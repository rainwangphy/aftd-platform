import AFTD.Prelude
import AFTD.Kb.Tcs.BrgcWord
import AFTD.Kb.Tcs.BrgcNecklaceFirstRank
import AFTD.Kb.Tcs.BitwordNecklaceAdjacent
import AFTD.Kb.Tcs.BitwordNecklaceAdjacentOfBrgcRankReflection
import AFTD.Kb.Tcs.BrgcConsecutiveFirstRankWordOneBit
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankModFour
import AFTD.Kb.Tcs.BitwordRotate

/-!
# brgc_necklace_order_consecutive_adjacent_of_prime

Topic: combinatorics   Node: 1d1a7512eb6e

Provenance: original. Related work: arXiv:2610.24758 (Optimal single-track Gray codes from Gray-ordered necklaces), Conjecture 1 (prime case of a conjecture from 2007), Sec. 1. The paper verifies it for all primes n <= 47 by computation and proves it implies optimal single-track Gray codes; it fails for composite n such as 6 and 9.

For every prime n, consecutive necklaces of D_n (the nonconstant binary necklaces of length n ordered by the binary reflected Gray code rank of their first occurrence) are adjacent in the necklace graph Q_n: some representatives differ in exactly one bit.
-/

theorem brgc_necklace_order_consecutive_adjacent_of_prime :
    ∀ n : ℕ, n.Prime → ∀ t t' : ℕ, brgc_necklace_first_rank n t →
      brgc_necklace_first_rank n t' → t < t' →
      (∀ s, t < s → s < t' → ¬ brgc_necklace_first_rank n s) →
      bitword_necklace_adjacent n (brgc_word t) (brgc_word t') := by
  intro n hp t u ht hu tu between
  obtain ⟨k,hk,e⟩ := brgc_consecutive_first_rank_word_one_bit n hp t u ht hu tu between
  exact ⟨0,hp.pos,k,hk,by simpa only [Function.iterate_zero_apply] using e⟩
