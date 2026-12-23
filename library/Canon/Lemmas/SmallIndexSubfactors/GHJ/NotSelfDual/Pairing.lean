import Canon.Lemmas.SmallIndexSubfactors.Duality.Click
import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Chain
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Overlaps

/-!
# The pairing of the two levels at a branch point

For `p` in `A 0 4` and `q` in `A 1 5` the number `tr (q p e₄ e₃ e₂ e₁)` is, for self-adjoint `p`
and `q`, the conjugate of the cell `tr (q e₁ e₂ e₃ e₄ p)` of the click. The pairing of the dual
lattice is its transpose, and its modulus is fixed when `q` is a univalent branch.

## Main results

* `SmallIndexSubfactors.GHJ.pairing_shift`: the transpose.
* `SmallIndexSubfactors.GHJ.IsThreeChain.normSq_pairing`: the modulus at a univalent branch.
-/

open LambdaLattice

namespace SmallIndexSubfactors.GHJ

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The word `e 4 * e 3 * e 2 * e 1`. -/
def word (L : LambdaLattice 𝔄) : 𝔄 := L.e 4 * L.e 3 * L.e 2 * L.e 1

/-- The pairing of `A 0 4` with `A 1 5` by the rotation of one strand. -/
def pairing (L : LambdaLattice 𝔄) (p q : 𝔄) : ℂ := L.tr (q * p * word L)

/-- The adjoint of the word is the ascending word. -/
theorem star_word (L : LambdaLattice 𝔄) : star (word L) = L.asc 0 4 := by
  simp [word, asc_succ, (L.e_isStarProjection _ _).isSelfAdjoint.star_eq, mul_assoc]

/-- The word lies in `A 0 5`. -/
theorem word_mem (L : LambdaLattice 𝔄) : word L ∈ L.alg 0 5 := by
  have := star_mem (L.asc_mem 0 4)
  rwa [← star_word, star_star] at this

/-- The word ends with `e 1`. -/
theorem word_mul_e_one (L : LambdaLattice 𝔄) : word L * L.e 1 = word L := by
  rw [word, mul_assoc, (L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq]

/-- The word times its adjoint. -/
theorem word_mul_star (L : LambdaLattice 𝔄) :
    word L * star (word L) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 3 • L.e 4 := by
  rw [← L.star_asc_mul_asc 0 3, ← star_word, star_star]

/-- The adjoint of the word times the word. -/
theorem star_word_mul (L : LambdaLattice 𝔄) :
    star (word L) * word L = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 3 • L.e 1 := by
  rw [← L.asc_mul_star_asc 0 3, ← star_word, star_star]

/-- The first two Jones projections move through the word. -/
theorem e_mul_word (L : LambdaLattice 𝔄) :
    L.e 1 * word L = ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 4 * L.e 3 * L.e 1) ∧
      L.e 2 * word L = ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 4 * L.e 2 * L.e 1) := by
  refine ⟨?_, ?_⟩
  · calc L.e 1 * word L = (L.e 1 * L.e 4) * L.e 3 * L.e 2 * L.e 1 := by
          simp only [word, mul_assoc]
      _ = L.e 4 * (L.e 1 * L.e 3) * L.e 2 * L.e 1 := by
          rw [L.e_mul_comm 1 4 le_rfl (by omega)]
          simp only [mul_assoc]
      _ = L.e 4 * L.e 3 * (L.e 1 * L.e 2 * L.e 1) := by
          rw [L.e_mul_comm 1 3 le_rfl (by omega)]
          simp only [mul_assoc]
      _ = _ := by rw [L.e_mul_e_succ_mul_e 1 le_rfl, mul_smul_comm]
  · calc L.e 2 * word L = (L.e 2 * L.e 4) * L.e 3 * L.e 2 * L.e 1 := by
          simp only [word, mul_assoc]
      _ = L.e 4 * (L.e 2 * L.e 3 * L.e 2) * L.e 1 := by
          rw [L.e_mul_comm 2 4 (by omega) (by omega)]
          simp only [mul_assoc]
      _ = _ := by rw [L.e_mul_e_succ_mul_e 2 (by omega), mul_smul_comm, smul_mul_assoc]

/-- The conjugate of the pairing of self-adjoint elements is the cell of the click. -/
theorem conj_pairing {p q : 𝔄} (hp : star p = p) (hq : star q = q) :
    (starRingEnd ℂ) (pairing L p q) = L.tr (q * L.asc 0 4 * p) := by
  rw [pairing, ← L.tr_star, star_mul, star_mul, star_word, hp, hq, ← mul_assoc, L.tr_mul_comm,
    ← mul_assoc]

/-- **The transpose.** The pairing of the dual lattice, read in the ambient algebra, is the
transpose of the pairing. -/
theorem pairing_shift {p q : 𝔄} (hp : p ∈ L.alg 0 4) (hps : star p = p) (hq : q ∈ L.alg 1 5)
    (hqs : star q = q) :
    L.tr (L.shift p * q * (L.e 5 * L.e 4 * L.e 3 * L.e 2)) = pairing L p q := by
  refine (starRingEnd ℂ).injective ?_
  have hasc : star (L.e 5 * L.e 4 * L.e 3 * L.e 2) = L.asc 1 4 := by
    simp [asc_succ, (L.e_isStarProjection _ _).isSelfAdjoint.star_eq, mul_assoc]
  have h := tr_click_shift_mul hp hq
  rw [tr_click_mul _ (L.alg_mono _ _ _ _ le_rfl (by omega) hq),
    tr_click_mul _ (L.alg_mono _ _ _ _ le_rfl (by omega) hp)] at h
  rw [conj_pairing hps hqs, ← mul_left_cancel₀
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')) h, ← L.tr_star,
    star_mul (L.shift p * q), hasc, star_mul, ← shift_star, hps, hqs, ← mul_assoc, L.tr_mul_comm,
    ← mul_assoc]

namespace IsThreeChain

variable {ν F : 𝔄} (h : IsThreeChain L ν F)
include h

/-- The complement of the end of the chain kills `word * q`. -/
theorem top_mul_word_mul {q : 𝔄} (hqp : IsStarProjection q)
    (hqJ : ∀ j ∈ L.dualIdeal 4, q * j = 0) : ν * (word L * q) = word L * q := by
  have e3 := (mul_e_eq_zero hqp hqJ (j := 3) (by omega) (by omega)).2
  have e4 := (mul_e_eq_zero hqp hqJ (j := 4) (by omega) (by omega)).2
  have h1 : L.e 1 * (word L * q) = 0 := by
    rw [← mul_assoc, (e_mul_word L).1, smul_mul_assoc, mul_assoc (L.e 4),
      ← L.e_mul_comm 1 3 le_rfl (by omega), mul_assoc, mul_assoc, e3, mul_zero, mul_zero,
      smul_zero]
  have h2 : L.e 2 * (word L * q) = 0 := by
    rw [← mul_assoc, (e_mul_word L).2, smul_mul_assoc,
      ← L.e_mul_comm 2 4 (by omega) (by omega), mul_assoc (L.e 2),
      ← L.e_mul_comm 1 4 le_rfl (by omega), mul_assoc, mul_assoc, e4, mul_zero, mul_zero,
      smul_zero]
  have := h.mul_eq_zero_of_mem_basicIdeal h.top.one_sub_mem h1 h2
  rw [sub_mul, one_mul, sub_eq_zero] at this
  exact this.symm

/-- **The modulus of the pairing at a univalent branch.** For `p` central and minimal in the new
part of `A 0 4` and `q` in the new part of `A 1 5` of trace `λ` times that of the end of the
chain, the squared modulus of the pairing is `λ ^ 6 * (tr p) ^ 2`. -/
theorem normSq_pairing {p q : 𝔄} (hb : IsBranchPair L 4 ν F p q)
    (htq : L.tr q = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν) :
    (Complex.normSq (pairing L p q) : ℂ) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 6 * L.tr p ^ 2 := by
  obtain ⟨tν, htν, hν⟩ := L.exists_tr_eq_pos h.top.proj h.ne_zero
  have hν0 : L.tr ν ≠ 0 := by rw [hν]; exact Complex.ofReal_ne_zero.2 htν.ne'
  set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlamdef
  have hps := hb.r_proj.isSelfAdjoint.star_eq
  have hqs := hb.s_proj.isSelfAdjoint.star_eq
  -- the branch of the dual is its own corner
  have hW := hb.wenzlCorner_left (by omega : 2 ≤ 4)
  have hqW : L.wenzl 1 ν q = q := by
    have hd := hW.minimal.2.1.sub_of_mul_eq_right hb.s_proj hW.mul_left
    refine (sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)).symm
    rw [hd.isSelfAdjoint.star_eq, hd.isIdempotentElem.eq, map_sub, hW.tr_eq, htq, sub_self]
  have hov : L.tr (L.wenzl 4 ν p * L.wenzl 1 ν q) = L.tr p * L.tr q / L.tr ν := by
    rw [tr_wenzl_mul_wenzl (by omega : 2 ≤ 4) hb, hqW, sub_self, mul_zero, map_zero, sub_zero,
      h.tr_dualTop]
  -- the weight of the cell
  have hY : L.tr (q * (L.asc 0 3 * (ν * L.e 4) * star (L.asc 0 3))) = lam ^ 4 * L.tr q := by
    have hw : word L = L.e 4 * star (L.asc 0 3) := by
      simp [word, asc_succ, (L.e_isStarProjection _ _).isSelfAdjoint.star_eq, mul_assoc]
    have hν4 : ν * L.e 4 = L.e 4 * ν * L.e 4 := by
      rw [L.e_mul_comm_of_mem (by omega) h.top.mem, mul_assoc ν,
        (L.e_isStarProjection 4 (by omega)).isIdempotentElem.eq]
    calc L.tr (q * (L.asc 0 3 * (ν * L.e 4) * star (L.asc 0 3)))
        = L.tr (ν * (word L * q) * star (word L)) := by
          rw [hν4, hw, star_mul, star_star,
            (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq,
            L.tr_mul_comm (ν * _),
            show q * (L.asc 0 3 * (L.e 4 * ν * L.e 4) * star (L.asc 0 3)) =
              q * (L.asc 0 3 * L.e 4 * (ν * (L.e 4 * star (L.asc 0 3)))) by simp only [mul_assoc],
            L.tr_mul_comm q]
          simp only [mul_assoc]
      _ = _ := by
          rw [h.top_mul_word_mul hb.s_proj hb.s_mul, L.tr_mul_comm, ← mul_assoc, star_word_mul,
            smul_mul_assoc, map_smul, smul_eq_mul, L.tr_mul_comm,
            L.tr_mul_e_one (by omega) hb.s_mem]
          ring
  have key := tr_cell_mul_conj (by omega : 2 ≤ 4) hb
  rw [← conj_pairing hps hqs, Complex.conj_conj, hov, ← Complex.normSq_eq_conj_mul_self] at key
  rw [key, hY, htq]
  field_simp

end IsThreeChain

end SmallIndexSubfactors.GHJ
