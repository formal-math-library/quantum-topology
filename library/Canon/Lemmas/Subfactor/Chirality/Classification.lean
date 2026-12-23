import Canon.Lemmas.Subfactor.Chirality.Conjugate
import Canon.Lemmas.Subfactor.Chirality.Critical
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A fork has at most two lattices, exchanged by conjugation

By the phase equation two lattices with the dimensions of the same fork and the same modulus have
equal or conjugate phases, so the second is isomorphic to the first or to its conjugate. For the
fork without a further vertex the phase is `-1` and there is one lattice; when `q ^ (2 n + 2)` is
not real the lattice is not isomorphic to its conjugate.

## Main results

* `LambdaLattice.HasCriticalDims.isomorphic_or_isomorphic_conjugate`: at most two.
* `LambdaLattice.HasCriticalDims.isomorphic_of_pow_eq_neg_one`: one, when the phase is `-1`.
* `LambdaLattice.HasCriticalDims.not_isomorphic_conjugate`: two, when the phase is not real.
-/

open Module
open scoped ComplexConjugate
open ConjugateSpace

universe u v

namespace LambdaLattice

variable {𝔄 : Type u} {𝔅 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {n m : ℕ} {x : 𝔄} {x' : 𝔅} {ω ω' : ℂ}

/-- The conjugate lattice has the same dimensions. -/
theorem HasCriticalDims.conjugate (h : L.HasCriticalDims n m) :
    L.conjugate.HasCriticalDims n m :=
  ⟨h.two_le, h.le_two_mul, h.eval_ne_zero, h.eval_m_ne_zero,
    fun k hk => (finrank_starSubalgebraOrderIso _).trans (h.finrank_lt k hk),
    (finrank_starSubalgebraOrderIso _).trans h.finrank_self,
    (finrank_starSubalgebraOrderIso _).trans_le h.finrank_succ, h.modulus_cases⟩

/-- A lattice of one new element and its phase give one of the conjugate phase. -/
theorem IsCritical.exists_conjugate (hd : L.HasCriticalDims n m) (h : L.IsCritical n x ω) :
    ∃ y, L.conjugate.IsCritical n y (conj ω) := by
  obtain ⟨y, ω₀, hy⟩ := hd.conjugate.exists_isCritical
  obtain ⟨g, hg, c, hc⟩ := hy.alg_self _ h.capless.conjugate.mem
  refine ⟨y, ?_⟩
  have hX := h.capless.conjugate
  have hg0 : g = 0 := by
    refine L.conjugate.eq_zero_of_tr_star_mul_self ?_
    have e₁ := hX.tr_mul_of_mem (L.conjugate.jonesAlg_mono le_rfl (Nat.le_succ n) (star_mem hg))
    have e₂ := hy.capless.tr_mul_of_mem
      (L.conjugate.jonesAlg_mono le_rfl (Nat.le_succ n) (star_mem hg))
    rwa [hc, mul_add, map_add, mul_smul_comm, map_smul, e₂, smul_zero, add_zero] at e₁
  rw [hg0, zero_add] at hc
  have hc0 : c ≠ 0 := fun h0 => h.ne_zero (by
    have e := hc; rw [h0, zero_smul] at e; exact e)
  have hy2 := hy.capless.tr_sq_ne_zero hy.ne_zero
  have hcr : star c = c := by
    have e := hX.star_eq
    rw [hc, star_smul, hy.capless.star_eq] at e
    have e' := congrArg (fun z => L.conjugate.tr (y * z)) e
    simp only [mul_smul_comm, map_smul, smul_eq_mul] at e'
    exact mul_right_cancel₀ hy2 e'
  have hS : star (L.conjugate.cupSide n y) = conj ω • L.conjugate.cupSide n y := by
    have e := star_cupSide_conjugate (x := x) h.star_side
    rw [hc, cupSide_smul, star_smul, hcr, smul_comm] at e
    exact smul_right_injective _ hc0 e
  exact ⟨hy.two_le, hy.capless, hy.ne_zero, hy.alg_lt, hy.alg_self, hy.side_mem, hS,
    by rw [Complex.conj_conj, mul_comm]; exact h.mul_conj, hy.gen, hy.gen_one⟩

namespace HasCriticalDims

variable (h : L.HasCriticalDims n m)
include h

/-- **At most two lattices.** -/
theorem isomorphic_or_isomorphic_conjugate {m' : ℕ} (h' : L'.HasCriticalDims n m')
    (hd : L.modulus = L'.modulus) {q : ℂ} (hq : q ≠ 0) (hqq : q ≠ q⁻¹)
    (hdq : (L.modulus : ℂ) = q + q⁻¹) :
    L'.Isomorphic L ∨ L'.Isomorphic L.conjugate := by
  obtain ⟨x, ω, hx⟩ := h.exists_isCritical
  obtain ⟨x', ω', hx'⟩ := h'.exists_isCritical
  have hconj : conj ω = ω⁻¹ := eq_inv_of_mul_eq_one_right hx.mul_conj
  have key : ω' = ω ∨ ω' = ω⁻¹ := by
    rcases h.pow_eq_phase hx hq hqq hdq with e | e <;>
      rcases h'.pow_eq_phase hx' hq hqq (hd ▸ hdq) with e' | e' <;>
      rw [e] at e'
    exacts [Or.inl e'.symm, Or.inr (inv_eq_iff_eq_inv.1 e'.symm), Or.inr e'.symm,
      Or.inl (inv_injective e').symm]
  rcases key with rfl | rfl
  · exact Or.inl (h'.isomorphic h hd.symm hx' hx)
  · obtain ⟨y, hy⟩ := hx.exists_conjugate h
    rw [hconj] at hy
    exact Or.inr (h'.isomorphic h.conjugate hd.symm hx' hy)

/-- **One lattice when the phase is `-1`.** -/
theorem isomorphic_of_pow_eq_neg_one {m' : ℕ} (h' : L'.HasCriticalDims n m')
    (hd : L.modulus = L'.modulus) {q : ℂ} (hq : q ≠ 0) (hqq : q ≠ q⁻¹)
    (hdq : (L.modulus : ℂ) = q + q⁻¹) (hq1 : q ^ (2 * n + 2) = -1) : L.Isomorphic L' := by
  obtain ⟨x, ω, hx⟩ := h.exists_isCritical
  obtain ⟨x', ω', hx'⟩ := h'.exists_isCritical
  have hω : ∀ {r : ℂ}, (q ^ (2 * n + 2) = r ∨ q ^ (2 * n + 2) = r⁻¹) → r = -1 := fun {r} hr => by
    rcases hr with e | e <;> rw [hq1] at e
    · exact e.symm
    · rw [← inv_inv r, ← e, inv_neg, inv_one]
  have e₁ := hω (h.pow_eq_phase hx hq hqq hdq)
  have e₂ := hω (h'.pow_eq_phase hx' hq hqq (hd ▸ hdq))
  exact h.isomorphic h' hd (e₁ ▸ hx) (e₂ ▸ hx')

/-- **Two lattices when the phase is not real.** -/
theorem not_isomorphic_conjugate {q : ℂ} (hq : q ≠ 0) (hqq : q ≠ q⁻¹)
    (hdq : (L.modulus : ℂ) = q + q⁻¹) (hne : q ^ (2 * n + 2) ≠ (q ^ (2 * n + 2))⁻¹) :
    ¬ L.Isomorphic L.conjugate := by
  intro hiso
  obtain ⟨x, ω, hx⟩ := h.exists_isCritical
  obtain ⟨y, hy⟩ := hx.exists_conjugate h
  have e := hx.phase_eq hy hiso
  rw [eq_inv_of_mul_eq_one_right hx.mul_conj] at e
  rcases h.pow_eq_phase hx hq hqq hdq with e' | e' <;> rw [e'] at hne
  · exact hne e
  · exact hne (by rw [inv_inv]; exact e.symm)

end HasCriticalDims

/-- The root `exp (π i / h)` of the modulus `2 cos (π / h)`. -/
theorem exists_root_of_modulus_eq {h : ℕ} (hh : 2 ≤ h) {d : ℝ}
    (hd : d = 2 * Real.cos (Real.pi / h)) :
    ∃ q : ℂ, q ≠ 0 ∧ q ≠ q⁻¹ ∧ (d : ℂ) = q + q⁻¹ ∧
      ∀ k : ℕ, q ^ k = Complex.exp ((k * (Real.pi / h) : ℝ) * Complex.I) := by
  refine ⟨Complex.exp ((Real.pi / h : ℝ) * Complex.I), Complex.exp_ne_zero _, fun e => ?_, ?_,
    fun k => ?_⟩
  · rw [← Complex.exp_neg] at e
    have h1 := congrArg Complex.im e
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg] at h1
    have hpos : 0 < Real.sin (Real.pi / h) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
      refine div_lt_self Real.pi_pos ?_
      exact_mod_cast lt_of_lt_of_le one_lt_two hh
    linarith
  · rw [hd, ← Complex.exp_neg, ← neg_mul, Complex.ofReal_mul, Complex.ofReal_cos,
      Complex.cos]
    push_cast
    ring
  · rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf

end LambdaLattice
