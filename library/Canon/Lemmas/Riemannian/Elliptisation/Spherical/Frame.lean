/-
Linear total differential equations and frames for positive definite forms.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear total differential equations and frames

* `Riemannian.eqOn_zero_of_norm_fderiv_le`: a map on a convex set whose derivative is bounded by a
  multiple of its norm and that vanishes at one point of the set vanishes on the set.
* `Riemannian.exists_linearEquiv_inner_eq`: a positive definite symmetric form is the inner
  product of a Euclidean space of the same dimension in suitable coordinates.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Riemannian

/-- A map on a convex set whose derivative is bounded by a multiple of its norm, and that vanishes
at a point of the set, vanishes on the whole set: uniqueness for linear total differential
equations. -/
theorem eqOn_zero_of_norm_fderiv_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : E → Z} {f' : E → E →L[ℝ] Z} {K : Set E} {c : E}
    (hK : Convex ℝ K) (hc : c ∈ K) {C : ℝ} (hf : ∀ y ∈ K, HasFDerivAt f (f' y) y)
    (hb : ∀ y ∈ K, ∀ u, ‖f' y u‖ ≤ C * ‖u‖ * ‖f y‖) (h0 : f c = 0) : ∀ y ∈ K, f y = 0 := by
  intro y hy
  set γ : ℝ → E := fun t => AffineMap.lineMap c y t with hγ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := fun t ht => hK.lineMap_mem hc hy ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) (f' (γ t) (y - c)) t := fun t ht =>
    (hf _ (hmem t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C * ‖y - c‖)
    (f := f ∘ γ) (f' := fun t => f' (γ t) (y - c))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [hγ, h0])
    (fun t ht => hb _ (hmem t (Ico_subset_Icc_self ht)) _) 1 (right_mem_Icc.2 zero_le_one)
  simpa [hγ] using h

/-- In suitable coordinates a positive definite symmetric bilinear form is the inner product of
a Euclidean space of the same dimension. -/
theorem exists_linearEquiv_inner_eq {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hPW : Module.finrank ℝ P = Module.finrank ℝ W)
    (B : P →L[ℝ] P →L[ℝ] ℝ) (hs : ∀ p q, B p q = B q p) (hpos : ∀ p, p ≠ 0 → 0 < B p p) :
    ∃ Φ : P ≃L[ℝ] W, ∀ p q, ⟪Φ p, Φ q⟫ = B p q := by
  let B₀ : LinearMap.BilinForm ℝ P :=
    LinearMap.mk₂ ℝ (fun p q => B p q) (fun a a' b => by simp) (fun s a b => by simp)
      (fun a b b' => by simp) (fun s a b => by simp)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B₀) ⟨hs⟩
  have hvpos : ∀ i, 0 < B (v i) (v i) := fun i => hpos _ (v.ne_zero i)
  let w := (stdOrthonormalBasis ℝ W).reindex (finCongr hPW.symm)
  let Φ₀ : P →ₗ[ℝ] W := v.constr ℝ fun i => √(B (v i) (v i)) • w i
  have hΦ : ∀ p q, ⟪Φ₀ p, Φ₀ q⟫ = B p q := by
    have : (innerₗ W).compl₁₂ Φ₀ Φ₀ = B₀ := by
      refine LinearMap.ext_basis v v fun i j => ?_
      simp only [LinearMap.compl₁₂_apply, Φ₀, Module.Basis.constr_basis, innerₗ_apply_apply,
        real_inner_smul_left, real_inner_smul_right, w.inner_eq_ite]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, mul_one, Real.mul_self_sqrt (hvpos i).le]
        rfl
      · rw [if_neg hij, mul_zero, mul_zero]
        exact (hv hij).symm
    intro p q
    exact LinearMap.congr_fun₂ this p q
  have hinj : Function.Injective Φ₀ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    by_contra h
    have := hpos p h
    rw [← hΦ, hp, inner_zero_left] at this
    exact lt_irrefl _ this
  exact ⟨(LinearEquiv.ofBijective Φ₀ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hPW).1 hinj⟩).toContinuousLinearEquiv,
    hΦ⟩

end Riemannian
