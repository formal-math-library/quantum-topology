/-
Domination of products of forms by linear scales in suitable coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination

/-!
# Domination by linear scales

If factors of a product of top degree are, through the differential of an injective change of
coordinates with bounded image, bounded on vectors respecting linear scales, then the value of
the product on a basis is dominated by an integrable function.

## Main results

* `QuantisationTheory.BVBFV.exists_domination_of_linearScales`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set
open _root_.BVBFV (HomForm wedgeValue IsLinearScaleTame exists_linearScaleBound)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {X J A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [Fintype J] [Fintype A]

/-- **Products of factors bounded by the scales are dominated by an integrable function.** -/
theorem exists_domination_of_linearScales (H : J → X →L[ℝ] ℝ)
    (D : A → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (μ : Measure X) [μ.IsAddHaarMeasure] {N : ℕ}
    (B : Basis (Fin N) ℝ X) {I : Type*} (L : List I) (deg : I → ℕ)
    (b : X → ∀ j, X [⋀^Fin (deg j)]→L[ℝ] ℝ) {Z : X → X} {S : Set X} (hS : MeasurableSet S)
    (hd : ∀ z ∈ S, HasFDerivAt Z (fderiv ℝ Z z) z) (hinj : InjOn Z S)
    (hbdd : Bornology.IsBounded (Z '' S)) (hH : ∀ z ∈ S, ∀ j, 0 < H j (Z z))
    (hD : ∀ z ∈ S, ∀ a, D a (Z z) ≠ 0)
    (hb : ∀ C : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ S, ∀ j ∈ L,
      ∃ a : X [⋀^Fin (deg j)]→L[ℝ] ℝ,
        (∀ u : Fin (deg j) → X, b z j u = a (⇑(fderiv ℝ Z z) ∘ u)) ∧
        ∀ x, (∀ i, IsLinearScaleTame H D C (Z z) (x i)) → |a x| ≤ R) :
    ∃ g : X → ℝ, Integrable g μ ∧ ∀ z ∈ S,
      |wedgeValue (L.map fun j => (⟨deg j, b z j⟩ : HomForm X)) B| ≤ g z := by
  classical
  obtain ⟨C, g, hg, hbound⟩ := exists_linearScaleBound H D μ B
  obtain ⟨R, hR0, hR⟩ := hb C
  obtain ⟨W, -, hW⟩ := _root_.BVBFV.exists_wedgeValue_bound (V := X) L deg R hR0 N
  refine ⟨S.indicator fun z => W * (|(fderiv ℝ Z z).det| * g (Z z)), ?_, fun z hz => ?_⟩
  · have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hS
      (fun z hz => (hd z hz).hasFDerivWithinAt) hinj g).1 (hg _ hbdd)
    simp only [smul_eq_mul] at h
    exact (integrable_indicator_iff hS).2 (h.const_mul W)
  rw [indicator_of_mem hz]
  choose a ha ha' using fun j : {j // j ∈ L} => hR z hz j.1 j.2
  let a' : ∀ j, X [⋀^Fin (deg j)]→L[ℝ] ℝ := fun j => if hj : j ∈ L then a ⟨j, hj⟩ else 0
  obtain ⟨Ω, hΩ⟩ := _root_.BVBFV.exists_alternatingMap_eq_wedgeValue
    (L.map fun j => (⟨deg j, a' j⟩ : HomForm X)) N
  have hval : wedgeValue (L.map fun j => (⟨deg j, b z j⟩ : HomForm X)) B =
      LinearMap.det (fderiv ℝ Z z : X →ₗ[ℝ] X) * Ω B := by
    refine ((_root_.BVBFV.wedgeValue_map_congr L deg (b z) a' id (⇑(fderiv ℝ Z z))
      (fun j hj u => ?_) _).trans (hΩ _).symm).trans ?_
    · simp only [a', dif_pos hj, Function.id_comp]
      exact ha ⟨j, hj⟩ u
    · exact (Manifold.alternatingMap_apply_comp_basis B Ω
        (fderiv ℝ Z z : X →ₗ[ℝ] X)).trans (smul_eq_mul _ _)
  have hΩB : |Ω B| ≤ W * g (Z z) := by
    refine hbound (Z z) (hH z hz) (hD z hz) Ω W fun x hx => ?_
    rw [hΩ]
    refine hW {y | IsLinearScaleTame H D C (Z z) y} a' (fun j hj y hy => ?_) x hx
    simp only [a', dif_pos hj]
    exact ha' ⟨j, hj⟩ y hy
  rw [hval, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hΩB (abs_nonneg _)

end QuantisationTheory.BVBFV
