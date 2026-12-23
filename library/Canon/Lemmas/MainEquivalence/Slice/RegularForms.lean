import Canon.Lemmas.MainEquivalence.GenusOne.ChartGenus
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary

/-!
# Regular forms on a curve with two charts

Let `F` be the field of functions of a curve of positive genus, with the derivation `d` of the
fields of two charts. There are a function `y` with `d y = 1` and a regular form `f • D y`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.genus_eq_curveGenus`
* `CurveField.exists_regularForm`: regular forms other than zero.
* `MainEquivalence.apply_baseDerivation`: the derivation on the functions on the overlap.
* `MainEquivalence.exists_smul_mem_regularForms`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory CurveField Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (IsFunctionField)
open KaehlerDifferential (D)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open SatakeTheory.MainEquivalence (curveGenus)
open scoped KaehlerDifferential

variable {k : Type u} [Field k] [IsAlgClosed k] {F : Type u} [Field F] [Algebra k F]

/-- The genus of a field of functions is that of the curve. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.genus_eq_curveGenus
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : IsFunctionField ψ) :
    genus k F = curveGenus X := by
  let g : C.toTwoChartCurve.A →ₐ[k] F := ψ.comp Algebra.TensorProduct.includeRight
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A F := .of_algebraMap_eq' g.comp_algebraMap.symm
  let e := Algebra.TensorProduct.lid k C.toTwoChartCurve.A
  have hg (a) : ψ a = g (e a) := congrArg ψ (e.symm_apply_apply a).symm
  have := (faithfulSMul_iff_algebraMap_injective C.toTwoChartCurve.A F).2
    (hψ.injective.comp e.symm.injective)
  have : IsFractionRing C.toTwoChartCurve.A F := .of_field _ F fun z ↦ by
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
    exact ⟨e a, e b, by rw [hg, hg]; rfl⟩
  exact SatakeTheory.MainEquivalence.genus_eq_curveGenus C F

/-- A curve of positive genus has a regular form other than zero. -/
theorem CurveField.exists_regularForm [CharZero k] [IsCurveField k F] (hg : genus k F ≠ 0) :
    ∃ η : Ω[F⁄k], η ≠ 0 ∧ ∀ x, η ∈ regularForms x := by
  have hd : 0 < finrank k (dualForms (regular : Place k F → Submodule k F)) := by
    rw [finrank_dualForms isLatticeFamily_regular]
    exact Nat.pos_of_ne_zero hg
  have := Module.nontrivial_of_finrank_pos hd
  obtain ⟨η, hη⟩ := exists_ne (0 : dualForms (regular : Place k F → Submodule k F))
  exact ⟨η.1 1, fun h ↦ hη (Subtype.ext (LinearMap.ext_ring h)),
    fun x ↦ η.2 x 1 (mem_regular.2 (one_mem _))⟩

namespace MainEquivalence

variable {C : TwoChartCurve k} {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {d : Derivation k F F} (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
include hd

omit [IsAlgClosed k] in
/-- The derivation of the field of functions on the functions on the overlap. -/
theorem apply_baseDerivation (a : k ⊗[k] C.A) : d (ψ a) = ψ (baseDerivation k E.D a) := by
  induction a with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r a =>
    have h (b : C.A) : r ⊗ₜ[k] b = r • (1 ⊗ₜ[k] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [baseDerivation_tmul, h, h, _root_.map_smul ψ, _root_.map_smul ψ, d.map_smul, hd]

/-- **A coordinate and a regular form.** -/
theorem exists_smul_mem_regularForms [CharZero k] [IsCurveField k F] (hE : E.IsDual)
    (hg : genus k F ≠ 0) :
    ∃ y f : F, d y = 1 ∧ f ≠ 0 ∧ ∀ x, f • D k F y ∈ regularForms x := by
  obtain ⟨φ, -, hφ⟩ := hE.exists₁
  let y := ψ (1 ⊗ₜ C.i₁ (φ Polynomial.X))
  have hy : d y = 1 := by
    rw [hd, E.map₁, hφ, map_one]
    exact map_one ψ
  have hy0 : D k F y ≠ 0 := fun h ↦ by simpa [h, hy] using d.liftKaehlerDifferential_comp_D y
  obtain ⟨η, hη, hη'⟩ := exists_regularForm hg
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hy0 η
  exact ⟨y, f, hy, fun h ↦ hη (by rw [h, zero_smul]), hη'⟩

end MainEquivalence

end
