import Canon.Lemmas.FurtherTheory.BalancedTensorProduct.MonoidalFunctor
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Extension
import Canon.Lemmas.FurtherTheory.LinearFunctors.LinearSection
import Canon.Lemmas.FurtherTheory.QCModule.ActionValues
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.UnitObjectExists

/-!
# Symmetric monoidal functors preserve unit objects and tensor products

The unit objects of a symmetric monoidal infinity-category are those of the monoidal
infinity-category that underlies it.  So the symmetric monoidal functors preserve them, as they
preserve tensor products.

## Main results

* `Supplements.InvertibleObjects.isMonoidalUnit_iff_isUnitObject`
* `Supplements.InvertibleObjects.areNaturallyEquivalent_tensor_fibreMap`
* `Supplements.InvertibleObjects.isUnitObject_fibreMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open FoundationalLemmas FoundationalLemmas.MonoidalTensor FurtherTheory FurtherTheory.ModuleObjects

namespace Supplements.InvertibleObjects

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- A unit of the underlying monoidal infinity-category is equivalent to every unit object. -/
theorem vertexIso_of_isMonoidalUnit
    {x : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    {z : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : IsMonoidalUnit (associativeMonoidal C.proj) x)
    (hz : C.IsUnitObject z) :
    (underlying C.proj : SSet.{u}).VertexIso ((associativeUnderlying C.proj).app _ x) z := by
  have := isIso_associativeUnderlying C.proj
  have := quasicategory_underlying C
  obtain ⟨μ, hμ⟩ := exists_isTensorProduct C
  let α := associativeUnderlying C.proj
  have h := ((areNaturallyEquivalent_unit_left hμ.isMonoidalProduct hx).comp_left
    (inv α)).comp_right α
  simp only [comp_lift_assoc, comp_const, Category.comp_id, lift_map_assoc, const_comp,
    Category.assoc, α, Category.id_comp, IsIso.inv_hom_id] at h
  obtain ⟨i⟩ := vertexIso_app h z
  obtain ⟨j⟩ := vertexIso_app (areNaturallyEquivalent_tensor_const hμ hz) (α.app _ x)
  have e₁ : (lift (SSet.const (α.app _ x)) (𝟙 _) ≫ μ).app _ z = μ.app _ (α.app _ x, z) :=
    congrArg (fun v => μ.app _ (v, z)) (SSet.const_app_vertex (α.app _ x) z)
  have e₂ : (lift (𝟙 _) (SSet.const z) ≫ μ).app _ (α.app _ x) = μ.app _ (α.app _ x, z) :=
    congrArg (fun v => μ.app _ (α.app _ x, v)) (SSet.const_app_vertex z (α.app _ x))
  exact ⟨(e₂ ▸ j).symm ≪≫ (e₁ ▸ i)⟩

/-- **The two notions of a unit agree.** -/
theorem isMonoidalUnit_iff_isUnitObject
    {x : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌} :
    IsMonoidalUnit (associativeMonoidal C.proj) x ↔
      C.IsUnitObject ((associativeUnderlying C.proj).app _ x) := by
  have := quasicategory_underlying C
  have := C.isSymmetricMonoidal
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨z, hz⟩ := C.exists_unit_object
    obtain ⟨i⟩ := vertexIso_of_isMonoidalUnit hx hz
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact isUnitObject_of_isInvertibleEdge hz he
  · have h := isDeltaMonoidal_associativeMonoidal C.proj
    have := h.isCoCartesianFibration.1
    have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
      quasicategory_fibre _ _
    obtain ⟨u, hu⟩ := UnitValue.exists_unit h
    obtain ⟨i⟩ := vertexIso_of_isEquivalence
      (ExteriorProduct.isEquivalence_associativeUnderlying C.proj)
      (vertexIso_of_isMonoidalUnit hu hx)
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact isMonoidalUnit_of_isInvertibleEdge hu he

variable {D : SymmetricMonoidalInfinityCategory.{u}} {f : D.total ⟶ C.total}
  (hf : IsSymMonFunctor D.proj C.proj f)

/-- **Symmetric monoidal functors preserve tensor products**, up to natural equivalence. -/
theorem areNaturallyEquivalent_tensor_fibreMap
    {μ₀ : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶ underlying D.proj}
    {μ : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hμ₀ : D.IsTensorProduct μ₀) (hμ : C.IsTensorProduct μ) :
    AreNaturallyEquivalent (μ₀ ≫ fibreMap f hf.1 (NFin.pt 1))
      ((fibreMap f hf.1 (NFin.pt 1) ⊗ₘ fibreMap f hf.1 (NFin.pt 1)) ≫ μ) := by
  have := D.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  have := isIso_associativeUnderlying D.proj
  have hf' : IsMonoidalFunctor (associativeMonoidal D.proj) (associativeMonoidal C.proj)
    (associativeFunctor f hf.1) := ZeroTensor.isMonoidalFunctor_lift hf
  let g : (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u}) ⟶
    deltaUnderlying 1 (associativeMonoidal C.proj) := fibreMap (associativeFunctor f hf.1) hf'.1 _
  have hg : g ≫ associativeUnderlying C.proj =
      associativeUnderlying D.proj ≫ fibreMap f hf.1 (NFin.pt 1) :=
    ExteriorProduct.fibreMap_associativeFunctor hf.1 hf'.1
  have h := ((areNaturallyEquivalent_tensor_map hf' hμ₀.isMonoidalProduct hμ.isMonoidalProduct
    (f₁ := g) (Subcomplex.lift_ι _ _)).comp_left
      (inv (associativeUnderlying D.proj) ⊗ₘ inv (associativeUnderlying D.proj))).comp_right
        (associativeUnderlying C.proj)
  simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc, hg, IsIso.inv_hom_id,
    Category.comp_id, Category.id_comp, IsIso.inv_hom_id_assoc, id_tensorHom_id] using h

/-- Symmetric monoidal functors preserve unit objects. -/
theorem isUnitObject_fibreMap {x : (underlying D.proj : SSet.{u}) _⦋0⦌} (hx : D.IsUnitObject x) :
    C.IsUnitObject ((fibreMap f hf.1 (NFin.pt 1)).app _ x) := by
  have := D.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := isIso_associativeUnderlying D.proj
  have hf' : IsMonoidalFunctor (associativeMonoidal D.proj) (associativeMonoidal C.proj)
    (associativeFunctor f hf.1) := ZeroTensor.isMonoidalFunctor_lift hf
  obtain ⟨y, rfl⟩ : ∃ y, (associativeUnderlying D.proj).app _ y = x :=
    ⟨(inv (associativeUnderlying D.proj)).app _ x,
      congrArg (fun φ : (underlying D.proj : SSet.{u}) ⟶ underlying D.proj => φ.app _ x)
        (IsIso.inv_hom_id (associativeUnderlying D.proj))⟩
  refine (congrArg (fun φ : (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u}) ⟶
    underlying C.proj => C.IsUnitObject (φ.app _ y))
      (ExteriorProduct.fibreMap_associativeFunctor hf.1 hf'.1)).mp ?_
  exact isMonoidalUnit_iff_isUnitObject.1 (UnitValue.isMonoidalUnit_fibreMap
    (isDeltaMonoidal_associativeMonoidal C.proj) hf' (isMonoidalUnit_iff_isUnitObject.2 hx))

end Supplements.InvertibleObjects
