import Canon.Lemmas.Supplements.InvertibleObjects.Products
import Canon.Lemmas.Supplements.InvertibleObjects.ValueAtUnit

/-!
# Invertible linear functors are invertible objects

Let `f : D ⟶ C` be a symmetric monoidal functor that preserves small colimits, where the tensor
product of `C` does so in each variable.  The functors from `D` to `C` that are linear over `D` and
preserve small colimits are the objects of `C`, by their values at the unit.  They have a product,
whose unit is `f`, and the invertible ones are the invertible objects of `C`.

## Main definitions

* `Supplements.InvertibleObjects.linearFunctorsFrom`: the infinity-category of these functors.

## Main results

* `Supplements.InvertibleObjects.exists_isEquivalence_linearFunctorsFrom`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open FurtherTheory FurtherTheory.ModuleAlong FurtherTheory.UnitValue leftModuleOfFunctor
open FoundationalLemmas FoundationalLemmas.MonoidalTensor FurtherTheory.ModuleObjects

namespace Supplements.InvertibleObjects

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : D.total ⟶ C.total}
  {μ₀ : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶ underlying D.proj}
  {μ : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}

/-- The functors from `D` to `C` that are linear over `D`, which acts on `C` through `f`, and that
preserve small colimits. -/
noncomputable abbrev linearFunctorsFrom (hf : f ≫ C.proj = D.proj) : SSet.{u} :=
  cocontinuousLinearFunctors.{w} (associativeMonoidal D.proj)
    (toAlgebra (associativeMonoidal D.proj) (𝟙 _))
    (toAlgebra (associativeMonoidal C.proj) (associativeFunctor f hf))

/-- **The invertible linear functors from `D` are the invertible objects of `C`.**  The linear
functors from `D` to `C` that preserve small colimits are the objects of `C`: here `v` sends such a
functor `F` to its value at the unit, and `φ F`, which is `F` on objects, sends `a` to `f a ⊗ v F`.
The functor `F` has an inverse `G`, for which `F a ⊗ G b` is `f (a ⊗ b)`, exactly when the object
`v F` has an inverse for the tensor product. -/
theorem exists_isEquivalence_linearFunctorsFrom (hf : IsSymMonFunctor D.proj C.proj f)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NFin.pt 1)))
    (hμc : PreservesColimitsInEachVariable.{w} μ)
    (hμ₀ : D.IsTensorProduct μ₀) (hμ : C.IsTensorProduct μ) :
    ∃ (v : linearFunctorsFrom.{w} hf.1 ⟶ underlying C.proj)
      (φ : (linearFunctorsFrom.{w} hf.1) _⦋0⦌ →
        ((underlying D.proj : SSet.{u}) ⟶ underlying C.proj)),
      InfinityCat.IsEquivalence v ∧
        (∀ F (hF : IsLinearFunctor _ _ _ ((homVertexEquiv _ _).symm F.1)), AreNaturallyEquivalent
          (hF.underlying ≫ fibreSource (Limits.pullback.lift_snd _ _ _) 0 ≫
            associativeUnderlying C.proj)
          (source₀ _ ≫ associativeUnderlying D.proj ≫ φ F)) ∧
        (∀ F, AreNaturallyEquivalent (φ F)
          (lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const (v.app _ F)) ≫ μ)) ∧
        ∀ F, (∃ G, AreNaturallyEquivalent ((φ F ⊗ₘ φ G) ≫ μ)
            (μ₀ ≫ fibreMap f hf.1 (NFin.pt 1))) ↔
          ∃ y, C.IsUnitObject (μ.app _ (v.app _ F, y)) := by
  have hf' : associativeFunctor f hf.1 ≫ associativeMonoidal C.proj = associativeMonoidal D.proj :=
    Limits.pullback.lift_snd _ _ _
  have := C.isSymmetricMonoidal
  have := D.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  have := isIso_associativeUnderlying D.proj
  have hαC := ExteriorProduct.isEquivalence_associativeUnderlying C.proj
  obtain ⟨_, _, -⟩ := id hαC
  have hT := hμ.isMonoidalProduct
  obtain ⟨v, φ, hv, hφ, hφ'⟩ := exists_isEquivalence_value
    (isDeltaMonoidal_associativeMonoidal D.proj) (ZeroTensor.isMonoidalFunctor_lift hf) hT
    (fun T h => by
      have e := (areNaturallyEquivalent_of_isMonoidalProduct h hT).comp_right
        (associativeUnderlying C.proj)
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at e
      exact preservesColimitsInEachVariable_of_comp hαC hαC.preservesSmallColimits
        hαC.preservesSmallColimits hμc e)
    (ExteriorProduct.preservesSmallColimits_associativeFunctor hf.1 hfc hf')
  have key (F) : AreNaturallyEquivalent
      (inv (associativeUnderlying D.proj) ≫ φ F ≫ associativeUnderlying C.proj)
      (lift (fibreMap f hf.1 (NFin.pt 1))
        (SSet.const ((v ≫ associativeUnderlying C.proj).app _ F)) ≫ μ) := by
    let g : (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u}) ⟶
      deltaUnderlying 1 (associativeMonoidal C.proj) := fibreMap (associativeFunctor f hf.1) hf' _
    have hg : g ≫ associativeUnderlying C.proj =
        associativeUnderlying D.proj ≫ fibreMap f hf.1 (NFin.pt 1) :=
      ExteriorProduct.fibreMap_associativeFunctor hf.1 hf'
    have h : AreNaturallyEquivalent (φ F) (lift g (SSet.const (v.app _ F)) ≫ _) := hφ F
    have h' := (h.comp_left (inv (associativeUnderlying D.proj))).comp_right
      (associativeUnderlying C.proj)
    simp only [Category.assoc, comp_lift_assoc, comp_const, lift_map_assoc, hg, IsIso.inv_hom_id,
      Category.comp_id, IsIso.inv_hom_id_assoc, const_comp] at h'
    exact h'
  refine ⟨v ≫ associativeUnderlying C.proj, fun F =>
    inv (associativeUnderlying D.proj) ≫ φ F ≫ associativeUnderlying C.proj, hv.comp hαC,
    fun F hF => ?_, key, fun F => ?_⟩
  · have h := (hφ' F hF).comp_right (associativeUnderlying C.proj)
    simp only [IsIso.hom_inv_id_assoc] at h ⊢
    exact h
  · obtain ⟨u, hu⟩ := C.exists_unit_object
    have hf₁ : AreNaturallyEquivalent (fibreMap f hf.1 (NFin.pt 1))
        (lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const u) ≫ μ) := by
      have h := (areNaturallyEquivalent_tensor_const hμ hu).comp_left (fibreMap f hf.1 (NFin.pt 1))
      rw [comp_lift_assoc, comp_const, Category.comp_id] at h
      exact h.symm
    refine ⟨fun ⟨G, hG⟩ => ⟨(v ≫ associativeUnderlying C.proj).app _ G, ?_⟩,
      fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨i⟩ := (areNaturallyEquivalent_product_iff hf hμ₀ hμ (key F) (key G) hf₁).1 hG
      obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
      exact isUnitObject_of_isInvertibleEdge hu he
    · obtain ⟨_, _, w, -, hw⟩ := hv.comp hαC
      refine ⟨w.app _ y, (areNaturallyEquivalent_product_iff hf hμ₀ hμ (key F) (key _) hf₁).2 ?_⟩
      obtain ⟨i⟩ := vertexIso_app_pair μ ((v ≫ associativeUnderlying C.proj).app _ F)
        (vertexIso_app hw y)
      obtain ⟨j⟩ := nonempty_iso_of_isUnitObject hy hu
      exact ⟨i ≪≫ j⟩

end Supplements.InvertibleObjects
