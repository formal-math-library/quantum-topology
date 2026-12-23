import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.Other.Proofs.Lemmas.Category.SplitSimpleFamily.Extension

/-!
# Endofunctors of a fusion category as summands of multiplications

In a cocomplete fusion category every cocontinuous linear endofunctor that preserves compact
objects is, as a functor, a direct summand of multiplication by a compact object: at each simple
object `r` the value is a summand of `r ⊗ (rᘁ ⊗ F r)` because the unit is one of `r ⊗ rᘁ`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.10.
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

namespace Canon

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0 Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] [IsAlgClosed k] {M : Type u} [Category.{v} M] [Abelian M]
  [Linear k M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]
  [IsIndFusionCategory k M]

/-- A cocontinuous linear compact-preserving endofunctor of a cocomplete fusion category is a
direct summand of multiplication from the right by a compact object. -/
theorem IsIndFusionCategory.exists_retract_tensorRight (F : M ⥤ M)
    (hF : IsCocontinuousLinear k F) (hFc : IsCompactPreserving F) :
    ∃ d : M, IsFinitelyPresentable.{v} d ∧ Nonempty (Retract F (tensorRight d)) := by
  classical
  obtain ⟨ι, _, r, hr⟩ := exists_isSplitSimpleFamily k (M := M)
  have := IsIndMultifusionCategory.isMonoidal_compact k (C := M)
  have hc : ∀ i, IsFinitelyPresentable.{v} (r i) := fun i ↦
    IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hr.simple i)
  let _ := fun i ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) (r i) (hc i)).2.some
  -- the unit is a direct summand of each `r ⊗ rᘁ`
  have hs : ∀ i, ∃ s : r i ⊗ (r i)ᘁ ⟶ 𝟙_ M, η_ (r i) (r i)ᘁ ≫ s = 𝟙 _ := fun i ↦ by
    have := IsIndFusionCategory.simple_unit (k := k) (C := M)
    have := hr.simple i
    have : Mono (η_ (r i) (r i)ᘁ) := mono_of_nonzero_from_simple fun h ↦ id_nonzero (r i) (by
      have hz := ExactPairing.evaluation_coevaluation (r i) (r i)ᘁ
      rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
      simpa using ((λ_ (r i)).inv ≫= hz.symm) =≫ (ρ_ (r i)).hom)
    exact IsIndFiniteSemisimple.exists_retraction_of_mono k _
  choose s hs using hs
  let g : ULift.{v} ι → M := fun i ↦ (r i.down)ᘁ ⊗ F.obj (r i.down)
  refine ⟨⨁ g, isFinitelyPresentable_of_cofan (biproduct.isColimit g) fun i ↦ ?_, ?_⟩
  · exact ObjectProperty.prop_tensor (P₁ := isCardinalPresentable M Cardinal.aleph0.{v})
      (P₂ := isCardinalPresentable M Cardinal.aleph0.{v})
      (Q := isCardinalPresentable M Cardinal.aleph0.{v})
      (IsIndFiniteSemisimple.isFinitelyPresentable_rightDual k
        (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
        (fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2) _)
      (hFc _ (hc i.down))
  have hR : IsCocontinuousLinear k (tensorRight (⨁ g)) :=
    ⟨inferInstance, inferInstance, IsIndMultifusionCategory.preservesColimits_tensorRight k _⟩
  obtain ⟨i, hi, -⟩ := hr.existsUnique_natTrans hF hR fun j ↦
    (λ_ _).inv ≫ η_ (r j) (r j)ᘁ ▷ F.obj (r j) ≫ (α_ _ _ _).hom ≫ r j ◁ biproduct.ι g ⟨j⟩
  obtain ⟨p, hp, -⟩ := hr.existsUnique_natTrans hR hF fun j ↦
    r j ◁ biproduct.π g ⟨j⟩ ≫ (α_ _ _ _).inv ≫ s j ▷ F.obj (r j) ≫ (λ_ _).hom
  refine ⟨⟨i, p, hr.natTrans_ext hF fun j ↦ ?_⟩⟩
  rw [NatTrans.comp_app, hi, hp, NatTrans.id_app]
  simp [g, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, hs]

end Canon
