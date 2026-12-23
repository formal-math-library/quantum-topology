import Canon.Bridge.Proofs.ModularExtension
import Canon.Lemmas.SharedLemmasB.SuperVectorCategory
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# Super-modular categories: the two definitions agree

`TensorCat.IsSuperModular B θ` is a condition on a unitary braided fusion category with a given
dagger and a given ribbon structure `θ`, and asks that the Müger centre be braided equivalent to
the category of super vector spaces. `Canon.IsSuperModular B` is a condition on a ribbon category,
asks for the existence of a dagger, and of the Müger centre only that its simple objects be the
unit object and one fermion. A ribbon category satisfies the second exactly when it has a dagger
for which the first holds with its own twist.

The direction from the first to the second is proved in `Canon.Bridge.Proofs.ModularExtension`.
-/

universe v u

namespace SharedLemmasB.SuperModular

open CategoryTheory MonoidalCategory TensorCat

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [BraidedCategory B]

/-- If the transparent simple objects are the unit object and one fermion, the Müger centre is
braided equivalent to the category of super vector spaces. -/
theorem isBraidedEquivalent_mugerCenter [IsFusion ℂ B]
    (h : Canon.HasSuperVectorMuegerCentre B) :
    IsBraidedEquivalent ℂ (mugerCenter B).FullSubcategory SVec.1 := by
  obtain ⟨f, hf, hfc, hall⟩ := h
  have : IsFusion ℂ (mugerCenter B).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory ℂ _
  have h1 : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  have hs (X : (mugerCenter B).FullSubcategory) : Simple X ↔ Simple X.obj :=
    SemisimpleAbelian.simple_fullSubcategory_iff (k := ℂ) _ X
  have hf1 : IsEmpty (f ≅ 𝟙_ B) := by
    refine ⟨fun e => ?_⟩
    have hβ : (β_ (𝟙_ B) (𝟙_ B)).hom = -𝟙 _ := braiding_self_eq_neg_id_of_iso e.symm hf.3
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, eq_neg_iff_add_eq_zero,
      ← two_smul ℂ, smul_eq_zero] at hβ
    have : Simple (𝟙_ B ⊗ 𝟙_ B) := Simple.of_iso (λ_ (𝟙_ B))
    exact hβ.elim two_ne_zero (id_nonzero (𝟙_ B ⊗ 𝟙_ B))
  obtain ⟨t⟩ := hf.2
  let ψ : (mugerCenter B).FullSubcategory := ⟨f, hfc⟩
  have hψ1 : IsEmpty (ψ ≅ 𝟙_ _) := ⟨fun e => hf1.false ((mugerCenter B).ι.mapIso e)⟩
  have hψβ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ) := ObjectProperty.hom_ext _ hf.3
  refine (SuperVectorCategory.isBraidedEquivalent_superVec ((hs ψ).2 hf.1) hψ1
    ⟨(mugerCenter B).isoMk t⟩ hψβ fun Y hY => ?_).symm.trans VecG.isBraidedEquivalent_sVec
  exact (hall Y.obj ((hs Y).1 hY) Y.property).imp (·.map (mugerCenter B).isoMk)
    (·.map (mugerCenter B).isoMk)

/-- A ribbon category is super-modular in the one sense exactly when, for some dagger, it is so in
the other sense with its own twist. -/
theorem isSuperModular_iff [MonoidalLinear ℂ B] [RigidCategory B] [Canon.RibbonCategory B] :
    Canon.IsSuperModular B ↔ ∃ (_ : IsFusion ℂ B) (_ : DaggerCategory B)
      (_ : IsUnitaryBraidedFusion B), IsSuperModular B (otherTwist B) := by
  constructor
  · rintro ⟨hB, ⟨U⟩, hd, hs⟩
    have : IsFusion ℂ B := IsFusion.of_otherFusionCategory ℂ B
    have h1 : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
    obtain ⟨d, hU⟩ := exists_isUnitaryBraidedFusion_of_other U
    refine ⟨inferInstance, d, hU, ⟨inferInstance, isRibbon_otherTwist B⟩, fun X hX => ?_,
      isBraidedEquivalent_mugerCenter hs⟩
    obtain ⟨r, hr, h⟩ := hd X hX
    refine ⟨r, hr, ?_⟩
    rw [ribbonScalarDim, ← catDim_toOtherRibbonCategory _ (isRibbon_otherTwist B)]
    exact (congrArg (endScalar ℂ) h).trans (endScalar_smul_id ℂ (id_nonzero _) _)
  · rintro ⟨_, _, _, h⟩
    exact h.toOtherSuperModular

end SharedLemmasB.SuperModular
