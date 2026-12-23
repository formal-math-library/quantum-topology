import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Presentability of a left-tensored category compared with another

Let a map of left-tensored infinity-categories over a map of monoidal infinity-categories
preserve and reflect colimits on underlying infinity-categories, as an equivalence does or the
inclusion of a full part closed under colimits, and let the map of monoidal ones preserve them.
If the target is presentably left tensored and the source has a presentable underlying
infinity-category, the source is presentably left tensored.

See more: Lurie, *Higher algebra*, Sections 4.2.3 and 4.8.4.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- A functor of two variables that is, after a functor that reflects colimit preservation, one
that preserves colimits in each variable read through colimit-preserving variables preserves
them. -/
theorem PreservesColimitsInEachVariable.of_preserves {A M B Y Z Z' : SSet.{u}}
    [Quasicategory A] [Quasicategory M] [Quasicategory B] [Quasicategory Z] [Quasicategory Z']
    (hZ' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), InfinityCat.HasColimitsOfShape K Z')
    {T' : B ⊗ Y ⟶ Z'} (hT' : PreservesColimitsInEachVariable.{w} T') {T : A ⊗ M ⟶ Z}
    {a : A ⟶ B} (ha : SSet.PreservesSmallColimits.{w} a)
    {b : M ⟶ Y} (hb : SSet.PreservesSmallColimits.{w} b) {c : Z ⟶ Z'}
    (hc : ∀ {X : SSet.{u}} [Quasicategory X] (f : X ⟶ Z),
      SSet.PreservesSmallColimits.{w} (f ≫ c) → SSet.PreservesSmallColimits.{w} f)
    (h : AreNaturallyEquivalent (T ≫ c) ((a ⊗ₘ b) ≫ T')) :
    PreservesColimitsInEachVariable.{w} T := by
  refine ⟨fun m => hc _ ?_, fun x => hc _ ?_⟩
  · have e : lift (𝟙 A) (SSet.const m) ≫ (a ⊗ₘ b) ≫ T' =
        a ≫ lift (𝟙 B) (SSet.const (b.app _ m)) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc a, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (𝟙 A) (SSet.const m))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp ha (hT'.1 _)) this.symm
  · have e : lift (SSet.const x) (𝟙 M) ≫ (a ⊗ₘ b) ≫ T' =
        b ≫ lift (SSet.const (a.app _ x)) (𝟙 Y) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (SSet.const x) (𝟙 M))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp hb (hT'.2 _)) this.symm

end SatakeTheory.RankOne.InfinityCat
