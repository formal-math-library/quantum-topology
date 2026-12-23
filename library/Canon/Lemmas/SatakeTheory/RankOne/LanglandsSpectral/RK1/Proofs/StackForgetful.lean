import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LiftedSchemeStacks
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.SchemeDeRhamPoints
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Forgetful.Proofs.Conservative

/-!
# From the stack of a smooth scheme to its de Rham prestack

The stack of a smooth separated scheme of finite type maps to the de Rham prestack of the scheme
by a map with conservative pullback: forgetting connections is conservative.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Lemma 2.2.6.

## Main results

* `LanglandsSpectral.RK1.exists_isConservative_schemeStack_deRham`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry LanglandsStatement
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open SatakeTheory.RankOne.SmoothCrystalsLight (isConservative_underlyingPullback_toDeRham)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **Forgetting connections is conservative**, as a map from the stack of a smooth scheme to the
de Rham prestack of the scheme. -/
theorem exists_isConservative_schemeStack_deRham
    {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))
    {W : Over (Spec (CommRingCat.of k))} (hW : smoothSeparatedFiniteType k W) :
    ∃ c₀ : F.obj W ⟶ (ClassicalLanglands.schemePrestack W).deRham,
      IsConservative (Prestack.underlyingPullback c₀) := by
  obtain ⟨s, hs⟩ := Prestack.exists_isToDeRham (F.obj W)
  obtain ⟨φ, hφ, -⟩ := exists_deRham_schemeDeRham (θ.app W)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ W)) hs
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hφe := Prestack.isEquivalence_underlying_pullback_of_fibrewise φ hφ
  have comp : ∀ {P Q R : SSet} {f : P ⟶ Q} {g : Q ⟶ R}, (∀ {x y} (a : SSet.Edge x y),
      IsInvertibleEdge (a.map f) → IsInvertibleEdge a) → IsConservative g →
      IsConservative (f ≫ g) := fun hf hg _ _ a ha =>
    hf a (hg (a.map _) (isInvertibleEdge_of_edge_eq rfl ha))
  exact ⟨s ≫ φ, (congrArg IsConservative (Prestack.underlyingPullback_comp s φ)).mpr
    (comp hφe.isInvertibleEdge_of_map (isConservative_underlyingPullback_toDeRham
      (F := (smoothSeparatedFiniteType k).ι ⋙ F) (smoothStackMap F θ) ⟨W, hW⟩ (hθ W) hs))⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
