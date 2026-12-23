import Canon.Lemmas.MainEquivalence.DeepBundles.InducedMaps
import Canon.Lemmas.MainEquivalence.DeepBundles.StackMaps
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion
import Canon.Lemmas.MainEquivalence.UniversalPoints.LinesOverParts
import Canon.MainEquivalence.OppositeLevi

/-!
# Bundles for the fixed points and for the opposite attractor

The fixed points of a one-parameter group lie in the opposite attractor, and its projection to its
own fixed points is an isomorphism on them.

## Main results

* `MainEquivalence.leviToOpposite_parabolicInclusion`
* `MainEquivalence.bijective_map_leviToOpposite`: maps of bundles for the fixed points.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory.BunPicard
open PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

/-- Maps of bundles are seen on the bundles that are induced along a homomorphism with a
retraction. -/
theorem bijective_map_of_retract {k : Type u} [CommRing k] {X G G₁ G₂ : Over (Spec (.of k))}
    [GrpObj G] [GrpObj G₁] [GrpObj G₂] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] [IsAffineHom G₁.hom] [Flat G₁.hom]
    [LocallyOfFinitePresentation G₁.hom] [IsAffineHom G₂.hom] [Flat G₂.hom]
    [LocallyOfFinitePresentation G₂.hom] {i : G ⟶ G₁} {q : G₁ ⟶ G₂} {r : G₂ ⟶ G} [IsMonHom i]
    [IsMonHom q] [IsMonHom r] (h : i ≫ q ≫ r = 𝟙 G) (a b : BunPoint X G) :
    Function.Bijective fun f : a ⟶ b =>
      (inducedFunctor X r).map ((inducedFunctor X q).map ((inducedFunctor X i).map f)) := by
  obtain ⟨α⟩ := nonempty_bunStackMap_comp_iso X (π₁ := q) (π₂ := r) rfl
  obtain ⟨β⟩ := nonempty_bunStackMap_retract_iso X h
  exact ClassicalPrestack.bijective_map_of_retraction
    (q := (bunStackMap X q).comp (bunStackMap X r)) (Bicategory.whiskerLeftIso
      (B := BasedCategory (CommAlgCat k)) (bunStackMap X i) α ≪≫ β) a b

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  (T : CharacterAction k H Λ) (l : Λ →+ ℤ)

/-- The inclusion of the fixed points factors through the opposite attractor. -/
@[reassoc (attr := simp)]
theorem leviToOpposite_parabolicInclusion :
    leviToOpposite T l ≫ parabolicInclusion T (-l) = leviInclusion T l :=
  (algHomEquivSpec_comp _ _).symm

/-- **Maps of bundles for the fixed points** are those of the bundles for the quotient of the
opposite attractor. -/
theorem bijective_map_leviToOpposite [IsAlgClosed k] [Algebra.FinitePresentation k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (a b : BunPoint X (leviGroup T l)) :
    Function.Bijective fun f : a ⟶ b => (inducedFunctor X (parabolicToLevi T (-l))).map
      ((inducedFunctor X (leviToOpposite T l)).map f) := by
  have h₀ : fixedIdeal T (-l) = fixedIdeal T l := by simp [fixedIdeal]
  let σ : H ⧸ fixedIdeal T l →ₐc[k] H ⧸ fixedIdeal T (-l) := inclusionHom h₀.ge
  have h₁ (y : H ⧸ attractorIdeal T (-l)) : inclusionHom (k := k) h₀.le
      (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T (-l)) y) =
        inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal T l) y := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [inclusionHom_mk, inclusionHom_mk, inclusionHom_mk]
  have h : leviToOpposite T l ≫ parabolicToLevi T (-l) ≫ groupMap σ = 𝟙 _ := by
    rw [leviToOpposite, parabolicToLevi, groupMap, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp,
      ← algHomEquivSpec_id]
    refine congrArg algHomEquivSpec (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x => ?_))
    exact (h₁ _).symm.trans (congrArg (inclusionHom (k := k) h₀.le)
      (inclusionHom_leviHom T (-l) (Ideal.Quotient.mk _ x)))
  have h₂ := bijective_map_of_retract h a b
  have hσ : Function.Surjective σ := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact ⟨.of_comp h₂.1, fun f => (h₂.2 ((inducedFunctor X (groupMap σ)).map f)).imp fun _ h =>
    inducedFunctor_map_injective hσ h⟩

end MainEquivalence

end
