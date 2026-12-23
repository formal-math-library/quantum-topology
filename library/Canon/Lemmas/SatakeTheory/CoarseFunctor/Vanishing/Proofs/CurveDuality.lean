import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CoverSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualityDescent
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ProperDuality

/-!
# Duality along the de Rham prestack of a curve

Let `T` be the de Rham prestack of a smooth proper scheme `X`, let `q : Y ⟶ T` be its cover by `X`
and let `Q` be the inverse dualising sheaf of `X`.  Let `N` and `N'` be the sheaves on `T` induced
from a sheaf `P` on `Y` with a dual `P'` and from `P' ⊗ Q`.  For every product `Z` of a prestack `W`
with `T` the direct image from `Z` to `W`, in the sense of a right adjoint of tensoring pullbacks
with `N`, is the value of a left adjoint of pullback at tensor products with `N'`.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.IsInverseDualising.exists_isUniversalArrowTo`: duality.
* `SatakeTheory.CoarseFunctor.Vanishing.exists_dualityCover_schemeDeRham`: the cover by `X`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement ClassicalLanglands
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Y' T W Z : Prestack k}

/-- **Duality for the projection from a product** with the target of a perfect cover. -/
theorem IsInverseDualising.exists_isUniversalArrowTo {q : Y ⟶ T} (hq : IsPerfectCover q)
    {Q : ColoursQCoh hm Y} (hQ : IsInverseDualising Q) {P P' : ColoursQCoh hm Y} [ExactPairing P' P]
    {N N' : ColoursQCoh hm T} {η : P ⟶ (pullbackColourMap hm q).obj N}
    (hη : (pullbackColourMap hm q).IsUniversalArrowTo η)
    {η' : P' ⊗ Q ⟶ (pullbackColourMap hm q).obj N'}
    (hη' : (pullbackColourMap hm q).IsUniversalArrowTo η') {w : Z ⟶ W} {p : Z ⟶ T}
    (hZ : IsIso (prod.lift w p)) {A : ColoursQCoh hm W} {E : ColoursQCoh hm Z}
    {θ : (pullbackColourMap hm w).obj A ⊗ (pullbackColourMap hm p).obj N ⟶ E}
    (hθ : ∀ B, Function.Bijective fun φ : B ⟶ A =>
      (pullbackColourMap hm w).map φ ▷ (pullbackColourMap hm p).obj N ≫ θ) :
    ∃ ζ : E ⊗ (pullbackColourMap hm p).obj N' ⟶ (pullbackColourMap hm w).obj A,
      (pullbackColourMap hm w).IsUniversalArrowTo ζ := by
  obtain ⟨a, s, -, ha, hu⟩ :=
    exists_coverSquare hm hZ hq.isUniversallyLeftAdjointable hq.leftFibrations
  have hW := @hQ W A
  generalize prod.fst W Y = f at ha hW
  subst ha
  exact exists_isUniversalArrowTo_of_square (pullbackColourMapComp hm a w) s hu hη hη' hθ hW

/-- Inverse dualising sheaves correspond along equivalences. -/
theorem IsInverseDualising.of_isPointwiseEquivalence {i : Y ⟶ Y'} (hi : IsPointwiseEquivalence i)
    {Q : ColoursQCoh hm Y} (hQ : IsInverseDualising Q) {Q' : ColoursQCoh hm Y'}
    (e : (pullbackColourMap hm i).obj Q' ≅ Q) : IsInverseDualising Q' := by
  intro W A M θ hθ
  let j := prod.map (𝟙 W) i
  have hj : IsPointwiseEquivalence j := by
    have h : (prodSwap W Y).hom ≫ prod.map i (𝟙 W) ≫ (prodSwap Y' W).hom = j := by
      dsimp only [prodSwap, j]
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.map_snd, ← Category.assoc,
          prod.lift_snd, prod.map_fst]
      · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.map_fst, ← Category.assoc,
          prod.lift_fst, prod.map_snd]
    exact h ▸ (isPointwiseEquivalence_of_isIso _).comp
      ((hi.prodMap W).comp (isPointwiseEquivalence_of_isIso _))
  have : (pullbackColourMap hm j).IsEquivalence :=
    isEquivalence_pullbackColourMap hm j (isEquivalence_points_of_isPointwiseEquivalence hj)
  have h₁ : j ≫ prod.fst W Y' = prod.fst W Y := (prod.map_fst _ _).trans (Category.comp_id _)
  have h₂ : j ≫ prod.snd W Y' = prod.snd W Y ≫ i := prod.map_snd _ _
  exact exists_isUniversalArrowTo_of_isEquivalence (pullbackColourMap hm j)
    (pullbackColourMapOfEq hm h₁).symm
    ((pullbackColourMapOfEq hm h₂).symm.app Q' ≪≫ (pullbackColourMapComp hm _ i).symm.app Q' ≪≫
      (pullbackColourMap hm (prod.snd W Y)).mapIso e) hθ (hQ W)

variable (hm) in
/-- **The de Rham prestack of a smooth proper scheme** has a perfect cover with an inverse dualising
sheaf that has a dual. -/
theorem exists_dualityCover_schemeDeRham (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] : ∃ (Y : Prestack k) (q : Y ⟶ (schemePrestack X).deRham), IsPerfectCover q ∧
      ∃ Q E : ColoursQCoh hm Y, Nonempty (ExactPairing Q E) ∧ IsInverseDualising Q := by
  obtain ⟨F, θ, hθ, -⟩ := exists_schemeStacks_points k
  obtain ⟨c, hc⟩ := exists_isPerfectCover_schemeStack X hθ
  obtain ⟨Q, E, ⟨_⟩, hQ⟩ := exists_isInverseDualising_schemeStack (hm := hm) hθ X
  let i := pathReplacement.incl c
  have hi : IsPointwiseEquivalence i := isPointwiseEquivalence_of_section
    (pathReplacement.incl_snd c)
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id c.hom (schemePrestack X).deRham.property)
  have : (pullbackColourMap hm i).IsEquivalence :=
    isEquivalence_pullbackColourMap hm i (isEquivalence_points_of_isPointwiseEquivalence hi)
  obtain ⟨E', ⟨a⟩⟩ := exists_exactPairing_inv (pullbackColourMap hm i) Q E
  exact ⟨_, _, hc, _, E', ⟨a⟩, hQ.of_isPointwiseEquivalence hi
    ((pullbackColourMap hm i).asEquivalence.counitIso.app Q)⟩

end SatakeTheory.CoarseFunctor.Vanishing
