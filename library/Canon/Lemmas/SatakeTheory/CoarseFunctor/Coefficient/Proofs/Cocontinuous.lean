import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PerfectCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PointSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.PerfectCover
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CocontinuousAdjoint

/-!
# Coefficients preserve colimits

Let `Z` be the product of prestacks `W` and `T`, let `T` have a perfect cover, and let `y` be a
compact sheaf on `W`.  Sheaves on `T` have exterior products with `y`, and the coefficient at `y` is
the right adjoint of these.  It preserves small colimits: the left adjoint of pullback to the cover
gives compact sheaves on `T` that detect zero, and it commutes with exterior products, so that their
exterior products with `y` are compact.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_isPerfectCover`: compact exterior products.

-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable {q : Y ⟶ T}

variable (hm) in
/-- Pullback along a perfect cover detects zero objects. -/
theorem IsPerfectCover.isZero (hq : IsPerfectCover q) {M : ColoursQCoh hm T}
    (hM : IsZero ((pullbackColourMap hm q).obj M)) : IsZero M := by
  have (X : Prestack k) : (hoToColours hm X).IsEquivalence := isEquivalence_underlyingToColours _
  have : (hoPullback q).ReflectsIsomorphisms := hq.reflectsIsomorphisms
  let Q := pullbackColourMap hm q
  let E := hoToColours hm T
  have : (E ⋙ Q).ReflectsIsomorphisms := reflectsIsomorphisms_of_iso (Tori.hoToColoursSquare hm q)
  have : Q.ReflectsIsomorphisms := reflectsIsomorphisms_of_iso (F := E.inv ⋙ E ⋙ Q)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.asEquivalence.counitIso Q ≪≫
      Q.leftUnitor)
  have : IsIso (Q.map (0 : M ⟶ M)) := ⟨0, hM.eq_of_src _ _, hM.eq_of_src _ _⟩
  have : IsIso (0 : M ⟶ M) := isIso_of_reflects_iso _ Q
  exact (IsZero.iff_id_eq_zero M).2 ((cancel_epi (0 : M ⟶ M)).1 (by simp))

variable (hq : IsPerfectCover q) (hZ : IsIso (prod.lift w p)) {K : ColoursQCoh hm W}
  (hK : factorsFiniteSums.{u} (ColoursQCoh hm W) K)

include hq hZ hK

/-- **Exterior products with a compact sheaf** are compact if they come from sheaves with a dual on
the cover. -/
theorem factorsFiniteSums_of_isPerfectCover {P P' : ColoursQCoh hm Y} [ExactPairing P P']
    {R : ColoursQCoh hm T} {η : P ⟶ (pullbackColourMap hm q).obj R}
    (hη : (pullbackColourMap hm q).IsUniversalArrowTo η) :
    factorsFiniteSums.{u} (ColoursQCoh hm Z)
      ((pullbackColourMap hm p).obj R ⊗ (pullbackColourMap hm w).obj K) := by
  let b : prod W Y ⟶ Z := prod.map (𝟙 W) q ≫ inv (prod.lift w p)
  have hbw : b ≫ w = prod.fst W Y := by
    rw [← prod.lift_fst w p, Category.assoc, IsIso.inv_hom_id_assoc, Prestack.prod.map_fst,
      Category.comp_id]
  have hbp : b ≫ p = prod.snd W Y ≫ q := by
    rw [← prod.lift_snd w p, Category.assoc, IsIso.inv_hom_id_assoc, Prestack.prod.map_snd]
  have sq : IsPullback (Hom.points b ≫ Hom.points w) (Hom.points (prod.snd W Y)) W.proj
      (Hom.points q ≫ T.proj) := by
    have h : Hom.points b ≫ Hom.points w = Hom.points (prod.fst W Y) := congrArg Hom.points hbw
    rw [Hom.points_proj, h]
    exact (isPullback_points_prodSnd W Y).flip
  obtain ⟨e, -, he⟩ := exists_colourPullback_square hbp.symm
  have h := isUniversalArrowTo_pullback_tensor hq.isUniversallyLeftAdjointable hq.leftFibrations
    (sq.of_right (congrArg Hom.points hbp) (isPullback_points_of_isIso hZ).flip).flip
    (fun A => ⟨_, he A⟩) hη ((pullbackColourMap hm w).obj K)
  exact Functor.IsUniversalArrowTo.factorsFiniteSums (Q := pullbackColourMap hm b) h
    ((factorsFiniteSums.{u} _).prop_of_iso (whiskerLeftIso _ (eqToIso (by rw [hbw]) ≪≫
      ((pullbackColourMapComp hm b w).app K).symm))
        (factorsFiniteSums_exterior hq.isPerfectArtinStack hK P P'))

/-- **A right adjoint of the exterior products with a compact sheaf preserves coproducts.** -/
theorem preservesCoproducts_of_isPerfectCover {R : ColoursQCoh hm Z ⥤ ColoursQCoh hm T}
    (adj : pullbackColourMap hm p ⋙ tensorRight ((pullbackColourMap hm w).obj K) ⊣ R) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) R := by
  obtain ⟨L, x, hx, hdet⟩ := exists_dualisable_generators hm hq.isPerfectArtinStack
  let Q := pullbackColourMap hm q
  have : Q.IsRightAdjoint := isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  let adjQ := Adjunction.ofIsRightAdjoint Q
  let := adjQ.leftAdjointCommShift ℤ
  have : R.Additive := adj.right_adjoint_additive
  refine preservesCoproducts_of_compact.{u} adj
    (fun a : L × ℤ => Q.leftAdjoint.obj ((x a.1)⟦a.2⟧)) (fun a n => ⟨⟨a.1, a.2 + n⟩,
      ⟨Q.leftAdjoint.mapIso ((shiftFunctorAdd _ a.2 n).app (x a.1)) ≪≫
        (Q.leftAdjoint.commShiftIso n).app _⟩⟩)
    (fun M hM => hq.isZero hm (hdet _ fun l n f => ?_)) (fun a => ?_) (fun a => ?_) J
  · obtain ⟨g, rfl⟩ := (adjQ.homEquiv _ _).surjective f
    rw [hM ⟨l, n⟩ g, adjQ.homEquiv_unit, Q.map_zero, comp_zero]
  · obtain ⟨P, ⟨_⟩⟩ := hx a.1 a.2
    exact factorsFiniteSums_obj adjQ (factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack _ P)
  · obtain ⟨P, ⟨_⟩⟩ := hx a.1 a.2
    exact factorsFiniteSums_of_isPerfectCover hq hZ hK (P := (x a.1)⟦a.2⟧) (P' := P)
      (adjQ.isUniversalArrowTo_unit _)

end SatakeTheory.CoarseFunctor
