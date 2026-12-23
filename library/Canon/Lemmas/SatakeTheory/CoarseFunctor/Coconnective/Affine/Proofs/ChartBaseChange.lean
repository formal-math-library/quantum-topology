import Canon.Lemmas.DerivedGeometry.BaseChange.LeftFibrationSquares
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.BaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartPush

/-!
# Universal arrows restricted along a left fibration with pointwise pushforward

Let pushforward along a left fibration `p : X ⟶ Y` be pointwise.  Then it changes base along any map
`g : Y' ⟶ Y`, so an arrow universal to pullback along `g` restricts to an arrow universal to
pullback along the base change of `g` to `X`.  For crystals on prestacks in groupoids this applies
to the smooth charts `X` of `Y`.

## Main results

* `SatakeTheory.CoarseFunctor.isKeptUniversal_of_leftFibration`: universal arrows restrict.
* `SatakeTheory.CoarseFunctor.isKeptUniversal_sliceMap`: the case of a smooth chart.

-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X Y X' Y' : Prestack k} {p : X ⟶ Y} (hp : SSet.leftFibrations (Hom.points p))
  (hP : HasPointwisePushforward p) {g : Y' ⟶ Y} {a : X' ⟶ X} {p' : X' ⟶ Y'}
  (hsq : CategoryTheory.IsPullback (dgPointsMap a) (dgPointsMap p') (dgPointsMap p) (dgPointsMap g))

include hp hP hsq in
/-- Every sheaf on `X` has a couniversal arrow that stays one along the square. -/
theorem exists_couniversal_of_leftFibration (w : a ≫ p = p' ≫ g) (W : qcohHo.obj (op X)) :
    ∃ (M : qcohHo.obj (op Y)) (ε : (sheafPullback p).obj M ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback p).map φ ≫ ε) ∧
      ∀ N, Function.Bijective fun φ : N ⟶ (sheafPullback g).obj M =>
        (sheafPullback p').map φ ≫
          eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w).symm M) ≫
            (sheafPullback a).map ε := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_dgPoints Y
  have := (isStableCategory_qcoh X).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  have := (isStableCategory_qcoh X').quasicategory
  have := (isStableCategory_qcoh Y').quasicategory
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_extensions hM p rfl hq hP
    (isStableCategory_qcoh _).quasicategory (isStableCategory_qcoh _).quasicategory
  have hQ : underlyingPullback p ≫ underlyingPullback a =
      underlyingPullback g ≫ underlyingPullback p' := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  obtain ⟨d₀, rfl⟩ := HomotopyCategory.mk_surjective W
  let d : (QCoh X : SSet.{u + 1}) _⦋0⦌ := d₀
  have hd := adj.isStronglyFinal_counitObject d
  replace hd := (congrArg IsStronglyFinal
    (Adjunction.counitObject_eq_pointOfEdge adj d)).mp hd
  refine ⟨HomotopyCategory.mk (G.hom.app _ d),
    HomotopyCategory.homMk (adj.counitArrow d).toTruncated, fun N₀ => ?_, fun M₀ => ?_⟩
  · obtain ⟨x₀, rfl⟩ := HomotopyCategory.mk_surjective N₀
    exact overObjects.bijective_map_comp_of_isStronglyFinal
      (F := underlyingPullback p) hd (x₀ : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
  · obtain ⟨x₀, rfl⟩ := HomotopyCategory.mk_surjective M₀
    let x : (QCoh Y' : SSet.{u + 1}) _⦋0⦌ := x₀
    let v : (QCoh Y : SSet.{u + 1}) _⦋0⦌ := G.hom.app _ d
    let ε₀ : SSet.Edge ((underlyingPullback p).app _ v) d := adj.counitArrow d
    have hv : (underlyingPullback a).app _ ((underlyingPullback p).app _ v) =
        (underlyingPullback p').app _ ((underlyingPullback g).app _ v) :=
      app_app_eq_of_square hQ v
    let ε₁ := SSet.Edge.map ε₀ (underlyingPullback a)
    let ε' := ε₁.ofEq hv rfl
    have h := isStronglyFinal_mapSquare_of_leftFibration hM hq p hp hP adj g hsq hQ d
    rw [Adjunction.counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
      overObjects.pointOfEdge_mapSquare (adj.counitArrow d) ε' rfl] at h
    refine (congrArg Function.Bijective (funext fun g => congrArg (_ ≫ ·) ?_)).mp
      (overObjects.bijective_map_comp_of_isStronglyFinal h x)
    exact (eqToHom_comp_homMk ε₁ hv _).symm

include hp hP hsq in
/-- **Universal arrows restrict along left fibrations with pointwise pushforward.** -/
theorem isKeptUniversal_of_leftFibration (w : p' ≫ g = a ≫ p) {M : qcohHo.obj (op Y')}
    {N : qcohHo.obj (op Y)} {η : M ⟶ (sheafPullback g).obj N}
    (hη : (sheafPullback g).IsUniversalArrowTo η) : IsKeptUniversal w η :=
  Functor.IsUniversalArrowTo.map_of_final (u := sheafPullback p) (v := sheafPullback p')
    (sheafPullback_square w) hη
    fun W => exists_couniversal_of_leftFibration hp hP hsq w.symm W

variable {W V : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {b : V.obj}
  (hb : ∀ x : V.obj, ∃ (c : V.obj) (m : x ⟶ c) (n : b ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : V.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hb in
/-- **Universal arrows of crystals restrict to a smooth chart of the target.** -/
theorem isKeptUniversal_sliceMap {M : qcohHo.obj (op W.deRham)} {N : qcohHo.obj (op V.deRham)}
    {η : M ⟶ (sheafPullback (ClassicalPrestack.deRhamMap F)).obj N}
    (hη : (sheafPullback (ClassicalPrestack.deRhamMap F)).IsUniversalArrowTo η) :
    IsKeptUniversal (LanglandsSpectral.deRhamMap_sliceMap_comp F b).symm η :=
  have w := (LanglandsSpectral.deRhamMap_sliceMap_comp F b).symm
  isKeptUniversal_of_leftFibration (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (ClassicalPrestack.leftFibrations_pointsMap_elementsProj V _))
    (hasPointwisePushforward_elementsProj V hb)
    (isPullback_dgPointsMap_of_points (ClassicalPrestack.isPullback_points_deRhamMap
      (LanglandsSpectral.isPullback_pointsMap_sliceMap F b).flip w).flip w.symm) w hη

end SatakeTheory.CoarseFunctor

end
