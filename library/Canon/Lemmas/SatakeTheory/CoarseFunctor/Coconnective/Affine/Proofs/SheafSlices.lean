import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SheafArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.UniversalOnSlices

/-!
# Universal arrows to pullback of sheaves, checked over the affine points of a base

Let `f : X' ⟶ X` and `h : X ⟶ Q` be maps of prestacks over a field of characteristic zero and let
`η` be an arrow from a sheaf on `X'` to the pullback of a sheaf on `X`.  If for every affine point
`t` of `Q` the base change of `η` to the path replacement of `t` is a universal arrow, then `η` is
a universal arrow.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_of_slices`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open DerivedGeometry DerivedGeometry.Prestack InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- The sheaves on a prestack, as sections of the family of modules, form a quasicategory. -/
theorem quasicategory_sectionsAt (Z : Prestack k) : Quasicategory (sectionsAt (moduleFamilyProj k)
    (dgPoints.algebra Z ▷ InfinityCat.NFin.{u + 1}) (InfinityCat.NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) :=
  (isStableCategory_qcoh Z).quasicategory

/-- The cylinder of an edge does not depend on the names of its ends. -/
theorem cylinder_ofEq {K B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}
    {a b a' b' : (sectionsAt q G t : SSet.{u}) _⦋0⦌} (e : Edge a b) (ha : a = a') (hb : b = b') :
    sectionsAt.cylinder (e.ofEq ha hb) = sectionsAt.cylinder e := by
  subst ha hb
  rfl

/-- An arrow to a pullback that a strict base change keeps universal restricts to a universal arrow
of sections. -/
theorem isUniversalOver_of_isKeptUniversal {X' X X₁' X₁ : Prestack k} {f : X' ⟶ X} {f₁ : X₁' ⟶ X₁}
    {i : X₁' ⟶ X'} {j : X₁ ⟶ X} (w : i ≫ f = f₁ ≫ j)
    (sq : IsPullback (dgPointsMap f₁) (dgPointsMap i) (dgPointsMap j) (dgPointsMap f))
    {c : (QCoh X' : SSet.{u + 1}) _⦋0⦌} {d : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (e : Edge c ((underlyingPullback f).app _ d))
    (hk : IsKeptUniversal w (M := (SSet.hoObj c : qcohHo.obj (op X'))) (N := SSet.hoObj d)
      (HomotopyCategory.homMk e.toTruncated)) :
    IsUniversalOver (G := dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1})
      (G' := dgPoints.algebra X' ▷ InfinityCat.NFin.{u + 1}) (t := InfinityCat.NFin.pt.{u + 1} 1)
      (q := moduleFamilyProj k) (F := underlyingPullback f) (dgPointsMap f) e (dgPointsMap j) := by
  have he := underlyingPullback_app_of_eq w d
  have hu := Prestack.isUniversalArrow_of_isUniversalArrowTo f₁ _
    (isUniversalArrowTo_homMk_map w e hk he)
  have hd := sectionsAt.value_app (whiskerLeft_underlyingPullback_family j) d
  have hc := (cylinder_ofEq (e.map (underlyingPullback i)) rfl he).trans
    (sectionsAt.cylinder_map (whiskerLeft_underlyingPullback_family i) e)
  exact ⟨_, dgPointsMap f₁, dgPointsMap i, dgPoints.algebra X₁ ▷ _, dgPoints.algebra X₁' ▷ _,
    underlyingPullback f₁, (underlyingPullback i).app _ c, (underlyingPullback j).app _ d,
    (e.map (underlyingPullback i)).ofEq rfl he, sq, quasicategory_sectionsAt X₁,
    quasicategory_sectionsAt X₁', whiskerLeft_underlyingPullback_family f₁, hd, hc,
    fun b ↦ ⟨_, sectionsAt.value_app (whiskerLeft_underlyingPullback_family j) b⟩, hu⟩

/-- **Universal arrows to pullback, checked on slices.** -/
theorem isUniversalArrowTo_of_slices {X' X Q : Prestack k} (f : X' ⟶ X) (h : X ⟶ Q)
    {M : qcohHo.obj (op X')} {N : qcohHo.obj (op X)} (η : M ⟶ (sheafPullback f).obj N)
    (H : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ Q), ∃ (X₁' X₁ : Prestack k)
      (f₁ : X₁' ⟶ X₁) (i : X₁' ⟶ X') (j : X₁ ⟶ X) (g : X₁ ⟶ pathReplacement t)
      (w : i ≫ f = f₁ ≫ j),
      IsPullback (dgPointsMap f₁) (dgPointsMap i) (dgPointsMap j) (dgPointsMap f) ∧
      IsPullback (dgPointsMap g) (dgPointsMap j) (dgPointsMap (pathReplacement.proj t))
        (dgPointsMap h) ∧
      IsKeptUniversal w η) :
    (sheafPullback f).IsUniversalArrowTo η := by
  have := (isStableCategory_qcoh X').quasicategory
  have := (isStableCategory_qcoh X).quasicategory
  obtain ⟨c, rfl⟩ : ∃ c : (QCoh X' : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj c : qcohHo.obj (op X')) = M := ⟨_, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj d : qcohHo.obj (op X)) = N := ⟨_, rfl⟩
  obtain ⟨e, rfl⟩ : ∃ e : Edge c ((underlyingPullback f).app _ d),
      HomotopyCategory.homMk e.toTruncated = η := TwoCells.exists_homMk_eq η
  suffices hu : IsUniversalArrow (underlyingPullback f) e by
    intro W
    obtain ⟨w, rfl⟩ : ∃ w : (QCoh X : SSet.{u + 1}) _⦋0⦌,
        (SSet.hoObj w : qcohHo.obj (op X)) = W := ⟨_, rfl⟩
    exact hu.bijective_homMk w
  have := quasicategory_dgAlgebra k
  have := (leftFibrations_dgPointsAlgebra Q).innerFibration
  have : Quasicategory (dgPoints Q : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra Q)
  have := quasicategory_sectionsAt X'
  have := quasicategory_sectionsAt X
  refine isUniversalArrow_of_slices (isCoCartesianFibration_moduleFamilyProj k)
    (whiskerLeft_underlyingPullback_family f) e (dgPointsMap h) fun l ↦ ?_
  obtain ⟨A, t, y, hy, rfl⟩ := exists_initial_pathReplacement l
  obtain ⟨X₁', X₁, f₁, i, j, g, w, sq, sq', hk⟩ := H A t
  exact ⟨_, _, dgPointsMap (pathReplacement.proj t), SSet.yonedaEquiv.symm y, dgPointsMap g,
    dgPointsMap j, leftFibrations_dgPointsMap _ (pathReplacement.leftFibrations_points t),
    hy.leftAnodyne, (SSet.yonedaEquiv_symm_comp y _).trans (SSet.yonedaEquiv_symm_zero _), sq',
    isUniversalOver_of_isKeptUniversal w sq e hk⟩

end SatakeTheory.CoarseFunctor
