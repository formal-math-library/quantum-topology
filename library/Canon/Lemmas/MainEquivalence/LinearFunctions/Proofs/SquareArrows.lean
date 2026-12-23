import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.RestrictedArrows
import Canon.Lemmas.MainEquivalence.LinearFunctions.TensoredArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# Restrictions of universal arrows in squares

Along a universally left adjointable map of prestacks, universal arrows of sheaves stay universal
after base change and tensoring.  Products of arrows of this kind along two maps are treated one
factor at a time: the homology of the first factor is taken after base change to the other one.

## Main definition

* `MainEquivalence.arrowAlong`: the restriction of an arrow in a square.

## Main results

* `MainEquivalence.isTensorUniversal_arrowAlong`
* `MainEquivalence.isTensorUniversal_arrowAlong_arrowMul`
-/

universe u

open CategoryTheory MonoidalCategory Limits DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P R S B D : Prestack k}

/-- **The restriction** of an arrow to an inverse image, in a square of maps. -/
def arrowAlong {s : P ⟶ R} {q : R ⟶ S} {t : P ⟶ D} {p : D ⟶ S} (w : s ≫ q = t ≫ p)
    {M : sheafColours R} {C : sheafColours S} (x : M ⟶ (colourPullback q).obj C) :
    (colourPullback s).obj M ⟶ (colourPullback t).obj ((colourPullback p).obj C) :=
  (colourPullback s).map x ≫ eqToHom (colourPullback_obj_eq w C)

/-- The restriction is the inverse image, up to equalities of its ends. -/
theorem arrowAlong_heq {s : P ⟶ R} {q : R ⟶ S} {t : P ⟶ D} {p : D ⟶ S} (w : s ≫ q = t ≫ p)
    {M : sheafColours R} {C : sheafColours S} (x : M ⟶ (colourPullback q).obj C) :
    HEq (arrowAlong w x) ((colourPullback s).map x) :=
  CategoryTheory.comp_eqToHom_heq _ _

/-- Universal arrows along universally left adjointable maps stay universal after base change and
tensoring. -/
theorem isTensorUniversal_arrowAlong {s : P ⟶ R} {q : R ⟶ S} {t : P ⟶ D} {p : D ⟶ S}
    (w : s ≫ q = t ≫ p) (hq : IsUniversallyLeftAdjointable q)
    (hq' : SSet.leftFibrations (Hom.points q))
    (sq : IsPullback (Hom.points s) (Hom.points t) (Hom.points q) (Hom.points p))
    {M : sheafColours R} {C : sheafColours S} {x : M ⟶ (colourPullback q).obj C}
    (hx : (colourPullback q).IsUniversalArrowTo x) :
    IsTensorUniversal (colourPullback t) (arrowAlong w x) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  intro K
  have h := isUniversalArrowTo_pullback_tensor hq hq' sq (fun A => ⟨_, he A⟩) hx K
  rw [he] at h
  rwa [arrowMul, tensorHom_id]

variable {P₁ X₁ P' D' : Prestack k} {q : R ⟶ S} {s₁ : P₁ ⟶ R} {p₁ : X₁ ⟶ S} {c : P₁ ⟶ X₁}
  {σ : X₁ ⟶ B} {f₁ : P₁ ⟶ S} (hs₁ : IsUniversallyLeftAdjointable s₁)
  (hs₁' : SSet.leftFibrations (Hom.points s₁)) (hp₁ : IsUniversallyLeftAdjointable p₁)
  (hp₁' : SSet.leftFibrations (Hom.points p₁)) {N : sheafColours B} {M : sheafColours R}
  {m : (colourPullback (c ≫ σ)).obj N ⟶ (colourPullback s₁).obj M}
  (hm : (colourPullback s₁).IsUniversalArrowTo m) {C : sheafColours S}
  {η : (colourPullback σ).obj N ⟶ (colourPullback p₁).obj C}
  (hη : (colourPullback p₁).IsUniversalArrowTo η) {u : M ⟶ (colourPullback q).obj C}
  {w₁ : s₁ ≫ q = f₁} {wc : c ≫ p₁ = f₁}
  (hu : m ≫ (colourPullback s₁).map u ≫ eqToHom (colourPullback_obj_of_comp w₁ C).symm =
    restrictArrow c rfl wc η)
  {s : P ⟶ R} {t : P ⟶ D} {p : D ⟶ S} (w : s ≫ q = t ≫ p) {r : P' ⟶ P} {r₁ : P' ⟶ P₁}
  (sq : IsPullback (Hom.points r₁) (Hom.points r) (Hom.points s₁) (Hom.points s))
  {t' : P' ⟶ D'} {π : D' ⟶ D} {π₁ : D' ⟶ X₁}
  (sq' : IsPullback (Hom.points π₁) (Hom.points π) (Hom.points p₁) (Hom.points p))
  (wt : r ≫ t = t' ≫ π) (wc' : r₁ ≫ c = t' ≫ π₁) {s' : P' ⟶ R} {p' : D' ⟶ S} (hs' : r ≫ s = s')
  (hp' : π ≫ p = p') (w' : s' ≫ q = t' ≫ p') {M' : sheafColours R} {C' : sheafColours S}
  {y : M' ⟶ (colourPullback q).obj C'}
  (hy : IsTensorUniversal (colourPullback t') (arrowAlong w' y))

include hs₁ hs₁' hp₁ hp₁' hm hη hu sq sq' wt wc' hs' hp' hy

/-- **Restrictions of products**: let `u` come from the restriction of `η` to `P₁`. If the
restriction of `y` is universal after tensoring when it is taken after base change to `P₁`, then so
is the restriction of the product of `u` and `y`. -/
theorem isTensorUniversal_arrowAlong_arrowMul :
    IsTensorUniversal (colourPullback t) (arrowAlong w (arrowMul (colourPullback q) u y)) := by
  obtain ⟨e, he, happ⟩ := exists_colourPullback_square w
  obtain ⟨e', he', happ'⟩ := exists_colourPullback_square wt
  have hx {M : sheafColours R} {C : sheafColours S} (x : M ⟶ (colourPullback q).obj C) :
      (colourPullback s).map x ≫ e.hom.app C = arrowAlong w x := by rw [happ]; rfl
  have ha := isTensorUniversal_arrowAlong
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)) hs₁ hs₁' sq hm
  have hθ := isTensorUniversal_arrowAlong
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.w)) hp₁ hp₁' sq' hη
  have h := isTensorUniversal_map_arrowMul e (x := u) (y := y)
  rw [hx, hx, hx] at h
  have e₁ : (colourPullback r₁).obj ((colourPullback (c ≫ σ)).obj N) =
      (colourPullback t').obj ((colourPullback π₁).obj ((colourPullback σ).obj N)) := by
    have : r₁ ≫ c ≫ σ = t' ≫ π₁ ≫ σ := by rw [← Category.assoc, wc', Category.assoc]
    rw [colourPullback_obj_comp this, colourPullback_obj_comp (φ := π₁) rfl,
      colourPullback_obj_comp rfl]
  refine h (isTensorUniversal_arrowMul e' ha (eqToIso e₁) hθ ?_ ?_)
  · have h₁ : HEq ((colourPullback r₁).map (m ≫ (colourPullback s₁).map u))
        ((colourPullback t').map ((colourPullback π₁).map η)) := by
      have h₂ : HEq (m ≫ (colourPullback s₁).map u) ((colourPullback c).map η) := by
        rw [← Category.assoc] at hu
        exact (CategoryTheory.comp_eqToHom_heq _ _).symm.trans
          ((heq_of_eq hu).trans (restrictArrow_heq rfl wc η))
      refine (map_heq _ (colourPullback_obj_comp rfl N).symm ?_ h₂).trans
        ((colourPullback_map_heq wc' η).trans (colourPullback_map_heq rfl η).symm)
      rw [colourPullback_obj_comp w₁, colourPullback_obj_comp wc]
    have w₂ : r₁ ≫ s₁ = r ≫ s := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
    have w₃ : π₁ ≫ p₁ = π ≫ p := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.w)
    have h₂ : HEq ((colourPullback r).map (arrowAlong w u))
        ((colourPullback r₁).map ((colourPullback s₁).map u)) :=
      (map_heq _ rfl (colourPullback_obj_eq w C).symm (arrowAlong_heq w u)).trans
        ((colourPullback_map_heq rfl u).trans (colourPullback_map_heq w₂ u).symm)
    rw [happ']
    refine eq_of_heq (HEq.trans ?_ (h₁.trans (HEq.trans ?_ (eqToHom_comp_heq _ e₁).symm)))
    · rw [Functor.map_comp]
      refine heq_comp rfl (colourPullback_obj_eq w₂ M).symm ?_ (arrowAlong_heq w₂ m)
        ((CategoryTheory.comp_eqToHom_heq _ _).trans h₂)
      exact (colourPullback_obj_eq wt _).symm.trans ((congrArg (colourPullback r).obj
        (colourPullback_obj_eq w C).symm).trans (colourPullback_obj_eq w₂ _).symm)
    · exact (map_heq _ rfl (colourPullback_obj_eq w₃ C).symm (arrowAlong_heq w₃ η)).symm
  · refine hy.of_iso (eqToIso (colourPullback_obj_comp hs' M'))
      (eqToIso (colourPullback_obj_comp hp' C').symm) ?_
    rw [happ', eqToIso.hom, eqToIso.hom, eqToHom_map]
    refine eq_of_heq ((CategoryTheory.comp_eqToHom_heq _ _).trans (HEq.trans ?_
      (eqToHom_comp_heq _ (colourPullback_obj_comp hs' M')).symm))
    refine HEq.trans ?_ (CategoryTheory.comp_eqToHom_heq _ _).symm
    exact (map_heq _ rfl (colourPullback_obj_eq w C').symm (arrowAlong_heq w y)).trans
      ((colourPullback_map_heq hs' y).trans (arrowAlong_heq w' y).symm)

end MainEquivalence

end
