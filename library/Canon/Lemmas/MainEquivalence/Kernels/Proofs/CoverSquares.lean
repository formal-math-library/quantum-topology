import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExchangedImages
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.UniversalLifts

/-!
# Direct images along base changes of a prestack with a perfect cover

Let `A` be a prestack with compact units and a perfect cover, such as the de Rham prestack of a
smooth variety.  Direct images along the base changes of `A` carry universal arrows to universal
arrows.

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImage.restrictImage_of_isIso`: direct images restrict along
  isomorphisms.
* `SatakeTheory.MainEquivalence.IsDirectImage.isUniversalArrowTo_of_isPullback`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- A square of functors carried along two others. -/
theorem map_comp_eqToHom_of_square {C D C' D' C₁ D₁ : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] [Category* C₁] [Category* D₁] {Q : D ⥤ C} {E : C ⥤ C'}
    {B : D ⥤ D'} {R : D' ⥤ C'} {J : C' ⥤ C₁} {J' : D' ⥤ D₁} {Q' : D₁ ⥤ C₁} {P : C ⥤ C₁}
    {P' : D ⥤ D₁} (hP : P = E ⋙ J) (hP' : P' = B ⋙ J') (e : R ⋙ J = J' ⋙ Q') {M : C} {F₀ : D}
    {N : C'} {F : D'} {u₀ : M ⟶ Q.obj F₀} {β : B.obj F₀ ⟶ F} {α : E.obj M ⟶ N} {u : N ⟶ R.obj F}
    {p : E.obj (Q.obj F₀) = R.obj (B.obj F₀)} (h : E.map u₀ ≫ eqToHom p ≫ R.map β = α ≫ u)
    {p₁ : P.obj (Q.obj F₀) = Q'.obj (P'.obj F₀)} {p₂ : P'.obj F₀ = J'.obj (B.obj F₀)}
    {p₃ : P.obj M = J.obj (E.obj M)} : P.map u₀ ≫ eqToHom p₁ ≫ Q'.map (eqToHom p₂ ≫ J'.map β) =
      (eqToHom p₃ ≫ J.map α) ≫ J.map u ≫ (eqToIso e).hom.app F := by
  subst hP hP'
  have hβ := Functor.congr_hom e.symm β
  have h' := congrArg J.map h
  simp only [Functor.comp_map, Functor.map_comp, eqToHom_map, Category.assoc] at hβ h' ⊢
  simp [hβ, ← reassoc_of% h', eqToHom_app]

/-- Direct images restrict along isomorphisms. -/
theorem IsDirectImage.restrictImage_of_isIso {X Y X' : Prestack k} {p : X ⟶ Y} {M : sheafColours Y}
    {R : sheafColours X} {a : (colourPullback p).obj M ⟶ R} (ha : IsDirectImage p a) {u : X' ⟶ X}
    [IsIso u] {p' : X' ⟶ Y} (w : u ≫ p = p') :
    IsDirectImage p' (MainEquivalence.restrictImage w a) := fun N => by
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso u)
  have h := Function.Bijective.comp (g := (colourPullback u).map)
    ⟨(colourPullback u).map_injective, (colourPullback u).map_surjective⟩ (ha N)
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    ((eqToIso (colourPullback_obj_of_comp w N)).symm.homFromEquiv.bijective.comp h)
  have := Functor.congr_hom (colourPullback_of_comp w) φ
  simp only [Functor.comp_map] at this
  simp [MainEquivalence.restrictImage, this]

section

variable {P P' W D W' D' : Prestack k} {s : P ⟶ P'} {p : P ⟶ W} {p' : P' ⟶ D} {q : W ⟶ D}
  {e : W' ⟶ W} {b : D' ⟶ D} {r : W' ⟶ D'} (w' : p ≫ q = s ≫ p')
  (hs : ∀ {N : sheafColours P} {F : sheafColours P'} {u : N ⟶ (colourPullback s).obj F},
    (colourPullback s).IsUniversalArrowTo u → ∀ {R : sheafColours W}
      {α : (colourPullback p).obj R ⟶ N}, IsDirectImage _ α → ∀ {F₀ : sheafColours D}
      {β : (colourPullback p').obj F₀ ⟶ F}, IsDirectImage _ β →
      ∀ {u₀ : R ⟶ (colourPullback q).obj F₀},
        (colourPullback p).map u₀ ≫ MainEquivalence.pullImage w'.symm β = α ≫ u →
          (colourPullback q).IsUniversalArrowTo u₀)
  {j : P ⟶ W'} [IsIso j] {j' : P' ⟶ D'} [IsIso j'] (hj : j ≫ e = p) (hj' : j' ≫ b = p')
  (hjr : j ≫ r = s ≫ j')

include hs hj hj' hjr

/-- Direct images keep universal arrows over a square isomorphic to one where this holds. -/
theorem IsDirectImage.isUniversalArrowTo_of_isIso (w : r ≫ b = e ≫ q) {N : sheafColours W'}
    {F : sheafColours D'} {u : N ⟶ (colourPullback r).obj F}
    (hu : (colourPullback r).IsUniversalArrowTo u) {R : sheafColours W}
    {α : (colourPullback e).obj R ⟶ N} (hα : IsDirectImage _ α) {F₀ : sheafColours D}
    {β : (colourPullback b).obj F₀ ⟶ F} (hβ : IsDirectImage _ β)
    {u₀ : R ⟶ (colourPullback q).obj F₀}
    (hu₀ : (colourPullback e).map u₀ ≫ MainEquivalence.pullImage w β = α ≫ u) :
    (colourPullback q).IsUniversalArrowTo u₀ := by
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso j)
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso j')
  have e₃ : colourPullback r ⋙ colourPullback j = colourPullback j' ⋙ colourPullback s :=
    (colourPullback_of_comp hjr).trans (colourPullback_comp rfl)
  refine hs (isUniversalArrowTo_map_square (eqToIso e₃) (η := u)
    (fun _ => ⟨(colourPullback j).map_injective, (colourPullback j).map_surjective⟩)
    (fun _ => ⟨(colourPullback j').map_injective, (colourPullback j').map_surjective⟩) hu)
    (hα.restrictImage_of_isIso hj) (hβ.restrictImage_of_isIso hj') ?_
  rw [MainEquivalence.pullImage, MainEquivalence.restrictImage, MainEquivalence.restrictImage]
  rw [MainEquivalence.pullImage] at hu₀
  exact map_comp_eqToHom_of_square (colourPullback_of_comp hj).symm
    (colourPullback_of_comp hj').symm e₃ hu₀

end

variable [SSet.Quasicategory (DGAlgebra k)] {A Y : Prestack k}
  {c : Y ⟶ A} (hc : IsPerfectCover c)
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))
  {D W D' W' : Prestack k} {q : W ⟶ D} (hq : IsUniversallyLeftAdjointable q) {b : D' ⟶ D}
  {e : W' ⟶ W} {r : W' ⟶ D'} {a : D' ⟶ A}
  (h : IsPullback (Hom.points a) (Hom.points b) A.proj D.proj)
  (h' : IsPullback (Hom.points r) (Hom.points e) (Hom.points b) (Hom.points q))

include hc hA hq h h'

/-- **Direct images along base changes** of a prestack with a perfect cover keep universal
arrows. -/
theorem IsDirectImage.isUniversalArrowTo_of_isPullback (w : r ≫ b = e ≫ q) {N : sheafColours W'}
    {F : sheafColours D'} {u : N ⟶ (colourPullback r).obj F}
    (hu : (colourPullback r).IsUniversalArrowTo u) {R : sheafColours W}
    {α : (colourPullback e).obj R ⟶ N} (hα : IsDirectImage _ α) {F₀ : sheafColours D}
    {β : (colourPullback b).obj F₀ ⟶ F} (hβ : IsDirectImage _ β)
    {u₀ : R ⟶ (colourPullback q).obj F₀}
    (hu₀ : (colourPullback e).map u₀ ≫ MainEquivalence.pullImage w β = α ≫ u) :
    (colourPullback q).IsUniversalArrowTo u₀ := by
  have := isIso_prodLift_of_isPullback h
  have := isIso_prodLift_of_isPullback (isPullback_points_comp h h')
  refine IsDirectImage.isUniversalArrowTo_of_isIso (j := inv (prod.lift (r ≫ a) e))
    (j' := inv (prod.lift a b)) (prod.map_snd (𝟙 A) q).symm
    (fun hu _ _ hα _ _ hβ _ h => hα.isUniversalArrowTo_of_isPerfectCover hc hA hq hu hβ h)
    ?_ ?_ ?_ w hu hα hβ hu₀
  · rw [IsIso.inv_comp_eq, prod.lift_snd]
  · rw [IsIso.inv_comp_eq, prod.lift_snd]
  · rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst, ← Category.assoc,
        prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, ← Category.assoc,
        prod.lift_snd, w]

end SatakeTheory.MainEquivalence

end
