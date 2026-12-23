import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal

/-!
# Direct images of sheaves along left fibrations

Let pushforward along a left fibration of prestacks be pointwise, as for smooth charts.  Then every
sheaf on the source has a direct image, and direct images change base.  So jointly epic arrows
restrict along such a map.

## Main results

* `SatakeTheory.MainEquivalence.exists_isDirectImage_of_leftFibration`: direct images exist.
* `SatakeTheory.MainEquivalence.IsDirectImage.pullImage_of_leftFibration`: they change base.
* `CategoryTheory.AreJointlyEpic.pullImage`: jointly epic arrows restrict.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open InfinityCat.Operators SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Direct images of isomorphic sheaves. -/
theorem IsDirectImage.comp_iso {X Y : Prestack k} {p : X ⟶ Y} {M : sheafColours Y}
    {R R' : sheafColours X} {a : (colourPullback p).obj M ⟶ R} (ha : IsDirectImage p a)
    (i : R ≅ R') : IsDirectImage p (a ≫ i.hom) := fun N => by
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    (i.homToEquiv.bijective.comp (ha N))
  simp

variable [SSet.Quasicategory (DGAlgebra k)] {X Y X' Y' : Prestack k} {p : X ⟶ Y}
  (hp : SSet.leftFibrations (Hom.points p)) (hP : HasPointwisePushforward p)

section

variable {g : Y' ⟶ Y} {u : X' ⟶ X} {p' : X' ⟶ Y'}
  (hsq : IsPullback (dgPointsMap u) (dgPointsMap p') (dgPointsMap p) (dgPointsMap g))
  (w : u ≫ p = p' ≫ g)

include hp hP hsq

/-- Every sheaf on the source has a direct image that changes base along the square. -/
theorem exists_isDirectImage_pullImage (R : sheafColours X) :
    ∃ (M : sheafColours Y) (a : (colourPullback p).obj M ⟶ R),
      IsDirectImage p a ∧ IsDirectImage p' (pullImage w a) := by
  have h (Z : Prestack k) : (toSheafColours Z).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor Z)
  have := h X
  have := h Y
  have := h X'
  have := h Y'
  let i := (toSheafColours X).objObjPreimageIso R
  obtain ⟨M, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration hp hP hsq w
    ((toSheafColours X).objPreimage R)
  let κ {U V : Prestack k} (φ : U ⟶ V) :
      toSheafColours V ⋙ colourPullback φ ≅ sheafPullback φ ⋙ toSheafColours U :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  have h₁' := (couniversal_iff_of_equivalences (κ p) ε).2 h₁
  have h₂' := (couniversal_iff_of_equivalences (κ p') _).2 h₂
  refine ⟨(toSheafColours Y).obj M, ((κ p).hom.app M ≫ (toSheafColours X).map ε) ≫ i.hom,
    IsDirectImage.comp_iso h₁' i, ?_⟩
  have h₃ : IsDirectImage p' (pullImage w ((κ p).hom.app M ≫ (toSheafColours X).map ε)) := by
    refine fun N => Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (h₂' N)
    refine congrArg ((colourPullback p').map φ ≫ ·) ((Category.id_comp _).trans
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map _ _) ?_)))
    exact (colourPullback_map_toSheafColours u ε).symm.trans
      (congrArg (colourPullback u).map (Category.id_comp _).symm)
  simpa [pullImage] using h₃.comp_iso ((colourPullback u).mapIso i)

/-- **Direct images change base** along left fibrations with pointwise pushforward. -/
theorem IsDirectImage.pullImage_of_leftFibration {M : sheafColours Y} {R : sheafColours X}
    {a : (colourPullback p).obj M ⟶ R} (ha : IsDirectImage p a) :
    IsDirectImage p' (MainEquivalence.pullImage w a) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  obtain ⟨M', a', h₁, h₂⟩ := exists_isDirectImage_pullImage hp hP hsq w R
  have hinv (N : sheafColours Y) : e.inv.app N = eqToHom (colourPullback_obj_eq w N).symm := by
    rw [← cancel_epi (e.hom.app N), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
  have key := keepsCouniversal_of_one (θ := e) h₁ fun N => by rw [hinv]; exact h₂ N
  exact fun N => by simpa only [hinv, MainEquivalence.pullImage] using key a ha N

end

include hp hP

/-- **Every sheaf has a direct image** along a left fibration with pointwise pushforward. -/
theorem exists_isDirectImage_of_leftFibration (R : sheafColours X) :
    ∃ (M : sheafColours Y) (a : (colourPullback p).obj M ⟶ R), IsDirectImage p a := by
  obtain ⟨M, a, h, -⟩ := exists_isDirectImage_pullImage (g := 𝟙 Y) (u := 𝟙 X) hp hP (by
    rw [dgPointsMap_id, dgPointsMap_id]
    exact .of_id_fst) (by simp) R
  exact ⟨M, a, h⟩

/-- **Jointly epic arrows restrict** along left fibrations with pointwise pushforward. -/
theorem _root_.CategoryTheory.AreJointlyEpic.pullImage {I : Type*} {W S : I → Prestack k}
    {f : ∀ i, W i ⟶ Y} {a : ∀ i, S i ⟶ W i} {f' : ∀ i, S i ⟶ X}
    (sq : ∀ i, IsPullback (dgPointsMap (f' i)) (dgPointsMap (a i)) (dgPointsMap p)
      (dgPointsMap (f i))) (w : ∀ i, a i ≫ f i = f' i ≫ p) {M : ∀ i, sheafColours (W i)}
    {P : sheafColours Y} {t : ∀ i, M i ⟶ (colourPullback (f i)).obj P} (ht : AreJointlyEpic t) :
    AreJointlyEpic (F := fun i => colourPullback (f' i)) (M := (colourPullback p).obj P) fun i =>
      (colourPullback (a i)).map (t i) ≫ eqToHom (colourPullback_obj_eq (w i) P) := by
  intro N φ φ' h
  obtain ⟨Q, ε, hε⟩ := exists_isDirectImage_of_leftFibration hp hP N
  obtain ⟨ψ, rfl⟩ := (hε P).2 φ
  obtain ⟨ψ', rfl⟩ := (hε P).2 φ'
  refine congrArg (fun ψ => (colourPullback p).map ψ ≫ ε) (ht ψ ψ' fun i => ?_)
  refine (hε.pullImage_of_leftFibration hp hP (sq i) (w i).symm (M i)).1 ?_
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (w i)
  have key (ψ : P ⟶ Q) : (colourPullback (a i)).map (t i ≫ (colourPullback (f i)).map ψ) ≫
      MainEquivalence.pullImage (w i).symm ε = ((colourPullback (a i)).map (t i) ≫
        eqToHom (colourPullback_obj_eq (w i) P)) ≫
          (colourPullback (f' i)).map ((colourPullback p).map ψ ≫ ε) := by
    have hn := e.hom.naturality ψ
    rw [he, he] at hn
    dsimp only [Functor.comp_map, Functor.comp_obj] at hn
    simp only [MainEquivalence.pullImage, Functor.map_comp, Category.assoc]
    rw [← reassoc_of% hn]
  exact (key ψ).trans ((h i).trans (key ψ').symm)

end SatakeTheory.MainEquivalence
