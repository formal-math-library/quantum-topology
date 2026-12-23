import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Kernels.ValuesAlongSquares

/-!
# Direct images at points

Direct images along `A × W ⟶ W` and `A × (L × W) ⟶ W` at a point of `W`: they are the direct images
of the restrictions to `A` and to `S = A × L`.

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImage.atPoint`: direct images along `A`, at a point.
* `SatakeTheory.MainEquivalence.IsDirectImage.factorsAt`: direct images along `A × L`, at a point.
* `SatakeTheory.MainEquivalence.bijective_map_comp`: arrows from the unit at a point, for an arrow of
  direct images that is bijective on them.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.CoarseFunctor (atPoint)

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] {A L S W : Prestack k}

theorem atPoint_comp_snd (τ : point k ⟶ W) : atPoint A τ ≫ prod.snd A W = toPoint A ≫ τ :=
  prod.lift_snd _ _

theorem factorsAt_comp_snd {p : S ⟶ A} {b : S ⟶ L} (τ : point k ⟶ W) :
    factorsAt p b τ ≫ prod.snd A (prod L W) ≫ prod.snd L W = toPoint S ≫ τ := by
  rw [factorsAt, ← Category.assoc, prod.lift_snd, prod.lift_snd]

theorem isIso_lift_toPoint (A : Prestack k) : IsIso (prod.lift (𝟙 A) (toPoint A)) :=
  ⟨prod.fst A (point k), prod.lift_fst _ _, prod.hom_ext (by
    rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp]) (toPoint_ext _ _)⟩

theorem isIso_lift_lift_toPoint (p : S ⟶ A) (b : S ⟶ L) [IsIso (prod.lift p b)] :
    IsIso (prod.lift p (prod.lift b (toPoint S))) := by
  have h := isIso_lift_toPoint L
  have e : prod.lift p (prod.lift b (toPoint S)) =
      prod.lift p b ≫ prod.map (𝟙 A) (prod.lift (𝟙 L) (toPoint L)) := by
    rw [prod.lift_map, Category.comp_id]
    refine congrArg _ (prod.hom_ext ?_ (toPoint_ext _ _))
    rw [Category.assoc, prod.lift_fst, prod.lift_fst, Category.comp_id]
  have : IsIso (prod.map (𝟙 A) (prod.lift (𝟙 L) (toPoint L))) :=
    ⟨prod.map (𝟙 A) (inv (prod.lift (𝟙 L) (toPoint L))), by
      rw [prod.map_map, IsIso.hom_inv_id, Category.comp_id, prodMap_id], by
      rw [prod.map_map, IsIso.inv_hom_id, Category.comp_id, prodMap_id]⟩
  rw [e]
  exact IsIso.comp_isIso

end Points

variable {k : Type u} [Field k] [CharZero k]

section Images

variable {X Y X' Y' : Prestack k} {p : X ⟶ Y} {u : X' ⟶ X} {M : sheafColours Y} {R : sheafColours X}

theorem pullImage_eq {p' : X' ⟶ Y'} {v : Y' ⟶ Y} (w : u ≫ p = p' ≫ v)
    (a : (colourPullback p).obj M ⟶ R) (h : (colourPullback p').obj ((colourPullback v).obj M) =
      (colourPullback u).obj ((colourPullback p).obj M)) :
    pullImage w a = eqToHom h ≫ (colourPullback u).map a := rfl

theorem restrictImage_eq {p' : X' ⟶ Y} (w : u ≫ p = p') (a : (colourPullback p).obj M ⟶ R)
    (h : (colourPullback p').obj M = (colourPullback u).obj ((colourPullback p).obj M)) :
    restrictImage w a = eqToHom h ≫ (colourPullback u).map a := rfl

/-- Restrictions along a square after a map. -/
theorem pullImage_eq_restrictImage {Z : Prestack k} {p' : X' ⟶ Y'} {v : Y' ⟶ Y} (w : u ≫ p = p' ≫ v)
    (a : (colourPullback p).obj M ⟶ R) {z : Z ⟶ X'} {u' : Z ⟶ X} {q : Z ⟶ Y'} (hu : z ≫ u = u')
    (hq : z ≫ p' = q) (w' : u' ≫ p = q ≫ v) : pullImage w' a =
      restrictImage hq (pullImage w a) ≫ eqToHom (colourPullback_obj_of_comp hu R).symm := by
  rw [pullImage_eq w' a (colourPullback_obj_eq w' M).symm,
    pullImage_eq w a (colourPullback_obj_eq w M).symm,
    restrictImage_eq hq _ (colourPullback_obj_of_comp hq _)]
  exact eqToHom_comp_map_of_comp (colourPullback_of_comp hu) a _ _ _ _

/-- Restrictions of direct images along squares, at isomorphic prestacks. -/
theorem IsDirectImage.pullImage_of_isIso {Z : Prestack k} {p' : X' ⟶ Y'} {v : Y' ⟶ Y}
    {w : u ≫ p = p' ≫ v} {a : (colourPullback p).obj M ⟶ R}
    (ha : IsDirectImage p' (MainEquivalence.pullImage w a)) {z : Z ⟶ X'} [IsIso z] {u' : Z ⟶ X}
    {q : Z ⟶ Y'} (hu : z ≫ u = u') (hq : z ≫ p' = q) (w' : u' ≫ p = q ≫ v) :
    IsDirectImage q (MainEquivalence.pullImage w' a) := by
  rw [pullImage_eq_restrictImage w a hu hq]
  exact (ha.restrictImage_of_isIso hq).comp_iso (eqToIso (colourPullback_obj_of_comp hu R).symm)

/-- Restriction along a square is natural in arrows to the inverse image. -/
theorem map_comp_pullImage_of_comp {p' : X' ⟶ Y'} {v : Y' ⟶ Y} (w : u ≫ p = p' ≫ v)
    {M' : sheafColours Y} {a : (colourPullback p).obj M ⟶ R} {a' : (colourPullback p).obj M' ⟶ R}
    {f : M ⟶ M'} (h : (colourPullback p).map f ≫ a' = a) {N : sheafColours Y'}
    (g : N ⟶ (colourPullback v).obj M) :
    (colourPullback p').map (g ≫ (colourPullback v).map f) ≫ pullImage w a' =
      (colourPullback p').map g ≫ pullImage w a := by
  have := map_map_comp_pullImage w (h.trans (Category.comp_id _).symm)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at this
  rw [Functor.map_comp, Category.assoc, this]

end Images

variable {A L S W : Prestack k} (hA : IsPerfectArtinStack A) (τ : point k ⟶ W)

include hA in
/-- **Direct images at a point.** -/
theorem IsDirectImage.atPoint {M : sheafColours W} {R : sheafColours (prod A W)}
    {α : (colourPullback (prod.snd A W)).obj M ⟶ R} (hα : IsDirectImage _ α) :
    IsDirectImage (toPoint A) (MainEquivalence.pullImage (atPoint_comp_snd τ) α) := by
  have := isIso_lift_toPoint A
  refine (hα.pullImage hA τ).pullImage_of_isIso (z := prod.lift (𝟙 A) (toPoint A)) ?_
    (prod.lift_snd _ _) (atPoint_comp_snd τ)
  rw [prod.lift_map, Category.id_comp]
  rfl

variable {p : S ⟶ A} {b : S ⟶ L} [IsIso (prod.lift p b)] (hL : IsPerfectArtinStack L)

include hA hL

/-- **Direct images along `A × L`, at a point.** -/
theorem IsDirectImage.factorsAt {M : sheafColours W} {R : sheafColours (prod A (prod L W))}
    {α : (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).obj M ⟶ R}
    (hα : IsDirectImage _ α) : IsDirectImage (toPoint S) (MainEquivalence.pullImage
      (factorsAt_comp_snd (p := p) (b := b) τ) α) := by
  have := isIso_lift_lift_toPoint p b
  refine (hα.pullImage_snd_snd τ hA hL).pullImage_of_isIso
    (z := prod.lift p (prod.lift b (toPoint S))) ?_ (toPoint_ext _ _) (factorsAt_comp_snd τ)
  rw [prod.lift_map, prod.lift_map, Category.comp_id, Category.comp_id]
  rfl

/-- **Arrows of direct images at a point.**  If an arrow of direct images is bijective on arrows
from `o` at a point of `W`, so is the arrow of the sheaves on `A` and `S = A × L`. -/
theorem bijective_map_comp
    (e : colourPullback (prod.map (𝟙 A) (prod.snd L W)) ⋙ colourPullback (factorsAt p b τ) ≅
      colourPullback (atPoint A τ) ⋙ colourPullback p)
    (he : ∀ X, e.inv.app X = eqToHom (colourPullback_obj_eq (factorsAt_comp p b τ).symm X))
    {M M' : sheafColours W} {R : sheafColours (prod A W)} {D : sheafColours (prod A (prod L W))}
    (α : (colourPullback (prod.snd A W)).obj M ⟶ R)
    {ε : (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).obj M' ⟶ D}
    (hε : IsDirectImage _ ε) {t : M ⟶ M'}
    (Ψ : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R ⟶ D)
    (ht : (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).map t ≫ ε =
      restrictImage (u := prod.map (𝟙 A) (prod.snd L W)) (p := prod.snd A W)
          (p' := prod.snd A (prod L W) ≫ prod.snd L W) (prod.map_snd _ _) α ≫ Ψ)
    {o : sheafColours (point k)} (h : Function.Bijective fun g : o ⟶ (colourPullback τ).obj M =>
      g ≫ (colourPullback τ).map t) :
    Function.Bijective fun g : o ⟶ (colourPullback τ).obj M =>
      (colourPullback p).map ((colourPullback (toPoint A)).map g ≫
        pullImage (atPoint_comp_snd τ) α) ≫ e.inv.app R ≫
          (colourPullback (factorsAt p b τ)).map Ψ := by
  have hp : p ≫ toPoint A = toPoint S := toPoint_ext _ _
  have h₀ : (colourPullback (toPoint S)).obj o =
    (colourPullback p).obj ((colourPullback (toPoint A)).obj o) := colourPullback_obj_of_comp hp o
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((eqToIso h₀).homFromEquiv.bijective.comp ((hε.factorsAt hA τ hL (p := p) (b := b) o).comp h))
  have h₃ : (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).obj M =
      (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj
        ((colourPullback (prod.snd A W)).obj M) := colourPullback_obj_of_comp (prod.map_snd _ _) M
  have h₄ : (colourPullback (toPoint S)).obj ((colourPullback τ).obj M) =
      (colourPullback (factorsAt p b τ)).obj
        ((colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).obj M) :=
    (colourPullback_obj_eq (factorsAt_comp_snd τ) M).symm
  have h₅ : (colourPullback (toPoint A)).obj ((colourPullback τ).obj M) =
      (colourPullback (atPoint A τ)).obj ((colourPullback (prod.snd A W)).obj M) :=
    (colourPullback_obj_eq (atPoint_comp_snd τ) M).symm
  refine (congrArg (eqToHom h₀.symm ≫ ·)
    (map_comp_pullImage_of_comp (factorsAt_comp_snd (p := p) (b := b) τ) ht g)).trans ?_
  rw [restrictImage_eq _ α h₃, pullImage_eq _ _ h₄, pullImage_eq _ α h₅]
  exact map_comp_map_of_square (colourPullback_of_comp hp) e α (he _) g Ψ

end SatakeTheory.MainEquivalence

end
