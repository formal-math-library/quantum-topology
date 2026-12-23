import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Strict pullbacks of categories

A square of categories that is a pullback on objects and on morphisms is one on nerves.

## Main results

* `SatakeTheory.isPullback_nerveMap_of_existsUnique`: the criterion.
* `SatakeTheory.isPullback_nerveMap_of_isIso`, `SatakeTheory.isPullback_nerveMap_of_isIso_left`: changes
  of the corners.
-/

universe v u

open CategoryTheory Limits

namespace SatakeTheory

variable {A B D E D' E' : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} D]
  [Category.{v} E] [Category.{v} D'] [Category.{v} E'] {P : E ⥤ B} {G : A ⥤ B} {L : D ⥤ E}
  {M : D ⥤ A}

/-- Isomorphisms of categories are isomorphisms on nerves. -/
theorem isIso_nerveMap_of_inverse {F : D ⥤ E} {F' : E ⥤ D} (h : F ⋙ F' = 𝟭 D)
    (h' : F' ⋙ F = 𝟭 E) : IsIso (nerveMap F) :=
  ⟨nerveMap F', congrArg nerveMap h, congrArg nerveMap h'⟩

/-- Pullbacks of nerves do not change along isomorphisms to their corner. -/
theorem isPullback_nerveMap_of_isIso {R : D ⥤ D'} [IsIso (nerveMap R)]
    (h : IsPullback (nerveMap L) (nerveMap M) (nerveMap P) (nerveMap G)) {L' : D' ⥤ E}
    {M' : D' ⥤ A} (hL : R ⋙ L' = L) (hM : R ⋙ M' = M) :
    IsPullback (nerveMap L') (nerveMap M') (nerveMap P) (nerveMap G) := by
  subst hL hM
  exact h.of_iso (asIso (nerveMap R)) (Iso.refl _) (Iso.refl _) (Iso.refl _) rfl rfl rfl rfl

/-- Pullbacks of nerves do not change along isomorphisms to an end. -/
theorem isPullback_nerveMap_of_isIso_left {R : E' ⥤ E} [IsIso (nerveMap R)]
    (h : IsPullback (nerveMap L) (nerveMap M) (nerveMap P) (nerveMap G)) {L' : D ⥤ E'}
    {P' : E' ⥤ B} (hL : L' ⋙ R = L) (hP : R ⋙ P = P') :
    IsPullback (nerveMap L') (nerveMap M) (nerveMap P') (nerveMap G) := by
  subst hL hP
  exact h.of_iso (Iso.refl _) (asIso (nerveMap R)).symm (Iso.refl _) (Iso.refl _)
    ((IsIso.comp_inv_eq _).2 rfl) rfl ((IsIso.eq_inv_comp _).2 rfl) rfl

/-- **Strict pullbacks of categories** are pullbacks of nerves. -/
theorem isPullback_nerveMap_of_existsUnique (h : L ⋙ P = M ⋙ G)
    (hobj : ∀ (e : E) (a : A), P.obj e = G.obj a → ∃! d, L.obj d = e ∧ M.obj d = a)
    (hmap : ∀ {x y : D} (f : L.obj x ⟶ L.obj y) (g : M.obj x ⟶ M.obj y),
      P.map f = eqToHom (Functor.congr_obj h x) ≫ G.map g ≫ eqToHom (Functor.congr_obj h y).symm →
        ∃! t : x ⟶ y, L.map t = f ∧ M.map t = g) :
    IsPullback (nerveMap L) (nerveMap M) (nerveMap P) (nerveMap G) := by
  have hw {x y : D} (t : x ⟶ y) : P.map (L.map t) = eqToHom (Functor.congr_obj h x) ≫
      G.map (M.map t) ≫ eqToHom (Functor.congr_obj h y).symm := Functor.congr_hom h t
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun c => congrArg (fun F => (c : ComposableArrows D _) ⋙ F) h,
      ?_, ?_⟩
  · rintro (c : ComposableArrows D _) (c' : ComposableArrows D _) ⟨h₁, h₂⟩
    replace h₁ : c ⋙ L = c' ⋙ L := h₁
    replace h₂ : c ⋙ M = c' ⋙ M := h₂
    refine CategoryTheory.Functor.ext (fun i => (hobj _ _ (Functor.congr_obj h _)).unique
      ⟨Functor.congr_obj h₁ i, Functor.congr_obj h₂ i⟩ ⟨rfl, rfl⟩) fun i j f =>
        (hmap _ _ (hw _)).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩
    · simpa [eqToHom_map] using (Functor.congr_hom h₁ f).symm
    · simpa [eqToHom_map] using (Functor.congr_hom h₂ f).symm
  · intro (c : ComposableArrows E _) (d : ComposableArrows A _) hcd
    have hcd' : c ⋙ P = d ⋙ G := hcd
    choose a ha using fun i => (hobj (c.obj i) (d.obj i) (Functor.congr_obj hcd' i)).exists
    have key {i j} (f : i ⟶ j) := hmap (x := a i) (y := a j)
      (eqToHom (ha i).1 ≫ c.map f ≫ eqToHom (ha j).1.symm)
      (eqToHom (ha i).2 ≫ d.map f ≫ eqToHom (ha j).2.symm) (by
        have := Functor.congr_hom hcd' f
        simp only [Functor.comp_map] at this
        simp [eqToHom_map, this])
    choose t ht hu using fun i j => key (i := i) (j := j)
    refine ⟨({ obj := a
               map {i j} f := t i j f
               map_id i := ?_
               map_comp {i j l} f g := ?_ } : ComposableArrows D _),
      CategoryTheory.Functor.ext (fun i => (ha i).1) fun i j f => (ht i j f).1,
      CategoryTheory.Functor.ext (fun i => (ha i).2) fun i j f => (ht i j f).2⟩
    · exact (hu i i (𝟙 i) (𝟙 _) ⟨by simp, by simp⟩).symm
    · exact (hu i l (f ≫ g) _ ⟨by simp [ht], by simp [ht]⟩).symm

end SatakeTheory
