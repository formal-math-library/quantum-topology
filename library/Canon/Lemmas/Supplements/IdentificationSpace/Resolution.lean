import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Lifting
import Canon.Lemmas.Supplements.IdentificationSpace.Cofibrant

/-!
# The standard resolution is cofibrant

The objects of the standard resolution of a linear Gray category are words, and its 1-morphisms are
composites of elementary ones.  So lifts of the letters and of the generating 1-morphisms give lifts
of all objects and 1-morphisms that respect units, composites and tensor products.

## Main results

* `Supplements.IdentificationSpace.isCofibrant_resolution`
* `Supplements.IdentificationSpace.isCovering_counit`
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearGrayCat LinearTwoCat

namespace Supplements.IdentificationSpace

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι)

/-- The standard resolution is cofibrant. -/
theorem isCofibrant_resolution : IsCofibrant D.resolution.left := by
  change IsCofibrant D.words
  intro T K T' G Y ho hh a
  choose s hs using fun i j (x : D.hom i j) => ho i j (of x)
  have hs' (a : K) (i j) (x : D.hom i j) :
      LinearGrayCat.Functor.obj (G a) i j (s i j x) = LinearGrayCat.Functor.obj (Y a) i j (of x) :=
    (hs i j x).obj_eq a
  have hx {i j : ι} (x : D.Word i j) : IsOver G Y (idArr x) (idArr (Word.over s x).1) := fun a =>
    (mapArr_id (LinearGrayCat.Functor.fn (G a) i j) _).trans ((congrArg idArr
      (Word.obj_over s (G a) (Y a) (hs' a) x)).trans
        (mapArr_id (LinearGrayCat.Functor.fn (Y a) i j) x).symm)
  choose g hg using fun i j (x y : D.Word i j) (f : x.1 ⟶ y.1) =>
    hh i j x y _ _ (hx x) (hx y) (gen f)
  have h (a : K) {i j : ι} {x y : D.Word i j} (f : x ⟶ y) :=
    Word.exists_over s (G a) (Y a) (hs' a) g (fun i j x y f => hg i j x y f a) f
  choose q hq hq' using fun i j (x y : D.Word i j) (f : x ⟶ y) => h a f
  have hq'' {i j : ι} {x y : D.Word i j} (f : x ⟶ y) : IsOver G Y (arr f) (arr (q i j x y f)) :=
    fun b => by
      obtain ⟨r, hr, hr'⟩ := h b f
      rwa [(hq i j x y f).unique hr]
  exact ⟨{ obj := fun _ _ x => (Word.over s x).1
           map := q _ _ _ _
           over_obj := Word.obj_over s (G a) (Y a) (hs' a)
           over_map := hq' _ _ _ _
           map_id := fun x => (hq _ _ _ _ _).unique ⟨rfl, rfl⟩
           map_comp := fun f h => eq_of_arr <| Word.IsComposite.arr_eq List.map_append rfl rfl
             (hq _ _ _ _ (f ≫ h)) ((hq _ _ _ _ f).comp (hq _ _ _ _ h))
           obj_unit := fun _ => rfl
           obj_tensor := fun x y => congrArg Sigma.fst (Word.over_append s x y)
           map_left := fun c _ _ f => Word.IsComposite.arr_eq (Word.map_stepOver_lwhisker s g _ c)
             (Word.over_append s _ _) (Word.over_append s _ _)
             (hq _ _ _ _ ((Word.leftMap c _ _).obj f)) ((hq _ _ _ _ f).left (Word.over s c))
           map_right := fun c _ _ f => Word.IsComposite.arr_eq (Word.map_stepOver_rwhisker s g _ c)
             (Word.over_append s _ _) (Word.over_append s _ _)
             (hq _ _ _ _ ((Word.rightMap c _ _).obj f)) ((hq _ _ _ _ f).right (Word.over s c)) },
    fun p => hq'' p⟩

/-- The strict functor from the standard resolution is a covering. -/
theorem isCovering_counit : IsCovering D.counit where
  exists_obj x := ⟨of x, rfl⟩
  exists_hom p := ⟨gen p, rfl⟩

end Supplements.IdentificationSpace
