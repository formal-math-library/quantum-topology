import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Lifting
import Canon.Lemmas.Supplements.Multifusion.PathFunctor

/-!
# Strict functors over a family of strict functors

Let `G a : T ⟶ T' a` be strict functors of linear Gray categories, one of which is full and faithful
on 2-morphisms.  If the objects and the 1-morphisms of `C` have unique lifts along all of them, then
the lifts form a strict functor `C ⟶ T`.

## Main definitions

* `Supplements.IdentificationSpace.IsOver`: lifts of 1-morphisms along a family.

## Main results

* `Supplements.IdentificationSpace.exists_valuesOver`
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace Supplements.IdentificationSpace

open FurtherNotions.PathGray hiding mapCell_leftCell mapCell_rightCell mapCell_cross
open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type}

/-- Strict functors with the same values at 1-morphisms are equal if their composites with one that
is faithful on 2-morphisms are. -/
theorem functor_ext_of_comp {C T T' : LinearGrayCat.{w, u} k ι} {G : T ⟶ T'} {V V' : C ⟶ T}
    (hG : ∀ i j (x y : T.hom i j), ((LinearGrayCat.Functor.fn G i j).map x y).IsEquivalence)
    (h : ∀ i j p, mapArr (LinearGrayCat.Functor.fn V i j) p =
      mapArr (LinearGrayCat.Functor.fn V' i j) p) (hV : V ≫ G = V' ≫ G) : V = V' :=
  functor_ext fun i j θ => LinearGrayCat.cell_ext G (h i j (arr θ.dom)) (h i j (arr θ.cod))
    (congrArg (fun W : C ⟶ T' => mapCell (LinearGrayCat.Functor.fn W i j) θ) hV)

section Family

variable {C T : LinearGrayCat.{w, u} k ι} {K : Type} {T' : K → LinearGrayCat.{w, u} k ι}
  (G : ∀ a, T ⟶ T' a) (Y : ∀ a, C ⟶ T' a)

/-- A 1-morphism lies over another one if their images agree. -/
def IsOver {i j : ι} (p : Quiver.Total (C.hom i j)) (q : Quiver.Total (T.hom i j)) : Prop :=
  ∀ a, mapArr (LinearGrayCat.Functor.fn (G a) i j) q = mapArr (LinearGrayCat.Functor.fn (Y a) i j) p

variable {G Y} {i j l : ι}

theorem IsOver.comp {x y z : C.hom i j} {x' y' z' : T.hom i j} {p : x ⟶ y} {q : y ⟶ z}
    {p' : x' ⟶ y'} {q' : y' ⟶ z'} (h : IsOver G Y (arr p) (arr p'))
    (h' : IsOver G Y (arr q) (arr q')) : IsOver G Y (arr (p ≫ q)) (arr (p' ≫ q')) := fun a =>
  (congrArg arr ((LinearGrayCat.Functor.fn (G a) i j).map_comp p' q')).trans
    ((arr_comp (h a) (h' a)).trans
      (congrArg arr ((LinearGrayCat.Functor.fn (Y a) i j).map_comp p q)).symm)

theorem IsOver.obj_eq {x : C.hom i j} {x' : T.hom i j} (h : IsOver G Y (idArr x) (idArr x'))
    (a : K) :
    LinearGrayCat.Functor.obj (G a) i j x' = LinearGrayCat.Functor.obj (Y a) i j x :=
  congrArg Quiver.Total.left (h a)

theorem isOver_unit (i : ι) : IsOver G Y (idArr (C.unit i)) (idArr (T.unit i)) := fun a => by
  rw [mapArr_id, mapArr_id, (G a).obj_unit, (Y a).obj_unit]

theorem IsOver.left {x : C.hom i j} {x' : T.hom i j} (hx : IsOver G Y (idArr x) (idArr x'))
    {p : Quiver.Total (C.hom j l)} {q : Quiver.Total (T.hom j l)} (h : IsOver G Y p q) :
    IsOver G Y (leftArr C x p) (leftArr T x' q) := fun a => by
  rw [mapArr_leftArr, mapArr_leftArr, hx.obj_eq, h a]

theorem IsOver.right {y : C.hom j l} {y' : T.hom j l} (hy : IsOver G Y (idArr y) (idArr y'))
    {p : Quiver.Total (C.hom i j)} {q : Quiver.Total (T.hom i j)} (h : IsOver G Y p q) :
    IsOver G Y (rightArr C y p) (rightArr T y' q) := fun a => by
  rw [mapArr_rightArr, mapArr_rightArr, hy.obj_eq, h a]

theorem IsOver.tensor {x : C.hom i j} {x' : T.hom i j} {y : C.hom j l} {y' : T.hom j l}
    (hx : IsOver G Y (idArr x) (idArr x')) (hy : IsOver G Y (idArr y) (idArr y')) :
    IsOver G Y (idArr (C.tensor x y)) (idArr (T.tensor x' y')) := by
  rw [← leftArr_id, ← leftArr_id]
  exact hx.left hy

/-- Unique lifts of the 1-morphisms respect units, composites and tensor products. -/
theorem exists_valuesOver
    (hu : ∀ i j (p : Quiver.Total (C.hom i j)) (q q' : Quiver.Total (T.hom i j)),
      IsOver G Y p q → IsOver G Y p q' → q = q')
    (ho : ∀ i j (x : C.hom i j), ∃ x', IsOver G Y (idArr x) (idArr x'))
    (hh : ∀ i j (x y : C.hom i j) (x' y' : T.hom i j), IsOver G Y (idArr x) (idArr x') →
      IsOver G Y (idArr y) (idArr y') → ∀ p : x ⟶ y, ∃ q : x' ⟶ y', IsOver G Y (arr p) (arr q))
    (a : K) : ∃ P : LinearGrayCat.ValuesOver (G a) (Y a), ∀ {i j : ι} {x y : C.hom i j} (p : x ⟶ y),
      IsOver G Y (arr p) (arr (P.map p)) := by
  choose o ho using ho
  choose h hh using fun i j x y => hh i j x y _ _ (ho i j x) (ho i j y)
  exact ⟨{ obj := o
           map := h _ _ _ _
           over_obj := fun x => (ho _ _ x).obj_eq a
           over_map := fun p => hh _ _ _ _ p a
           map_id := fun x => eq_of_arr (hu _ _ _ _ _ (hh _ _ _ _ _) (ho _ _ x))
           map_comp := fun p q => eq_of_arr (hu _ _ _ _ _ (hh _ _ _ _ _)
             ((hh _ _ _ _ p).comp (hh _ _ _ _ q)))
           obj_unit := fun i => congrArg Quiver.Total.left (hu _ _ _ _ _ (ho _ _ _)
             (isOver_unit i))
           obj_tensor := fun x y => congrArg Quiver.Total.left (hu _ _ _ _ _ (ho _ _ _)
             ((ho _ _ x).tensor (ho _ _ y)))
           map_left := fun x _ _ p => hu _ _ _ _ _ (hh _ _ _ _ _) ((ho _ _ x).left (hh _ _ _ _ p))
           map_right := fun x _ _ p => hu _ _ _ _ _ (hh _ _ _ _ _)
             ((ho _ _ x).right (hh _ _ _ _ p)) }, fun p => hh _ _ _ _ p⟩

end Family

end Supplements.IdentificationSpace
