/-
The sides of the faces of a prism, seen from outside.
-/
import Canon.Lemmas.StringNet.EdgeLoops
import Canon.Lemmas.StringNet.Mirror
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Cells

/-!
# The sides of the faces of a prism

The walks along the faces of the boundary of a prism, seen from outside.

## Main definitions

* `TuraevViro.outerPrism`: the boundary of a prism, seen from outside.

## Main results

* `TuraevViro.walk_outerPrism_bottom`, `TuraevViro.walk_outerPrism_up`: the sides of a square.
* `TuraevViro.walk_outerPrism_lower`, `TuraevViro.walk_outerPrism_upper`: the sides of the polygons.
-/

open Function StringNet

namespace TuraevViro

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (f : F)

/-- The boundary of the prism over a face, seen from outside. -/
abbrev outerPrism :=
  (prism (nextSide N f) (sameCycle_nextSide N f)).mirror

/-- The sides of the square over the side `x`, from the edge at the bottom on. -/
theorem walk_outerPrism_bottom (x : {x // N.face x = f}) : walk (outerPrism N f) (.bottom, x) =
    [(.bottom, x), (.up, x), (.top, x), (.down, nextSide N f x)] := by
  refine walk_eq_iterate _ (n := 4) (by decide)
    (congrArg (PrismDart.bottom, ·) ((nextSide N f).symm_apply_apply x)) fun m hm h0 h => ?_
  interval_cases m <;> exact nomatch congrArg Prod.fst h

/-- The sides of the square over the side `x`, from the vertical edge where `x` starts on. -/
theorem walk_outerPrism_up (x : {x // N.face x = f}) : walk (outerPrism N f) (.up, x) =
    [(.up, x), (.top, x), (.down, nextSide N f x), (.bottom, x)] := by
  refine (walk_eq_iterate _ (n := 4) (by decide)
    (congrArg (PrismDart.up, ·) ((nextSide N f).symm_apply_apply x)) fun m hm h0 h => ?_).trans ?_
  · interval_cases m <;> exact nomatch congrArg Prod.fst h
  · exact congrArg (fun y => [(PrismDart.up, x), (.top, x), (.down, nextSide N f x), (.bottom, y)])
      ((nextSide N f).symm_apply_apply x)

variable {α β : Type*}

/-- A map that intertwines two maps carries the orbits of one to those of the other. -/
private theorem iterate_minimalPeriod_map {s : α → α} {t : β → β} {g : α → β} (hg : Injective g)
    (h : ∀ x, g (s x) = t (g x)) (x : α) :
    List.iterate t (g x) (minimalPeriod t (g x)) =
      (List.iterate s x (minimalPeriod s x)).map g := by
  have hi := Semiconj.iterate_right (f := g) h
  rw [map_iterate_eq_iterate fun m _ => hi m x, minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_]
  rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, ← hi, hg.eq_iff]

/-- The sides of the polygon at the bottom. -/
theorem walk_outerPrism_lower (x : {x // N.face x = f}) : walk (outerPrism N f) (.lower, x) =
    (List.iterate (nextSide N f) x (minimalPeriod (nextSide N f) x)).map (.lower, ·) :=
  iterate_minimalPeriod_map (Prod.mk_right_injective _) (fun _ => rfl) x

/-- The sides of the polygon at the top. -/
theorem walk_outerPrism_upper (x : {x // N.face x = f}) :
    walk (outerPrism N f) (.upper, (nextSide N f).symm x) = ((List.iterate (nextSide N f) x
      (minimalPeriod (nextSide N f) x)).map (.upper, ·)).reverse := by
  refine (walk_mirror_rot (prism (nextSide N f) (sameCycle_nextSide N f))
    (M' := outerPrism N f) rfl rfl (.top, x)).trans ?_
  have h := iterate_minimalPeriod_map (s := nextSide N f) (g := (PrismDart.top, ·))
    (t := (prism (nextSide N f) (sameCycle_nextSide N f)).rot⁻¹ *
      (prism (nextSide N f) (sameCycle_nextSide N f)).flip)
    (Prod.mk_right_injective _) (fun _ => rfl) x
  rw [walk, h, List.map_reverse, List.map_map]
  rfl

/-- The sides of a face of the surface. -/
theorem walk_eq_map_val (x : {x // N.face x = f}) :
    walk N x = (List.iterate (nextSide N f) x (minimalPeriod (nextSide N f) x)).map Subtype.val :=
  iterate_minimalPeriod_map Subtype.val_injective (fun _ => rfl) x

end TuraevViro
