import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode

/-!
# New colours on closed-up braid words

Giving every strand of a coloured braid word, closed up on its right, a new colour by its old one
gives the closed-up word of the new colours.

## Main result

* `Canon.BraidWord.colourStrands_closeUp_cutClosure`
-/

namespace Canon.BraidWord

open SlicedTangle

universe u u' v

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ') → List (TangleEnd κ') → Type v}
  {n : ℕ} (g : κ → κ')

/-- New colours at the bottom give the new colours of the old ones on top. -/
theorem topColours_comp : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    topColours (g ∘ c) w = g ∘ topColours c w
  | [], _ => rfl
  | l :: w, c => topColours_comp w (coloursAbove c l.1)

theorem map_upEnds : ∀ {m : ℕ} (c : Fin m → κ),
    (upEnds c).map (Prod.map g _root_.id) = upEnds (g ∘ c)
  | 0, _ => rfl
  | _ + 1, c => congrArg ((g (c 0), true) :: ·) (map_upEnds (Fin.tail c))

theorem colourStrands_wordSlices : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    (wordSlices c w).map (Slice.colourStrands (Coupon := Coupon) g) = wordSlices (g ∘ c) w
  | [], _ => rfl
  | l :: w, c => by
    refine congrArg₂ List.cons ?_ (colourStrands_wordSlices w (coloursAbove c l.1))
    simp [letterSlice, Slice.colourStrands, Generator.colourStrands, List.map_take, List.map_drop,
      map_upEnds]

theorem colourStrands_cupsWord : ∀ s : List (TangleEnd κ),
    (cupsWord s).map (Slice.colourStrands (Coupon := Coupon) g) =
      cupsWord (s.map (Prod.map g _root_.id))
  | [] => rfl
  | a :: s => by
    simp [cupsWord, ← colourStrands_cupsWord s, Slice.colourStrands, Slice.whisker,
      Generator.colourStrands, TangleEnd.flip, Function.comp_def]

theorem colourStrands_capsWord : ∀ s : List (TangleEnd κ),
    (capsWord s).map (Slice.colourStrands (Coupon := Coupon) g) =
      capsWord (s.map (Prod.map g _root_.id))
  | [] => rfl
  | a :: s => by
    simp [capsWord, ← colourStrands_capsWord s, Slice.colourStrands, Slice.whisker,
      Generator.colourStrands, TangleEnd.flip, Function.comp_def]

/-- A closed-up braid word with new colours is that of the new colours. -/
theorem colourStrands_closeUp_cutClosure (c : Fin (n + 1) → κ) (w : BraidWord (n + 1))
    (h : topColours c w = c) (h' : topColours (g ∘ c) w = g ∘ c) :
    (closeUp (cutClosure (Coupon := NoCoupon κ) c w h)).colourStrands (Coupon := Coupon) g =
      closeUp (cutClosure (Coupon := Coupon) (g ∘ c) w h') := by
  refine SlicedTangle.ext ?_
  show List.map _ _ = _
  have hw : ∀ (W : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)),
      (W.map (Slice.whisker · l r)).map (Slice.colourStrands (Coupon := Coupon) g) =
        (W.map (Slice.colourStrands g)).map
          (Slice.whisker · (l.map (Prod.map g _root_.id)) (r.map (Prod.map g _root_.id))) := by
    intro W l r
    simp [List.map_map, Function.comp_def, Slice.colourStrands, Slice.whisker]
  have hd : ∀ s : List (TangleEnd κ),
      (dualEnds s).map (Prod.map g _root_.id) = dualEnds (s.map (Prod.map g _root_.id)) := fun s => by
    simp [dualEnds, List.map_map, Function.comp_def, TangleEnd.flip]
  rw [slices_closeUp_cutClosure, slices_closeUp_cutClosure, List.map_append, List.map_append, hw,
    hw, hw, colourStrands_cupsWord, colourStrands_capsWord, colourStrands_wordSlices, hd,
    map_upEnds, List.map_nil]

end Canon.BraidWord
