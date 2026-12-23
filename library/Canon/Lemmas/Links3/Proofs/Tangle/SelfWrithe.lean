/-
The self-writhes of a sliced diagram: the two forms agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe
import Canon.Published3.Tangle.Writhe

/-!
# Self-writhes of sliced diagrams

`Canon.SlicedTangle.selfWrithe` and `Published3.SlicedTangle.selfWrithe` give a diagram without
coupons and a colour the same number.

## Main results

* `Published3.Links.selfWrithe_slicedTangleEquiv`
-/

namespace Published3.Links

universe u

variable {κ : Type u} [DecidableEq κ]

open Canon.SlicedTangle (NoCoupon)

/-- A simple tangle adds the same to both self-writhes. -/
theorem toAdd_selfFactor (k : κ) (x : Canon.SlicedTangle.Slice κ (NoCoupon κ)) :
    (x.selfFactor (Canon.SlicedTangle.colourWeight k)).toAdd =
      ElementaryTangle.selfSign k (simpleEquiv x).2.1 := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing a b o =>
    obtain ⟨a, d⟩ := a
    obtain ⟨b, d'⟩ := b
    simp only [Canon.SlicedTangle.Slice.selfFactor]
    show _ = if a = k ∧ b = k then
      (if o then 1 else -1) * (if d = d' then 1 else -1) else (0 : ℤ)
    by_cases hab : a = b
    · subst hab
      by_cases hk : a = k
      · cases d <;> cases d' <;> cases o <;> simp [hk, Canon.SlicedTangle.colourWeight,
          Canon.SlicedTangle.crossingIsPositive]
      · simp [hk, Canon.SlicedTangle.colourWeight]
    · rw [if_neg hab, if_neg fun h => hab (h.1.trans h.2.symm)]
      rfl
  | cup a => rfl
  | cap a => rfl
  | coupon box => exact box.elim

/-- **The self-writhes agree.** -/
theorem selfWrithe_slicedTangleEquiv {s t : List (TangleEnd κ)}
    (T : Canon.SlicedTangle κ (NoCoupon κ) s t) (k : κ) :
    (slicedTangleEquiv T).selfWrithe k = Canon.SlicedTangle.selfWrithe k T.slices := by
  rw [SlicedTangle.selfWrithe, Canon.SlicedTangle.selfWrithe, Canon.SlicedTangle.selfWeight,
    toAdd_list_sum, List.map_map]
  show ((T.slices.map simpleEquiv).map _).sum = _
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => (toAdd_selfFactor k x).symm)

end Published3.Links
