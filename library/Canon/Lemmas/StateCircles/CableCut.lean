import Canon.Lemmas.StateCircles.CableStrands
import Canon.Lemmas.StateCircles.Rewire

/-!
# The blackboard cable, cut open along an arc

In the setting of `Canon.Lemmas.StateCircles.Cable`, with an orientation `out` of the base
diagram, the `m` parallel copies of the arc at a dart `d₀` are cut open.  The copies are numbered
from a fixed side of the oriented strand, so the `i`-th copy ends at the darts
`strandDart (d₀, i)` and `strandDart (α d₀, i)`.  A pairing `κ` of the `2m` free ends closes the
cable up again: `StateCircles.Cable.cutEdge` is the resulting involution on the darts.

* `StateCircles.Cable.cutDart`: the darts at the free ends.
* `StateCircles.Cable.cutEdge`: the arcs of the cable closed up along a pairing of the free ends.
* `StateCircles.Cable.cutEdge_swap`: closing up along the pairing of the two ends of every copy
  gives the cable back.
-/

namespace StateCircles

namespace Cable

variable {H : Type*}

section Defs

variable (α a b : H → H) (t out : H → Bool) (m : ℕ) (d₀ : H)

/-- The darts of the cable at the ends of the `m` parallel copies of the arc at `d₀`: the end
`Sum.inl i` is the end of the `i`-th copy at `d₀`, the end `Sum.inr i` its end at `α d₀`. -/
def cutDart : Fin m ⊕ Fin m → H × Fin m × Fin m :=
  Sum.elim (fun i => strandDart t out m (d₀, i)) (fun i => strandDart t out m (α d₀, i))

/-- The arcs of the cable with the copies of the arc at `d₀` cut open and their `2m` ends joined
in pairs by `κ`. -/
noncomputable def cutEdge (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m) :
    H × Fin m × Fin m → H × Fin m × Fin m :=
  rewire (edge α a b t m) (cutDart α t out m d₀) κ

end Defs

variable {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)
  {out : H → Bool} (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)

include h ho_ab in
theorem strandIdx_ab (d : H) (r : Fin m) :
    strandIdx t out m (a (b d)) r = (strandIdx t out m d r).rev := by
  unfold strandIdx
  rw [ho_ab, t_ab h]
  cases out d <;> cases t d <;> simp

include h ho_α ho_ab in
/-- The row of the `i`-th parallel copy at the far end of an arc. -/
theorem flip_strandIdx (d : H) (i : Fin m) :
    flip α t m d (strandIdx t out m d i) = strandIdx t out m (α d) i := by
  have e := strandIdx_flip_rev h m ho_α ho_ab d (strandIdx t out m d i)
  rw [strandIdx_ab_rev h m ho_ab] at e
  rw [strandIdx_strandIdx] at e
  have e2 := congrArg (strandIdx t out m (α d)) e
  rwa [strandIdx_strandIdx] at e2

include h ho_α ho_ab in
/-- The arc of the cable at the end of the `i`-th copy of the arc at `d`. -/
theorem edge_strandDart (d : H) (i : Fin m) :
    edge α a b t m (strandDart t out m (d, i)) = strandDart t out m (α d, i) := by
  have e1 : edge α a b t m (strandDart t out m (d, i)) =
      (α d, flip α t m d (strandIdx t out m d i), ⟨0, i.pos⟩) := dif_pos rfl
  rw [e1, flip_strandIdx h m ho_α ho_ab]
  rfl

omit h in
theorem strandDart_injective (d : H) :
    Function.Injective fun i : Fin m => strandDart t out m (d, i) := by
  intro i i' e
  have e1 : strandIdx t out m d i = strandIdx t out m d i' := congrArg (fun x => x.2.1) e
  have e2 := congrArg (strandIdx t out m d) e1
  rwa [strandIdx_strandIdx, strandIdx_strandIdx] at e2

include h in
theorem cutDart_injective (d₀ : H) : Function.Injective (cutDart α t out m d₀) := by
  rintro (i | i) (i' | i') e
  · exact congrArg Sum.inl (strandDart_injective m d₀ e)
  · exact absurd (congrArg Prod.fst e).symm (h.α_ne d₀)
  · exact absurd (congrArg Prod.fst e) (h.α_ne d₀)
  · exact congrArg Sum.inr (strandDart_injective m (α d₀) e)

include h ho_α ho_ab in
/-- The arcs of the cable join the two ends of every copy of the arc that is cut. -/
theorem edge_cutDart (d₀ : H) (p : Fin m ⊕ Fin m) :
    edge α a b t m (cutDart α t out m d₀ p) = cutDart α t out m d₀ p.swap := by
  rcases p with i | i
  · exact edge_strandDart h m ho_α ho_ab d₀ i
  · have e := edge_strandDart h m ho_α ho_ab (α d₀) i
    rw [h.α_α] at e
    exact e

include h ho_α ho_ab in
/-- Closing the cut cable up along the pairing of the two ends of every copy gives the cable. -/
theorem cutEdge_swap (d₀ : H) : cutEdge α a b t out m d₀ Sum.swap = edge α a b t m :=
  rewire_eq_self _ (cutDart_injective h m d₀) (edge_cutDart h m ho_α ho_ab d₀)

omit h in
/-- Cutting at the other end of the arc exchanges the two families of free ends. -/
theorem cutDart_α (hα : ∀ d, α (α d) = d) (d₀ : H) (p : Fin m ⊕ Fin m) :
    cutDart α t out m (α d₀) p = cutDart α t out m d₀ p.swap := by
  rcases p with i | i
  · rfl
  · show strandDart t out m (α (α d₀), i) = strandDart t out m (d₀, i)
    rw [hα]

include h in
/-- Cutting at the other end of the arc: the same closed-up cable, for the pairing with the two
families of free ends exchanged. -/
theorem cutEdge_α (d₀ : H) (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m) :
    cutEdge α a b t out m (α d₀) κ = cutEdge α a b t out m d₀ (Sum.swap ∘ κ ∘ Sum.swap) := by
  have e : cutDart α t out m (α d₀) = cutDart α t out m d₀ ∘ Sum.swap :=
    funext (cutDart_α m h.α_α d₀)
  unfold cutEdge
  rw [e, rewire_comp_involution _ (cutDart_injective h m d₀) Sum.swap_swap]

end Cable

end StateCircles
