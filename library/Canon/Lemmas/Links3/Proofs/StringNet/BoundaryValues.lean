import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph
import Canon.Published3.StringNet.BoundaryValue

/-!
# Boundary values of string nets

In the proofs about string nets the points of a boundary value are numbered.  Without the numbers it
is an official boundary value, and every official one arises in this way, from numbered ones that
differ by a renumbering only.

## Main definition and results

* `Published3.Links.BoundaryValues.ofNumbered`: a boundary value without the numbers.
* `Published3.Links.BoundaryValues.surjective_ofNumbered`: every official one has a numbering.
* `Published3.Links.BoundaryValues.ofNumbered_eq_iff`: it is unique up to renumbering.
-/

open Function

noncomputable section

namespace Published3.Links.BoundaryValues

variable {S C : Type*}

/-- The numbers of the points of a boundary value. -/
def numbering (V : Canon.StringNet.BoundaryValue S C) :
    Fin V.size ≃ Finset.univ.map ⟨V.point, V.point_injective⟩ :=
  (Equiv.ofInjective V.point V.point_injective).trans (Equiv.subtypeEquivRight fun b => by simp)

/-- A numbered boundary value without the numbers. -/
def ofNumbered (V : Canon.StringNet.BoundaryValue S C) : BoundaryValue S C where
  points := Finset.univ.map ⟨V.point, V.point_injective⟩
  colour := V.colour ∘ (numbering V).symm

/-- The points of a boundary value without the numbers. -/
theorem mem_points_ofNumbered {V : Canon.StringNet.BoundaryValue S C} {b : S} :
    b ∈ (ofNumbered V).points ↔ ∃ i, V.point i = b := by
  simp [ofNumbered]

/-- The colours of a boundary value without the numbers. -/
theorem colour_ofNumbered {V : Canon.StringNet.BoundaryValue S C} {i : Fin V.size} {b : S}
    (h : V.point i = b) (hb : b ∈ (ofNumbered V).points) :
    (ofNumbered V).colour ⟨b, hb⟩ = V.colour i := by
  subst h
  exact congrArg V.colour ((numbering V).symm_apply_apply i)

/-- Official boundary values are equal if they have the same points with the same colours. -/
theorem eq_of_colour {V W : BoundaryValue S C} (h : ∀ b, b ∈ V.points ↔ b ∈ W.points)
    (hc : ∀ b hb hb', V.colour ⟨b, hb⟩ = W.colour ⟨b, hb'⟩) : V = W := by
  obtain ⟨P, c⟩ := V
  obtain ⟨Q, d⟩ := W
  obtain rfl : P = Q := Finset.ext h
  exact congrArg _ (funext fun b => hc b.1 b.2 b.2)

/-- **Every boundary value** has a numbering. -/
theorem surjective_ofNumbered : Surjective (ofNumbered (S := S) (C := C)) := fun W => by
  let e := W.points.equivFin
  let V : Canon.StringNet.BoundaryValue S C :=
    { size := W.points.card
      point := fun i => (e.symm i).1
      colour := fun i => W.colour (e.symm i)
      point_injective := Subtype.val_injective.comp e.symm.injective }
  refine ⟨V, eq_of_colour (fun b => mem_points_ofNumbered.trans ⟨?_, fun hb =>
    ⟨e ⟨b, hb⟩, congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)⟩⟩) fun b hb hb' => ?_⟩
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · obtain ⟨i, rfl⟩ := mem_points_ofNumbered.1 hb
    exact colour_ofNumbered (V := V) rfl hb

/-- **Numbered boundary values** are the same without the numbers if and only if they differ by a
renumbering of the points. -/
theorem ofNumbered_eq_iff {V W : Canon.StringNet.BoundaryValue S C} :
    ofNumbered V = ofNumbered W ↔
      ∃ e : Fin V.size ≃ Fin W.size, W.point ∘ e = V.point ∧ W.colour ∘ e = V.colour := by
  constructor
  · intro h
    have hc : ∀ b hb hb', (ofNumbered V).colour ⟨b, hb⟩ = (ofNumbered W).colour ⟨b, hb'⟩ :=
      h ▸ fun _ _ _ => rfl
    have hp (b : S) : (∃ i, V.point i = b) ↔ ∃ j, W.point j = b := by
      rw [← mem_points_ofNumbered, h, mem_points_ofNumbered]
    choose e he using fun i => (hp (V.point i)).1 ⟨i, rfl⟩
    refine ⟨.ofBijective e ⟨fun i j hij => V.point_injective (by rw [← he, hij, he]), fun j => ?_⟩,
      funext he, funext fun i => ?_⟩
    · obtain ⟨i, hi⟩ := (hp (W.point j)).2 ⟨j, rfl⟩
      exact ⟨i, W.point_injective ((he i).trans hi)⟩
    · have hi := mem_points_ofNumbered.2 ⟨i, rfl⟩
      have hi' := mem_points_ofNumbered.2 ⟨e i, he i⟩
      exact (colour_ofNumbered (he i) hi').symm.trans
        ((hc _ hi hi').symm.trans (colour_ofNumbered rfl hi))
  · rintro ⟨e, hp, hc⟩
    refine eq_of_colour (fun b => ?_) fun b hb hb' => ?_
    · rw [mem_points_ofNumbered, mem_points_ofNumbered, ← hp]
      exact e.exists_congr_left.trans (by simp)
    · obtain ⟨i, rfl⟩ := mem_points_ofNumbered.1 hb
      rw [colour_ofNumbered rfl hb, colour_ofNumbered (congrFun hp i) hb', ← hc]
      rfl

end Published3.Links.BoundaryValues
