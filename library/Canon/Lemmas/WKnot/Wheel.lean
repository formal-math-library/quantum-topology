import Canon.WKnot.Expansion
import Canon.Lemmas.WKnot.ArrowAlgebra
import Canon.Lemmas.WKnot.ArrowClass

/-!
# The arrow and the wheels in the space of arrow diagrams

The single arrow and the wheels as elements of the space `𝒜ˢʷ(↑)` of arrow diagrams itself;
their images in the graded completion are `Completion.arrow` and `Completion.wheel`. The
words of a wheel are words of diagrams, the arrow is homogeneous of degree one and the wheel
with `k` spokes of degree `k`.
-/

namespace WKnot

open List

theorem tails_wheelWord (k : ℕ) (s : Finset (Fin k)) :
    tails (wheelWord k s) = (List.finRange k).map (finRotate k) := by
  unfold wheelWord
  rw [tails_flatMap, ← List.flatMap_singleton' ((List.finRange k).map (finRotate k)),
    List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl

theorem heads_wheelWord (k : ℕ) (s : Finset (Fin k)) :
    heads (wheelWord k s) = List.finRange k := by
  unfold wheelWord
  rw [heads_flatMap]
  conv_rhs => rw [← List.flatMap_singleton' (List.finRange k)]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl

/-- Every word of a wheel is the word of an arrow diagram. -/
theorem valid_wheelWord (k : ℕ) (s : Finset (Fin k)) : Valid (wheelWord k s) := by
  refine ⟨?_, ?_⟩
  · rw [tails_wheelWord]
    exact (List.nodup_finRange k).map (finRotate k).injective
  · rw [tails_wheelWord, heads_wheelWord]
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange k)
      ((List.nodup_finRange k).map (finRotate k).injective)).2 fun i => ?_
    simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
    exact ⟨(finRotate k).symm i, (finRotate k).apply_symm_apply i⟩

namespace ArrowSpace

/-- The class of the diagram with a single arrow. -/
noncomputable def arrowClass : ArrowSpace :=
  ofWord ([Sum.inl 0, Sum.inr 0] : List (ℕ ⊕ ℕ))

/-- The wheel with `k` spokes in the space of arrow diagrams: the alternating sum of the
classes of its `2 ^ k` words. -/
noncomputable def wheelClass (k : ℕ) : ArrowSpace :=
  ∑ s : Finset (Fin k), ((-1) ^ s.card : ℚ) • ofWord (wheelWord k s)

theorem Completion.arrow_eq_of : Completion.arrow = Completion.of arrowClass :=
  rfl

theorem Completion.wheel_eq_of (k : ℕ) : Completion.wheel k = Completion.of (wheelClass k) :=
  rfl

theorem arrowClass_mem_degreePart : arrowClass ∈ degreePart 1 :=
  ofWord_mem_degreePart (w := ([Sum.inl 0, Sum.inr 0] : List (ℕ ⊕ ℕ))) ⟨by decide, by decide⟩

theorem wheelClass_mem_degreePart (k : ℕ) : wheelClass k ∈ degreePart k := by
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  have h := ofWord_mem_degreePart (valid_wheelWord k s)
  rwa [tails_wheelWord, List.length_map, List.length_finRange] at h

/-- The arrow is homogeneous of degree one. -/
theorem Completion.coe_arrow_apply (m : ℕ) :
    (Completion.arrow m : ArrowSpace) = if m = 1 then arrowClass else 0 :=
  Completion.coe_of_apply_of_mem arrowClass_mem_degreePart m

/-- The wheel with `k` spokes is homogeneous of degree `k`. -/
theorem Completion.coe_wheel_apply (k m : ℕ) :
    (Completion.wheel k m : ArrowSpace) = if m = k then wheelClass k else 0 :=
  Completion.coe_of_apply_of_mem (wheelClass_mem_degreePart k) m

end ArrowSpace

end WKnot
