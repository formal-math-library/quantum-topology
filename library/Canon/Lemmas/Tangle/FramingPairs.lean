import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# The framing of a framed tangle as a field on its image

A framed tangle has one framing vector at each of its points, so its framing is known from the
set of pairs of a point and the framing vector there.  Two framed tangles whose underlying
tangles differ by a change of parametrisation and that have the same such pairs differ by that
change of parametrisation as framed tangles.

## Main results

* `FramedTangleB.circleFrame_eq_of_circle_eq`: the framing vector of a closed curve depends on
  the point only.
* `FramedTangleB.arcFrame_eq_of_face`: the framing vector at a point of an arc on the bottom or
  the top face is `(0, -1, 0)`.
* `FramedTangleB.image_fst_pairs`: the image of a framed tangle from its framing pairs.
* `FramedTangleB.pairs_eq_of_isBlackboard`: the framing pairs of a blackboard framing.
* `FramedTangleB.isReparam_of_pairs_subset`: a change of parametrisation of the underlying
  tangles that respects the framing pairs is a change of parametrisation of framed tangles.
-/

open Set

namespace FramedTangleB

variable {a c : ℕ}

/-- A framed tangle has one framing vector at each point of its closed curves: at two
parameters with the same point, the framing vectors agree. -/
theorem circleFrame_eq_of_circle_eq (T : FramedTangleB a c) {j j' : Fin c} {x y : ℝ}
    (h : T.circle j x = T.circle j' y) : T.circleFrame j x = T.circleFrame j' y := by
  obtain ⟨rfl, n, hn⟩ := T.toTangleB.circle_eq_imp h
  have e : x = y + n * 1 := by rw [mul_one, ← hn]; ring
  rw [e]
  exact (T.circleFrame_periodic j).int_mul n y

/-- At a point of an arc on the bottom or on the top face of the box, the framing vector is
`(0, -1, 0)`: such a point is an end point of the arc. -/
theorem arcFrame_eq_of_face (T : FramedTangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : (T.arc i t).2.2 ≤ 0 ∨ T.height ≤ (T.arc i t).2.2) : T.arcFrame i t = (0, -1, 0) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact T.arcFrame_zero i
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1]
    exact T.arcFrame_one i
  obtain ⟨-, -, -, -, p5, p6⟩ := T.arc_mem_openBox i t ⟨h0, h1⟩
  rcases hz with hz | hz
  · exact absurd hz (not_le.2 p5)
  · exact absurd hz (not_le.2 p6)

/-- The points of a framed tangle are the points that carry a framing vector. -/
theorem image_fst_pairs (T : FramedTangleB a c) :
    Prod.fst '' ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) = T.carrier := by
  ext p
  constructor
  · rintro ⟨q, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, Or.inr ⟨j, t, rfl⟩, rfl⟩

/-- For a framed tangle with the blackboard framing, the pairs of a point of the tangle and the
framing vector there are the pairs of a point of its image and the vector `(0, -1, 0)`. -/
theorem pairs_eq_of_isBlackboard (T : FramedTangleB a c) (hT : T.IsBlackboard) :
    ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)} :
      Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      (fun p : ℝ × ℝ × ℝ => (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))) '' T.carrier := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), by rw [hT.1 i t ht]⟩
    · exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), by rw [hT.2 j t]⟩
  · rintro ⟨p, hp | hp, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact Or.inl ⟨i, t, ht, by rw [hT.1 i t ht]⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr ⟨j, t, by rw [hT.2 j t]⟩

/-- Two framed tangles whose underlying tangles differ by a change of parametrisation, and such
that every pair of a point of the second and the framing vector there is such a pair of the
first, differ by a change of parametrisation as framed tangles. -/
theorem isReparam_of_pairs_subset {T T' : FramedTangleB a c}
    (h : T.toTangleB.IsReparam T'.toTangleB)
    (hsub : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T'.arc i t, T'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T'.circle j t, T'.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) ⊆
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)}) : T.IsReparam T' := by
  obtain ⟨σ, τ, φ, ψ, hv⟩ := h
  refine ⟨σ, τ, φ, ψ, hv, fun i t ht => ?_, fun j t => ?_⟩
  · have hφ : φ i t ∈ Icc (0 : ℝ) 1 :=
      (hv.arc_diffeo i).mem_Icc (hv.arc_zero i) (hv.arc_one i) ht
    rcases hsub (Or.inl ⟨σ i, t, ht, rfl⟩) with ⟨i', t', ht', he⟩ | ⟨j', t', he⟩
    · have he1 : T'.arc (σ i) t = T.arc i' t' := congrArg Prod.fst he
      rw [hv.arc_eq i ht] at he1
      obtain ⟨rfl, rfl⟩ := T.arc_injective i i' _ hφ _ ht' he1
      exact congrArg Prod.snd he
    · have he1 : T'.arc (σ i) t = T.circle j' t' := congrArg Prod.fst he
      rw [hv.arc_eq i ht] at he1
      exact absurd he1 (T.arc_ne_circle i j' _ hφ t')
  · rcases hsub (Or.inr ⟨τ j, t, rfl⟩) with ⟨i', t', ht', he⟩ | ⟨j', t', he⟩
    · have he1 : T'.circle (τ j) t = T.arc i' t' := congrArg Prod.fst he
      rw [hv.circle_eq j t] at he1
      exact absurd he1.symm (T.arc_ne_circle i' j _ ht' _)
    · have he1 : T'.circle (τ j) t = T.circle j' t' := congrArg Prod.fst he
      rw [hv.circle_eq j t] at he1
      exact (congrArg Prod.snd he).trans (T.circleFrame_eq_of_circle_eq he1).symm

end FramedTangleB
