/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRightEnds
import Canon.Lemmas.Skein.Closure.Maps
import Canon.Lemmas.Skein.EndCount
import Canon.Lemmas.Surface.IdealRealization.Incidence

/-!
# The closure pattern of a boundary tangle and the numbering of its ends

Let `S` be the glued space of a labelling `side₀` of the sides of a family of ideal triangles.
The boundary of `S` is the disjoint union of its boundary sides, each of them connected, so the
ends of a boundary tangle of `S` over one boundary side have pairwise different heights.  Hence
the ends of a parametrised boundary tangle of `S` are numbered by the pairs `(b, i)`, where `b`
is a boundary side and `i` is less than the number of ends of the tangle over `b`: the ends over
`b` are numbered from the highest one downwards.  These numbers of ends are the numbers of ears
of the closure patterns (`Surface.ClosurePattern`) along which the tangle is closed up, and the
matching of such a pattern is an involution without fixed points of the set of the pairs
`(b, i)`.

## Main statements

* `exists_equiv_sigma_fin_card_fiber`: the points of the fibres of a map on a finite type,
  numbered by decreasing height.
* `exists_involutive_ne`: a finite type with an even number of elements has an involution
  without fixed points.
* `Surface.ClosurePattern.boundary_eq_iUnion_sideSet`,
  `Surface.ClosurePattern.eq_of_mem_sideSet`,
  `Surface.ClosurePattern.connectedComponentIn_boundary_eq_sideSet`: the boundary is the disjoint
  union of the boundary sides, which are its connected components.
* `Surface.ClosurePattern.snd_ne_snd_of_mem_sideSet`: two ends of a boundary tangle over one
  boundary side have different heights.
* `Surface.ClosurePattern.exists_numbering`: the numbering of the ends of a parametrised
  boundary tangle.
* `Surface.ClosurePattern.paramEndCount_sideSet`: in such a numbering, the number of pairs
  `(b, i)` is the number of ends over `b`.
-/

open scoped Manifold ContDiff
open Set

universe u t

/-- **Numbering the fibres of a map by decreasing height.**  Let `s` be a map on a finite type
`Q` and let `ht` be a real function on `Q` which is injective on every fibre of `s`.  Then the
points of `Q` are numbered by the pairs `(b, i)`, where `b` is a value of `s` and `i` is less
than the number of points of the fibre of `b`, in such a way that the point `(b, i)` lies in the
fibre of `b` and the values of `ht` decrease as `i` increases. -/
theorem exists_equiv_sigma_fin_card_fiber {Q B : Type*} [Finite Q] (s : Q → B) (ht : Q → ℝ)
    (hinj : ∀ q q', s q = s q' → ht q = ht q' → q = q') :
    ∃ e : Q ≃ Σ b, Fin (Nat.card {q // s q = b}), (∀ q, (e q).1 = s q) ∧
      ∀ q q', (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 → ht q' < ht q := by
  classical
  have := Fintype.ofFinite Q
  have key : ∀ b, ∃ eb : {q // s q = b} ≃ Fin (Nat.card {q // s q = b}),
      ∀ q q' : {q // s q = b}, eb q < eb q' → ht q'.1 < ht q.1 := by
    intro b
    let : LinearOrder {q // s q = b} := LinearOrder.lift' (fun q => -ht q.1) fun q q' hqq =>
      Subtype.ext (hinj _ _ (q.2.trans q'.2.symm) (neg_injective hqq))
    let o : Fin (Nat.card {q // s q = b}) ≃o {q // s q = b} :=
      monoEquivOfFin _ Nat.card_eq_fintype_card.symm
    refine ⟨o.symm.toEquiv, fun q q' hlt => ?_⟩
    have h1 : q < q' := o.symm.lt_iff_lt.1 hlt
    have h2 : -ht q.1 < -ht q'.1 := h1
    exact neg_lt_neg_iff.1 h2
  choose eb heb using key
  refine ⟨(Equiv.sigmaFiberEquiv s).symm.trans (Equiv.sigmaCongrRight eb), fun q => rfl, ?_⟩
  intro q q' hb hlt
  have gen : ∀ (b b' : B) (x : {q // s q = b}) (y : {q // s q = b'}), b = b' →
      ((eb b x : ℕ) < eb b' y) → ht y.1 < ht x.1 := by
    rintro b _ x y rfl hxy
    exact heb b x y hxy
  exact gen _ _ ⟨q, rfl⟩ ⟨q', rfl⟩ hb hlt

/-- A finite type with an even number of elements has an involution without fixed points. -/
theorem exists_involutive_ne {α : Type*} [Finite α] (h : Even (Nat.card α)) :
    ∃ f : α → α, (∀ x, f (f x) = x) ∧ ∀ x, f x ≠ x := by
  obtain ⟨k, hk⟩ := h
  let e : α ≃ Fin k ⊕ Fin k :=
    ((Finite.equivFin α).trans (finCongr hk)).trans finSumFinEquiv.symm
  refine ⟨fun x => e.symm (e x).swap, fun x => ?_, fun x hx => ?_⟩
  · simp
  · have h1 : (e x).swap = e x := by
      have h2 := congrArg e hx
      rwa [Equiv.apply_symm_apply] at h2
    rcases hex : e x with i | i <;> rw [hex] at h1 <;> simp at h1

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E}

/-- The boundary side `b`, as a subset of the glued space, is the side of its triangle. -/
theorem sideSet_eq (b : BoundarySide side₀) :
    sideSet b = IdealRealization.sideSet side₀ b.1.1 b.1.2 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- A boundary side is a preconnected subset of the glued space. -/
theorem isPreconnected_sideSet (b : BoundarySide side₀) : IsPreconnected (sideSet b) := by
  rw [sideSet_eq]
  exact IdealRealization.isPreconnected_sideSet side₀ b.1.1 b.1.2

variable [hs₀ : Fact (SideLeTwo side₀)]

/-- Two boundary sides with a common point are equal. -/
theorem eq_of_mem_sideSet {b b' : BoundarySide side₀} {z : IdealRealization side₀}
    (hz : z ∈ sideSet b) (hz' : z ∈ sideSet b') : b = b' := by
  rw [sideSet_eq] at hz hz'
  exact Subtype.ext (b'.2 b.1 (side_eq_of_mem_sideSet hs₀.out hz hz'))

/-- The boundary of the glued space is the union of the boundary sides. -/
theorem boundary_eq_iUnion_sideSet :
    (𝓡∂ 2).boundary (IdealRealization side₀) = ⋃ b : BoundarySide side₀, sideSet b := by
  rw [IdealRealization.boundary_eq]
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨g, x, j, rfl, hj, hb⟩
    exact ⟨⟨(g, j), hb⟩, x, hj, rfl⟩
  · rintro ⟨b, x, hx, rfl⟩
    exact ⟨b.1.1, x, b.1.2, rfl, hx, b.2⟩

/-- A boundary side lies in the boundary of the glued space. -/
theorem sideSet_subset_boundary (b : BoundarySide side₀) :
    sideSet b ⊆ (𝓡∂ 2).boundary (IdealRealization side₀) := by
  rw [boundary_eq_iUnion_sideSet]
  exact subset_iUnion _ b

/-- The label of a boundary side is a boundary edge of the triangulation of the glued space by
its triangles. -/
theorem isBoundaryEdge_ofSide_side [Finite F] (hsurj : ∀ e : E, ∃ f k, side₀ f k = e)
    (b : BoundarySide side₀) :
    (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge (side₀ b.1.1 b.1.2) :=
  ⟨b.1, rfl, fun p hp => b.2 p hp⟩

/-- The edge of the triangulation of the glued space by its triangles that carries the label of
a boundary side is that boundary side. -/
theorem edgeSet_ofSide_side [Finite F] (hsurj : ∀ e : E, ∃ f k, side₀ f k = e)
    (b : BoundarySide side₀) :
    (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet (side₀ b.1.1 b.1.2) = sideSet b := by
  rw [sideSet_eq]
  exact (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet_side b.1.1 b.1.2

/-- The boundary sides are the connected components of the boundary of the glued space. -/
theorem connectedComponentIn_boundary_eq_sideSet [Finite F]
    (hsurj : ∀ e : E, ∃ f k, side₀ f k = e) {b : BoundarySide side₀}
    {z : IdealRealization side₀} (hz : z ∈ sideSet b) :
    connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀)) z = sideSet b := by
  rw [← edgeSet_ofSide_side hsurj b] at hz ⊢
  exact IdealTriangulation.connectedComponentIn_boundary_eq (isBoundaryEdge_ofSide_side hsurj b) hz

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
  {a : Fin m → ℝ × ℝ → IdealRealization side₀ × ℝ}

/-- Two different ends of a boundary tangle of the glued space over one boundary side have
different heights. -/
theorem snd_ne_snd_of_mem_sideSet
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c a)
    {q q' : Fin m × Bool} (hne : q ≠ q') {b : BoundarySide side₀}
    (hq : (a q.1 (Skein.endParam q.2, 0)).1 ∈ sideSet b)
    (hq' : (a q'.1 (Skein.endParam q'.2, 0)).1 ∈ sideSet b) :
    (a q.1 (Skein.endParam q.2, 0)).2 ≠ (a q'.1 (Skein.endParam q'.2, 0)).2 := by
  have hcc : connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀))
        (a q.1 (Skein.endParam q.2, 0)).1 =
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀))
        (a q'.1 (Skein.endParam q'.2, 0)).1 :=
    connectedComponentIn_eq ((isPreconnected_sideSet b).subset_connectedComponentIn hq
      (sideSet_subset_boundary b) hq')
  exact h.snd_ne_snd_of_connectedComponentIn_eq hne hcc
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩ ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- **The numbering of the ends of a boundary tangle.**  The `2 m` ends of a parametrised
boundary tangle of the glued space of a labelling, with `m` arcs, are numbered by the pairs
`(b, i)`, where `b` is a boundary side and `i` is less than a number `num b`, in such a way
that the end numbered `(b, i)` lies over the boundary side `b`, and on every boundary side the
heights of the ends decrease as `i` increases: `(b, 0)` is the highest end over `b`.  (Then
`num b` is the number of ends over `b`, see
`Surface.ClosurePattern.paramEndCount_sideSet`.) -/
theorem exists_numbering
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c a) :
    ∃ (num : BoundarySide side₀ → ℕ) (e : Fin m × Bool ≃ Σ b, Fin (num b)),
      (∀ q, (a q.1 (Skein.endParam q.2, 0)).1 ∈ sideSet (e q).1) ∧
      ∀ q q', (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
        (a q'.1 (Skein.endParam q'.2, 0)).2 < (a q.1 (Skein.endParam q.2, 0)).2 := by
  have hex : ∀ q : Fin m × Bool, ∃ b : BoundarySide side₀,
      (a q.1 (Skein.endParam q.2, 0)).1 ∈ sideSet b := fun q =>
    mem_iUnion.1 (boundary_eq_iUnion_sideSet (side₀ := side₀) ▸ h.end_mem q)
  choose s hs using hex
  obtain ⟨e, he, hlt⟩ := exists_equiv_sigma_fin_card_fiber s
    (fun q => (a q.1 (Skein.endParam q.2, 0)).2) fun q q' hqq hh => by
      by_contra hne
      exact snd_ne_snd_of_mem_sideSet h hne (hs q) (hqq ▸ hs q') hh
  exact ⟨_, e, fun q => he q ▸ hs q, hlt⟩

/-- In a numbering of the ends of a system of rectangles by pairs `(b, i)`, `i < num b`, such
that the end numbered `(b, i)` lies over the boundary side `b`, the number `num b` is the
number of ends over `b`. -/
theorem paramEndCount_sideSet {num : BoundarySide side₀ → ℕ}
    (e : Fin m × Bool ≃ Σ b, Fin (num b))
    (hside : ∀ q, (a q.1 (Skein.endParam q.2, 0)).1 ∈ sideSet (e q).1)
    (b : BoundarySide side₀) : Skein.paramEndCount a (sideSet b) = num b := by
  classical
  have hiff : ∀ q, (a q.1 (Skein.endParam q.2, 0)).1 ∈ sideSet b ↔ (e q).1 = b := fun q =>
    ⟨fun hb => eq_of_mem_sideSet (hside q) hb, fun hb => hb ▸ hside q⟩
  have h1 : Skein.paramEndCount a (sideSet b) = Nat.card {q // (e q).1 = b} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Skein.paramEndCount,
      Finset.card_filter]
    exact Finset.sum_congr rfl fun q _ => by simp only [hiff q]
  rw [h1, Nat.card_congr (e.subtypeEquiv (q := fun x => x.1 = b) fun q => Iff.rfl),
    Nat.card_congr (Equiv.sigmaSubtype b), Nat.card_fin]

end ClosurePattern

end Surface
