import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusArcs

/-!
# An insertion carried along a family of charts

A smooth family of charts that tangles and fixed lines cross in straight slots, with some room
round the box, carries one insertion along: the braid replaces the straight slots at every time,
and gives a smooth family of tangles.

## Main definitions

* `Canon.SlabTangle.slotMargin`: the room round the box;
* `Canon.SlabTangle.CrossesStraight`: a chart crossed in straight slots, with room.

## Main results

* `Canon.SlabTangle.exists_insertion_family`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h m : ℕ}

/-- The room round the box on `m` slots, across the slots and above and below them. -/
def slotMargin (m : ℕ) : Set V :=
  {x | x 0 ∈ Icc (0 : ℝ) (m + 1) ∧ x 1 ∈ Ioo (-2 : ℝ) 2 ∧ x 2 ∈ Ioo (-2 : ℝ) 3}

/-- In the room round the box, the chart meets the slab only, the fixed lines in the straight
lines over the obstacles and the tangle in those over the other slots. -/
structure CrossesStraight (e : V → V) (obst : Finset (Fin m)) (γ : SlabTangle n h) : Prop where
  mem_slab : ∀ x ∈ slotMargin m, e x 2 ∈ Ioo (0 : ℝ) 1
  lines : ∀ x ∈ slotMargin m, e x ∈ fixedLines n h ↔ ∃ p ∈ obst, x 0 = (p : ℕ) + 1 ∧ x 1 = 0
  slots : ∀ x ∈ slotMargin m, e x ∈ γ.image ↔ ∃ p ∉ obst, x 0 = (p : ℕ) + 1 ∧ x 1 = 0

theorem slotBox_subset_slotMargin : slotBox m ⊆ slotMargin m := fun _ ⟨h0, h1, h2⟩ =>
  ⟨h0, ⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- A chart crossed in straight slots with room is crossed in straight slots. -/
theorem CrossesStraight.crosses {e : V → V} {obst : Finset (Fin m)} {γ : SlabTangle n h}
    (hc : CrossesStraight e obst γ) (hpos : Skein.IsPositiveEmbedding (standardOrientation 3) e) :
    Crosses e obst γ := by
  have key : ∀ (A : Set V) (S : Finset (Fin m) → Fin m → Prop), (∀ x ∈ slotMargin m,
      e x ∈ A ↔ ∃ p, S obst p ∧ x 0 = (p : ℕ) + 1 ∧ x 1 = 0) →
      A ∩ e '' slotBox m = e '' ⋃ (p) (_ : S obst p), slot p := fun A S hA => by
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      obtain ⟨p, hp, h0, h1⟩ := (hA x (slotBox_subset_slotMargin hx)).1 hy
      refine ⟨x, mem_iUnion₂.2 ⟨p, hp, x 2, hx.2.2, ?_⟩, rfl⟩
      rw [BraidWord.strand_nil]
      ext j
      fin_cases j <;> simp [h0, h1]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, z, hz, rfl⟩ := mem_iUnion₂.1 hx
      exact ⟨(hA _ (slotBox_subset_slotMargin (strand_mem_slotBox _ p hz))).2
        ⟨p, hp, by simp [BraidWord.strand_nil]⟩, _, strand_mem_slotBox _ p hz, rfl⟩
  exact ⟨hpos, fun x hx => hc.mem_slab x (slotBox_subset_slotMargin hx),
    key _ (fun o p => p ∈ o) hc.lines, key _ (fun o p => p ∉ o) hc.slots⟩

/-- One insertion carried along a family of charts crossed in straight slots gives a smooth
family of tangles. -/
theorem exists_insertion_family {e : ℝ → V → V} {Ψ : ℝ → SlabTangle n h}
    (he : ContDiff ℝ ∞ fun q : ℝ × V => e q.1 q.2)
    (hpos : ∀ s, Skein.IsPositiveEmbedding (standardOrientation 3) (e s))
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2)
    {δ : ℝ} (_hδ : 0 < δ) (hends : ∀ s i t, t < δ ∨ 1 - δ < t →
      (Ψ s).toFun i t = !₂[(i : ℝ) + 1, 0, t] ∧ (Ψ s).toFun i t ∉ e s '' slotBox m)
    {obst : Finset (Fin m)} (hc : ∀ s, CrossesStraight (e s) obst (Ψ s))
    {g : BraidGroup m} (hg : BraidGroup.toPerm g = 1) {X : Fin m → Set V}
    (hX : IsInsertion obst g X) :
    ∃ G : ℝ → SlabTangle n h, (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (G q.1).toFun i q.2) ∧
      (∀ s i t, t < δ ∨ 1 - δ < t → (G s).toFun i t = !₂[(i : ℝ) + 1, 0, t]) ∧
      ∀ s, IsInserted (e s) obst X (Ψ s) (G s) := by
  obtain ⟨A, hA, hXA⟩ := hX.exists_arcs hg
  have hcr := fun s => (hc s).crosses (hpos s)
  exact ⟨fun s => (hcr s).insertArcs hA,
    Crosses.contDiff_replace he hΨ hcr (A := fun _ => A)
      (fun p => (hA.contDiff p).comp contDiff_snd) fun _ => hA,
    fun s i t ht => (replaceSlots_of_notMem A (hends s i t ht).2).trans (hends s i t ht).1,
    fun s => funext hXA ▸ (hcr s).isInserted_insertArcs hA⟩

end Canon.SlabTangle
