/-
Sets made of whole lines over proper arcs of the blocks.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Moves

/-!
# Traces on blocks

A closed set in a union of blocks, for example a family of vertical squares, may consist of whole
lines over disjoint proper arcs of the discs, whose ends are marked points off the arcs of the
gluing or points inside these.  The latter are the crossings of the set with the gluing
rectangles.  If each component of the set has a marked line and there are crossings, some arc runs
from a marked point to a crossing.

## Main definitions

* `SkeinStructure.Guts.Blocks.HasTraces`: a set of whole lines over proper arcs.
* `SkeinStructure.Guts.Blocks.crossings`: where it meets the gluing rectangles.

## Main results

* `SkeinStructure.Guts.Blocks.HasTraces.exists_marked_crossing`: an arc from a marked point to a
  crossing.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- An arc in the disc with exactly its two ends on the rim. -/
structure IsProperArc (γ : C(I, closedBall (0 : ℂ) 1)) : Prop where
  isEmbedding : IsEmbedding γ
  norm_eq_one_iff (t : I) : ‖(γ t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- The lines over the marked points. -/
def markedLines : Set X :=
  ⋃ r, B.block r '' (B.marked r ×ˢ univ)

/-- A marked point of the rim of a block that is on no arc. -/
def IsFreeMark (r : Fin b) (z : closedBall (0 : ℂ) 1) : Prop :=
  z ∈ B.marked r ∧ ∀ j, B.owner j = r → z ∉ range (B.arc j)

/-- A point inside an arc of a block. -/
def IsArcInner (r : Fin b) (z : closedBall (0 : ℂ) 1) : Prop :=
  ∃ j t, B.owner j = r ∧ t ≠ 0 ∧ t ≠ 1 ∧ B.arc j t = z

/-- The set `K` is made of the whole lines over finitely many disjoint proper arcs of the discs,
with ends at marked points off the arcs or inside arcs, and each component of it has a marked
line. -/
structure HasTraces (B : Blocks P W b k) (K : Set X) : Prop where
  subset : K ⊆ W
  arcs (r : Fin b) : ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
    (∀ i, IsProperArc (γ i)) ∧ Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
    (∀ i t, t = 0 ∨ t = 1 → B.IsFreeMark r (γ i t) ∨ B.IsArcInner r (γ i t)) ∧
    B.block r ⁻¹' K = (⋃ i, range (γ i)) ×ˢ univ
  meets : ∀ x ∈ K, (connectedComponentIn K x ∩ B.markedLines).Nonempty

/-- The points of the arcs over which the set `K` runs. -/
def crossings (K : Set X) : Set ((Fin k × Bool) × I) :=
  {p | B.block (B.owner p.1) (B.arc p.1 p.2, 0) ∈ K}

/-- The track of `K` on the disc of a block. -/
def track (K : Set X) (r : Fin b) : Set (closedBall (0 : ℂ) 1) :=
  {z | B.block r (z, 0) ∈ K}

variable {B} {K : Set X}

/-- A free mark is not inside an arc. -/
theorem IsFreeMark.not_isArcInner {r : Fin b} {z : closedBall (0 : ℂ) 1}
    (h : B.IsFreeMark r z) : ¬ B.IsArcInner r z :=
  fun ⟨j, t, hj, _, _, ht⟩ => h.2 j hj ⟨t, ht⟩

/-- The set holds whole lines. -/
theorem HasTraces.mem_iff (h : B.HasTraces K) (r : Fin b) (z : closedBall (0 : ℂ) 1) (s : I) :
    B.block r (z, s) ∈ K ↔ z ∈ B.track K r := by
  obtain ⟨n, γ, -, -, -, hpre⟩ := h.arcs r
  have h1 : (z, s) ∈ B.block r ⁻¹' K ↔ z ∈ ⋃ i, range (γ i) := by rw [hpre]; simp
  have h0 : (z, (0 : I)) ∈ B.block r ⁻¹' K ↔ z ∈ ⋃ i, range (γ i) := by rw [hpre]; simp
  exact h1.trans h0.symm

/-- The arcs of a track. -/
theorem HasTraces.exists_arcs (h : B.HasTraces K) (r : Fin b) :
    ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ i, IsProperArc (γ i)) ∧ Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      (∀ i t, t = 0 ∨ t = 1 → B.IsFreeMark r (γ i t) ∨ B.IsArcInner r (γ i t)) ∧
      B.track K r = ⋃ i, range (γ i) := by
  obtain ⟨n, γ, h1, h2, h3, hpre⟩ := h.arcs r
  refine ⟨n, γ, h1, h2, h3, ?_⟩
  ext z
  show (z, (0 : I)) ∈ B.block r ⁻¹' K ↔ _
  rw [hpre]
  simp

/-- Conversely arcs covering the track are arcs of the set. -/
theorem preimage_eq_of_trace {r : Fin b} (h : ∀ z s, B.block r (z, s) ∈ K ↔ z ∈ B.track K r)
    {S : Set (closedBall (0 : ℂ) 1)} (hS : B.track K r = S) :
    B.block r ⁻¹' K = S ×ˢ univ := by
  ext ⟨z, s⟩
  rw [mem_preimage, h, hS]
  simp

/-- A point of the rim in the track is a free mark or inside an arc. -/
theorem HasTraces.rim_trace (h : B.HasTraces K) {r : Fin b} {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ B.track K r) (hn : ‖(z : ℂ)‖ = 1) : B.IsFreeMark r z ∨ B.IsArcInner r z := by
  obtain ⟨n, γ, h1, -, h3, htr⟩ := h.exists_arcs r
  rw [htr, mem_iUnion] at hz
  obtain ⟨i, t, rfl⟩ := hz
  exact h3 i t (((h1 i).norm_eq_one_iff t).1 hn)

/-- A crossing is inside its arc. -/
theorem HasTraces.crossing_inner (h : B.HasTraces K) {j : Fin k × Bool} {t : I}
    (hjt : (j, t) ∈ B.crossings K) : t ≠ 0 ∧ t ≠ 1 := by
  rcases h.rim_trace (r := B.owner j) (z := B.arc j t) hjt (B.norm_arc j t) with hf | hi
  · exact absurd ⟨t, rfl⟩ (hf.2 j rfl)
  · obtain ⟨i, u, hi, h0, h1, hu⟩ := hi
    obtain ⟨rfl, rfl⟩ := B.arc_eq_arc hi hu
    exact ⟨h0, h1⟩

/-- Crossings come in pairs. -/
theorem HasTraces.crossing_otherArc (h : B.HasTraces K) {j : Fin k × Bool} {t : I} :
    (otherArc j, t) ∈ B.crossings K ↔ (j, t) ∈ B.crossings K := by
  show B.block _ (_, 0) ∈ K ↔ B.block _ (_, 0) ∈ K
  conv_rhs => rw [B.block_arc j t 0]
  exact (h.mem_iff _ _ _).symm

/-- There are finitely many crossings. -/
theorem HasTraces.finite_crossings (h : B.HasTraces K) : (B.crossings K).Finite := by
  refine (finite_iUnion fun j : Fin k × Bool => (?_ : ({j} ×ˢ {t | (j, t) ∈ B.crossings K}).Finite)).subset
    fun p hp => mem_iUnion.2 ⟨p.1, rfl, hp⟩
  refine (finite_singleton j).prod ?_
  obtain ⟨n, γ, h1, -, -, htr⟩ := h.exists_arcs (B.owner j)
  refine ((finite_iUnion fun i => (((finite_singleton (1 : I)).insert 0).image (γ i))).preimage
    (B.arc_injective j).injOn).subset fun t ht => ?_
  have ht' : B.arc j t ∈ B.track K (B.owner j) := ht
  rw [htr, mem_iUnion] at ht'
  obtain ⟨i, u, hu⟩ := ht'
  refine mem_iUnion.2 ⟨i, u, ?_, hu⟩
  simpa using ((h1 i).norm_eq_one_iff u).1 (hu ▸ B.norm_arc j t)

/-- **An arc from a marked point to a crossing**, when there is a crossing: otherwise the lines
over the arcs with crossings would hold whole components without a marked line. -/
theorem HasTraces.exists_marked_crossing [T2Space X] (h : B.HasTraces K)
    (hne : (B.crossings K).Nonempty) :
    ∃ (r : Fin b) (γ : C(I, closedBall (0 : ℂ) 1)), IsProperArc γ ∧ range γ ⊆ B.track K r ∧
      B.IsFreeMark r (γ 0) ∧ B.IsArcInner r (γ 1) := by
  classical
  by_contra hno
  simp only [not_exists, not_and] at hno
  choose n γ hγ hdis hend htr using h.exists_arcs
  let cross : ∀ r, Fin (n r) → Prop := fun r i =>
    B.IsArcInner r (γ r i 0) ∨ B.IsArcInner r (γ r i 1)
  -- an arc with one crossing has two
  have hboth : ∀ r i, cross r i → ∀ t, t = 0 ∨ t = 1 → B.IsArcInner r (γ r i t) := by
    intro r i hc t ht
    refine (hend r i t ht).resolve_left fun hf => ?_
    have hrange : range (γ r i) ⊆ B.track K r := htr r ▸ subset_iUnion (fun i => range (γ r i)) i
    rcases ht with rfl | rfl
    · exact hno r (γ r i) (hγ r i) hrange hf
        (hc.resolve_left hf.not_isArcInner)
    · let δ : C(I, closedBall (0 : ℂ) 1) := (γ r i).comp ⟨σ, unitInterval.continuous_symm⟩
      have hδ : IsProperArc δ := ⟨(hγ r i).isEmbedding.comp unitInterval.symmHomeomorph.isEmbedding,
        fun u => ((hγ r i).norm_eq_one_iff _).trans (by simp [or_comm])⟩
      exact hno r δ hδ (fun _ ⟨u, hu⟩ => hrange ⟨σ u, hu⟩) (by simpa [δ] using hf)
        (by simpa [δ] using hc.resolve_right hf.not_isArcInner)
  let lines : (∀ r, Fin (n r) → Prop) → Set X := fun q =>
    ⋃ r, ⋃ i ∈ {i | q r i}, B.block r '' (range (γ r i) ×ˢ univ)
  have hclosed : ∀ q, IsClosed (lines q) := fun q => isClosed_iUnion_of_finite fun r =>
    (toFinite _).isClosed_biUnion fun i _ =>
      (((isCompact_range (γ r i).continuous).prod isCompact_univ).image
        (B.block r).continuous).isClosed
  have hcov : K ⊆ lines cross ∪ lines fun r i => ¬ cross r i := by
    intro x hx
    obtain ⟨r, ⟨z, s⟩, rfl⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset (h.subset hx))
    have hz := (h.mem_iff r z s).1 hx
    rw [htr, mem_iUnion] at hz
    obtain ⟨i, hi⟩ := hz
    by_cases hc : cross r i
    · exact Or.inl (mem_iUnion.2 ⟨r, mem_iUnion₂.2 ⟨i, hc, (z, s), ⟨hi, trivial⟩, rfl⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨r, mem_iUnion₂.2 ⟨i, hc, (z, s), ⟨hi, trivial⟩, rfl⟩⟩)
  have hsep : ∀ r i, cross r i → ∀ s t r' i' (p : closedBall (0 : ℂ) 1 × I), p.1 ∈ range (γ r' i') →
      B.block r (γ r i t, s) = B.block r' p → cross r' i' := by
    rintro r i hc s t r' i' p ⟨t', ht'⟩ he
    rcases B.eq_of_block_eq _ _ _ _ he with ⟨rfl, rfl⟩ | ⟨j, u, hr, hz, hr', hz', -⟩
    · have : i = i' := by
        by_contra hne
        exact disjoint_left.1 (hdis r hne) (mem_range_self t) ⟨t', ht'⟩
      exact this ▸ hc
    · simp only at hz
      change _ = B.arc j u at hz
      change _ = B.arc (otherArc j) u at hz'
      have hu : (j, u) ∈ B.crossings K := by
        show B.block (B.owner j) (B.arc j u, 0) ∈ K
        rw [← hr, ← hz]
        show γ r i t ∈ B.track K r
        rw [htr]
        exact mem_iUnion.2 ⟨i, mem_range_self t⟩
      have hn : ‖(γ r' i' t' : ℂ)‖ = 1 := by rw [ht', hz', B.norm_arc]
      have hin : B.IsArcInner r' (γ r' i' t') :=
        ⟨otherArc j, u, hr'.symm, (h.crossing_inner hu).1, (h.crossing_inner hu).2,
          (ht'.trans hz').symm⟩
      rcases ((hγ r' i').norm_eq_one_iff t').1 hn with rfl | rfl
      exacts [Or.inl hin, Or.inr hin]
  -- a component with a crossing
  obtain ⟨⟨j, u⟩, hju⟩ := hne
  have hju' : B.arc j u ∈ B.track K (B.owner j) := hju
  rw [htr, mem_iUnion] at hju'
  obtain ⟨i, t, ht⟩ := hju'
  have hinner : B.IsArcInner (B.owner j) (γ (B.owner j) i t) :=
    ⟨j, u, rfl, (h.crossing_inner hju).1, (h.crossing_inner hju).2, ht.symm⟩
  have hci : cross (B.owner j) i := by
    rcases ((hγ _ i).norm_eq_one_iff t).1 (ht ▸ B.norm_arc j u) with rfl | rfl
    exacts [Or.inl hinner, Or.inr hinner]
  obtain ⟨x, hxc, hxm⟩ := h.meets _ hju
  have hx : x ∈ lines cross := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      _ _ (hclosed cross) (hclosed _) ((connectedComponentIn_subset _ _).trans hcov) ?_).resolve_right
        (fun hsub => ?_) hxc
    · refine eq_empty_iff_forall_notMem.2 fun y ⟨_, hy, hy'⟩ => ?_
      simp only [lines, mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] at hy hy'
      obtain ⟨r, i, hc, ⟨z, s⟩, ⟨⟨t, rfl⟩, -⟩, rfl⟩ := hy
      obtain ⟨r', i', hc', p, ⟨hp, -⟩, he⟩ := hy'
      exact hc' (hsep r i hc s t r' i' p hp he.symm)
    · have hmem := hsub (mem_connectedComponentIn hju)
      simp only [lines, mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] at hmem
      obtain ⟨r', i', hc', p, ⟨hp, -⟩, he⟩ := hmem
      exact hc' (hsep _ i hci 0 t r' i' p hp (by rw [ht]; exact he.symm))
  simp only [lines, mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] at hx
  obtain ⟨r, i, hc, ⟨z, s⟩, ⟨⟨t, rfl⟩, -⟩, rfl⟩ := hx
  obtain ⟨r', ⟨w, s'⟩, ⟨hw, -⟩, he⟩ := mem_iUnion.1 hxm
  obtain ⟨hwn, hwe⟩ := B.marked_subset r' hw
  rcases B.eq_of_block_eq _ _ _ _ he with ⟨rfl, hp⟩ | ⟨j, u, hr', hw', hr, hz, -⟩
  · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 hp
    obtain ⟨j, u, hj, h0, h1, hu⟩ := hboth _ i hc t (((hγ _ i).norm_eq_one_iff t).1 hwn)
    exact (hwe j hj u hu).elim h0 h1
  · simp only at hw' hz
    change _ = B.arc (otherArc j) u at hz
    obtain ⟨j', u', hj', h0, h1, hu'⟩ := hboth _ i hc t
      (((hγ _ i).norm_eq_one_iff t).1 (hz ▸ B.norm_arc _ u))
    obtain ⟨rfl, rfl⟩ := B.arc_eq_arc (hj'.trans hr) (hu'.trans hz)
    exact (hwe j hr'.symm _ hw'.symm).elim h0 h1

end Blocks

end SkeinStructure.Guts

end
