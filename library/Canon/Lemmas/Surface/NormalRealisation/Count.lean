/-
The points of an arc system on an edge of an ideal triangulation.
-/
import Canon.Lemmas.Surface.NormalRealisation.Defs

/-!
# The points of an arc system on an edge

The arcs of an arc system (`Surface.IdealTriangulation.IsArcSystem`) which rounds a chord
pattern (`Surface.IdealTriangulation.IsChordPattern`) meet the edges of the triangulation at
their ends only, and an end is the point of its side at its parameter.  So the points of the
arcs on an edge are counted by the ends of the chords on one side of that edge.

## Main results

* `Surface.IdealTriangulation.IsArcSystem.isSidePoint_arcEnd`: an end of an arc is the point of
  its side at its parameter.
* `Surface.IdealTriangulation.IsArcSystem.iUnion_image_inter_edgeSet`: the points of the arcs on
  the edge of a side of a face are the ends of the arcs on that side.
* `Surface.IdealTriangulation.IsArcSystem.ncard_iUnion_image_inter_edgeSet`: their number is the
  number of the ends of the chords on that side.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {P : Type*} {lam : IdealTriangulation S F E}
  {α : P → ℝ → S} {face : P → F} {y : P → ℝ → Fin 3 → ℝ} {a b : P → Fin 3} {σ τ : P → ℝ}
  {mate : P × Bool → P × Bool} {ρ : ℝ}

/-- An end of an arc of an arc system whose lifts join the ends of the chords `(a, σ)`, `(b, τ)`
is the point of the side of that end at the parameter of that end. -/
theorem IsArcSystem.isSidePoint_arcEnd (hα : lam.IsArcSystem α face y a b mate ρ)
    (h0 : ∀ p, y p 0 = sideAt (a p) (σ p)) (h1 : ∀ p, y p 1 = sideAt (b p) (τ p))
    (q : P × Bool) :
    lam.IsSidePoint (chordSide face a b q).1 (chordSide face a b q).2 (chordParam σ τ q)
      (arcEnd α q 0) := by
  obtain ⟨p, β⟩ := q
  cases β
  · obtain ⟨h, hl⟩ := hα.lift p 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨⟨y p 0, h⟩, ?_, ?_, ?_⟩
    · simp [chordSide, h0]
    · simp [chordSide, chordParam, h0]
    · simpa [chordSide, arcEnd] using hl
  · obtain ⟨h, hl⟩ := hα.lift p 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨⟨y p 1, h⟩, ?_, ?_, ?_⟩
    · simp [chordSide, h1]
    · simp [chordSide, chordParam, h1]
    · simpa [chordSide, arcEnd] using hl

/-- An end of an arc lies on the edge of its side. -/
theorem IsArcSystem.arcEnd_mem_edgeSet (hα : lam.IsArcSystem α face y a b mate ρ)
    (h0 : ∀ p, y p 0 = sideAt (a p) (σ p)) (h1 : ∀ p, y p 1 = sideAt (b p) (τ p))
    (q : P × Bool) :
    arcEnd α q 0 ∈ lam.edgeSet (lam.side (chordSide face a b q).1 (chordSide face a b q).2) :=
  mem_edgeSet_iff_isSidePoint.2 ⟨_, _, _, rfl, hα.isSidePoint_arcEnd h0 h1 q⟩

/-- A point of an arc of an arc system, at a parameter in `[0, 1]`, which lies on an edge is an
end of the arc. -/
theorem IsArcSystem.eq_zero_or_eq_one_of_mem_edgeSet (hα : lam.IsArcSystem α face y a b mate ρ)
    {p : P} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {e : E} (h : α p u ∈ lam.edgeSet e) :
    u = 0 ∨ u = 1 := by
  by_contra hne
  rw [not_or] at hne
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm hne.1), lt_of_le_of_ne hu.2 hne.2⟩
  obtain ⟨hy, hl⟩ := hα.lift p u hu
  exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨y p u, hy⟩) (hα.pos p u hu') e (hl ▸ h)

/-- The points on the edge of the side `k` of the face `f` of the arcs of an arc system which
rounds a chord pattern are the ends of the arcs on that side: an end on the other side of the
edge is also the mated end, which lies on the side `k` of `f`. -/
theorem IsArcSystem.iUnion_image_inter_edgeSet (hp : lam.IsChordPattern face a b σ τ mate)
    (hα : lam.IsArcSystem α face y a b mate ρ) (h0 : ∀ p, y p 0 = sideAt (a p) (σ p))
    (h1 : ∀ p, y p 1 = sideAt (b p) (τ p)) (f : F) (k : Fin 3) :
    (⋃ p, α p '' Icc (0 : ℝ) 1) ∩ lam.edgeSet (lam.side f k) =
      (fun q => arcEnd α q 0) '' {q | chordSide face a b q = (f, k)} := by
  ext s
  constructor
  · rintro ⟨hs, hse⟩
    obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hs
    -- the point is an end `q` of the arc `p`
    obtain ⟨q, hq⟩ : ∃ q : P × Bool, arcEnd α q 0 = α p u := by
      rcases hα.eq_zero_or_eq_one_of_mem_edgeSet hu hse with rfl | rfl
      · exact ⟨(p, false), by simp [arcEnd]⟩
      · exact ⟨(p, true), by simp [arcEnd]⟩
    have hmem := hα.arcEnd_mem_edgeSet h0 h1 q
    rw [hq] at hmem
    have hside : lam.side (chordSide face a b q).1 (chordSide face a b q).2 = lam.side f k := by
      by_contra hne
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) hmem hse
    by_cases hfk : chordSide face a b q = (f, k)
    · exact ⟨q, hfk, hq⟩
    · refine ⟨mate q, ?_, ?_⟩
      · have h3 := lam.side_le_two (chordSide face a b (mate q)) (chordSide face a b q) (f, k)
          (hp.side_mate q) hside
        rcases h3 with h3 | h3 | h3
        · exact absurd h3 (hp.chordSide_mate_ne q)
        · exact absurd h3 hfk
        · exact h3
      · have := hα.join q 0 (by simpa using hα.rho_pos)
        simp only [neg_zero] at this
        show arcEnd α (mate q) 0 = α p u
        rw [this, hq]
  · rintro ⟨q, hq, rfl⟩
    have hq' : chordSide face a b q = (f, k) := hq
    refine ⟨mem_iUnion.2 ⟨q.1, ?_⟩, ?_⟩
    · obtain ⟨p, β⟩ := q
      cases β
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [arcEnd]⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [arcEnd]⟩
    · have := hα.arcEnd_mem_edgeSet h0 h1 q
      rwa [hq'] at this

/-- Two ends of arcs on the same side of a face which are the same point of the surface are the
same end. -/
theorem IsArcSystem.injOn_arcEnd (hp : lam.IsChordPattern face a b σ τ mate)
    (hα : lam.IsArcSystem α face y a b mate ρ) (h0 : ∀ p, y p 0 = sideAt (a p) (σ p))
    (h1 : ∀ p, y p 1 = sideAt (b p) (τ p)) (c : F × Fin 3) :
    InjOn (fun q => arcEnd α q 0) {q | chordSide face a b q = c} := by
  intro q hq q' hq' h
  have hq1 : chordSide face a b q = c := hq
  have hq2 : chordSide face a b q' = c := hq'
  have hs := hα.isSidePoint_arcEnd h0 h1 q
  have hs' := hα.isSidePoint_arcEnd h0 h1 q'
  rw [hq1] at hs
  rw [hq2] at hs'
  have h' : arcEnd α q 0 = arcEnd α q' 0 := h
  rw [← h'] at hs'
  exact hp.eq_of_chordParam_eq q q' (hq1.trans hq2.symm) (hs.param_eq hs')

/-- **The number of points of an arc system on an edge.**  The arcs of an arc system which rounds
a chord pattern meet the edge of the side `k` of the face `f` in as many points as the chords
have ends on that side. -/
theorem IsArcSystem.ncard_iUnion_image_inter_edgeSet
    (hp : lam.IsChordPattern face a b σ τ mate) (hα : lam.IsArcSystem α face y a b mate ρ)
    (h0 : ∀ p, y p 0 = sideAt (a p) (σ p)) (h1 : ∀ p, y p 1 = sideAt (b p) (τ p)) (f : F)
    (k : Fin 3) :
    ((⋃ p, α p '' Icc (0 : ℝ) 1) ∩ lam.edgeSet (lam.side f k)).ncard =
      Nat.card {q : P × Bool // chordSide face a b q = (f, k)} := by
  rw [hα.iUnion_image_inter_edgeSet hp h0 h1 f k,
    (hα.injOn_arcEnd hp h0 h1 (f, k)).ncard_image, ← Nat.card_coe_set_eq]
  rfl

end IdealTriangulation

end Surface
