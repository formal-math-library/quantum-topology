/-
The arcs of a normal curve around an ideal vertex of a smooth ideal triangulation.
-/
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# The normal curve around an ideal vertex

Let `v` be an ideal vertex of an ideal triangulation without boundary edges.  In every corner
`(f, i)` of the class `v` take the chord of the triangle from the point of the side `i` at the
parameter `1 / 8` to the point of the side `i + 2` at the parameter `7 / 8`: the points of the
triangle with the coordinate `7 / 8` at the vertex `i`.  These chords form a chord pattern: the
first end of the chord of a corner is glued to the second end of the chord of the next corner
around the vertex.  Rounded at the edges, they give a normal curve which meets every edge once
for each of its ends at `v`, and whose arcs stay in the corners `3 / 4 < x i` of the triangles.

## Main definitions

* `Surface.IdealTriangulation.VertexCorner lam v`: the corners of the class `v`.

## Main statements

* `Surface.IdealTriangulation.exists_isChordPattern_vertexCorner`: the chords around an ideal
  vertex form a chord pattern.
* `Surface.IdealTriangulation.exists_vertexNumbers`: the number of the ends of an edge at an
  ideal vertex is a function of the edge.
* `Surface.IdealTriangulation.exists_isNormalCurve_vertexArcs`: the normal curve around an ideal
  vertex, with its arcs in the triangles.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The corners of the faces of an ideal triangulation at the ideal vertex `v`: the index type of
the chords around `v`. -/
abbrev VertexCorner (lam : IdealTriangulation S F E) (v : lam.Vertex) : Type _ :=
  {q : F × Fin 3 // lam.vertex q.1 q.2 = v}

namespace VertexCorner

variable {lam : IdealTriangulation S F E} {v : lam.Vertex}

/-- The face of a corner. -/
def face (p : lam.VertexCorner v) : F :=
  p.1.1

/-- The chord around the corner at the vertex `i` starts on the side `i`. -/
def startSide (p : lam.VertexCorner v) : Fin 3 :=
  p.1.2

/-- The chord around the corner at the vertex `i` ends on the side `i + 2`. -/
def endSide (p : lam.VertexCorner v) : Fin 3 :=
  p.1.2 + 2

/-- The chord around a corner starts at the parameter `1 / 8` of its first side. -/
noncomputable def startParam (_ : lam.VertexCorner v) : ℝ :=
  1 / 8

/-- The chord around a corner ends at the parameter `1 - 1 / 8` of its second side. -/
noncomputable def endParam (_ : lam.VertexCorner v) : ℝ :=
  1 - 1 / 8

/-- An end of a chord around `v` is determined by its side and by whether it is a first or a
second end. -/
theorem eq_of_chordSide_eq {q q' : lam.VertexCorner v × Bool}
    (hs : chordSide face startSide endSide q = chordSide face startSide endSide q')
    (hβ : q.2 = q'.2) : q = q' := by
  obtain ⟨⟨⟨f, i⟩, hp⟩, β⟩ := q
  obtain ⟨⟨⟨f', i'⟩, hp'⟩, β'⟩ := q'
  obtain rfl : β = β' := hβ
  have hf : f = f' := congrArg Prod.fst hs
  subst hf
  have hi : i = i' := by
    have h2 := congrArg Prod.snd hs
    cases β
    · exact h2
    · exact add_right_cancel (show i + 2 = i' + 2 from h2)
  subst hi
  rfl

/-- The points of the chord around the corner at the vertex `i` have the coordinate `7 / 8` at
that vertex. -/
theorem apply_eq_of_mem_segment {i : Fin 3} {z : Fin 3 → ℝ}
    (hz : z ∈ segment ℝ (sideAt i (1 / 8)) (sideAt (i + 2) (1 - 1 / 8))) : z i = 7 / 8 := by
  obtain ⟨c, d, -, -, hcd, rfl⟩ := hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sideAt_self, sideAt_add_two_apply_self]
  linear_combination (7 / 8 : ℝ) * hcd

/-- The points of the chord around the corner at the vertex `i` have coordinates at most `1 / 8`
at the two other vertices. -/
theorem apply_le_of_mem_segment {i j : Fin 3} (hij : j ≠ i) {z : Fin 3 → ℝ}
    (hz : z ∈ segment ℝ (sideAt i (1 / 8)) (sideAt (i + 2) (1 - 1 / 8))) : z j ≤ 1 / 8 := by
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hz
  have hj : j = i + 1 ∨ j = i + 2 := by
    revert i j
    decide
  rcases hj with rfl | rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sideAt_add_one,
      sideAt_add_two_apply_add_one]
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sideAt_add_two,
      sideAt_add_two_apply_add_two]
    nlinarith

end VertexCorner

open VertexCorner

variable {lam : IdealTriangulation S F E}

/-- **The chord pattern around an ideal vertex.**  On an ideal triangulation without boundary
edges the chords around the corners of an ideal vertex `v`, with their ends at the parameters
`1 / 8` and `1 - 1 / 8` of the sides, form a chord pattern: a first end on a side is mated with
the second end on the other side of the edge. -/
theorem exists_isChordPattern_vertexCorner (hb : ∀ e, ¬ lam.IsBoundaryEdge e) (v : lam.Vertex) :
    ∃ mate : lam.VertexCorner v × Bool → lam.VertexCorner v × Bool,
      lam.IsChordPattern face startSide endSide startParam endParam mate := by
  -- the mate of an end: the end of the other kind on the other side of the edge
  have hex : ∀ q : lam.VertexCorner v × Bool, ∃ q' : lam.VertexCorner v × Bool,
      chordSide face startSide endSide q' ≠ chordSide face startSide endSide q ∧
      lam.side (chordSide face startSide endSide q').1 (chordSide face startSide endSide q').2 =
        lam.side (chordSide face startSide endSide q).1 (chordSide face startSide endSide q).2 ∧
      q'.2 = !q.2 := by
    rintro ⟨⟨⟨f, i⟩, hp⟩, β⟩
    cases β
    · obtain ⟨c, hne, hside⟩ := lam.exists_ne_and_side_eq_of_not_isBoundaryEdge (f := f) (k := i)
        (hb _)
      have e : c.2 + 1 + 2 = c.2 := by
        generalize c.2 = l
        fin_cases l <;> rfl
      have hv : lam.vertex c.1 (c.2 + 1) = v := by
        rw [← hp]
        refine (Quot.sound ⟨?_, ?_⟩).symm
        · change (f, i) ≠ (c.1, c.2 + 1 + 2)
          rw [e]
          exact fun h => hne h.symm
        · change lam.side f i = lam.side c.1 (c.2 + 1 + 2)
          rw [e]
          exact hside.symm
      refine ⟨(⟨(c.1, c.2 + 1), hv⟩, true), ?_, ?_, rfl⟩
      · change (c.1, c.2 + 1 + 2) ≠ (f, i)
        rw [e]
        exact hne
      · change lam.side c.1 (c.2 + 1 + 2) = lam.side f i
        rw [e]
        exact hside
    · obtain ⟨c, hne, hside⟩ := lam.exists_ne_and_side_eq_of_not_isBoundaryEdge (f := f)
        (k := i + 2) (hb _)
      have hv : lam.vertex c.1 c.2 = v := by
        rw [← hp]
        exact Quot.sound ⟨hne, hside⟩
      exact ⟨(⟨c, hv⟩, false), hne, hside, rfl⟩
  choose mate hne hside hkind using hex
  have hmm : ∀ q, mate (mate q) = q := by
    intro q
    refine eq_of_chordSide_eq ?_ ?_
    · rcases lam.side_le_two _ _ _ (hside (mate q)) (hside q) with h | h | h
      · exact absurd h (hne (mate q))
      · exact absurd h (hne q)
      · exact h
    · rw [hkind, hkind, Bool.not_not]
  have hparam : ∀ q : lam.VertexCorner v × Bool,
      chordParam startParam endParam q = if q.2 then 1 - 1 / 8 else 1 / 8 := fun q => rfl
  refine ⟨mate, ?_, ?_, ?_, hmm, hne, hside, ?_, ?_⟩
  · rintro ⟨⟨f, i⟩, hp⟩
    change i ≠ i + 2
    fin_cases i <;> decide
  · intro q
    rw [hparam]
    split_ifs <;> constructor <;> norm_num
  · rintro ⟨⟨f, i⟩, hp⟩ ⟨⟨f', i'⟩, hp'⟩ hpp' hf
    have hf' : f = f' := hf
    subst hf'
    have hii' : i' ≠ i := fun h => hpp' (Subtype.ext (Prod.ext rfl h.symm))
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : z i' ≤ 1 / 8 := apply_le_of_mem_segment hii' hz
    have h2 : z i' = 7 / 8 := apply_eq_of_mem_segment hz'
    linarith
  · intro q
    rw [hparam, hparam, hkind]
    cases q.2 <;> norm_num
  · intro q q' hs hpar
    refine eq_of_chordSide_eq hs ?_
    rw [hparam, hparam] at hpar
    cases h : q.2 <;> cases h' : q'.2 <;> simp only [h, h'] at hpar ⊢ <;> norm_num at hpar

/-- The number of ends of the chords around `v` on the side `k` of the face `f`: one for each
end of that side at `v`. -/
theorem VertexCorner.card_chordSide_eq [DecidableEq lam.Vertex] (v : lam.Vertex) (f : F)
    (k : Fin 3) :
    Nat.card {q : lam.VertexCorner v × Bool // chordSide face startSide endSide q = (f, k)} =
      (if lam.vertex f k = v then 1 else 0) + (if lam.vertex f (k + 1) = v then 1 else 0) := by
  -- the first ends and the second ends on the side
  have hsplit : {q : lam.VertexCorner v × Bool | chordSide face startSide endSide q = (f, k)} =
      {q | q.1.1 = (f, k) ∧ q.2 = false} ∪ {q | q.1.1 = (f, k + 1) ∧ q.2 = true} := by
    ext ⟨⟨⟨g, i⟩, hp⟩, β⟩
    cases β
    · simp [chordSide, face, startSide]
    · have hi : ∀ i k : Fin 3, i + 2 = k ↔ i = k + 1 := by decide
      simp [chordSide, face, endSide, hi]
  have hdisj : Disjoint {q : lam.VertexCorner v × Bool | q.1.1 = (f, k) ∧ q.2 = false}
      {q | q.1.1 = (f, k + 1) ∧ q.2 = true} := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have hcount : ∀ (i : Fin 3) (β : Bool),
      {q : lam.VertexCorner v × Bool | q.1.1 = (f, i) ∧ q.2 = β}.ncard =
        if lam.vertex f i = v then 1 else 0 := by
    intro i β
    split_ifs with hv
    · have : {q : lam.VertexCorner v × Bool | q.1.1 = (f, i) ∧ q.2 = β} = {(⟨(f, i), hv⟩, β)} := by
        ext ⟨⟨c, hp⟩, β'⟩
        simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, Subtype.mk.injEq]
      rw [this, ncard_singleton]
    · have : {q : lam.VertexCorner v × Bool | q.1.1 = (f, i) ∧ q.2 = β} = ∅ := by
        ext ⟨⟨c, hp⟩, β'⟩
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact absurd hp hv
      rw [this, ncard_empty]
  have hfin : ∀ s : Set (lam.VertexCorner v × Bool), s.Finite := fun s => by
    have := lam.finite_faces
    exact Set.toFinite s
  change Nat.card ↥{q : lam.VertexCorner v × Bool | chordSide face startSide endSide q = (f, k)} = _
  rw [Nat.card_coe_set_eq, hsplit, ncard_union_eq hdisj (hfin _) (hfin _), hcount, hcount]

open Classical in
/-- **The edge numbers of the loop around an ideal vertex.**  For every ideal vertex `v` of an
ideal triangulation there is a function of the edges whose value on the edge of the side `j` of
the face `f` is the number of the ends of that side at `v`: the two sides of an edge have their
ends at the same ideal vertices. -/
theorem exists_vertexNumbers (lam : IdealTriangulation S F E) (v : lam.Vertex) :
    ∃ k : E → ℤ, ∀ f j, k (lam.side f j) =
      (if lam.vertex f j = v then 1 else 0) + (if lam.vertex f (j + 1) = v then 1 else 0) := by
  choose sf sk hsf using lam.side_surjective
  refine ⟨fun e => (if lam.vertex (sf e) (sk e) = v then 1 else 0) +
    (if lam.vertex (sf e) (sk e + 1) = v then 1 else 0), fun f j => ?_⟩
  have hside := hsf (lam.side f j)
  beta_reduce
  generalize sf (lam.side f j) = g at hside ⊢
  generalize sk (lam.side f j) = l at hside ⊢
  by_cases hne : (g, l) = (f, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    rfl
  · -- the two sides of the edge are glued with their directions opposed
    have e1 : ∀ i : Fin 3, i + 1 + 2 = i := by decide
    have h1 : lam.vertex g l = lam.vertex f (j + 1) := by
      refine Quot.sound ⟨?_, ?_⟩
      · change (g, l) ≠ (f, j + 1 + 2)
        rw [e1]
        exact hne
      · change lam.side g l = lam.side f (j + 1 + 2)
        rw [e1]
        exact hside
    have h2 : lam.vertex f j = lam.vertex g (l + 1) := by
      refine Quot.sound ⟨?_, ?_⟩
      · change (f, j) ≠ (g, l + 1 + 2)
        rw [e1]
        exact fun h => hne h.symm
      · change lam.side f j = lam.side g (l + 1 + 2)
        rw [e1]
        exact hside.symm
    rw [h1, h2, add_comm]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

open Classical in
/-- **The normal curve around an ideal vertex, with its arcs.**  Let `v` be an ideal vertex of
a smooth ideal triangulation of a surface without boundary.  Some subset `C` of the surface in
normal position meets every edge once for each of its ends at `v`, and is the union of the
images of arcs `y q` of the triangles, one for every corner `q` of the class `v`: the arc `y q`
runs in the triangle from the point of the side `q.2` at the parameter `1 / 8` to the point of
the side `q.2 + 2` at the parameter `1 - 1 / 8`, in the open triangle in between, and stays in
the corner `3 / 4 < x q.2`. -/
theorem exists_isNormalCurve_vertexArcs [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) (v : lam.Vertex)
    {k : E → ℤ} (hk : ∀ f j, k (lam.side f j) =
      (if lam.vertex f j = v then 1 else 0) + (if lam.vertex f (j + 1) = v then 1 else 0)) :
    ∃ (C : Set S) (y : F × Fin 3 → ℝ → Fin 3 → ℝ), lam.IsNormalCurve C k ∧
      (∀ z, z ∈ C ↔ ∃ q : F × Fin 3, lam.vertex q.1 q.2 = v ∧ ∃ x : idealTriangle,
        (x : Fin 3 → ℝ) ∈ y q '' Icc 0 1 ∧ lam.faceMap q.1 x = z) ∧
      ∀ q : F × Fin 3, lam.vertex q.1 q.2 = v →
        ContinuousOn (y q) (Icc 0 1) ∧ InjOn (y q) (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, y q s ∈ idealTriangle) ∧
        y q 0 = sideAt q.2 (1 / 8) ∧ y q 1 = sideAt (q.2 + 2) (1 - 1 / 8) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∀ j, 0 < y q s j) ∧ ∀ s ∈ Icc (0 : ℝ) 1, 3 / 4 < y q s q.2 := by
  -- chords, arcs, closed curves
  obtain ⟨mate, hp⟩ := lam.exists_isChordPattern_vertexCorner
    (fun e => not_isBoundaryEdge_of_boundaryless e) v
  have := lam.finite_faces
  obtain ⟨W, Y, ε, r, hR⟩ := hp.exists_isRounding h
  have hα := hR.isArcSystem h hp
  obtain ⟨n, γ, hγ, hC⟩ := hα.exists_isNormalSystem
  have h0 : ∀ p : lam.VertexCorner v, roundedLift face startSide endSide startParam endParam Y ε
      p 0 = sideAt p.1.2 (1 / 8) := hR.roundedLift_zero
  have h1 : ∀ p : lam.VertexCorner v, roundedLift face startSide endSide startParam endParam Y ε
      p 1 = sideAt (p.1.2 + 2) (1 - 1 / 8) := hR.roundedLift_one
  set y : F × Fin 3 → ℝ → Fin 3 → ℝ := fun q =>
    if hq : lam.vertex q.1 q.2 = v then
      roundedLift face startSide endSide startParam endParam Y ε ⟨q, hq⟩ else 0 with hy
  have hyp : ∀ p : lam.VertexCorner v,
      y p.1 = roundedLift face startSide endSide startParam endParam Y ε p := fun p => by
    rw [hy]
    exact dif_pos p.2
  refine ⟨⋃ i, range (γ i), y, ⟨n, γ, hγ, rfl, fun e => ?_⟩, fun z => ?_, fun q hq => ?_⟩
  · -- the points on an edge are the ends of the chords on one of its sides
    obtain ⟨f, j, rfl⟩ := lam.side_surjective e
    rw [hC, hα.ncard_iUnion_image_inter_edgeSet hp h0 h1 f j, VertexCorner.card_chordSide_eq, hk]
    push_cast
    rfl
  · rw [hC]
    constructor
    · intro hz
      obtain ⟨p, s, hs, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨hmem, hlift⟩ := hα.lift p s hs
      exact ⟨p.1, p.2, ⟨_, hmem⟩, ⟨s, hs, by rw [hyp]⟩, hlift⟩
    · rintro ⟨q, hq, x, ⟨s, hs, hx⟩, rfl⟩
      obtain ⟨hmem, hlift⟩ := hα.lift ⟨q, hq⟩ s hs
      refine mem_iUnion.2 ⟨⟨q, hq⟩, s, hs, ?_⟩
      rw [← hlift]
      congr 1
      exact Subtype.ext (by rw [← hx, hyp ⟨q, hq⟩])
  · set p : lam.VertexCorner v := ⟨q, hq⟩ with hpdef
    have hyq : y q = roundedLift face startSide endSide startParam endParam Y ε p := hyp p
    rw [hyq]
    refine ⟨hα.continuousOn p, ?_, fun s hs => (hα.lift p s hs).1, h0 p, h1 p, hα.pos p, ?_⟩
    · -- the lift of an arc is injective: its two ends lie on different sides
      have hne : roundedLift face startSide endSide startParam endParam Y ε p 0 ≠
          roundedLift face startSide endSide startParam endParam Y ε p 1 := by
        intro heq
        have h2 := congrFun heq (p.1.2 + 2)
        rw [h0, h1, sideAt_add_two, sideAt_self] at h2
        norm_num at h2
      intro s hs s' hs' heq
      have hαeq : roundedArc lam face startSide endSide startParam endParam W Y ε p s =
          roundedArc lam face startSide endSide startParam endParam W Y ε p s' := by
        obtain ⟨hm, hl⟩ := hα.lift p s hs
        obtain ⟨hm', hl'⟩ := hα.lift p s' hs'
        rw [← hl, ← hl']
        congr 1
        exact Subtype.ext heq
      rcases hα.inj p p s hs s' hs' hαeq with ⟨-, hss⟩ | ⟨β, β', -, rfl, rfl⟩
      · exact hss
      · cases β <;> cases β'
        · rfl
        · exact absurd (by simpa using heq) hne
        · exact absurd (by simpa using heq.symm) hne
        · rfl
    · -- an arc stays near its chord, which lies at the height `7 / 8` of the corner
      intro s hs
      have hthick := hR.roundedLift_mem_thickening p hs
      obtain ⟨w, hw, hdist⟩ := Metric.mem_thickening_iff.1 hthick
      have hwi : w p.1.2 = 7 / 8 := VertexCorner.apply_eq_of_mem_segment hw
      have hr : r ≤ 1 / 16 := by
        have h3 := hR.radius_le (p, false)
        have h4 : chordPt face startSide endSide startParam endParam ((p, false) :
            lam.VertexCorner v × Bool)
            ((chordSide face startSide endSide ((p, !false) : lam.VertexCorner v × Bool)).2 + 2)
            = 1 / 8 := by
          change sideAt p.1.2 (1 / 8) (p.1.2 + 2 + 2) = 1 / 8
          have e : p.1.2 + 2 + 2 = p.1.2 + 1 := by
            generalize p.1.2 = l
            fin_cases l <;> rfl
          rw [e, sideAt_add_one]
        rw [h4] at h3
        linarith
      have h5 := dist_le_pi_dist
        (roundedLift face startSide endSide startParam endParam Y ε p s) w p.1.2
      rw [Real.dist_eq] at h5
      have h6 := (abs_lt.1 (lt_of_le_of_lt h5 hdist)).1
      rw [hwi] at h6
      change 3 / 4 < roundedLift face startSide endSide startParam endParam Y ε p s p.1.2
      linarith

end IdealTriangulation

end Surface
