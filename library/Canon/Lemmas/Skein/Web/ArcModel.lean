/-
Plane graphs all of whose edges are graphs of functions of the abscissa.
-/
import Canon.Lemmas.Skein.Web.KinkModel

/-!
# Plane graphs made of graphs of functions

An `ArcModel` lists finitely many points of the plane and edges between them, each edge the graph
of a smooth function over the interval between the abscissae of its two points. Its side
conditions are about real functions, and it gives a graph in `ℂ` with one label.

The file also gives what local moves between two such graphs need on the level of graphs: their
outward tangents, when two of them coincide off a disc, and a criterion for a point of the rim to
be a limit of points of a connected piece inside.

## Main definitions

* `ManifoldGraph.ArcModel`: the data.
* `ManifoldGraph.ArcModel.toGraph`: the labelled graph that they describe.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace ManifoldGraph

open KinkModel (graphPt outTangent)

/-- Points of the plane joined by edges that are graphs of functions of the abscissa, each edge
running to the right. -/
structure ArcModel (nV nE : ℕ) where
  /-- The points. -/
  vtx : Fin nV → ℂ
  /-- The point where an edge begins and the one where it ends. -/
  endIdx : Fin nE × Bool → Fin nV
  /-- The ordinate along an edge. -/
  height : Fin nE → ℝ → ℝ
  /-- The listed points are distinct. -/
  vtx_injective : Function.Injective vtx
  /-- The ordinates depend smoothly on the abscissa. -/
  contDiff_height : ∀ i, ContDiff ℝ ∞ (height i)
  /-- An edge runs to the right. -/
  re_lt : ∀ i, (vtx (endIdx (i, false))).re < (vtx (endIdx (i, true))).re
  /-- An edge begins and ends at its points. -/
  height_end : ∀ p, height p.1 (vtx (endIdx p)).re = (vtx (endIdx p)).im
  /-- Inside its interval an edge misses the points. -/
  off_vtx : ∀ i k, (vtx (endIdx (i, false))).re < (vtx k).re →
    (vtx k).re < (vtx (endIdx (i, true))).re → height i (vtx k).re ≠ (vtx k).im
  /-- Inside their intervals two edges do not meet. -/
  disjoint : ∀ i j x, x ∈ Ioo (vtx (endIdx (i, false))).re (vtx (endIdx (i, true))).re →
    x ∈ Ioo (vtx (endIdx (j, false))).re (vtx (endIdx (j, true))).re →
      height i x = height j x → i = j
  /-- No point has exactly two ends. -/
  card_ne_two : ∀ k, (Finset.univ.filter fun p => endIdx p = k).card ≠ 2

namespace ArcModel

variable {nV nE : ℕ} (A : ArcModel nV nE)

/-- The abscissa at which an edge begins. -/
noncomputable def lo (i : Fin nE) : ℝ := (A.vtx (A.endIdx (i, false))).re

/-- The abscissa at which an edge ends. -/
noncomputable def hi (i : Fin nE) : ℝ := (A.vtx (A.endIdx (i, true))).re

/-- The width of an edge is positive. -/
theorem sub_pos (i : Fin nE) : 0 < A.hi i - A.lo i := _root_.sub_pos.2 (A.re_lt i)

/-- The edge as a curve on `[0, 1]`. -/
noncomputable def curve (i : Fin nE) (t : ℝ) : ℂ :=
  graphPt (A.height i) (A.lo i + (A.hi i - A.lo i) * t)

/-- The parameter of an abscissa on an edge. -/
noncomputable def param (i : Fin nE) (x : ℝ) : ℝ := (x - A.lo i) / (A.hi i - A.lo i)

/-- The curve at the parameter of `x` is the point over `x`. -/
theorem curve_param (i : Fin nE) (x : ℝ) : A.curve i (A.param i x) = graphPt (A.height i) x := by
  rw [curve, param, mul_div_cancel₀ _ (A.sub_pos i).ne', add_sub_cancel]

/-- Abscissae in the interval of an edge have parameters in `[0, 1]`. -/
theorem param_mem {i : Fin nE} {x : ℝ} (h : x ∈ Icc (A.lo i) (A.hi i)) :
    A.param i x ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [h.1]) (A.sub_pos i).le,
    (div_le_one (A.sub_pos i)).2 (by linarith [h.2])⟩

/-- Parameters in `[0, 1]` have abscissae in the interval of the edge. -/
theorem abscissa_mem {i : Fin nE} {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    A.lo i + (A.hi i - A.lo i) * t ∈ Icc (A.lo i) (A.hi i) :=
  ⟨by nlinarith [A.sub_pos i, h.1], by nlinarith [A.sub_pos i, h.2]⟩

/-- An end of an edge is at its point. -/
theorem curve_end (p : Fin nE × Bool) :
    A.curve p.1 (if p.2 then 1 else 0) = A.vtx (A.endIdx p) := by
  obtain ⟨i, b⟩ := p
  have he := A.height_end (i, b)
  cases b <;> simp [curve, lo, hi, graphPt, he]

/-- An end lies at a listed point exactly when that is its point. -/
theorem curve_end_eq_iff (p : Fin nE × Bool) (k : Fin nV) :
    A.curve p.1 (if p.2 then 1 else 0) = A.vtx k ↔ A.endIdx p = k := by
  rw [A.curve_end, A.vtx_injective.eq_iff]

/-- An edge has everywhere a velocity, with positive horizontal part. -/
theorem hasDerivAt_curve (i : Fin nE) (t : ℝ) :
    HasDerivAt (A.curve i) ((A.hi i - A.lo i) •
      (⟨1, deriv (A.height i) (A.lo i + (A.hi i - A.lo i) * t)⟩ : ℂ)) t :=
  KinkModel.hasDerivAt_graphEdge
    ((A.contDiff_height i).differentiable (by simp) _).hasDerivAt

/-- The labelled graph of the model. -/
noncomputable def toGraph : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Unit id where
  V := range A.vtx
  finite_V := finite_range _
  nE := nE
  nC := 0
  edge := A.curve
  loop j := j.elim0
  contMDiffOn_edge i := contMDiffOn_iff_contDiffOn.2
    (KinkModel.contDiff_graphEdge (A.contDiff_height i) _ _).contDiffOn
  mfderivWithin_edge_ne_zero i t ht :=
    KinkModel.mfderivWithin_ne_zero (A.hasDerivAt_curve i t)
      (fun h => (A.sub_pos i).ne' (by simpa using congrArg Complex.re h)) ht
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := ⟨_, (A.curve_end (i, b)).symm⟩
  cell_notMem c s hs := by
    rcases c with i | j
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      rintro ⟨k, hk⟩
      change A.vtx k = A.curve i s at hk
      have hre : (A.vtx k).re = A.lo i + (A.hi i - A.lo i) * s := by rw [hk]; rfl
      refine A.off_vtx i k ?_ ?_ ?_
      · show A.lo i < _
        rw [hre]; nlinarith [A.sub_pos i, hs.1]
      · show _ < A.hi i
        rw [hre]; nlinarith [A.sub_pos i, hs.2]
      · rw [hre]; rw [hk]; rfl
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · have hre : A.lo i + (A.hi i - A.lo i) * s = A.lo i' + (A.hi i' - A.lo i') * s' :=
          congrArg Complex.re h
        have him : A.height i (A.lo i + (A.hi i - A.lo i) * s) =
            A.height i' (A.lo i' + (A.hi i' - A.lo i') * s') := congrArg Complex.im h
        have h₁ : A.lo i + (A.hi i - A.lo i) * s ∈ Ioo (A.lo i) (A.hi i) :=
          ⟨by nlinarith [A.sub_pos i, hs.1], by nlinarith [A.sub_pos i, hs.2]⟩
        have h₂ : A.lo i + (A.hi i - A.lo i) * s ∈ Ioo (A.lo i') (A.hi i') := by
          rw [hre]; exact ⟨by nlinarith [A.sub_pos i', hs'.1], by nlinarith [A.sub_pos i', hs'.2]⟩
        obtain rfl := A.disjoint i i' _ h₁ h₂ (by rw [him, hre])
        exact ⟨rfl, mul_left_cancel₀ (A.sub_pos i).ne' (by linarith)⟩
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨k, rfl⟩ := hv
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => A.curve_end_eq_iff p k),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact A.card_ne_two k
  valence_ext v _ hv := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
  label _ _ := ()
  involutive _ := rfl
  label_not _ _ := rfl

/-- The outward tangent at an end, from the slope of the edge there. -/
theorem outTangent_curve (p : Fin nE × Bool) {s : ℝ}
    (h : HasDerivAt (A.height p.1) s (A.vtx (A.endIdx p)).re) :
    outTangent (A.curve p.1) p.2 =
      ((if p.2 then -1 else 1 : ℝ) * (A.hi p.1 - A.lo p.1)) • (⟨1, s⟩ : ℂ) := by
  obtain ⟨i, b⟩ := p
  have hx : A.lo i + (A.hi i - A.lo i) * (if b then 1 else 0) = (A.vtx (A.endIdx (i, b))).re := by
    cases b <;> simp [lo, hi]
  rw [← hx] at h
  show outTangent (fun t => graphPt (A.height i) (A.lo i + (A.hi i - A.lo i) * t)) b = _
  rw [KinkModel.outTangent_eq b (v := (A.hi i - A.lo i) • (⟨1, s⟩ : ℂ))
    (KinkModel.hasDerivAt_graphEdge h), smul_smul]

/-- Two ends of one strand, on opposite sides of a point and with one slope there, are
opposite. -/
theorem outTangent_opposite {p q : Fin nE × Bool} {s : ℝ} (hpq : p.2 ≠ q.2)
    (hp : HasDerivAt (A.height p.1) s (A.vtx (A.endIdx p)).re)
    (hq : HasDerivAt (A.height q.1) s (A.vtx (A.endIdx q)).re) :
    ∃ c : ℝ, c < 0 ∧ outTangent (A.curve q.1) q.2 = c • outTangent (A.curve p.1) p.2 := by
  have := A.sub_pos p.1
  have := A.sub_pos q.1
  refine ⟨-((A.hi q.1 - A.lo q.1) / (A.hi p.1 - A.lo p.1)), by
    simp only [neg_lt_zero]; positivity, ?_⟩
  rw [A.outTangent_curve p hp, A.outTangent_curve q hq, smul_smul]
  congr 1
  obtain ⟨i, b⟩ := p
  obtain ⟨j, b'⟩ := q
  cases b <;> cases b' <;> simp at hpq ⊢ <;> field_simp <;> ring

/-- Ends with different slopes at their point are transverse. -/
theorem outTangent_transverse {p q : Fin nE × Bool} {s s' : ℝ} (hs : s ≠ s')
    (hp : HasDerivAt (A.height p.1) s (A.vtx (A.endIdx p)).re)
    (hq : HasDerivAt (A.height q.1) s' (A.vtx (A.endIdx q)).re) :
    LinearIndependent ℝ ![outTangent (A.curve p.1) p.2, outTangent (A.curve q.1) q.2] := by
  rw [A.outTangent_curve p hp, A.outTangent_curve q hq]
  set a : ℝ := (if p.2 then -1 else 1 : ℝ) * (A.hi p.1 - A.lo p.1) with ha
  set b : ℝ := (if q.2 then -1 else 1 : ℝ) * (A.hi q.1 - A.lo q.1) with hb
  have ha0 : a ≠ 0 := mul_ne_zero (by split_ifs <;> norm_num) (A.sub_pos p.1).ne'
  have hb0 : b ≠ 0 := mul_ne_zero (by split_ifs <;> norm_num) (A.sub_pos q.1).ne'
  refine KinkModel.linearIndependent_of_det_ne_zero ?_
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_one]
  have : a * b * (s' - s) ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) (sub_ne_zero.2 (Ne.symm hs))
  intro h
  exact this (by linarith)

/-- Listed points marked as crossings of a model, with the choice of the upper ends and the slope
of the edges there: at each of them two ends have each mark, the ends with one mark lie on
opposite sides with one slope, and ends with different marks have different slopes. -/
structure Marking where
  /-- The marked points. -/
  crossings : Finset (Fin nV)
  /-- Whether an end is on the upper strand. -/
  over : Fin nE × Bool → Bool
  /-- The slope of an edge at an end of it that lies at a marked point. -/
  slope : Fin nE × Bool → ℝ
  /-- Either strand has two ends at a marked point. -/
  card_strand : ∀ k ∈ crossings, ∀ b,
    (Finset.univ.filter fun p => A.endIdx p = k ∧ over p = b).card = 2
  /-- The slopes. -/
  hasDerivAt : ∀ p, A.endIdx p ∈ crossings →
    HasDerivAt (A.height p.1) (slope p) (A.vtx (A.endIdx p)).re
  /-- The ends with one mark go on as one smooth curve. -/
  same : ∀ p q, p ≠ q → A.endIdx p ∈ crossings → A.endIdx q = A.endIdx p → over q = over p →
    p.2 ≠ q.2 ∧ slope q = slope p
  /-- The ends with different marks cross. -/
  ne_slope : ∀ p q, A.endIdx p ∈ crossings → A.endIdx q = A.endIdx p → over q ≠ over p →
    slope p ≠ slope q

namespace Marking

variable {A} (μ : A.Marking)

/-- The marked points as a set in the plane. -/
def points : Set ℂ := A.vtx '' (μ.crossings : Set (Fin nV))

/-- An end lies at a marked point exactly when its index is marked. -/
theorem curve_end_mem_points (p : Fin nE × Bool) :
    A.curve p.1 (if p.2 then 1 else 0) ∈ μ.points ↔ A.endIdx p ∈ μ.crossings := by
  rw [A.curve_end, points, A.vtx_injective.mem_set_image, Finset.mem_coe]

/-- A marked point is a listed point, and so not on the boundary. -/
theorem points_subset : μ.points ⊆ A.toGraph.V \ (𝓘(ℝ, ℂ)).boundary ℂ := by
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
  exact image_subset_range _ _

/-- Two ends of either mark at a marked point. -/
theorem card_points {x : ℂ} (hx : x ∈ μ.points) (b : Bool) :
    Nat.card {p : Fin nE × Bool //
      A.curve p.1 (if p.2 then 1 else 0) = x ∧ μ.over p = b} = 2 := by
  obtain ⟨k, hk, rfl⟩ := hx
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_left' (A.curve_end_eq_iff p k)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact μ.card_strand k hk b

/-- The ends with one mark are opposite. -/
theorem opposite {p q : Fin nE × Bool} (hpq : p ≠ q)
    (hx : A.curve p.1 (if p.2 then 1 else 0) ∈ μ.points)
    (he : A.curve q.1 (if q.2 then 1 else 0) = A.curve p.1 (if p.2 then 1 else 0))
    (ho : μ.over q = μ.over p) :
    ∃ c : ℝ, c < 0 ∧ outTangent (A.curve q.1) q.2 = c • outTangent (A.curve p.1) p.2 := by
  rw [μ.curve_end_mem_points] at hx
  rw [A.curve_end, A.curve_end, A.vtx_injective.eq_iff] at he
  obtain ⟨hb, hs⟩ := μ.same p q hpq hx he ho
  exact A.outTangent_opposite hb (μ.hasDerivAt p hx) (hs ▸ μ.hasDerivAt q (he ▸ hx))

/-- The ends with different marks are transverse. -/
theorem transverse {p q : Fin nE × Bool} (hx : A.curve p.1 (if p.2 then 1 else 0) ∈ μ.points)
    (he : A.curve q.1 (if q.2 then 1 else 0) = A.curve p.1 (if p.2 then 1 else 0))
    (ho : μ.over q ≠ μ.over p) :
    LinearIndependent ℝ ![outTangent (A.curve p.1) p.2, outTangent (A.curve q.1) q.2] := by
  rw [μ.curve_end_mem_points] at hx
  rw [A.curve_end, A.curve_end, A.vtx_injective.eq_iff] at he
  exact A.outTangent_transverse (μ.ne_slope p q hx he ho) (μ.hasDerivAt p hx)
    (μ.hasDerivAt q (he ▸ hx))

/-- The same points with the other strand on top at each. -/
def flip : A.Marking where
  crossings := μ.crossings
  over p := !μ.over p
  slope := μ.slope
  card_strand k hk b := by
    simpa [Bool.not_eq_eq_eq_not] using μ.card_strand k hk (!b)
  hasDerivAt := μ.hasDerivAt
  same p q hpq hp hq ho := μ.same p q hpq hp hq (by simpa using ho)
  ne_slope p q hp hq ho := μ.ne_slope p q hp hq (by simpa using ho)

end Marking

/-- A point over the interval of an edge is a point of the graph. -/
theorem graphPt_mem_support {i : Fin nE} {x : ℝ} (h : x ∈ Icc (A.lo i) (A.hi i)) :
    graphPt (A.height i) x ∈ A.toGraph.support :=
  Or.inr (mem_iUnion.2 ⟨.inl i, A.param i x, A.param_mem h, A.curve_param i x⟩)

/-- The points of the graph are those over the intervals of its edges and the listed ones. -/
theorem mem_support_iff {y : ℂ} : y ∈ A.toGraph.support ↔
    (∃ k, A.vtx k = y) ∨ ∃ i, ∃ x ∈ Icc (A.lo i) (A.hi i), graphPt (A.height i) x = y := by
  constructor
  · rintro (⟨k, rfl⟩ | h)
    · exact Or.inl ⟨k, rfl⟩
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases c with i | j
      · exact Or.inr ⟨i, _, A.abscissa_mem ht, rfl⟩
      · exact j.elim0
  · rintro (⟨k, rfl⟩ | ⟨i, x, hx, rfl⟩)
    · exact Or.inl ⟨k, rfl⟩
    · exact A.graphPt_mem_support hx

/-- A model runs along another off `S` when near each abscissa of a point outside `S` each of
its edges has the height of an edge of the other. -/
theorem cellsAgree {mV mE : ℕ} (B : ArcModel mV mE) {S : Set ℂ}
    (h : ∀ i, ∀ x ∈ Icc (A.lo i) (A.hi i), graphPt (A.height i) x ∉ S →
      ∃ j, ∀ᶠ x' in 𝓝[Icc (A.lo i) (A.hi i)] x,
        x' ∈ Icc (B.lo j) (B.hi j) ∧ A.height i x' = B.height j x') :
    KinkModel.CellsAgreeOff S A.toGraph B.toGraph := by
  rintro (i | j) s hs hS
  swap
  · exact j.elim0
  change s ∈ Icc (0 : ℝ) 1 at hs
  obtain ⟨j, hj⟩ := h i _ (A.abscissa_mem hs) hS
  have hmaps : MapsTo (fun t => A.lo i + (A.hi i - A.lo i) * t) (Icc 0 1)
      (Icc (A.lo i) (A.hi i)) := fun t ht => A.abscissa_mem ht
  have hev := (((by fun_prop : Continuous fun t => A.lo i + (A.hi i - A.lo i) * t).continuousWithinAt
    (s := Icc 0 1) (x := s)).tendsto_nhdsWithin hmaps).eventually hj
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have key := KinkModel.graph_agree (f := A.height i) (g := B.height j) (a := A.lo i)
    (ℓ := A.hi i - A.lo i) (a' := B.lo j) (ℓ' := B.hi j - B.lo j) (s := s) (ε := ε)
    (A.sub_pos i) (B.sub_pos j) fun t ht => by
      have := hball ⟨by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩, ht.1⟩
      exact ⟨this.1.1, by linarith [this.1.2], this.2⟩
  exact ⟨.inl j, false, _, ε, hε, key.1, key.2.1, key.2.2, fun _ => rfl⟩

end ArcModel

/-- A point of a preconnected piece of `S`, the piece lying in `B` but for finitely many points
and having a point in `B`, is a limit of points of `S` in `B`. -/
theorem mem_closure_inter_of_isPreconnected {X : Type*} [TopologicalSpace X] [T1Space X]
    {T S B F : Set X} {y : X} (hT : IsPreconnected T) (hTS : T ⊆ S) (hy : y ∈ T)
    (hB : (T ∩ B).Nonempty) (hF : F.Finite) (hcov : T ⊆ B ∪ F) : y ∈ closure (S ∩ B) := by
  by_contra hn
  have hn' : y ∉ closure (T ∩ B) := fun h =>
    hn (closure_mono (inter_subset_inter_left _ hTS) h)
  obtain ⟨z, hzT, hzB⟩ := hB
  have hzy : z ≠ y := fun h => hn' (subset_closure ⟨h ▸ hy, h ▸ hzB⟩)
  have hF' : IsClosed (closure (T ∩ B) ∪ (F \ {y})) :=
    isClosed_closure.union (hF.subset sdiff_subset).isClosed
  obtain ⟨w, -, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 hT {y} (closure (T ∩ B) ∪ (F \ {y}))
    isClosed_singleton hF'
    (fun x hx => by
      rcases eq_or_ne x y with h | h
      · exact Or.inl h
      · rcases hcov hx with hB' | hF'
        · exact Or.inr (Or.inl (subset_closure ⟨hx, hB'⟩))
        · exact Or.inr (Or.inr ⟨hF', h⟩))
    ⟨y, hy, rfl⟩ ⟨z, hzT, Or.inl (subset_closure ⟨hzT, hzB⟩)⟩
  rcases hw₂ with h | h
  · exact hn' (mem_singleton_iff.1 hw₁ ▸ h)
  · exact h.2 hw₁

end ManifoldGraph
