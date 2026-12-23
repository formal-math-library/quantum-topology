import Canon.Lemmas.Port.Manifold.IdealTriangulation.EdgeStar
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Cusps of the crossing coverings of an ideal triangulation

A cusp of a crossing covering is a class of sheets over corners, two sheets being identified when
they are joined across an edge near one of its ends. Every marked point has a neighbourhood such
that each point of the covering over it has a cusp, and the cusp is locally constant there.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Port

/-- The coordinate at a vertex is one at this vertex and zero at the others. -/
lemma stdTriangleCoord_vertex (j n : Fin 3) :
    stdTriangleCoord j (stdTriangleVertex n) = if j = n then 1 else 0 := by
  have := stdTriangleCoord_sidePath j n 0
  simp [sidePath] at this
  simpa using this

/-- A point of the triangle has one coordinate at most above one half. -/
lemma eq_of_half_lt_stdTriangleCoord {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle)
    {m n : Fin 3} (hm : 1 / 2 < stdTriangleCoord m z) (hn : 1 / 2 < stdTriangleCoord n z) :
    m = n := by
  obtain ⟨a, b, c⟩ := hz
  fin_cases m <;> fin_cases n <;> simp [stdTriangleCoord] at * <;> linarith

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A parameter of the edge along a side of a face. -/
def sideParam (f : Fin T.numFaces) (k : Fin 3) : ℝ → ℝ := (T.exists_side_parameter f k).choose

/-- The parameter of the edge at the end `n` of the side `k` of a face. -/
def sideEnd (f : Fin T.numFaces) (k n : Fin 3) : ℝ :=
  T.sideParam f k (if n = k then 0 else 1)

/-- The parameter along a side is continuous. -/
lemma continuousOn_sideParam (f : Fin T.numFaces) (k : Fin 3) :
    ContinuousOn (T.sideParam f k) (Icc 0 1) := (T.exists_side_parameter f k).choose_spec.1

/-- The edge in the parameter along a side is the side of the face. -/
lemma edge_sideParam (f : Fin T.numFaces) (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.edge (T.side f k) (T.sideParam f k s) = T.face f (sidePath k s) :=
  (T.exists_side_parameter f k).choose_spec.2.2.2.2 s hs

/-- The end of a side is an end of the edge. -/
lemma sideEnd_eq_zero_or_one (f : Fin T.numFaces) (k n : Fin 3) :
    T.sideEnd f k n = 0 ∨ T.sideEnd f k n = 1 := by
  unfold sideEnd
  split_ifs
  exacts [(T.exists_side_parameter f k).choose_spec.2.2.1,
    (T.exists_side_parameter f k).choose_spec.2.2.2.1]

/-- A depth `δ` of the corners is small when it is less than one third and moves the parameters
along all sides by less than one half. -/
def IsSmallDepth (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 3 ∧ ∀ f k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ →
    |T.sideParam f k s - T.sideParam f k t| < 1 / 2

/-- There is a small depth. -/
lemma exists_isSmallDepth : ∃ δ, T.IsSmallDepth δ := by
  have h : ∀ p : Fin T.numFaces × Fin 3, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ →
        |T.sideParam p.1 p.2 s - T.sideParam p.1 p.2 t| < 1 / 2 := fun p => by
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (T.continuousOn_sideParam p.1 p.2))
      (1 / 2) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ s hs t ht hst
    exact hd' s hs t ht (hst.trans_lt hδ.2)
  have h' : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (1 / 3) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_all.2 h).and h').exists
  exact ⟨δ, hδ'.1, hδ'.2, fun f k => hδ (f, k)⟩

variable {T}

/-- On a side near a corner the parameter is near the end of the edge there. -/
lemma abs_sideParam_sub_sideEnd_lt {δ : ℝ} (hδ : T.IsSmallDepth δ) {f : Fin T.numFaces}
    {k n : Fin 3} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hn : 1 - δ ≤ stdTriangleCoord n (sidePath k s)) :
    (n = k ∨ n = k + 1) ∧ |T.sideParam f k s - T.sideEnd f k n| < 1 / 2 := by
  have hne : ∀ j : Fin 3, j + 1 ≠ j := by decide
  obtain ⟨h₀, h₁, h₂⟩ := hδ
  rw [stdTriangleCoord_sidePath] at hn
  unfold sideEnd
  split_ifs at hn with a b
  · subst a
    rw [if_pos rfl]
    exact ⟨.inl rfl, h₂ f n s hs 0 (left_mem_Icc.2 zero_le_one)
      (by rw [sub_zero, abs_of_nonneg hs.1]; linarith)⟩
  · subst b
    rw [if_neg (hne k)]
    exact ⟨.inr rfl, h₂ f k s hs 1 (right_mem_Icc.2 zero_le_one)
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith)⟩
  · linarith

variable (T)

/-- The neighbourhood of a marked point at depth `δ`: the points, other than the other marked
points, all of whose preimages in the faces have a coordinate above `1 - δ` at a vertex sent to
the marked point. -/
def cuspNhd (δ : ℝ) (v : S.carrier) : Set S.carrier :=
  (((S.marked : Set S.carrier) \ {v}) ∪ ⋃ f, T.face f '' {z | z ∈ stdTriangle ∧
    ∀ n, T.face f (stdTriangleVertex n) = v → stdTriangleCoord n z ≤ 1 - δ})ᶜ

/-- The neighbourhood of a marked point is open. -/
lemma isOpen_cuspNhd (δ : ℝ) (v : S.carrier) : IsOpen (T.cuspNhd δ v) := by
  refine (IsClosed.union ((S.marked.finite_toSet.subset sdiff_subset).isClosed)
    (isClosed_iUnion_of_finite fun f => ?_)).isOpen_compl
  refine (IsCompact.image_of_continuousOn ?_
    ((T.face_continuousOn f).mono fun z hz => hz.1)).isClosed
  refine isCompact_stdTriangle.inter_right ?_
  show IsClosed {z | ∀ n, T.face f (stdTriangleVertex n) = v → stdTriangleCoord n z ≤ 1 - δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le (continuous_stdTriangleCoord n) continuous_const

/-- A marked point lies in its neighbourhood. -/
lemma mem_cuspNhd {δ : ℝ} (hδ : 0 < δ) {v : S.carrier} (hv : v ∈ S.marked) :
    v ∈ T.cuspNhd δ v := by
  rintro (h | h)
  · exact h.2 rfl
  obtain ⟨f, z, ⟨hz, hle⟩, e⟩ := mem_iUnion.1 h
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact T.notMem_marked f z hi (e ▸ hv)
  · obtain ⟨t, ht, e'⟩ := (T.face_side f k).mapsTo hk
    exact (T.edge _).notMem_marked t ht (e'.trans e ▸ hv)
  · have := hle n e
    rw [stdTriangleCoord_vertex, if_pos rfl] at this
    linarith

variable {T}

/-- Every preimage of a point of the neighbourhood is near a corner at the marked point. -/
lemma exists_corner_of_mem_cuspNhd {δ : ℝ} {v : S.carrier} {f : Fin T.numFaces}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle) (hx : T.face f z ∈ T.cuspNhd δ v) :
    ∃ n, T.face f (stdTriangleVertex n) = v ∧ 1 - δ < stdTriangleCoord n z := by
  by_contra h
  push Not at h
  exact hx (.inr (mem_iUnion.2 ⟨f, z, ⟨hz, h⟩, rfl⟩))

end IdealTriangulation

end Port

end
