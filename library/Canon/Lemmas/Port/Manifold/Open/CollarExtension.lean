import Canon.Lemmas.Port.Manifold.TopologicalManifold

/-!
# An open collar attached to a manifold

An open collar attached to a manifold `M` with boundary, realised as the subspace
`M × {0} ∪ ∂M × [0, ∞)` of `M × ℝ`, gives a manifold without boundary, with half-space charts
extended over the collar.

## Main definitions

* `Port.OpenCollarExtension`: the extended manifold;
* `Port.OpenCollarExtension.chart`: a chart extended over the collar.
-/

noncomputable section

open Set Topology

namespace Port

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A manifold with an open collar attached outside, as a subspace of `M × ℝ`. -/
abbrev OpenCollarExtension (n : ℕ) (M : Type*) [TopologicalSpace M] : Type _ :=
  {p : M × ℝ // p.2 = 0 ∨ p.1 ∈ manifoldBoundary n M ∧ 0 ≤ p.2}

namespace OpenCollarExtension

/-- A half-space chart sends boundary points to the bounding hyperplane. -/
theorem chart_apply_zero (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M}
    (hx : x ∈ e.source) (hb : x ∈ manifoldBoundary n M) : (e x).val 0 = 0 :=
  mem_manifoldBoundary_halfSpace_iff.1
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e hx).1 hb)

/-- The depth of a vector below the bounding hyperplane. -/
def depth (v : EuclideanSpace ℝ (Fin n)) : ℝ := max (-(v 0)) 0

/-- The nearest point of the half-space. -/
def clamp (n : ℕ) [NeZero n] : C(EuclideanSpace ℝ (Fin n), EuclideanHalfSpace n) :=
  ⟨fun v ↦ ⟨v + depth v • EuclideanSpace.single (0 : Fin n) (1 : ℝ), by
      have := le_max_left (-(v 0)) 0
      simp [depth]
      linarith⟩,
    Continuous.subtype_mk (by unfold depth; fun_prop) _⟩

theorem depth_sub_smul (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (p : OpenCollarExtension n M) (hp : p.1.1 ∈ e.source) :
    depth ((e p.1.1).val - p.1.2 • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = p.1.2 := by
  rcases p.2 with ht | ⟨hb, ht⟩
  · have := (e p.1.1).2
    simp [depth, ht, max_eq_right (neg_nonpos.2 this)]
  · simp [depth, chart_apply_zero e hp hb, ht]

theorem clamp_sub_smul (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (p : OpenCollarExtension n M) (hp : p.1.1 ∈ e.source) :
    clamp n ((e p.1.1).val - p.1.2 • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = e p.1.1 :=
  Subtype.ext (by simp [clamp, depth_sub_smul e p hp])

theorem mem_extension (h : IsTopologicalManifoldWithBoundary n M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {v : EuclideanSpace ℝ (Fin n)}
    (hv : clamp n v ∈ e.target) :
    depth v = 0 ∨ e.symm (clamp n v) ∈ manifoldBoundary n M ∧ 0 ≤ depth v := by
  rcases le_or_gt 0 (v 0) with h0 | h0
  · exact Or.inl (max_eq_right (neg_nonpos.2 h0))
  · refine Or.inr ⟨h.mem_manifoldBoundary_iff.2 ⟨e, e.map_target hv, ?_⟩, le_max_right _ _⟩
    rw [e.right_inv hv]
    simp [clamp, depth, max_eq_left (neg_nonneg.2 h0.le)]

open Classical in
/-- The point of the extension with given coordinates in an extended chart. -/
def chartInv (h : IsTopologicalManifoldWithBoundary n M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (p₀ : OpenCollarExtension n M)
    (v : EuclideanSpace ℝ (Fin n)) : OpenCollarExtension n M :=
  if hv : clamp n v ∈ e.target then ⟨(e.symm (clamp n v), depth v), mem_extension h e hv⟩ else p₀

theorem val_chartInv (h : IsTopologicalManifoldWithBoundary n M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (p₀ : OpenCollarExtension n M)
    {v : EuclideanSpace ℝ (Fin n)} (hv : clamp n v ∈ e.target) :
    (chartInv h e p₀ v).1 = (e.symm (clamp n v), depth v) := by
  rw [chartInv, dif_pos hv]

/-- A half-space chart extended over the collar. -/
def chart (h : IsTopologicalManifoldWithBoundary n M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (p₀ : OpenCollarExtension n M) :
    OpenPartialHomeomorph (OpenCollarExtension n M) (EuclideanSpace ℝ (Fin n)) where
  toFun p := (e p.1.1).val - p.1.2 • EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  invFun := chartInv h e p₀
  source := {p | p.1.1 ∈ e.source}
  target := clamp n ⁻¹' e.target
  map_source' p hp := by
    simp only [mem_preimage, clamp_sub_smul e p hp]
    exact e.map_source hp
  map_target' v hv := by
    simp only [mem_ofPred_eq, val_chartInv h e p₀ hv]
    exact e.map_target hv
  left_inv' p hp := Subtype.ext <| by
    rw [val_chartInv h e p₀ ((clamp_sub_smul e p hp).symm ▸ e.map_source hp),
      clamp_sub_smul e p hp, depth_sub_smul e p hp, e.left_inv hp]
  right_inv' v hv := by
    simp only [val_chartInv h e p₀ hv, e.right_inv hv]
    simp [clamp]
  open_source := e.open_source.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := e.open_target.preimage (clamp n).continuous
  continuousOn_toFun := by
    refine (continuous_subtype_val.comp_continuousOn ?_).sub
      ((continuous_snd.comp continuous_subtype_val).smul continuous_const).continuousOn
    exact e.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
      fun p hp ↦ hp
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have hd : Continuous (depth (n := n)) := by unfold depth; fun_prop
    exact ((e.continuousOn_symm.comp (clamp n).continuous.continuousOn fun v hv ↦ hv).prodMk
      hd.continuousOn).congr fun v hv ↦ val_chartInv h e p₀ hv

/-- The extended charts make the extension a manifold without boundary. -/
@[reducible] def chartedSpace (h : IsTopologicalManifoldWithBoundary n M) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (OpenCollarExtension n M) where
  atlas := range fun p : OpenCollarExtension n M ↦ chart h (h.exists_chart p.1.1).choose p
  chartAt p := chart h (h.exists_chart p.1.1).choose p
  mem_chart_source p := (h.exists_chart p.1.1).choose_spec
  chart_mem_atlas p := ⟨p, rfl⟩

/-- The manifold inside its extension. -/
def incl (n : ℕ) (M : Type*) [TopologicalSpace M] : C(M, OpenCollarExtension n M) :=
  ⟨fun x ↦ ⟨(x, 0), Or.inl rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

omit [NeZero n] in
/-- The extension is not compact when the boundary is not empty. -/
theorem noncompactSpace (hb : (manifoldBoundary n M).Nonempty) :
    NoncompactSpace (OpenCollarExtension n M) := by
  refine ⟨fun hc ↦ ?_⟩
  obtain ⟨x, hx⟩ := hb
  obtain ⟨C, hC⟩ := (hc.image (continuous_snd.comp continuous_subtype_val)).bddAbove
  have := hC ⟨⟨(x, max C 0 + 1), Or.inr ⟨hx, by positivity⟩⟩, mem_univ _, rfl⟩
  linarith [le_max_left C 0, show max C 0 + 1 ≤ C from this]

end OpenCollarExtension

end Port

end
