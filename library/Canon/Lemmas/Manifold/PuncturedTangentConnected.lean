/-
The bundle of nonzero tangent vectors of a connected manifold without boundary is path-connected.
-/
import Canon.Manifold.PuncturedTangentBundle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Path-connectedness of the bundle of nonzero tangent vectors

On a connected manifold without boundary, of dimension at least two, any two nonzero tangent
vectors are joined by a path of nonzero tangent vectors.

## Main results

* `Manifold.PuncturedTangentBundle.exists_isPathConnected_forall_proj_mem`: near an interior
  point, the nonzero tangent vectors over a neighbourhood lie in a path-connected set.
* `Manifold.PuncturedTangentBundle.pathConnectedSpace_of_boundaryless`: the bundle of nonzero
  tangent vectors of a connected manifold without boundary of dimension at least two is
  path-connected.
* `Manifold.PuncturedTangentBundle.pathConnectedSpace_of_one_lt_finrank`: the same, with the
  dimension of the model space given as a natural number.
-/

open scoped Manifold ContDiff Topology

open Set Bundle

noncomputable section

namespace Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Near an interior point `x` of a manifold of dimension at least two, the nonzero tangent
vectors with foot point in a suitable neighbourhood of `x` all lie in one path-connected set of
nonzero tangent vectors: the image of the product of a ball of a chart with the punctured model
space under the trivialisation of the tangent bundle. -/
theorem exists_isPathConnected_forall_proj_mem (hE : 1 < Module.rank ℝ E) {x : M}
    (hx : I.IsInteriorPoint x) :
    ∃ U ∈ 𝓝 x, ∃ W : Set (PuncturedTangentBundle I M), IsPathConnected W ∧
      ∀ v : PuncturedTangentBundle I M, proj v ∈ U → v ∈ W := by
  set e := trivializationAt E (TangentSpace I) x with he
  set φ := extChartAt I x with hφ
  have h1 : φ.target ∈ 𝓝 (φ x) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hP1 : PathConnectedSpace (Metric.ball (φ x) r) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_ball _ _).isPathConnected (Metric.nonempty_ball.2 hr))
  have hP2 : PathConnectedSpace ({0}ᶜ : Set E) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank hE 0)
  have hbase : ∀ y ∈ Metric.ball (φ x) r, φ.symm y ∈ e.baseSet := by
    intro y hy
    have h2 := φ.map_target (hball hy)
    rwa [hφ, extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := I)] at h2
  have hne : ∀ (b : M) (hb : b ∈ e.baseSet) (w : E), w ≠ 0 → e.symm b w ≠ 0 :=
    fun b hb w hw h => hw ((e.continuousLinearEquivAt ℝ b hb).symm.map_eq_zero_iff.1 h)
  let F : Metric.ball (φ x) r × ({0}ᶜ : Set E) → PuncturedTangentBundle I M := fun p =>
    ⟨⟨φ.symm p.1, e.symm (φ.symm p.1) p.2⟩, hne _ (hbase _ p.1.2) _ p.2.2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    exact e.continuousOn_symm.comp_continuous
      (((continuousOn_extChartAt_symm x).comp_continuous
        (continuous_subtype_val.comp continuous_fst) fun p => hball p.1.2).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p => ⟨hbase _ p.1.2, mem_univ _⟩
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r,
    Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
    range F, isPathConnected_range hF, fun v hv => ?_⟩
  have hb : proj v ∈ e.baseSet := by
    have h2 := hv.1
    rwa [hφ, extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := I)] at h2
  have h3 : (e v.1).2 ≠ 0 := fun h =>
    v.2 ((e.continuousLinearEquivAt ℝ (proj v) hb).map_eq_zero_iff.1 h)
  refine ⟨⟨⟨φ (proj v), hv.2⟩, ⟨(e v.1).2, h3⟩⟩, Subtype.ext ?_⟩
  show TotalSpace.mk (φ.symm (φ (proj v))) (e.symm (φ.symm (φ (proj v))) (e v.1).2) = v.1
  rw [e.mk_symm (hbase _ hv.2), φ.left_inv hv.1]
  have h4 : (proj v, (e v.1).2) = e v.1 := e.mk_proj_snd' hb
  rw [h4]
  exact e.symm_apply_apply (e.mem_source.2 hb)

/-- The bundle of nonzero tangent vectors of a connected manifold without boundary, of dimension
at least two, is path-connected. -/
theorem pathConnectedSpace_of_boundaryless [BoundarylessManifold I M] [ConnectedSpace M]
    (hE : 1 < Module.rank ℝ E) : PathConnectedSpace (PuncturedTangentBundle I M) := by
  obtain ⟨w, hw⟩ := (isPathConnected_compl_singleton_of_one_lt_rank hE (0 : E)).nonempty
  have hfib : ∀ x : M, ∃ v : PuncturedTangentBundle I M, proj v = x := fun x =>
    ⟨⟨⟨x, w⟩, hw⟩, rfl⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨v₀, hv₀⟩ := hfib x₀
  choose U hU W hW hUW using fun x : M => exists_isPathConnected_forall_proj_mem hE
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  let A : Set M := {x | ∀ v : PuncturedTangentBundle I M, proj v = x → Joined v₀ v}
  have key : ∀ (x : M) (v : PuncturedTangentBundle I M), Joined v₀ v → proj v ∈ U x →
      U x ⊆ A := by
    intro x v hv hvU y hy u hu
    exact hv.trans (((hW x).joinedIn v (hUW x v hvU) u (hUW x u (hu.symm ▸ hy))).joined)
  have hA : IsClopen A := by
    refine ⟨isClosed_of_closure_subset fun x hx => ?_, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · obtain ⟨y, hyU, hyA⟩ := mem_closure_iff_nhds.1 hx (U x) (hU x)
      obtain ⟨v, hv⟩ := hfib y
      have hvU : proj v ∈ U x := hv.symm ▸ hyU
      exact key x v (hyA v hv) hvU (mem_of_mem_nhds (hU x))
    · obtain ⟨v, hv⟩ := hfib x
      have hvU : proj v ∈ U x := hv.symm ▸ mem_of_mem_nhds (hU x)
      exact Filter.mem_of_superset (hU x) (key x v (hx v hv) hvU)
  have hv₀U : proj v₀ ∈ U x₀ := hv₀.symm ▸ mem_of_mem_nhds (hU x₀)
  have huniv : A = univ :=
    hA.eq_univ ⟨x₀, key x₀ v₀ (Joined.refl v₀) hv₀U (mem_of_mem_nhds (hU x₀))⟩
  have h1 : ∀ v : PuncturedTangentBundle I M, Joined v₀ v := fun v =>
    (huniv ▸ mem_univ (proj v) : proj v ∈ A) v rfl
  exact ⟨⟨v₀⟩, fun u v => (h1 u).symm.trans (h1 v)⟩

/-- The bundle of nonzero tangent vectors of a connected manifold without boundary, modelled on a
space of finite dimension at least two, is path-connected. -/
theorem pathConnectedSpace_of_one_lt_finrank [BoundarylessManifold I M] [ConnectedSpace M]
    (hE : 1 < Module.finrank ℝ E) : PathConnectedSpace (PuncturedTangentBundle I M) :=
  pathConnectedSpace_of_boundaryless (by simpa using Module.lt_rank_of_lt_finrank hE)

end Manifold.PuncturedTangentBundle
