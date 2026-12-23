/-
The top simplices of a triangulated manifold and the local orientations that they carry.
-/
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.Triangulation.OrientationCycle

/-!
# Top simplices of a triangulated manifold

The simplices of dimension `n` of a triangulation of an `n`-manifold come arbitrarily close to
every interior point: a maximal simplex is a neighbourhood of its inner points, so it is
injected into a chart and a piece of a chart is injected into it, and by invariance of domain
its dimension is `n`.

Hence signs on the `n`-simplices give a fundamental cycle as soon as every simplex, with its
sign, represents the orientation at its inner points: the signed sum has no boundary, so near a
point the property spreads from the top simplex next to it.

## Main results

* `TriangulationB.exists_simplex_toSingular_mem`: top simplices are dense near interior points.
* `TriangulationB.Orientation.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt`: local
  agreement of every simplex gives a fundamental cycle.
* `TriangulationB.Orientation.isLocalCycleAt_single_of_isFundamentalCycle`: on a manifold
  without boundary a fundamental cycle gives local agreement of every simplex.
* `TriangulationB.Orientation.isFundamentalCycle_singularChain_iff`: the two together.
-/

open scoped Manifold Topology
open Module Set Metric AlgebraicTopology

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {T : TriangulationB M} {d : ℕ}

variable (I) in
include I in
/-- A simplex of a triangulated manifold has at most the dimension of the manifold: a piece of
it is injected into a chart. -/
theorem Simplex.le_finrank [FiniteDimensional ℝ E] (s : T.Simplex d) : d ≤ finrank ℝ E := by
  let e := extChartAt I (s.cellFun 0)
  have hcont : ContinuousOn s.cellFun (ball (0 : Fin d → ℝ) 1) :=
    s.continuousOn_cellFun.mono ball_subset_closedBall
  have hU : IsOpen (ball (0 : Fin d → ℝ) 1 ∩ s.cellFun ⁻¹' e.source) :=
    hcont.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source (s.cellFun 0))
  have hne : (ball (0 : Fin d → ℝ) 1 ∩ s.cellFun ⁻¹' e.source).Nonempty :=
    ⟨0, mem_ball_self one_pos, mem_extChartAt_source (s.cellFun 0)⟩
  have hf : ContinuousOn (e ∘ s.cellFun) (ball (0 : Fin d → ℝ) 1 ∩ s.cellFun ⁻¹' e.source) :=
    (continuousOn_extChartAt (s.cellFun 0)).comp (hcont.mono inter_subset_left) fun _ hy => hy.2
  have hinj : InjOn (e ∘ s.cellFun) (ball (0 : Fin d → ℝ) 1 ∩ s.cellFun ⁻¹' e.source) :=
    fun y hy z hz h => s.injOn_cellFun (ball_subset_closedBall hy.1)
      (ball_subset_closedBall hz.1) (e.injOn hy.2 hz.2 h)
  have h := Brouwer.finrank_le_of_continuousOn_injOn hU hne hf hinj
  rwa [finrank_fin_fun] at h

/-- A simplex which is a neighbourhood of an interior point of the manifold has at least the
dimension of the manifold: the barycentric coordinates inject a piece of a chart. -/
theorem Simplex.finrank_le [FiniteDimensional ℝ E] (s : T.Simplex d) {x : M}
    (hx : I.IsInteriorPoint x) (hs : Set.range s.toSingular ∈ 𝓝 x) : finrank ℝ E ≤ d := by
  let π : M → Fin d → ℝ := fun z j =>
    (T.toHomeomorph.symm z : Fin T.numVertices → ℝ) (s.vertex j.succ)
  have hπ : Continuous π := continuous_pi fun j =>
    (continuous_apply _).comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)
  have hπs : ∀ (t : stdSimplex ℝ (Fin (d + 1))) (j : Fin d), π (s.toSingular t) j = t j.succ :=
    fun t j => by
      simp only [π, Simplex.toSingular, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
      exact s.map_vertex_apply t _
  let e := extChartAt I x
  have hU : IsOpen (interior e.target ∩ e.symm ⁻¹' interior (Set.range s.toSingular)) :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      isOpen_interior
  have hne : (interior e.target ∩ e.symm ⁻¹' interior (Set.range s.toSingular)).Nonempty := by
    refine ⟨e x, mem_interior_iff_mem_nhds.2 (mem_interior_iff_mem_nhds.1
      (ModelWithCorners.isInteriorPoint_iff.1 hx)), ?_⟩
    rw [Set.mem_preimage, e.left_inv (mem_extChartAt_source x)]
    exact mem_interior_iff_mem_nhds.2 hs
  have hf : ContinuousOn (π ∘ e.symm)
      (interior e.target ∩ e.symm ⁻¹' interior (Set.range s.toSingular)) :=
    hπ.comp_continuousOn ((continuousOn_extChartAt_symm x).mono fun _ hy => interior_subset hy.1)
  have hinj : InjOn (π ∘ e.symm)
      (interior e.target ∩ e.symm ⁻¹' interior (Set.range s.toSingular)) := by
    intro y hy z hz h
    obtain ⟨t, ht⟩ := interior_subset hy.2
    obtain ⟨t', ht'⟩ := interior_subset hz.2
    refine e.symm.injOn (interior_subset hy.1) (interior_subset hz.1) ?_
    rw [← ht, ← ht']
    have h1 : ∀ j : Fin d, t j.succ = t' j.succ := fun j => by
      rw [← hπs t j, ← hπs t' j, ht, ht']
      exact congrFun h j
    have h0 : t 0 = t' 0 := by
      have e1 := stdSimplex.sum_eq_one t
      have e2 := stdSimplex.sum_eq_one t'
      rw [Fin.sum_univ_succ] at e1 e2
      simp only [h1] at e1
      linarith
    exact congrArg s.toSingular (Subtype.ext (funext fun k => Fin.cases h0 h1 k))
  have h := Brouwer.finrank_le_of_continuousOn_injOn hU hne hf hinj
  rwa [finrank_fin_fun] at h

/-- **Top simplices are dense near interior points.**  Every neighbourhood of an interior point
of a triangulated manifold contains a point with positive barycentric coordinates in a simplex
of the dimension of the manifold. -/
theorem exists_simplex_toSingular_mem [FiniteDimensional ℝ E] (T : TriangulationB M) {x : M}
    (hx : I.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ (s : T.Simplex (finrank ℝ E)) (b : stdSimplex ℝ (Fin (finrank ℝ E + 1))),
      (∀ i, 0 < b i) ∧ s.toSingular b ∈ U := by
  classical
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  obtain ⟨t', htt', hmax⟩ := Finset.exists_le_maximal
    (Finset.univ.filter fun u : Finset (Fin T.numVertices) => u ∈ T.complex.faces)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
  have ht' : t' ∈ T.complex.faces := (Finset.mem_filter.1 hmax.1).2
  obtain ⟨k, hk⟩ : ∃ k, t'.card = k + 1 :=
    ⟨t'.card - 1, (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem t' ht'))).symm⟩
  let s : T.Simplex k := ⟨t', ht', hk⟩
  obtain ⟨q, hq⟩ := s.mem_range_toSingular (y := T.toHomeomorph.symm x)
    ⟨hyt.1, fun i hi => hyt.2 i fun hi' => hi (htt' hi')⟩
  rw [Homeomorph.apply_symm_apply] at hq
  have hW : interior U ∩ I.interior M ∈ 𝓝 (s.toSingular q) := by
    rw [hq]
    exact Filter.inter_mem (interior_mem_nhds.2 hU)
      ((Brouwer.isOpen_manifoldInterior I).mem_nhds hx)
  obtain ⟨b, hb, hbU, hbi⟩ := s.exists_toSingular_mem_of_mem_nhds q hW
  have hrange : Set.range s.toSingular ∈ 𝓝 (s.toSingular b) :=
    s.range_toSingular_mem_nhds (fun u hu hsu => Finset.Subset.antisymm
      (hmax.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hsu) hsu) hb
  have hge : finrank ℝ E ≤ k := s.finrank_le hbi hrange
  have hle : k ≤ finrank ℝ E := s.le_finrank I
  obtain rfl : k = finrank ℝ E := le_antisymm hle hge
  exact ⟨s, b, fun i => lt_of_le_of_ne (b.2.1 i) (Ne.symm (hb i)), interior_subset hbU⟩

variable [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **Local agreement gives a fundamental cycle.**  If every top simplex of an oriented
triangulation, with its sign, represents the orientation of the manifold at its inner points,
the signed sum of the simplices is a fundamental cycle. -/
theorem Orientation.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt
    [FiniteDimensional ℝ E] (oT : T.Orientation d) (hd : finrank ℝ E = d)
    (h : ∀ (s : T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1))), (∀ i, 0 < b i) →
      Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet ((oT.sign s : ℤˣ) : ℤ))
        (s.toSingular b)) :
    Manifold.IsFundamentalCycle o oT.singularChain := by
  have : T2Space M := T.toHomeomorph.t2Space
  refine ⟨hd, by rw [oT.singularChainBoundary_singularChain]; exact Submodule.zero_mem _,
    fun x hx => ?_⟩
  obtain ⟨N, hN, -, -, -, hprop⟩ :=
    Manifold.exists_nhds_isLocalCycleAt o hd hx (Filter.univ_mem (f := 𝓝 x))
  obtain ⟨s, b, hb, hbN⟩ := T.exists_simplex_toSingular_mem hx hN
  subst hd
  exact hprop _ (by rw [oT.singularChainBoundary_singularChain]; exact Submodule.zero_mem _)
    _ hbN _ (mem_of_mem_nhds hN) ((h s b hb).of_homologousRel
      (oT.homologousRel_singularChain_single_of_ne_zero s fun i => (hb i).ne').symm)

/-- On a manifold without boundary, if the signed sum of the top simplices is a fundamental
cycle, every simplex, with its sign, represents the orientation at its inner points. -/
theorem Orientation.isLocalCycleAt_single_of_isFundamentalCycle [BoundarylessManifold I M]
    (oT : T.Orientation d) (h : Manifold.IsFundamentalCycle o oT.singularChain) (s : T.Simplex d)
    (b : stdSimplex ℝ (Fin (d + 1))) (hb : ∀ i, 0 < b i) :
    Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet ((oT.sign s : ℤˣ) : ℤ))
      (s.toSingular b) :=
  Manifold.IsLocalCycleAt.of_homologousRel (h.2.2 _ BoundarylessManifold.isInteriorPoint)
    (oT.homologousRel_singularChain_single_of_ne_zero s fun i => (hb i).ne')

/-- On a manifold without boundary the signed sum of the top simplices is a fundamental cycle
exactly when the dimension is right and every simplex, with its sign, represents the orientation
at its inner points. -/
theorem Orientation.isFundamentalCycle_singularChain_iff [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (oT : T.Orientation d) :
    Manifold.IsFundamentalCycle o oT.singularChain ↔ finrank ℝ E = d ∧
      ∀ (s : T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1))), (∀ i, 0 < b i) →
        Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet ((oT.sign s : ℤˣ) : ℤ))
          (s.toSingular b) :=
  ⟨fun h => ⟨h.1, oT.isLocalCycleAt_single_of_isFundamentalCycle h⟩,
    fun h => oT.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt h.1 h.2⟩

end TriangulationB
