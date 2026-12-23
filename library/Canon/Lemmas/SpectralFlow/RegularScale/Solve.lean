/-
Equations with smooth right hand sides for symmetric operators with regular weak solutions.
-/
import Canon.Lemmas.SpectralFlow.RegularOperator
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Solving with regular operators

A symmetric operator `T` on an inner product space `S` of smooth sections is solvable here when it
is regular and a Cauchy sequence that solves `(T - μ) u = f` weakly, with `f` in `S`, converges in
`S`, as elliptic regularity gives.  Then `T - μ` is onto the orthogonal complement of its kernel
in `S` itself, with a bounded inverse there.

## Main definition and results

* `SpectralFlow.SolvableOperator T`: regularity with right hand sides.
* `SpectralFlow.SolvableOperator.exists_apply_sub_eq`: solutions orthogonal to the kernel.
* `SpectralFlow.SolvableOperator.exists_bijective_sub`: a shift with a bounded inverse.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- A regular operator for which Cauchy sequences of weak solutions of `(T - μ) u = f` converge
in the space. -/
structure SolvableOperator (T : End ℝ S) : Prop extends RegularOperator T where
  /-- A Cauchy sequence that solves weakly with a right hand side in the space converges there. -/
  exists_tendsto_source : ∀ (μ : ℝ) (f : S) (u : ℕ → S), CauchySeq u →
    (∀ v, Tendsto (fun n => ⟪u n, T v - μ • v⟫) atTop (𝓝 ⟪f, v⟫)) → ∃ a, Tendsto u atTop (𝓝 a)

/-- The eigenspace of an operator defined everywhere, as a kernel. -/
theorem mem_ker_sub_smul_iff {T : End ℝ S} {μ : ℝ} {v : S} :
    v ∈ LinearMap.ker (T - μ • LinearMap.id) ↔ T v = μ • v := by
  simp [LinearMap.mem_ker, sub_eq_zero]

namespace RegularOperator

variable {T : End ℝ S} (hT : RegularOperator T)

include hT

/-- The kernel of `T - μ` is finite-dimensional. -/
theorem finiteDimensional_ker_sub (μ : ℝ) :
    FiniteDimensional ℝ (LinearMap.ker (T - μ • LinearMap.id)) := by
  have := hT.finiteDimensional_spectralSubspace μ μ
  refine Submodule.finiteDimensional_of_le (S₂ := spectralSubspace (T.toPMap ⊤) (Set.Icc μ μ))
    fun v hv => ?_
  exact eigenspace_le_spectralSubspace _ (Set.left_mem_Icc.mpr le_rfl)
    (mem_eigenspace_toPMap_iff.mpr (mem_ker_sub_smul_iff.mp hv))

/-- Orthogonally to its kernel `T - μ` is bounded below. -/
theorem exists_pos_le_norm_sub_orthogonal (μ : ℝ) :
    ∃ m, 0 < m ∧ ∀ v ∈ (LinearMap.ker (T - μ • LinearMap.id))ᗮ,
      m * ‖v‖ ≤ ‖T v - μ • v‖ := by
  obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal μ 0
  refine ⟨m, hm, fun v hv => hb v ?_⟩
  have h : spectralSubspace (T.toPMap ⊤) (Set.Icc (μ - 0) (μ + 0)) ≤
      LinearMap.ker (T - μ • LinearMap.id) := by
    refine iSup₂_le fun ν hν w hw => mem_ker_sub_smul_iff.mpr ?_
    simp only [sub_zero, add_zero, Set.Icc_self, Set.mem_singleton_iff] at hν
    subst hν
    exact mem_eigenspace_toPMap_iff.mp hw
  exact Submodule.orthogonal_le h hv

/-- Some real number is no eigenvalue. -/
theorem exists_eigenspace_eq_bot : ∃ c : ℝ, eigenspace (T.toPMap ⊤) c = ⊥ := by
  have := hT.finiteDimensional_spectralSubspace 0 1
  obtain ⟨c, hc, hcb⟩ := ((Set.Icc_infinite zero_lt_one).sdiff
    (finite_setOf_eigenspace_ne_bot (T.toPMap ⊤) (Set.Icc 0 1))).nonempty
  exact ⟨c, by_contra fun h => hcb ⟨hc, h⟩⟩

end RegularOperator

namespace SolvableOperator

variable {T : End ℝ S} (hT : SolvableOperator T)

include hT

/-- **The Fredholm alternative on smooth sections.**  A right hand side orthogonal to the kernel
of `T - μ` is the image of a vector orthogonal to that kernel. -/
theorem exists_apply_sub_eq (μ : ℝ) {f : S} (hf : ∀ z, T z = μ • z → ⟪f, z⟫ = 0) :
    ∃ u : S, T u - μ • u = f ∧ ∀ z, T z = μ • z → ⟪u, z⟫ = 0 := by
  set A : End ℝ S := T - μ • LinearMap.id with hA
  have hAv : ∀ v, A v = T v - μ • v := fun v => by simp [hA]
  have hAsym : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫ := fun v w => by
    simp only [hAv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hT.isSymmetric v w]
  set R : Submodule ℝ (Completion S) :=
    (LinearMap.range A).map (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap with hR
  have hmemR : ∀ v, ((A v : S) : Completion S) ∈ R := fun v =>
    Submodule.mem_map.mpr ⟨A v, LinearMap.mem_range_self A v, rfl⟩
  have hfR : (f : Completion S) ∈ closure (R : Set (Completion S)) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
      SetLike.mem_coe, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨u, hu⟩ : ∃ u : ℕ → S, Tendsto (fun n => (u n : Completion S)) atTop (𝓝 z) := by
      obtain ⟨x, hx, hxz⟩ :=
        mem_closure_iff_seq_limit.mp (Completion.denseRange_coe (α := S) z)
      choose u hu using hx
      exact ⟨u, by simpa only [hu] using hxz⟩
    have hCau : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
      exact ⟨N, fun i hi j hj => by simpa only [Completion.dist_eq] using hN i hi j hj⟩
    have hweak : ∀ v, Tendsto (fun n => ⟪u n, T v - μ • v⟫) atTop (𝓝 0) := fun v => by
      have h := hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ((A v : S) : Completion S)))
      rw [Submodule.inner_left_of_mem_orthogonal (hmemR v) hz] at h
      simpa only [Completion.inner_coe, hAv] using h
    obtain ⟨a, ha⟩ := hT.exists_tendsto μ u hCau hweak
    have hz' : z = (a : Completion S) :=
      tendsto_nhds_unique hu ((Completion.continuous_coe S).tendsto a |>.comp ha)
    have hAa : A a = 0 := ext_inner_right ℝ fun v => by
      rw [inner_zero_left, hAsym, hAv]
      exact tendsto_nhds_unique (ha.inner tendsto_const_nhds) (hweak v)
    rw [hz', Completion.inner_coe, real_inner_comm]
    exact hf a (sub_eq_zero.mp (by rw [← hAv]; exact hAa))
  obtain ⟨x, hx, hxf⟩ := mem_closure_iff_seq_limit.mp hfR
  choose w hw using fun n => Submodule.mem_map.mp (hx n)
  choose v hv using fun n => LinearMap.mem_range.mp (hw n).1
  have hAvf : Tendsto (fun n => A (v n)) atTop (𝓝 f) := by
    rw [tendsto_iff_dist_tendsto_zero] at hxf ⊢
    refine hxf.congr fun n => ?_
    rw [← (hw n).2, hv n]
    exact Completion.dist_eq (w n) f
  set K := LinearMap.ker A with hK
  have : FiniteDimensional ℝ K := hT.toRegularOperator.finiteDimensional_ker_sub μ
  choose p hp q hq hpq using fun n => K.exists_add_mem_mem_orthogonal (v n)
  have hAq : ∀ n, A (q n) = A (v n) := fun n => by
    rw [hpq n, map_add, LinearMap.mem_ker.mp (hp n), zero_add]
  obtain ⟨m, hm, hb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal μ
  have hqC : CauchySeq q := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hAvf.cauchySeq (m * ε) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 := hb _ (Submodule.sub_mem _ (hq i) (hq j))
    rw [← hAv, map_sub, hAq, hAq, ← dist_eq_norm (A (v i))] at h1
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (h1.trans_lt (hN i hi j hj)) hm.le
  have hweak : ∀ z, Tendsto (fun n => ⟪q n, T z - μ • z⟫) atTop (𝓝 ⟪f, z⟫) := fun z => by
    refine (hAvf.inner tendsto_const_nhds).congr fun n => ?_
    rw [← hAq n, hAsym, hAv]
  obtain ⟨a, ha⟩ := hT.exists_tendsto_source μ f q hqC hweak
  refine ⟨a, ?_, fun z hz => ?_⟩
  · refine ext_inner_right ℝ fun z => ?_
    rw [← hAv, hAsym, hAv]
    exact tendsto_nhds_unique (ha.inner tendsto_const_nhds) (hweak z)
  · refine tendsto_nhds_unique (ha.inner (𝕜 := ℝ) tendsto_const_nhds) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact (Submodule.inner_left_of_mem_orthogonal
      (mem_ker_sub_smul_iff.mpr hz) (hq n)).symm

/-- A shift of a solvable operator has a bounded inverse on the space itself. -/
theorem exists_bijective_sub : ∃ c : ℝ, ∃ C : ℝ,
    Function.Bijective (fun u => T u - c • u) ∧ ∀ u, ‖u‖ ≤ C * ‖T u - c • u‖ := by
  obtain ⟨c, hc⟩ := hT.toRegularOperator.exists_eigenspace_eq_bot
  obtain ⟨m, hm, hb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub hc
  have h0 : ∀ z, T z = c • z → z = 0 := fun z hz =>
    (Submodule.eq_bot_iff _).mp hc z (mem_eigenspace_toPMap_iff.mpr hz)
  refine ⟨c, m⁻¹, ⟨fun u v huv => sub_eq_zero.mp (h0 _ ?_), fun f => ?_⟩, fun u => ?_⟩
  · simp only [map_sub, smul_sub] at huv ⊢
    linear_combination (norm := abel) huv
  · obtain ⟨u, hu, -⟩ := hT.exists_apply_sub_eq c (f := f) fun z hz => by simp [h0 z hz]
    exact ⟨u, hu⟩
  · rw [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
    exact hb u

end SolvableOperator

end SpectralFlow
