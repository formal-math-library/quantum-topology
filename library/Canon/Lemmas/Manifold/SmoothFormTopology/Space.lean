/-
The Fréchet space of smooth forms.
-/
import Canon.Lemmas.Manifold.SmoothFormTopology.Complete
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# The Fréchet space of smooth forms

With the smooth topology the smooth forms of a manifold without boundary are a locally convex
topological vector space; on a closed manifold it is first countable and complete, so that it is a
Fréchet space.

## Main definitions

* `Manifold.SmoothForms.smoothForms E X V k`: the smooth forms among all forms.

## Main results

* `Manifold.SmoothForms.locallyConvexSpace`: the smooth forms are a locally convex space.
* `Manifold.SmoothForms.firstCountableTopology`, `Manifold.SmoothForms.completeSpace`: on a closed
  manifold this space is first countable and complete.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Manifold.SmoothForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

variable (E X V k) in
/-- The smooth forms among all forms. -/
def smoothForms : Submodule ℝ ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) where
  carrier := {η | IsSmoothForm 𝓘(ℝ, E) η}
  add_mem' h h' := h.add h'
  zero_mem' := isSmoothForm_zero
  smul_mem' r _ h := h.const_smul r

/-- The derivatives of smooth forms in a chart add. -/
theorem chartDeriv_add {η η' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm 𝓘(ℝ, E) η) (hη' : IsSmoothForm 𝓘(ℝ, E) η') (x₀ : X) (j : ℕ) {p : E}
    (hp : p ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    chartDeriv (η + η') x₀ j p = chartDeriv η x₀ j p + chartDeriv η' x₀ j p := by
  rw [chartDeriv, formInChart_add]
  exact iteratedFDerivWithin_add_apply
    (((hη x₀).contDiffWithinAt hp).of_le (by exact_mod_cast le_top))
    (((hη' x₀).contDiffWithinAt hp).of_le (by exact_mod_cast le_top))
    (isOpen_extChartAt_target x₀).uniqueDiffOn hp

/-- The derivatives of a smooth form in a chart scale. -/
theorem chartDeriv_smul (r : ℝ) {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm 𝓘(ℝ, E) η) (x₀ : X) (j : ℕ) {p : E}
    (hp : p ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    chartDeriv (r • η) x₀ j p = r • chartDeriv η x₀ j p := by
  rw [chartDeriv, formInChart_smul]
  exact iteratedFDerivWithin_const_smul_apply
    (((hη x₀).contDiffWithinAt hp).of_le (by exact_mod_cast le_top))
    (isOpen_extChartAt_target x₀).uniqueDiffOn hp

variable (E X) in
/-- Compact sets of coordinates with an order of derivatives. -/
def Piece : Type _ :=
  Σ x₀ : X, {K : Set E // IsCompact K ∧ K ⊆ (extChartAt 𝓘(ℝ, E) x₀).target} × ℕ

/-- The compact set of a piece. -/
def Piece.carrier (i : Piece E X) : Set E := i.2.1.1

instance (i : Piece E X) : CompactSpace i.carrier := isCompact_iff_compactSpace.1 i.2.1.2.1

variable (V k) in
/-- The values of the derivatives on a piece. -/
abbrev Piece.Value (i : Piece E X) : Type _ :=
  ContinuousMultilinearMap ℝ (fun _ : Fin i.2.2 => E) (E [⋀^Fin k]→L[ℝ] V)

variable (E X V k) in
/-- The derivatives of smooth forms on all pieces. -/
def jets : smoothForms E X V k →ₗ[ℝ] ∀ i : Piece E X, C(i.carrier, i.Value V k) where
  toFun η i := ⟨fun p => chartDeriv η.1 i.1 i.2.2 p,
    (((η.2 i.1).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      (isOpen_extChartAt_target _).uniqueDiffOn).mono i.2.1.2.2).comp_continuous
        continuous_subtype_val Subtype.prop⟩
  map_add' η η' := funext fun i => ContinuousMap.ext fun p =>
    chartDeriv_add η.2 η'.2 i.1 i.2.2 (i.2.1.2.2 p.2)
  map_smul' r η := funext fun i => ContinuousMap.ext fun p =>
    chartDeriv_smul r η.2 i.1 i.2.2 (i.2.1.2.2 p.2)

/-- The smooth topology on the smooth forms is induced by their derivatives on all pieces. -/
theorem isInducing_jets : letI := smoothFormTopology 𝓘(ℝ, E) X V k
    Topology.IsInducing (jets E X V k) := by
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) :=
    smoothFormTopology 𝓘(ℝ, E) X V k
  have hiff : ∀ (l : Filter (smoothForms E X V k)) (η : smoothForms E X V k),
      Tendsto (jets E X V k) l (𝓝 (jets E X V k η)) ↔ Tendsto Subtype.val l (𝓝 η.1) := by
    intro l η
    rw [tendsto_nhds_iff, FloerAnalysis.PathSpace.tendsto_pi_iff_tendstoUniformly
      (B := fun i : Piece E X => i.carrier) (G := fun i : Piece E X => i.Value V k)]
    simp only [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact ⟨fun h x₀ j K hK hKs => h ⟨x₀, ⟨K, hK, hKs⟩, j⟩, fun h i =>
      h i.1 i.2.2 i.2.1.1 i.2.1.2.1 i.2.1.2.2⟩
  refine Topology.isInducing_iff_nhds.2 fun η => le_antisymm ?_ ?_
  · exact tendsto_iff_comap.1 ((hiff _ η).2 continuous_subtype_val.continuousAt)
  · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
    exact (hiff _ η).1 tendsto_comap

/-- The continuous functions on a compact space are a locally convex space. -/
private theorem locallyConvexSpace_continuousMap {K G : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup G] [NormedSpace ℝ G] : LocallyConvexSpace ℝ C(K, G) :=
  NormedSpace.toLocallyConvexSpace

/-- **The smooth forms are a locally convex space** for the smooth topology. -/
theorem locallyConvexSpace : letI := smoothFormTopology 𝓘(ℝ, E) X V k
    IsTopologicalAddGroup (smoothForms E X V k) ∧ ContinuousSMul ℝ (smoothForms E X V k) ∧
      LocallyConvexSpace ℝ (smoothForms E X V k) := by
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) :=
    smoothFormTopology 𝓘(ℝ, E) X V k
  have h := (isInducing_jets (E := E) (X := X) (V := V) (k := k)).eq_induced
  have h1 : ∀ i : Piece E X, LocallyConvexSpace ℝ C(i.carrier, i.Value V k) := fun i =>
    locallyConvexSpace_continuousMap (K := i.carrier) (G := i.Value V k)
  have h2 : LocallyConvexSpace ℝ (∀ i : Piece E X, C(i.carrier, i.Value V k)) :=
    Pi.locallyConvexSpace
  rw [h]
  exact ⟨topologicalAddGroup_induced _, continuousSMul_induced _, LocallyConvexSpace.induced _⟩

/-- On a closed manifold the smooth forms are first countable. -/
theorem firstCountableTopology [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace X] :
    letI := smoothFormTopology 𝓘(ℝ, E) X V k
    FirstCountableTopology (smoothForms E X V k) := by
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) :=
    smoothFormTopology 𝓘(ℝ, E) X V k
  have h := (baireSpace_subtype (E := E) (X := X) (V := V) (k := k) (fun _ => True)
    fun _ _ _ _ => trivial).2
  let e : smoothForms E X V k → {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V //
      IsSmoothForm 𝓘(ℝ, E) η ∧ True} := fun η => ⟨η.1, η.2, trivial⟩
  have he : Topology.IsInducing e := Topology.IsInducing.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsInducing.subtypeVal
  exact he.firstCountableTopology

/-- A small summand moves a point a little. -/
private theorem dist_add_lt_of_dist_zero_lt {G : Type*} [SeminormedAddCommGroup G] {a b : G}
    {ε : ℝ} (h : dist 0 a < ε) : dist b (a + b) < ε := by
  rwa [add_comm, dist_self_add_right, ← dist_zero_left]

/-- **The smooth forms of a closed manifold are complete**, so that they are a Fréchet space. -/
theorem completeSpace [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace X] :
    letI := smoothFormTopology 𝓘(ℝ, E) X V k
    haveI := (locallyConvexSpace (E := E) (X := X) (V := V) (k := k)).1
    @CompleteSpace (smoothForms E X V k) (IsTopologicalAddGroup.rightUniformSpace _) := by
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) :=
    smoothFormTopology 𝓘(ℝ, E) X V k
  have hg := (locallyConvexSpace (E := E) (X := X) (V := V) (k := k)).1
  let : UniformSpace (smoothForms E X V k) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (smoothForms E X V k) := isUniformAddGroup_of_addCommGroup
  have : FirstCountableTopology (smoothForms E X V k) := firstCountableTopology
  have : (uniformity (smoothForms E X V k)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  obtain ⟨t, r, hr, hcov⟩ := FloerAnalysis.PathSpace.exists_finite_cover (E := E) (X := X)
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : Tendsto (fun q : ℕ × ℕ => ((u q.2 - u q.1 : smoothForms E X V k) :
      (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V)) atTop (𝓝 0) := by
    have h2 := cauchySeq_iff_tendsto.1 hu
    rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at h2
    exact (continuous_subtype_val.tendsto _).comp h2
  have h0 : ∀ x j, ∀ p ∈ (extChartAt 𝓘(ℝ, E) x).target,
      chartDeriv (0 : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) x j p = 0 :=
    fun x j p hp => by
      have := chartDeriv_smul 0 (isSmoothForm_zero (I := 𝓘(ℝ, E)) (M := X) (V := V) (k := k)) x j hp
      rw [zero_smul] at this
      exact this.trans (zero_smul ℝ
        (chartDeriv (0 : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) x j p))
  obtain ⟨η, hηs, hη, -⟩ := exists_limit_of_cauchy hcov (F := fun n => (u n).1) (fun n => (u n).2)
    fun x hx j => uniformCauchySeqOn_deriv_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (tendstoUniformlyOn_deriv_iff.1
        (tendsto_nhds_iff.1 h1 x j _ (isCompact_closedBall _ _) (hr x hx)) ε hε)
      refine ⟨max N.1 N.2, fun m hm n hn p hp => ?_⟩
      have h2 := hN (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩ p hp
      have h3 := chartDeriv_add (u n - u m).2 (u m).2 x j (hr x hx hp)
      rw [show ((u n - u m).1 + (u m).1) = (u n).1 from
        congrArg Subtype.val (sub_add_cancel (u n) (u m))] at h3
      rw [h0 x j p (hr x hx hp)] at h2
      rw [h3]
      exact dist_add_lt_of_dist_zero_lt
        (G := ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V)) h2
  exact ⟨⟨η, hηs⟩, tendsto_subtype_rng.2 hη⟩

end Manifold.SmoothForms
