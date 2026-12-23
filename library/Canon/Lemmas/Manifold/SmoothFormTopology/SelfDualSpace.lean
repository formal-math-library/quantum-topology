/-
The Fréchet space of smooth self-dual two-forms of a four-manifold.
-/
import Canon.Lemmas.Manifold.SmoothFormTopology.Complete
import Canon.Lemmas.Manifold.SpincFour.Operator.Forms

/-!
# The space of smooth self-dual two-forms

The smooth self-dual two-forms of an oriented Riemannian four-manifold form a topological vector
space for the smooth topology, and on a closed manifold a first countable Baire space.  It is the
space of perturbations of the Seiberg-Witten equations.

## Main definitions

* `Manifold.SelfDualForms g o`: this space.

## Main results

* `Manifold.SelfDualForms.tendsto_nhds_iff`: convergence is that of all derivatives in the charts.
* `Manifold.SelfDualForms.dense_subtype`: it is the space of the smooth self-dual forms with the
  topology induced from the smooth topology on all forms.
-/

open Module Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)

/-- The smooth self-dual two-forms among all two-forms. -/
def selfDualFormsSubmodule :
    Submodule ℝ ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) where
  carrier := {η | IsSmoothForm (𝓡 4) η ∧ IsSelfDual g o η}
  add_mem' := fun {η η'} hη hη' => ⟨hη.1.add hη'.1,
    (map_add (hodgeStar g o 2) η η').trans (congrArg₂ (· + ·) hη.2 hη'.2)⟩
  zero_mem' := ⟨isSmoothForm_zero, map_zero _⟩
  smul_mem' := fun r η hη => ⟨hη.1.const_smul r,
    (map_smul (hodgeStar g o 2) r η).trans (congrArg (r • ·) hη.2)⟩

/-- The smooth self-dual two-forms as a space of their own, to carry the smooth topology. -/
def SelfDualForms : Type _ := selfDualFormsSubmodule g o

namespace SelfDualForms

/-- The smooth self-dual forms are an additive group. -/
instance : AddCommGroup (SelfDualForms g o) :=
  inferInstanceAs (AddCommGroup (selfDualFormsSubmodule g o))

/-- The smooth self-dual forms are a real vector space. -/
instance : Module ℝ (SelfDualForms g o) :=
  inferInstanceAs (Module ℝ (selfDualFormsSubmodule g o))

variable {g o}

/-- The form underlying a point of the space. -/
def form : SelfDualForms g o →ₗ[ℝ] ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (selfDualFormsSubmodule g o).subtype

/-- The underlying form is smooth. -/
theorem isSmooth (η : SelfDualForms g o) : IsSmoothForm (𝓡 4) (form η) :=
  (η : selfDualFormsSubmodule g o).2.1

/-- The underlying form is self-dual. -/
theorem isSelfDual (η : SelfDualForms g o) : IsSelfDual g o (form η) :=
  (η : selfDualFormsSubmodule g o).2.2

variable (g o) in
/-- The smooth topology on the smooth self-dual forms. -/
instance : TopologicalSpace (SelfDualForms g o) :=
  TopologicalSpace.induced form (smoothFormTopology (𝓡 4) M ℝ 2)

/-- Convergence is that of the forms in the smooth topology. -/
theorem tendsto_nhds {α : Type*} {l : Filter α} {F : α → SelfDualForms g o}
    {η : SelfDualForms g o} :
    Tendsto F l (𝓝 η) ↔
      Tendsto (fun a => form (F a)) l (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) (form η)) := by
  let _ : TopologicalSpace ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
    smoothFormTopology (𝓡 4) M ℝ 2
  exact (Topology.IsInducing.induced (form (g := g) (o := o))).tendsto_nhds_iff

/-- **Convergence of self-dual forms** is uniform convergence of all derivatives on compact subsets
of the charts. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {F : α → SelfDualForms g o}
    {η : SelfDualForms g o} :
    Tendsto F l (𝓝 η) ↔
      ∀ (x₀ : M) (j : ℕ) (K : Set E4), IsCompact K → K ⊆ (extChartAt (𝓡 4) x₀).target →
        TendstoUniformlyOn (fun a => SmoothForms.chartDeriv (form (F a)) x₀ j)
          (SmoothForms.chartDeriv (form η) x₀ j) l K :=
  tendsto_nhds.trans SmoothForms.tendsto_nhds_iff

/-- The derivatives of a smooth self-dual form in a chart add. -/
theorem chartDeriv_add (η η' : SelfDualForms g o) (x₀ : M) (j : ℕ) {p : E4}
    (hp : p ∈ (extChartAt (𝓡 4) x₀).target) :
    SmoothForms.chartDeriv (form (η + η')) x₀ j p =
      SmoothForms.chartDeriv (form η) x₀ j p + SmoothForms.chartDeriv (form η') x₀ j p := by
  rw [map_add, SmoothForms.chartDeriv, formInChart_add]
  exact iteratedFDerivWithin_add_apply
    ((η.isSmooth x₀).contDiffWithinAt hp |>.of_le (by exact_mod_cast le_top))
    ((η'.isSmooth x₀).contDiffWithinAt hp |>.of_le (by exact_mod_cast le_top))
    (isOpen_extChartAt_target x₀).uniqueDiffOn hp

/-- The derivatives of a smooth self-dual form in a chart scale. -/
theorem chartDeriv_smul (r : ℝ) (η : SelfDualForms g o) (x₀ : M) (j : ℕ) {p : E4}
    (hp : p ∈ (extChartAt (𝓡 4) x₀).target) :
    SmoothForms.chartDeriv (form (r • η)) x₀ j p = r • SmoothForms.chartDeriv (form η) x₀ j p := by
  rw [map_smul, SmoothForms.chartDeriv, formInChart_smul]
  exact iteratedFDerivWithin_const_smul_apply
    ((η.isSmooth x₀).contDiffWithinAt hp |>.of_le (by exact_mod_cast le_top))
    (isOpen_extChartAt_target x₀).uniqueDiffOn hp

/-- A product `r • f` near `r₀ • f₀`. -/
theorem dist_smul_lt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f f₀ : G}
    {r r₀ C ε : ℝ} (hε : 0 < ε) (hf₀ : ‖f₀‖ ≤ C) (hr : |r - r₀| < min 1 (ε / 2 / (|C| + 1)))
    (hf : dist f₀ f < ε / 2 / (|r₀| + 1)) : dist (r₀ • f₀) (r • f) < ε := by
  have hB : 0 < |r₀| + 1 := by positivity
  have hr1 : |r| ≤ |r₀| + 1 := by
    linarith [abs_sub_abs_le_abs_sub r r₀, hr.trans_le (min_le_left _ _)]
  rw [dist_eq_norm] at hf ⊢
  rw [show r₀ • f₀ - r • f = (r₀ - r) • f₀ + r • (f₀ - f) by rw [sub_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
  calc |r - r₀| * ‖f₀‖ + |r| * ‖f₀ - f‖
      ≤ ε / 2 / (|C| + 1) * (|C| + 1) + (|r₀| + 1) * ‖f₀ - f‖ :=
        add_le_add (mul_le_mul (hr.le.trans (min_le_right _ _))
          (hf₀.trans (by linarith [le_abs_self C])) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hr1 (norm_nonneg _))
    _ < ε / 2 / (|C| + 1) * (|C| + 1) + (|r₀| + 1) * (ε / 2 / (|r₀| + 1)) :=
        add_lt_add_right (mul_lt_mul_of_pos_left hf hB) _
    _ = ε := by rw [div_mul_cancel₀ _ (by positivity), mul_div_cancel₀ _ hB.ne', add_halves]

/-- Sums of nearby points are nearby. -/
theorem dist_add_lt {G : Type*} [SeminormedAddCommGroup G] {a b c d : G} {ε : ℝ}
    (h₁ : dist a c < ε / 2) (h₂ : dist b d < ε / 2) : dist (a + b) (c + d) < ε :=
  (dist_add_add_le a b c d).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

/-- Addition is continuous. -/
instance : ContinuousAdd (SelfDualForms g o) where
  continuous_add := continuous_iff_continuousAt.2 fun q => tendsto_nhds_iff.2 fun x₀ j K hK hKs => by
    refine SmoothForms.tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
    have h1 := SmoothForms.tendstoUniformlyOn_deriv_iff.1
      (tendsto_nhds_iff.1 (continuous_fst.continuousAt (x := q)) x₀ j K hK hKs) (ε / 2) (half_pos hε)
    have h2 := SmoothForms.tendstoUniformlyOn_deriv_iff.1
      (tendsto_nhds_iff.1 (continuous_snd.continuousAt (x := q)) x₀ j K hK hKs) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with a ha hb p hp
    rw [chartDeriv_add _ _ x₀ j (hKs hp), chartDeriv_add _ _ x₀ j (hKs hp)]
    exact dist_add_lt (G := ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) (E4 [⋀^Fin 2]→L[ℝ] ℝ))
      (ha p hp) (hb p hp)

/-- Scalar multiplication is continuous. -/
instance : ContinuousSMul ℝ (SelfDualForms g o) where
  continuous_smul := continuous_iff_continuousAt.2 fun q => tendsto_nhds_iff.2 fun x₀ j K hK hKs => by
    refine SmoothForms.tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (((q.2.isSmooth x₀).continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
        (isOpen_extChartAt_target x₀).uniqueDiffOn).mono hKs)
    have hr : ∀ᶠ a in 𝓝 q, dist a.1 q.1 < min 1 (ε / 2 / (|C| + 1)) :=
      continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds q.1 (lt_min one_pos (by positivity)))
    have h2 := SmoothForms.tendstoUniformlyOn_deriv_iff.1
      (tendsto_nhds_iff.1 (continuous_snd.continuousAt (x := q)) x₀ j K hK hKs) (ε / 2 / (|q.1| + 1))
        (by positivity)
    filter_upwards [hr, h2] with a hr hd p hp
    rw [chartDeriv_smul _ _ x₀ j (hKs hp), chartDeriv_smul _ _ x₀ j (hKs hp)]
    exact dist_smul_lt (G := ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) (E4 [⋀^Fin 2]→L[ℝ] ℝ))
      hε (hC p hp) hr (hd p hp)

/-- The space is a topological group. -/
instance : IsTopologicalAddGroup (SelfDualForms g o) where
  continuous_neg := by simpa using continuous_const_smul (T := SelfDualForms g o) (-1 : ℝ)

/-- Self-duality passes to pointwise limits. -/
theorem isSelfDual_of_tendsto {F : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hlim : ∀ x, Tendsto (fun n => (show E4 [⋀^Fin 2]→L[ℝ] ℝ from F n x)) atTop
      (𝓝 (show E4 [⋀^Fin 2]→L[ℝ] ℝ from η x)))
    (hF : ∀ n, IsSelfDual g o (F n)) : IsSelfDual g o η := by
  have := FloerAnalysis.SmoothAscoli.finiteDimensional_cmm (E := E4) (F := ℝ) 2
  have : FiniteDimensional ℝ (E4 [⋀^Fin 2]→L[ℝ] ℝ) := FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E4) (F := ℝ)
      (ι := Fin 2)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  refine funext fun x => (mem_selfDualSubmodule_iff η x).1 ?_
  have hcl : ∀ s : Submodule ℝ (E4 [⋀^Fin 2]→L[ℝ] ℝ), IsClosed (s : Set (E4 [⋀^Fin 2]→L[ℝ] ℝ)) :=
    fun s => Submodule.closed_of_finiteDimensional s
  exact (hcl (selfDualSubmodule g o x)).mem_of_tendsto (hlim x)
    (Eventually.of_forall fun n => (mem_selfDualSubmodule_iff (F n) x).2 (congrFun (hF n) x))

/-- On a closed manifold the space is a Baire space. -/
instance [CompactSpace M] : BaireSpace (SelfDualForms g o) :=
  (SmoothForms.baireSpace_subtype (IsSelfDual g o) fun _ _ => isSelfDual_of_tendsto).1

/-- On a closed manifold the space is first countable. -/
instance [CompactSpace M] : FirstCountableTopology (SelfDualForms g o) :=
  (SmoothForms.baireSpace_subtype (IsSelfDual g o) fun _ _ => isSelfDual_of_tendsto).2

/-- A dense set of the space is dense among the smooth self-dual forms with the topology induced
from the smooth topology on all forms. -/
theorem dense_subtype {P : ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) → Prop}
    (h : Dense {η : SelfDualForms g o | P (form η)}) :
    @Dense {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ //
        IsSmoothForm (𝓡 4) η ∧ IsSelfDual g o η}
      (TopologicalSpace.induced Subtype.val (smoothFormTopology (𝓡 4) M ℝ 2)) {η | P η.1} :=
  h

end SelfDualForms

end Manifold
