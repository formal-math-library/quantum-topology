/-
The Fréchet space of smooth real forms as a type.
-/
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.SmoothFormTopology.Space
import Canon.Manifold.DeRham
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# The space of smooth real forms

The smooth real forms of a manifold with the smooth topology.  On a closed manifold and on its
powers they are a Baire space, hence barrelled.

## Main definitions

* `Manifold.FormSpace I X k`: the space.

## Main results

* `Manifold.FormSpace.continuous_eval`: the value at a point is continuous.
* `Manifold.FormSpace.tendsto_zero`, `Manifold.FormSpace.hasSum`: limits and series of forms from
  bounds on their derivatives in charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section General

variable {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] (k : ℕ)

/-- The **space of the smooth real forms** of degree `k` with the smooth topology. -/
def FormSpace : Type _ := smoothForms I X k

namespace FormSpace

instance : AddCommGroup (FormSpace I X k) := inferInstanceAs (AddCommGroup (smoothForms I X k))

instance : Module ℝ (FormSpace I X k) := inferInstanceAs (Module ℝ (smoothForms I X k))

instance : TopologicalSpace (FormSpace I X k) :=
  (smoothFormTopology I X ℝ k).induced Subtype.val

variable {I X k}

/-- Convergence in the space of forms is convergence in the smooth topology. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → FormSpace I X k} {η : FormSpace I X k} :
    Tendsto f l (𝓝 η) ↔
      Tendsto (fun i => (f i).1) l (@nhds _ (smoothFormTopology I X ℝ k) η.1) := by
  let : TopologicalSpace ((x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
    smoothFormTopology I X ℝ k
  exact (Topology.IsInducing.mk rfl : Topology.IsInducing
    (Subtype.val : FormSpace I X k → _)).tendsto_nhds_iff

/-- The values of forms are continuous. -/
theorem continuous_eval (y : X) (v : Fin k → TangentSpace I y) :
    Continuous fun η : FormSpace I X k => η.1 y v := by
  let : TopologicalSpace ((x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
    smoothFormTopology I X ℝ k
  refine Continuous.comp (g := fun η : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ => η y v) ?_
    continuous_induced_dom
  let S : Set (Set E) := {K | IsCompact K ∧ K ⊆ (extChartAt I y).target}
  have h1 : Continuous fun η : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ =>
      UniformOnFun.ofFun S
        (iteratedFDerivWithin ℝ 0 (formInChartB I y η) (extChartAt I y).target) :=
    continuous_iff_le_induced.2 (iInf_le_of_le y (iInf_le _ 0))
  have hp : extChartAt I y y ∈ ⋃₀ S :=
    ⟨{extChartAt I y y}, ⟨isCompact_singleton, singleton_subset_iff.2 (mem_extChartAt_target y)⟩,
      mem_singleton _⟩
  have h2 := ((UniformOnFun.uniformContinuous_eval_of_mem_sUnion _ S hp).continuous.comp
    h1).eval_const fun i : Fin 0 => i.elim0
  have key : ∀ (η : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (w : Fin k → E),
      formInChartB I y η (extChartAt I y y) w = (show E [⋀^Fin k]→L[ℝ] ℝ from η y) w := by
    intro η w
    rw [formInChart_apply, extChartAt_to_inv]
    exact congrArg (η y) (funext fun i => tangentCoordChange_self (mem_extChartAt_source y))
  exact ((continuous_eval_const (F := E [⋀^Fin k]→L[ℝ] ℝ) v).comp h2).congr fun η => key η v

end FormSpace

end General

namespace FormSpace

open SmoothForms

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {k : ℕ}

/-- The smooth forms of a manifold are a topological vector space, on a closed manifold a Baire
space. -/
private theorem of_eq {I : ModelWithCorners ℝ E E} (h : I = 𝓘(ℝ, E)) [IsManifold I ∞ X] :
    IsTopologicalAddGroup (FormSpace I X k) ∧ ContinuousSMul ℝ (FormSpace I X k) ∧
      (FiniteDimensional ℝ E → CompactSpace X → BaireSpace (FormSpace I X k)) := by
  subst h
  refine ⟨(SmoothForms.locallyConvexSpace (E := E) (X := X) (V := ℝ) (k := k)).1,
    (SmoothForms.locallyConvexSpace (E := E) (X := X) (V := ℝ) (k := k)).2.1, fun _ _ => ?_⟩
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ) :=
    smoothFormTopology 𝓘(ℝ, E) X ℝ k
  have h := (SmoothForms.baireSpace_subtype (E := E) (X := X) (V := ℝ) (k := k) (fun _ => True)
    fun _ _ _ _ => trivial).1
  let e : {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ //
      IsSmoothForm 𝓘(ℝ, E) η ∧ True} ≃ₜ FormSpace 𝓘(ℝ, E) X k :=
    { toFun := fun η => ⟨η.1, η.2.1⟩
      invFun := fun η => ⟨η.1, η.2, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact e.baireSpace

variable [IsManifold 𝓘(ℝ, E) ∞ X]

instance : IsTopologicalAddGroup (FormSpace 𝓘(ℝ, E) X k) := (of_eq rfl).1

instance : ContinuousSMul ℝ (FormSpace 𝓘(ℝ, E) X k) := (of_eq rfl).2.1

instance [FiniteDimensional ℝ E] [CompactSpace X] : BaireSpace (FormSpace 𝓘(ℝ, E) X k) :=
  (of_eq rfl).2.2 inferInstance inferInstance

/-! ### Convergence -/

/-- Forms tend to zero as soon as the derivatives in charts do so uniformly on compact sets. -/
theorem tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → FormSpace 𝓘(ℝ, E) X k}
    (h : ∀ (x₀ : X) (j : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt 𝓘(ℝ, E) x₀).target →
      ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i, ∀ p ∈ K, ‖chartDeriv (f i).1 x₀ j p‖ ≤ b i) :
    Tendsto f l (𝓝 0) := by
  refine tendsto_iff.2 (SmoothForms.tendsto_nhds_iff.2 fun x₀ j K hK hKs => ?_)
  obtain ⟨b, hb, hf⟩ := h x₀ j K hK hKs
  refine tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  filter_upwards [hb.eventually_lt_const hε] with i hi p hp
  have h0 : chartDeriv (0 : FormSpace 𝓘(ℝ, E) X k).1 x₀ j p = 0 := by
    have := SmoothForms.chartDeriv_smul 0 (0 : FormSpace 𝓘(ℝ, E) X k).2 x₀ j (hKs hp)
    rw [zero_smul] at this
    exact this.trans (zero_smul ℝ (chartDeriv (0 : FormSpace 𝓘(ℝ, E) X k).1 x₀ j p))
  rw [h0, dist_zero_left]
  exact (hf i p hp).trans_lt hi

/-- A series of forms on a closed manifold converges as soon as its derivatives in charts converge
absolutely and uniformly on compact sets and it converges at every point. -/
theorem hasSum [FiniteDimensional ℝ E] [CompactSpace X] {Λ : Type*}
    {f : Λ → FormSpace 𝓘(ℝ, E) X k} {η : FormSpace 𝓘(ℝ, E) X k}
    (h : ∀ (x₀ : X) (j : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt 𝓘(ℝ, E) x₀).target →
      ∃ b : Λ → ℝ, Summable b ∧ ∀ l, ∀ p ∈ K, ‖chartDeriv (f l).1 x₀ j p‖ ≤ b l)
    (hs : ∀ x v, HasSum (fun l => (f l).1 x v) (η.1 x v)) : HasSum f η := by
  let : UniformSpace (FormSpace 𝓘(ℝ, E) X k) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (FormSpace 𝓘(ℝ, E) X k) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (FormSpace 𝓘(ℝ, E) X k) := SmoothForms.completeSpace
  let J : FormSpace 𝓘(ℝ, E) X k →ₗ[ℝ] ∀ i : Piece E X, C(i.carrier, i.Value ℝ k) := jets E X ℝ k
  have hJ : Topology.IsInducing J := isInducing_jets
  have hJu : IsUniformInducing J := AddMonoidHom.isUniformInducing_of_isInducing hJ
  have hsum : Summable fun l => J (f l) := by
    refine Pi.summable.2 fun i => ?_
    obtain ⟨b, hb, hfb⟩ := h i.1 i.2.2 i.2.1.1 i.2.1.2.1 i.2.1.2.2
    refine Summable.of_norm_bounded hb.abs fun l => ?_
    exact (ContinuousMap.norm_le _ (abs_nonneg _)).2 fun p => (hfb l p p.2).trans (le_abs_self _)
  have hf : Summable f := by
    rw [summable_iff_cauchySeq_finset] at hsum ⊢
    refine (hJu.cauchy_map_iff (F := map (fun s : Finset Λ => ∑ l ∈ s, f l) atTop)).1 ?_
    rw [map_map]
    simpa only [Function.comp_def, map_sum, CauchySeq] using hsum
  suffices h : η = ∑' l, f l by
    rw [h]
    exact hf.hasSum
  refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => (hs x v).unique ?_)
  let e : FormSpace 𝓘(ℝ, E) X k →+ ℝ :=
    { toFun := fun ζ => ζ.1 x v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact hf.hasSum.map e (continuous_eval x v)

/-! ### Powers of a manifold -/

/-- A power of the model space is a model space. -/
private theorem pi_self (m : ℕ) :
    (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℝ, E)) = 𝓘(ℝ, Fin m → E) := by
  refine ModelWithCorners.ext rfl rfl ?_ ?_ <;> exact Set.ext fun x => by simp [ModelWithCorners.pi]

variable {m : ℕ}

instance : IsTopologicalAddGroup
    (FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℝ, E)) (Fin m → X) k) :=
  (@of_eq (Fin m → E) _ _ (Fin m → X) _ (piChartedSpace (fun _ : Fin m => E) fun _ => X) k _
    (pi_self m) (isManifold_pi _ _)).1

instance : ContinuousSMul ℝ
    (FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℝ, E)) (Fin m → X) k) :=
  (@of_eq (Fin m → E) _ _ (Fin m → X) _ (piChartedSpace (fun _ : Fin m => E) fun _ => X) k _
    (pi_self m) (isManifold_pi _ _)).2.1

instance [FiniteDimensional ℝ E] [CompactSpace X] : BaireSpace
    (FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℝ, E)) (Fin m → X) k) :=
  (@of_eq (Fin m → E) _ _ (Fin m → X) _ (piChartedSpace (fun _ : Fin m => E) fun _ => X) k _
    (pi_self m) (isManifold_pi _ _)).2.2 inferInstance inferInstance

end FormSpace

end Manifold
