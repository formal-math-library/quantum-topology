import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.Other.Proofs.TQFT.Extended.SubmanifoldChart

/-!
# Members of fibrewise submanifolds

At every parameter a fibrewise submanifold of a finite-dimensional bundle cuts out a submanifold:
near each point it is the graph over the tangent space there.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.isSubmanifold_fibre`.
-/

open Set
open scoped ContDiff

namespace Canon.Bordism

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- The members of a fibrewise submanifold are submanifolds. -/
theorem IsFibrewiseSubmanifold.isSubmanifold_fibre (hS : IsFibrewiseSubmanifold d S) (t : P) :
    IsSubmanifold d {e | (e, t) ∈ S} := by
  intro x hx
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, t) ∈ S} x) with hT
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  set π : E →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, σ, hO, hW, hxW, hσ, hval, huniq⟩ := hS.exists_graph (p := (x, t)) hx hT π hπ
  have hd : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ T := by
    rw [Module.finrank_fin_fun, hT]
    exact (hS.finrank_span_tangentConeAt (p := (x, t)) hx).symm
  let φ : (Fin d → ℝ) ≃L[ℝ] T := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let f : (Fin d → ℝ) → E := fun z ↦ σ (φ z, t)
  let D : Set (Fin d → ℝ) := {z | (φ z, t) ∈ O}
  have hDo : IsOpen D := hO.preimage (φ.continuous.prodMk continuous_const)
  have hf : ContDiffOn ℝ ∞ f D := fun z hz ↦
    (ContDiffAt.comp (g := fun y ↦ σ (y, t)) z (hσ.1 (φ z, t) hz)
      φ.contDiff.contDiffAt).contDiffWithinAt
  let D' : Set (Fin d → ℝ) := D ∩ f ⁻¹' {e | (e, t) ∈ W}
  let co : E → Fin d → ℝ := fun e ↦ φ.symm (π e)
  have hco : ContDiff ℝ ∞ co := φ.symm.contDiff.comp π.contDiff
  have hW' : IsOpen {e : E | (e, t) ∈ W} := hW.preimage (Continuous.prodMk_left t)
  have hD' : IsOpen D' := hf.continuousOn.isOpen_inter_preimage hDo hW'
  have hback : ∀ e, (e, t) ∈ W → (e, t) ∈ S → co e ∈ D ∧ f (co e) = e := fun e he heS ↦ by
    simpa [D, f, co] using huniq (e, t) he heS
  have hfor : ∀ z ∈ D, (f z, t) ∈ S ∧ co (f z) = z := fun z hz ↦ by
    refine ⟨(hval _ hz).1, ?_⟩
    show φ.symm (π (σ (φ z, t))) = z
    rw [(hval _ hz).2, φ.symm_apply_apply]
  refine ⟨{
    domain := D'
    source := {e | (e, t) ∈ W} ∩ co ⁻¹' D'
    param := f
    coord := co
    isOpen_domain := hD'
    isOpen_source := hW'.inter (hD'.preimage hco.continuous)
    contDiffOn_param := hf.mono inter_subset_left
    contDiffOn_coord := hco.contDiffOn
    param_mem := fun z hz ↦ ⟨(hfor z hz.1).1, hz.2, show co (f z) ∈ D' by rwa [(hfor z hz.1).2]⟩
    coord_mem := fun e he ↦ he.2
    coord_param := fun z hz ↦ (hfor z hz.1).2
    param_coord := fun e he ↦ (hback e he.2.1 he.1).2 }, hxW, ?_, ?_⟩
  · exact (hback x hxW hx).1
  · show (f (co x), t) ∈ W
    rw [(hback x hxW hx).2]
    exact hxW

end Canon.Bordism
