import Canon.Manifold.TangentFraming
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuous trivialisations of the tangent bundle are framings

A continuous family of linear isomorphisms from `ℝⁿ` onto the tangent spaces has a continuous
inverse, because inversion of matrices is continuous, so it is a framing.

## Main results

* `Manifold.IsTangentFraming.of_continuous`
-/

open scoped Manifold ContDiff Topology

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- A continuous trivialisation of the tangent bundle by linear isomorphisms is a framing: in a
local trivialisation the inverse is given by the inverse matrices. -/
theorem IsTangentFraming.of_continuous
    (h : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) : IsTangentFraming F := by
  refine ⟨h, ?_⟩
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀.proj with he
  have hx₀ : x₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀.proj
  let A : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun p =>
    LinearMap.toContinuousLinearMap ((e.linearMapAt ℝ p).comp (F p).toLinearMap)
  have hA_apply : ∀ p ∈ e.baseSet, ∀ v, A p v = (e ⟨p, F p v⟩).2 := by
    intro p hp v
    show e.linearMapAt ℝ p (F p v) = _
    rw [e.coe_linearMapAt_of_mem hp]
  have hA : ContinuousOn A e.baseSet := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h2 : Continuous fun p : M => (⟨p, F p v⟩ : TangentBundle I M) :=
      h.comp (continuous_id.prodMk continuous_const)
    have h1 : ContinuousOn (fun p : M => (e ⟨p, F p v⟩).2) e.baseSet :=
      continuous_snd.comp_continuousOn
        (e.continuousOn.comp h2.continuousOn fun p hp => e.mem_source.2 hp)
    exact h1.congr fun p hp => hA_apply p hp v
  have hinj : ∀ p ∈ e.baseSet, Function.Injective (A p) := by
    intro p hp v w hvw
    rw [hA_apply p hp, hA_apply p hp] at hvw
    have h3 : e ⟨p, F p v⟩ = e ⟨p, F p w⟩ := by
      refine Prod.ext ?_ hvw
      rw [e.coe_fst (e.mem_source.2 hp), e.coe_fst (e.mem_source.2 hp)]
    have h4 := e.injOn (e.mem_source.2 hp) (e.mem_source.2 hp) h3
    exact (F p).injective (Bundle.TotalSpace.mk_inj.1 h4)
  have hinv : ∀ p ∈ e.baseSet, (A p).IsInvertible := fun p hp =>
    ⟨(LinearEquiv.ofInjectiveEndo (A p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
      (hinj p hp)).toContinuousLinearEquiv, by ext v; rfl⟩
  have hsymm : ∀ x : TangentBundle I M, x.proj ∈ e.baseSet →
      (A x.proj).inverse (e x).2 = (F x.proj).symm x.2 := by
    intro x hx
    rw [(hinv _ hx).inverse_apply_eq, hA_apply _ hx, LinearEquiv.apply_symm_apply]
  have hcont : ContinuousAt
      (fun x : TangentBundle I M => (x.proj, (A x.proj).inverse (e x).2)) x₀ := by
    have hp : ContinuousAt (fun x : TangentBundle I M => x.proj) x₀ :=
      (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) (TangentSpace I)).continuousAt
    have hAp : ContinuousAt (fun x : TangentBundle I M => A x.proj) x₀ :=
      ContinuousAt.comp (f := fun x : TangentBundle I M => x.proj)
        (hA.continuousAt (e.open_baseSet.mem_nhds hx₀)) hp
    have hI : ContinuousAt (fun x : TangentBundle I M => (A x.proj).inverse) x₀ :=
      ContinuousAt.comp (f := fun x : TangentBundle I M => A x.proj)
        (g := ContinuousLinearMap.inverse)
        ((hinv _ hx₀).contDiffAt_map_inverse (n := 0)).continuousAt hAp
    have he2 : ContinuousAt (fun x : TangentBundle I M => (e x).2) x₀ :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hx₀))).snd
    exact hp.prodMk (hI.clm_apply he2)
  refine hcont.congr ?_
  filter_upwards [e.open_source.mem_nhds (e.mem_source.2 hx₀)] with x hx
  rw [hsymm x (e.mem_source.1 hx)]

end Manifold
