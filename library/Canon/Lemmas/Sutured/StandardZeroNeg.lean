/-
Standard zeros of a field and of its negative.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Sutured.Diagram

/-!
# Standard zeros of the negative field

Where a field has a standard zero of index `k`, the negative field has one of index `3 - k`: the
coordinates are taken in the opposite order and moved into the open half-space.

## Main results

* `Sutured.HasStandardZero.neg`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The negative of a field has a standard zero of index `3 - k` where the field has one of index
`k`. -/
theorem HasStandardZero.neg {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : M} {k : ℕ} (hk : k ≤ 3)
    (h : HasStandardZero w p k) : HasStandardZero (fun q => -w q) p (3 - k) := by
  obtain ⟨hp, e, he, hpe, hread⟩ := h
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), R v i = v i.rev :=
    ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toContinuousLinearEquiv,
      fun v i => by simp [LinearIsometryEquiv.piLpCongrLeft]⟩
  set c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 - R (e p).1 0)
  let Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ :=
    { toFun := fun z => R z + c
      invFun := fun y => R.symm (y - c)
      source := {z | 0 < (R z + c) 0}
      target := {y | 0 < y 0}
      map_source' := fun z hz => hz
      map_target' := fun y hy => by simpa using hy
      left_inv' := fun z _ => by simp
      right_inv' := fun y _ => by simp
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt continuous_const (by fun_prop)
      contMDiffOn_toFun := (R.contDiff.add contDiff_const).contMDiff.contMDiffOn
      contMDiffOn_invFun :=
        (R.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn }
  set Φ := Manifold.interiorFlatChart e he
  obtain ⟨e', he', hes, hea, -, -⟩ :=
    Manifold.exists_mem_maximalAtlas_of_flat (Φ.trans Ψ) fun y hy => hy.1
  have hsrc : ∀ q ∈ e'.source, q ∈ e.source ∧ (e' q).1 = R (e q).1 + c := fun q hq => by
    have hq' : q ∈ Φ.source := (hes ▸ hq).1
    rw [Manifold.interiorFlatChart_source] at hq'
    exact ⟨hq'.1, hea q hq⟩
  have hpe' : p ∈ e'.source := by
    rw [hes]
    refine ⟨?_, ?_⟩
    · show p ∈ Φ.source
      rw [Manifold.interiorFlatChart_source]
      exact ⟨hpe, hp⟩
    · show 0 < (R (e p).1 + c) 0
      simp [c]
  refine ⟨hp, e', he', hpe', fun q hq => ?_⟩
  obtain ⟨hqe, hval⟩ := hsrc q hq
  have hev : (fun r => (e' r).1) =ᶠ[𝓝 q] (fun z => R z + c) ∘ fun r => (e r).1 := by
    filter_upwards [e'.open_source.mem_nhds hq] with r hr using (hsrc r hr).2
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q :=
    ((((𝓡∂ 3).contMDiff).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).contMDiffAt
      (e.open_source.mem_nhds hqe)).mdifferentiableAt (n := ∞) (by simp)
  have hadd : HasFDerivAt (fun z => R z + c) (R : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (e q).1 :=
    R.hasFDerivAt.add_const c
  have hder : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e' r).1) q (-w q)) =
      R (-(show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q (w q))) := by
    rw [hev.mfderiv_eq, mfderiv_comp q hadd.differentiableAt.mdifferentiableAt hd,
      mfderiv_eq_fderiv, hadd.fderiv]
    exact congrArg R (map_neg (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun r => (e r).1) q) (w q))
  refine hder.trans (PiLp.ext fun i => ?_)
  rw [hR, PiLp.neg_apply, hread q hqe, hval, (hsrc p hpe').2]
  simp only [PiLp.add_apply, hR]
  have hi := i.is_lt
  have hv : (i.rev : ℕ) = 2 - i := by rw [Fin.val_rev]; omega
  rw [hv]
  split_ifs <;> first | omega | ring

end Sutured

end
