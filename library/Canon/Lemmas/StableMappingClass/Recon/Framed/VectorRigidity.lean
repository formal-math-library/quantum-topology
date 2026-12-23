/-
An automorphism of a smooth stable curve fixing a tangent vector at a mark is the identity.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Automorphisms fixing a tangent vector

A stable curve has finitely many automorphisms.  An automorphism of finite order fixing a point
with derivative one commutes with the sum of a chart over its powers, which is injective near the
point, so it is the identity near the point and, on a smooth curve, everywhere.

## Main results

* `StableMappingClass.Recon.eq_id_of_curveDeriv_eq`.
-/

open Set Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- A function of finite order near a fixed point with derivative one there is the identity near
it. -/
theorem eventuallyEq_id_of_iterate_eventuallyEq {T : ℂ → ℂ} {a : ℂ} (hT : HasStrictDerivAt T 1 a)
    (ha : T a = a) {N : ℕ} (hN : N ≠ 0) (hper : T^[N] =ᶠ[𝓝 a] id) : T =ᶠ[𝓝 a] id := by
  set φ : ℂ → ℂ := fun z => ∑ j ∈ Finset.range N, T^[j] z
  have hφ : HasStrictDerivAt φ (∑ j ∈ Finset.range N, (1 : ℂ) ^ j) a :=
    HasStrictDerivAt.fun_sum fun j _ => HasStrictDerivAt.iterate a hT ha j
  have hne : (∑ j ∈ Finset.range N, (1 : ℂ) ^ j) ≠ 0 := by simpa using hN
  have hinv := hφ.eventually_left_inverse hne
  have hTa : Tendsto T (𝓝 a) (𝓝 a) := by simpa only [ha] using hT.hasDerivAt.continuousAt.tendsto
  filter_upwards [hinv, hTa.eventually hinv, hper] with z hz hTz hzN
  have hφT : φ (T z) = φ z := by
    change ∑ j ∈ Finset.range N, T^[j] (T z) = ∑ j ∈ Finset.range N, T^[j] z
    simp only [← iterate_succ_apply]
    have h := (Finset.sum_range_succ' (fun j => T^[j] z) N).symm.trans
      (Finset.sum_range_succ (fun j => T^[j] z) N)
    simp only [iterate_zero_apply] at h
    rw [show T^[N] z = z from hzN] at h
    exact add_right_cancel h
  rw [hφT, hz] at hTz
  exact hTz.symm

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- A stable curve has finitely many automorphisms. -/
theorem finite_automorphisms (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    Finite (automorphisms C) := by
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  exact (hF.exists_isSliceData hf0 hg hmany).1

/-- **Rigidity by a vector.**  An automorphism of a smooth stable curve that fixes a nonzero
tangent vector at a mark is the identity. -/
theorem eq_id_of_curveDeriv_eq (hg : 2 < 2 * g + n) (hC : C.nodes = 0)
    {e : RiemannSurface.Biholomorph C.carrier C.carrier} (he : IsNodalIso C C e) (i : Fin n)
    {v : ℂ} (hv : v ≠ 0) (h : curveDeriv e.toEquiv (C.mark i) v = v) (x : C.carrier) :
    e.toEquiv x = x := by
  set p := C.mark i
  set f : C.carrier → C.carrier := ⇑e.toEquiv
  set c := chartAt ℂ p
  set T : ℂ → ℂ := c ∘ f ∘ c.symm with hTdef
  have hfp : f p = p := (he.2 i).symm
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := e.mdifferentiable_toFun
  have hev : ∀ᶠ z in 𝓝 (c p), z ∈ c.target ∧ f (c.symm z) ∈ c.source := by
    refine (c.open_target.eventually_mem (mem_chart_target ℂ p)).and ?_
    exact ((hf.continuous.tendsto' p p hfp).comp (c.tendsto_symm (mem_chart_source ℂ p))
      ).eventually_mem (c.open_source.mem_nhds (mem_chart_source ℂ p))
  have hTp : T (c p) = c p := by
    simp only [hTdef, comp_apply, c.left_inv (mem_chart_source ℂ p), hfp]
  have hTd : ∀ᶠ z in 𝓝 (c p), DifferentiableAt ℂ T z := hev.mono fun z hz =>
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
      hz.2).comp z ((hf _).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hz.1)))
  have hderiv : deriv T (c p) = 1 := by
    have hline : curveDeriv f p 1 = 1 := by
      have hsmul := (curveDeriv f p).map_smul v 1
      rw [smul_eq_mul, mul_one, smul_eq_mul] at hsmul
      exact mul_left_cancel₀ hv (hsmul.symm.trans (h.trans (mul_one v).symm))
    have hm : (curveDeriv f p : ℂ →L[ℂ] ℂ) = fderiv ℂ T (c p) := by
      simp [curveDeriv, (hf p).mfderiv, writtenInExtChartAt, hfp, hTdef, c,
        fderivWithin_univ, extChartAt]
    rw [← fderiv_apply_one_eq_deriv, ← hm, hline]
  have hstrict : HasStrictDerivAt T 1 (c p) := by
    obtain ⟨t, ht, hball⟩ := Metric.eventually_nhds_iff_ball.1 hTd
    have han := DifferentiableOn.analyticAt
      (fun z hz => (hball z hz).differentiableWithinAt) (Metric.ball_mem_nhds _ ht)
    rw [← hderiv]
    exact han.hasStrictDerivAt
  have hiter : ∀ j, T^[j] =ᶠ[𝓝 (c p)] c ∘ f^[j] ∘ c.symm := by
    intro j
    induction j with
    | zero => exact hev.mono fun z hz => (c.right_inv hz.1).symm
    | succ j ih =>
      have hT : Tendsto T (𝓝 (c p)) (𝓝 (c p)) := by
        simpa only [hTp] using hTd.self_of_nhds.continuousAt.tendsto
      filter_upwards [hev, hT.eventually ih] with z hz hj
      rw [iterate_succ_apply, hj]
      simp only [hTdef, comp_apply, c.left_inv hz.2, iterate_succ_apply]
  have := finite_automorphisms hg C
  obtain ⟨N, hN, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_finite (⟨e.toEquiv, e, he, rfl⟩ : automorphisms C))
  have hper : f^[N] = id := by
    have h1 := congrArg (fun σ : automorphisms C => ⇑(σ : Equiv.Perm C.carrier)) hpow
    simpa [Equiv.Perm.coe_pow] using h1
  have hT1 := eventuallyEq_id_of_iterate_eventuallyEq hstrict hTp hN.ne'
    ((hiter N).trans (hev.mono fun z hz => by simp [hper, c.right_inv hz.1]))
  have hfid : f =ᶠ[𝓝 p] id := by
    filter_upwards [(c.continuousAt (mem_chart_source ℂ p)).eventually hT1,
      c.open_source.eventually_mem (mem_chart_source ℂ p),
      (hf.continuous.tendsto' p p hfp).eventually_mem
        (c.open_source.mem_nhds (mem_chart_source ℂ p))] with y hy hys hyf
    simp only [hTdef, comp_apply, c.left_inv hys, id] at hy
    exact c.injOn hyf hys hy
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  exact apply_eq_of_eventuallyEq hf mdifferentiable_id hfid
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ x)

end StableMappingClass.Recon
