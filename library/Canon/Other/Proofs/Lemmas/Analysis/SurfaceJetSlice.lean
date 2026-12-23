import Canon.Other.Proofs.Lemmas.Analysis.CurveAgreement
import Canon.Other.Proofs.Lemmas.Analysis.SurfaceJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Slices of a parametrised surface and their derivatives

The derivatives along the second axis of a germ of a surface are entries of its jet. At a critical
point of a function the second derivatives are those of its Hessian, and where the Hessian kills
the second axis the third derivative along a curve touching that axis is the one along the axis.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

open SurfaceJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × ℝ → E}

namespace SurfaceJet

/-- Near zero the velocity of the slice is the parameter derivative. -/
lemma eventuallyEq_deriv_slice (hg : ContDiffAt ℝ ∞ g 0) :
    deriv (fun s => g ((0 : ℝ), s)) =ᶠ[𝓝 0] fun s => partialParam g (0, s) :=
  ((Continuous.tendsto' (f := fun s : ℝ => ((0 : ℝ), s)) (by fun_prop) 0 0 rfl).eventually
    (eventually_differentiableAt hg)).mono fun _ hs => (hasDerivAt_param hs).deriv

/-- The slice of a germ is smooth. -/
lemma contDiffAt_slice (hg : ContDiffAt ℝ ∞ g 0) : ContDiffAt ℝ ∞ (fun s => g ((0 : ℝ), s)) 0 :=
  hg.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivatives of the slice are entries of the jet. -/
lemma iteratedDeriv_slice (hg : ContDiffAt ℝ ∞ g 0) :
    deriv (fun s => g ((0 : ℝ), s)) 0 = surfaceJet g 1 ∧
      iteratedDeriv 2 (fun s => g ((0 : ℝ), s)) 0 = surfaceJet g 3 ∧
      iteratedDeriv 3 (fun s => g ((0 : ℝ), s)) 0 = surfaceJet g 6 := by
  have hp := contDiffAt_partialParam hg
  refine ⟨(eventuallyEq_deriv_slice hg).self_of_nhds, ?_, ?_⟩
  · rw [iteratedDeriv_succ', iteratedDeriv_one, (eventuallyEq_deriv_slice hg).deriv_eq]
    exact (eventuallyEq_deriv_slice hp).self_of_nhds
  · rw [iteratedDeriv_succ', (eventuallyEq_deriv_slice hg).iteratedDeriv_eq, iteratedDeriv_succ',
      iteratedDeriv_one, (eventuallyEq_deriv_slice hp).deriv_eq]
    exact (eventuallyEq_deriv_slice (contDiffAt_partialParam hp)).self_of_nhds

/-- The second derivatives along the axes as values of the second differential. -/
lemma surfaceJet_eq_fderiv_fderiv (hg : ContDiffAt ℝ ∞ g 0) :
    surfaceJet g 3 = fderiv ℝ (fderiv ℝ g) 0 (0, 1) (0, 1) ∧
      surfaceJet g 4 = fderiv ℝ (fderiv ℝ g) 0 (1, 0) (0, 1) ∧
      surfaceJet g 5 = fderiv ℝ (fderiv ℝ g) 0 (1, 0) (1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  have key : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun y => fderiv ℝ g y v) 0 w = fderiv ℝ (fderiv ℝ g) 0 w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  exact ⟨key (0, 1) (0, 1), key (0, 1) (1, 0), key (1, 0) (1, 0)⟩

/-- Along the graph of a function over the second axis. -/
lemma eventuallyEq_deriv_graph {k : ℝ → ℝ} {G : ℝ × ℝ → ℝ} (hk : ContDiffAt ℝ ∞ k 0)
    (hk0 : k 0 = 0) (hG : ContDiffAt ℝ ∞ G 0) :
    deriv (fun s => G (k s, s)) =ᶠ[𝓝 0]
      fun s => deriv k s * partialTime G (k s, s) + partialParam G (k s, s) := by
  have ht : Tendsto (fun s => (k s, s)) (𝓝 0) (𝓝 0) := by
    have h := (hk.continuousAt.prodMk continuousAt_id).tendsto
    simp only [hk0, id_eq] at h
    exact h
  filter_upwards [ht.eventually (eventually_differentiableAt hG),
    (hk.of_le (m := 1) (by simp)).eventually (by simp)] with s hG' hk'
  have h := hG'.hasFDerivAt.comp_hasDerivAt (f := fun s => (k s, s)) s
    ((hk'.differentiableAt (by simp)).hasDerivAt.prodMk (hasDerivAt_id s))
  refine h.deriv.trans ?_
  rw [fderiv_apply_eq (E := ℝ)]
  simp

/-- Where the first derivatives and the second ones along the second axis vanish, the third
derivative along a graph touching that axis is the one along the axis. -/
theorem iteratedDeriv_three_graph {k : ℝ → ℝ} {G : ℝ × ℝ → ℝ} (hk : ContDiffAt ℝ ∞ k 0)
    (hk0 : k 0 = 0) (hk1 : deriv k 0 = 0) (hG : ContDiffAt ℝ ∞ G 0)
    (h2 : partialTime G 0 = 0) (h4 : partialTime (partialParam G) 0 = 0) :
    iteratedDeriv 3 (fun s => G (k s, s)) 0 = partialParam (partialParam (partialParam G)) 0 := by
  have hsymm : partialParam (partialTime G) 0 = 0 := by
    have hd : DifferentiableAt ℝ (fderiv ℝ G) 0 :=
      (hG.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
    have h : partialParam (partialTime G) 0 = partialTime (partialParam G) 0 := by
      show fderiv ℝ (fun y => fderiv ℝ G y (1, 0)) 0 (0, 1) =
        fderiv ℝ (fun y => fderiv ℝ G y (0, 1)) 0 (1, 0)
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simpa using hG.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top) (0, 1) (1, 0)
    rw [h, h4]
  have hk' := AgreeToOrder.contDiffAt_deriv hk
  have hk'' := AgreeToOrder.contDiffAt_deriv hk'
  have hGt := contDiffAt_partialTime hG
  have hGp := contDiffAt_partialParam hG
  have sm : ∀ {H : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ H 0 → ContDiffAt ℝ ∞ (fun s => H (k s, s)) 0 :=
    fun {H} hH => by
      have h : ContDiffAt ℝ ∞ H (k 0, 0) := by rw [hk0]; exact hH
      exact h.comp (f := fun s => (k s, s)) (0 : ℝ) (hk.prodMk contDiffAt_id)
  have d : ∀ {H : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ H 0 →
      deriv (fun s => H (k s, s)) 0 = partialParam H 0 := fun hH => by
    rw [(eventuallyEq_deriv_graph hk hk0 hH).self_of_nhds]
    simp only [hk1, hk0]
    simp [Prod.zero_eq_mk]
  set A := fun s => partialTime G (k s, s)
  set B := fun s => deriv k s * partialTime (partialTime G) (k s, s) +
    partialParam (partialTime G) (k s, s)
  set C := fun s => deriv k s * partialTime (partialParam G) (k s, s) +
    partialParam (partialParam G) (k s, s)
  have e1 := eventuallyEq_deriv_graph hk hk0 hG
  have e2 : deriv (fun s => deriv k s * A s + partialParam G (k s, s)) =ᶠ[𝓝 0]
      fun s => deriv (deriv k) s * A s + deriv k s * B s + C s := by
    filter_upwards [(hk'.of_le (m := 1) (by simp)).eventually (by simp),
      ((sm hGt).of_le (m := 1) (by simp)).eventually (by simp),
      ((sm hGp).of_le (m := 1) (by simp)).eventually (by simp),
      eventuallyEq_deriv_graph hk hk0 hGt, eventuallyEq_deriv_graph hk hk0 hGp]
      with s a b c hB hC
    rw [deriv_fun_add ((a.differentiableAt (by simp)).fun_mul (b.differentiableAt (by simp)))
      (c.differentiableAt (by simp)), deriv_fun_mul (a.differentiableAt (by simp))
      (b.differentiableAt (by simp)), hB, hC]
  have hA0 : partialTime G (k 0, 0) = 0 := by simpa [hk0, Prod.zero_eq_mk] using h2
  have hB0 : B 0 = 0 := by simpa [B, hk0, hk1, Prod.zero_eq_mk] using hsymm
  have hBs : ContDiffAt ℝ ∞ B 0 :=
    (hk'.mul (sm (contDiffAt_partialTime hGt))).add (sm (contDiffAt_partialParam hGt))
  have hCs : ContDiffAt ℝ ∞ C 0 :=
    (hk'.mul (sm (contDiffAt_partialTime hGp))).add (sm (contDiffAt_partialParam hGp))
  have dA := ((sm hGt).differentiableAt (by simp))
  have dB := hBs.differentiableAt (by simp)
  have dC := hCs.differentiableAt (by simp)
  have d1 := hk'.differentiableAt (by simp)
  have d2 := hk''.differentiableAt (by simp)
  rw [iteratedDeriv_succ', e1.iteratedDeriv_eq, iteratedDeriv_succ', iteratedDeriv_one,
    e2.deriv_eq, deriv_fun_add ((d2.fun_mul dA).fun_add (d1.fun_mul dB)) dC,
    deriv_fun_add (d2.fun_mul dA) (d1.fun_mul dB), deriv_fun_mul d2 dA, deriv_fun_mul d1 dB, hA0,
      hB0, hk1,
    d hGt, hsymm]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  show deriv (fun s => deriv k s * partialTime (partialParam G) (k s, s) +
    partialParam (partialParam G) (k s, s)) 0 = _
  have e := (sm (contDiffAt_partialTime hGp)).differentiableAt (by simp)
  rw [deriv_fun_add (d1.fun_mul e) ((sm (contDiffAt_partialParam hGp)).differentiableAt (by simp)),
    deriv_fun_mul d1 e, d (contDiffAt_partialParam hGp), hk1, hk0]
  simp [← Prod.zero_eq_mk, h4]

end SurfaceJet

end Canon

end
