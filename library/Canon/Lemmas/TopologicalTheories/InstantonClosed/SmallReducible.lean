/-
Reducible critical points under small perturbations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.Manifold.Divergence.WeakDerivative

/-!
# Small perturbations keep the trivial connection as the only reducible critical point

A reducible connection `A` fixes a parallel imaginary unit `n`.  At a critical point the gradient
is `G n` with `G` divergence free, as the perturbation is invariant under the rotations about
`n`, so `G = dt` for a one-form `t` bounded by `G` in square mean, and `A + t n` is flat and
reducible, hence gauge trivial, hence a zero of the gradient.  The Lipschitz bound gives
`|G| ≤ K |π| |G|`, so `A` is flat when the perturbation is small.

* `FarTopology.InstantonClosed.exists_pos_hasOnlyTrivialReducible`: the two properties near zero.
* `FarTopology.InstantonClosed.exists_pos_isSmall`: all small perturbations are `IsSmall`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed
open Manifold.FrameHodge (codifferential)

noncomputable section

namespace FarTopology.InstantonClosed

/-- An imaginary quaternion that commutes with an imaginary unit is a multiple of it. -/
theorem eq_inner_smul_of_commute {p n : ℍ[ℝ]} (hp : p.re = 0) (hn : n.re = 0) (hn1 : ‖n‖ = 1)
    (h : p * n = n * p) : p = ⟪p, n⟫ • n := by
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hp, hn] at h1 h2 h3
  have hN := Quaternion.normSq_eq_norm_mul_self n
  rw [Quaternion.normSq_def', hn1, hn] at hN
  have hi : ⟪p, n⟫ = p.imI * n.imI + p.imJ * n.imJ + p.imK * n.imK := by
    simp [Quaternion.inner_def, hp, hn]
  rw [hi]
  ext
  · simp [hp, hn]
  · simp; linear_combination (-p.imI) * hN + (n.imJ / 2) * h3 - (n.imK / 2) * h2
  · simp; linear_combination (-p.imJ) * hN + (n.imK / 2) * h1 - (n.imI / 2) * h3
  · simp; linear_combination (-p.imK) * hN + (n.imI / 2) * h2 - (n.imJ / 2) * h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- A connection fixed by a gauge transformation other than `±1` has a parallel imaginary unit,
which commutes with what commutes with the gauge transformation. -/
theorem exists_parallel_unit [ConnectedSpace M] {A : Form M} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hfix : gaugeTransform e g A = A) (hg1 : g ≠ 1) (hg2 : g ≠ -1) :
    ∃ n : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n ∧ (∀ x, (n x).re = 0 ∧ ‖n x‖ = 1) ∧
      (∀ k x, e.deriv k n x = n x * A k x - A k x * n x) ∧
      ∀ (q : ℍ[ℝ]) x, (g x * q = q * g x ↔ n x * q = q * n x) := by
  have hd : ∀ k x, e.deriv k g x = g x * A k x - A k x * g x := fun k x => by
    have h := congrArg (g x * ·) (congrFun (congrFun hfix k) x)
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, mul_add, ← mul_assoc,
      mul_star_of_mem_gaugeGroup hg, one_mul] at h
    exact eq_sub_of_add_eq' h
  let re : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hgm := fun x => mdifferentiableAt_of_mem_gaugeGroup hg x
  have hrm : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => (g y).re) x := fun x =>
    (re.contDiff.comp_contMDiff hg.1 x).mdifferentiableAt (n := ∞) (by simp)
  have hre0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (g y).re) x = 0 := fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [(Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) v).symm, map_sum]
    refine (Finset.sum_eq_zero fun k _ => ?_).trans rfl
    rw [map_smul, e.isFrame.toBasisAt_coe]
    have h : Manifold.frameDeriv e.toFun k (fun y => re (g y)) x = 0 := by
      rw [deriv_clm_comp e re (hgm x) k, hd]
      show (g x * A k x - A k x * g x).re = 0
      simp [Quaternion.re_mul]
      ring
    have h0 : mfderiv (𝓡 3) 𝓘(ℝ) (fun y => (g y).re) x (e.toFun k x) = 0 := h
    rw [h0]
    exact smul_zero _
  obtain ⟨x₁⟩ : Nonempty M := inferInstance
  set c := (g x₁).re
  have hc : ∀ x, (g x).re = c := fun x =>
    Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
      (fun y _ => hrm y) (fun y _ => hre0 y) (mem_univ x) (mem_univ x₁)
  have hns : ∀ x, ‖g x - (c : ℍ[ℝ])‖ * ‖g x - (c : ℍ[ℝ])‖ = 1 - c * c := fun x => by
    have h := Quaternion.normSq_eq_norm_mul_self (g x)
    rw [hg.2 x, Quaternion.normSq_def', hc x] at h
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [hc x]
    linarith
  set s := Real.sqrt (1 - c * c)
  have hpos : 0 < 1 - c * c := by
    refine lt_of_le_of_ne ((mul_self_nonneg _).trans_eq (hns x₁)) fun h0 => ?_
    have hgc : ∀ x, g x = (c : ℍ[ℝ]) := fun x => by
      have h := hns x
      rw [← h0, mul_self_eq_zero, norm_eq_zero, sub_eq_zero] at h
      exact h
    have hcc : c = 1 ∨ c = -1 := mul_self_eq_one_iff.1 (by linarith)
    rcases hcc with h | h
    · exact hg1 (funext fun x => by simp [hgc x, h])
    · exact hg2 (funext fun x => by simp [hgc x, h])
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  refine ⟨fun x => s⁻¹ • g x + (-(s⁻¹ * c)) • (1 : ℍ[ℝ]), ?_, fun x => ⟨?_, ?_⟩, fun k x => ?_, fun q x => ?_⟩
  · exact ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s⁻¹)).smul hg.1).add contMDiff_const
  · show (s⁻¹ • g x + (-(s⁻¹ * c)) • (1 : ℍ[ℝ])).re = 0
    simp [hc x]
  · show ‖s⁻¹ • g x + (-(s⁻¹ * c)) • (1 : ℍ[ℝ])‖ = 1
    have h : s⁻¹ • g x + (-(s⁻¹ * c)) • (1 : ℍ[ℝ]) = s⁻¹ • (g x - (c : ℍ[ℝ])) := by
      ext <;> simp <;> ring
    rw [h, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le,
      show ‖g x - (c : ℍ[ℝ])‖ = s from by
        rw [show s = Real.sqrt (‖g x - (c : ℍ[ℝ])‖ * ‖g x - (c : ℍ[ℝ])‖) by rw [hns],
          Real.sqrt_mul_self (norm_nonneg _)],
      inv_mul_cancel₀ hs0.ne']
  · have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => s⁻¹ • g y) x :=
      mdifferentiableAt_const.smul (hgm x)
    rw [e.deriv_fun_add k h1 mdifferentiableAt_const, deriv_const', add_zero,
      show (fun y => s⁻¹ • g y) = s⁻¹ • g from rfl, e.deriv_const_smul k _ (hgm x), hd]
    simp only [add_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_left_inj]
    exact (smul_right_injective _ (inv_ne_zero hs0.ne')).eq_iff.symm

/-- The rotation by `s φ` about a parallel unit adds `s dφ n` to the connection. -/
theorem gaugeTransform_rotation {A : Form M} {n : M → ℍ[ℝ]}
    (hns : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn : ∀ x, (n x).re = 0 ∧ ‖n x‖ = 1)
    (hnd : ∀ k x, e.deriv k n x = n x * A k x - A k x * n x) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ) (s : ℝ) :
    ∃ g ∈ gaugeGroup M,
      gaugeTransform e g A = A + s • fun k x => Manifold.frameDeriv e.toFun k φ x • n x := by
  have hn2 : ∀ x, n x * n x = -1 := fun x => by
    have h := Quaternion.normSq_eq_norm_mul_self (n x)
    rw [(hn x).2, Quaternion.normSq_def', (hn x).1] at h
    ext <;> simp [Quaternion.re_mul, (hn x).1] <;> linarith
  set ψ := fun y => s * φ y
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ := (contDiff_const.mul contDiff_id).comp_contMDiff hφ
  set g : M → ℍ[ℝ] := fun y => Real.cos (ψ y) • (1 : ℍ[ℝ]) + Real.sin (ψ y) • n y
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => Real.cos (ψ y) :=
    Real.contDiff_cos.comp_contMDiff hψ
  have hss : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => Real.sin (ψ y) :=
    Real.contDiff_sin.comp_contMDiff hψ
  have hgg : g ∈ gaugeGroup M := ⟨(hcs.smul contMDiff_const).add (hss.smul hns), fun x => by
    have h := Quaternion.normSq_eq_norm_mul_self (g x)
    have h1 := Quaternion.normSq_eq_norm_mul_self (n x)
    rw [(hn x).2, Quaternion.normSq_def', (hn x).1] at h1
    rw [Quaternion.normSq_def'] at h
    simp [g, (hn x).1] at h
    nlinarith [Real.sin_sq_add_cos_sq (ψ x), norm_nonneg (g x)]⟩
  refine ⟨g, hgg, funext fun k => funext fun x => ?_⟩
  have hm : ∀ {f : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → MDifferentiableAt (𝓡 3) 𝓘(ℝ) f x :=
    fun hf => (hf x).mdifferentiableAt (by simp)
  have hnm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n x := (hns x).mdifferentiableAt (by simp)
  have hchain : ∀ {F : ℝ → ℝ} {F' : ℝ}, HasDerivAt F F' (ψ x) →
      Manifold.frameDeriv e.toFun k (fun y => F (ψ y)) x =
        Manifold.frameDeriv e.toFun k ψ x * F' := fun hF => by
    have h := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (e.toFun k x))
      (hF.hasFDerivAt.hasMFDerivAt.comp x (hm hψ).hasMFDerivAt).mfderiv
    exact h
  have hψd : Manifold.frameDeriv e.toFun k ψ x = s * Manifold.frameDeriv e.toFun k φ x :=
    Manifold.frameDeriv_clm_apply e.toFun k (s • ContinuousLinearMap.id ℝ ℝ) (hm hφ)
  have hgd : e.deriv k g x =
      -(s * Manifold.frameDeriv e.toFun k φ x * Real.sin (ψ x)) • (1 : ℍ[ℝ]) +
        (s * Manifold.frameDeriv e.toFun k φ x * Real.cos (ψ x)) • n x +
        Real.sin (ψ x) • (n x * A k x - A k x * n x) := by
    rw [show g = fun y => Real.cos (ψ y) • (1 : ℍ[ℝ]) + Real.sin (ψ y) • n y from rfl,
      e.deriv_fun_add k (p := fun y => Real.cos (ψ y) • (1 : ℍ[ℝ]))
        (q := fun y => Real.sin (ψ y) • n y)
        ((hm hcs).smul mdifferentiableAt_const) ((hm hss).smul hnm)]
    have h1 := Manifold.frameDeriv_fun_smul e.toFun k (f := fun _ : M => (1 : ℍ[ℝ])) (hm hcs)
      mdifferentiableAt_const
    have h2 := Manifold.frameDeriv_fun_smul e.toFun k (hm hss) hnm
    simp only [OrientedFrame.deriv] at hnd ⊢
    rw [h1, h2, hnd, hchain (Real.hasDerivAt_cos _), hchain (Real.hasDerivAt_sin _), hψd,
      Manifold.frameDeriv_fun_const, smul_zero, zero_add]
    simp only [mul_neg, neg_smul]
    abel
  have hne : g x ≠ 0 := fun h0 => by simpa [h0] using hgg.2 x
  have key : A k x * g x + e.deriv k g x =
      g x * (A k x + (s * Manifold.frameDeriv e.toFun k φ x) • n x) := by
    rw [hgd]
    simp only [g, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_add, hn2, smul_neg, neg_smul]
    module
  simp only [gaugeTransform, Pi.add_apply, Pi.smul_apply, smul_smul, mul_assoc, ← mul_add, key,
    inv_mul_cancel_left₀ hne]

/-- A gauge transformation fixing a connection fixes its shifts along forms it commutes with. -/
theorem gaugeTransform_add_eq_of_commute {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A d : Form M}
    (hfix : gaugeTransform e g A = A) (hd : ∀ k x, g x * d k x = d k x * g x) :
    gaugeTransform e g (A + d) = A + d := by
  funext k x
  have h := congrFun (congrFun hfix k) x
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg] at h ⊢
  simp only [Pi.add_apply, mul_add, add_mul]
  rw [mul_assoc (star (g x)) (d k x), ← hd, ← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
  conv_rhs => rw [← h]
  abel

/-- **Along a parallel unit the curvature is linear**: adding `t n` adds the curl of `t`. -/
theorem starCurvature_add_smul_parallel {A : Form M} (hA : IsConnection A) {n : M → ℍ[ℝ]}
    (hns : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hnd : ∀ k x, e.deriv k n x = n x * A k x - A k x * n x) {t : M → Fin 3 → ℝ}
    (ht : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t) (k : Fin 3) (x : M) :
    starCurvature e (A + fun l y => t y l • n y) k x = starCurvature e A k x +
      Manifold.frameCurl e.isFrame (fun i y => t y i) k x • n x := by
  have hm : ∀ l, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => t y l) x := fun l =>
    ((contMDiff_pi_space.1 ht l) x).mdifferentiableAt (by simp)
  have hnm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n x := (hns x).mdifferentiableAt (by simp)
  have hdd : ∀ i l, e.deriv i (A l + fun y => t y l • n y) x = e.deriv i (A l) x +
      (t x l • (n x * A i x - A i x * n x) +
        Manifold.frameDeriv e.toFun i (fun y => t y l) x • n x) := fun i l => by
    rw [← hnd]
    exact (e.deriv_fun_add i (((hA l).1 x).mdifferentiableAt (by simp))
      ((((contMDiff_pi_space.1 ht l).smul hns) x).mdifferentiableAt (by simp))).trans
        (congrArg _ (Manifold.frameDeriv_fun_smul e.toFun i (hm l) hnm))
  simp only [Manifold.frameCurl, sub_smul, Finset.sum_smul, starCurvature, Pi.add_apply, hdd,
    Ring.lie_def, smul_add, smul_sub, smul_smul, Finset.sum_add_distrib, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, mul_comm (t x (k + 1)) (t x (k + 2))]
  abel

variable [MeasurableSpace M] [BorelSpace M] {e} (P : PerturbationFamily e)

/-- A form orthogonal to the derivatives of all functions is divergence free. -/
theorem codifferential_eq_zero_of_forall_integral [CompactSpace M] [T2Space M] {f : M → Fin 3 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f)
    (hweak : ∀ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ →
      ∫ y, ∑ k, Manifold.frameDeriv e.toFun k φ y * f y k ∂Manifold.frameVolume e.toFun = 0)
    (x : M) : codifferential e.isFrame (fun k y => f y k) x = 0 := by
  set he := e.isFrame
  set δ := fun y => codifferential he (fun k z => f z k) y
  have hδ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ δ := by
    refine (Manifold.FrameHodge.reCoord.contMDiff.comp (Manifold.FrameHodge.contMDiff_signature he
      (Manifold.FrameHodge.contMDiff_imQCLM hf))).congr fun y => ?_
    rw [Function.comp_apply, Manifold.FrameHodge.signature_imQCLM he
      (hf.mdifferentiableAt (by simp)), Manifold.FrameHodge.reCoord_mk]
  have h := Manifold.FrameHodge.integral_inner_signature he
    (Manifold.FrameHodge.contMDiff_mk_zero hδ) (Manifold.FrameHodge.contMDiff_imQCLM hf)
  have h0 := Manifold.FrameHodge.eq_zero_of_integral_inner_self he
    (d := fun y => Manifold.FrameHodge.mk (δ y) 0)
    (Manifold.FrameHodge.contMDiff_mk_zero hδ).continuous (by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
        (h.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (hweak δ hδ)))
      · rw [Manifold.FrameHodge.signature_imQCLM he (hf.mdifferentiableAt (by simp)),
          Manifold.FrameHodge.inner_mk]
        simp only [Manifold.FrameHodge.inner_mk]
        simp [δ]
      · simp [Manifold.FrameHodge.signature_mk_zero he (hδ.mdifferentiableAt (by simp)),
          Manifold.FrameHodge.inner_eq_coord]) x
  simpa [δ] using congrArg Manifold.FrameHodge.reCoord h0

/-- **The gradient of a reducible connection is closed**: its component along a parallel unit is
divergence free. -/
theorem codifferential_inner_gradient [CompactSpace M] [T2Space M] (π : P.Element) {A : Form M}
    (hA : IsConnection A) {n : M → ℍ[ℝ]} (hns : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hn : ∀ x, (n x).re = 0 ∧ ‖n x‖ = 1)
    (hnd : ∀ k x, e.deriv k n x = n x * A k x - A k x * n x) (x : M) :
    codifferential e.isFrame (fun k y => ⟪P.gradient π A k y, n y⟫) x = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set he := e.isFrame
  set ν := Manifold.frameVolume e.toFun
  set f : M → Fin 3 → ℝ := fun y k => ⟪P.gradient π A k y, n y⟫
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f := contMDiff_pi_space.2 fun k =>
    contDiff_inner.comp_contMDiff ((P.isConnection_gradient π hA k).1.prodMk_space hns)
  have hweak : ∀ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ →
      ∫ y, ∑ k, Manifold.frameDeriv e.toFun k φ y * f y k ∂ν = 0 := by
    intro φ hφ
    set b : Form M := fun k y => Manifold.frameDeriv e.toFun k φ y • n y
    have hb : IsConnection b := fun k =>
      ⟨(contMDiff_pi_space.1 (Manifold.FrameHodge.contMDiff_frameDeriv_pi he hφ) k).smul hns,
        fun y => by simp [b, (hn y).1]⟩
    have hline : ∀ r : ℝ, P.eval π (A + r • b) = P.eval π A := fun r => by
      obtain ⟨g, hg, h⟩ := gaugeTransform_rotation e hns hn hnd hφ r
      rw [← h]
      exact tsum_congr fun i => by rw [(P.data i).eval_gaugeTransform e hg hA]
    have h := ((P.isGradient_gradient π hA).2 b hb fun _ => HasCompactSupport.of_compactSpace _)
    simp only [hline] at h
    have h0 := h.unique (hasDerivAt_const (0 : ℝ) (P.eval π A))
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h0
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]
  exact codifferential_eq_zero_of_forall_integral hf hweak x

variable [T2Space M] [ConnectedSpace M] {x₀ : M}

/-- **Small perturbations are good.**  Near zero the trivial connection is critical and
non-degenerate, and it is the only reducible critical point up to gauge. -/
theorem exists_pos_hasOnlyTrivialReducible [CompactSpace M]
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ r > 0, ∀ π : P.Element, P.norm π < r → HasOnlyTrivialReducible P π := by
  obtain ⟨r₀, hr₀, hnd₀⟩ := exists_pos_isNondegenerate_zero P hπ
  obtain ⟨C, hC0, hC⟩ := exists_primitive_le e hπ
  obtain ⟨K, hK0, hK⟩ := exists_l2_lipschitz P
  refine ⟨min r₀ (2 * (C + 1) * (K + 1))⁻¹, by positivity, fun π hr =>
    ⟨zero_mem_criticalSet P π, hnd₀ π (hr.trans_le (min_le_left _ _)), fun A hA hirr => ?_⟩⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h ν :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hAc, hAz⟩ := hA
  have hirr' := hirr
  simp only [InstantonFloer.Closed.IsIrreducible, not_forall, not_or] at hirr'
  obtain ⟨g, hg, hfix, hg1, hg2⟩ := hirr'
  obtain ⟨n, hns, hn, hnd, hcomm⟩ := exists_parallel_unit e hg hfix hg1 hg2
  set G := P.gradient π A
  have hGc : IsConnection G := P.isConnection_gradient π hAc
  set f : M → Fin 3 → ℝ := fun y k => ⟪G k y, n y⟫
  have hGn : ∀ k x, G k x = f x k • n x := fun k x => by
    have h := congrFun (congrFun (P.gradient_gaugeTransform π hg hAc) k) x
    rw [hfix] at h
    have h2 := congrArg (g x * ·) h
    simp only [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul] at h2
    exact eq_inner_smul_of_commute ((hGc k).2 x) (hn x).1 (hn x).2
      ((hcomm _ x).1 h2).symm
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f := contMDiff_pi_space.2 fun k =>
    contDiff_inner.comp_contMDiff ((hGc k).1.prodMk_space hns)
  obtain ⟨t, ht, -, hcurl, hbound⟩ :=
    hC f hf (codifferential_inner_gradient P π hAc hns hn hnd)
  -- the flat connection
  set d : Form M := fun k x => t x k • n x
  have hd : IsConnection d := fun k =>
    ⟨(contMDiff_pi_space.1 ht k).smul hns, fun x => by simp [d, (hn x).1]⟩
  set B : Form M := A + d
  have hB : IsConnection B := hAc.add hd
  have hflat : starCurvature e B = 0 := by
    funext k x
    rw [starCurvature_add_smul_parallel e hAc hns hnd ht, hcurl, ← hGn]
    exact congrFun (congrFun hAz k) x
  have hBfix : gaugeTransform e g B = B :=
    gaugeTransform_add_eq_of_commute e hg hfix fun k x => by
      simp only [d, mul_smul_comm, smul_mul_assoc, (hcomm (n x) x).2 rfl]
  have hBirr : ¬ InstantonFloer.Closed.IsIrreducible e B := fun h => (h g hg hBfix).elim hg1 hg2
  obtain ⟨g', hg', hBg⟩ := exists_eq_gaugeTransform_zero hπ hB hflat hBirr
  have hGB : P.gradient π B = 0 := by
    rw [hBg, P.gradient_gaugeTransform π hg' isConnection_trivial, gradient_zero P π]
    funext k x
    simp
  have h1 := hK π A B hAc hB
  rw [hGB, sub_zero] at h1
  have e1 : ∫ x, ∑ k, ‖(A - B) k x‖ ^ 2 ∂ν = ∫ x, ∑ k, t x k ^ 2 ∂ν := by
    simp [B, d, norm_smul, (hn _).2]
  have e2 : ∫ x, ∑ k, ‖G k x‖ ^ 2 ∂ν = ∫ x, ∑ k, f x k ^ 2 ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun k _ => ?_)
    rw [hGn, norm_smul, (hn x).2, mul_one, Real.norm_eq_abs, sq_abs]
  rw [e1, e2] at h1
  set X := ∫ x, ∑ k, f x k ^ 2 ∂ν
  have hN : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hsmall : C * (K * P.norm π) ^ 2 ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_right (hr.trans_le (min_le_right _ _)).le
      (show (0 : ℝ) ≤ 2 * (C + 1) * (K + 1) by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at h2
    have h3 : (2 * (C + 1)) * (K * P.norm π) ≤ 1 := by nlinarith [mul_nonneg hC0 hN]
    have h4 : K * P.norm π ≤ 1 / 2 := by nlinarith [mul_nonneg hC0 (mul_nonneg hK0 hN)]
    nlinarith [mul_nonneg hC0 (mul_nonneg hK0 hN), mul_nonneg hK0 hN]
  have hfc : Continuous fun x => ∑ k, f x k ^ 2 :=
    continuous_finsetSum _ fun k _ => (contMDiff_pi_space.1 hf k).continuous.pow 2
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  have hX : X = 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg (K * P.norm π))]
  have hz := eq_zero_of_integral_eq_zero (e := e) hfc
    (fun x => Finset.sum_nonneg fun k _ => sq_nonneg _) (hint hfc) hX
  have hflatA : starCurvature e A = 0 := by
    funext k x
    have h := congrFun hz x
    simp only [Pi.zero_apply] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _] at h
    have hk := (pow_eq_zero_iff two_ne_zero).1 (h k (Finset.mem_univ k))
    have hF := congrFun (congrFun hAz k) x
    simp only [vectorField, Pi.add_apply, Pi.zero_apply] at hF
    rwa [show P.gradient π A k x = f x k • n x from hGn k x, hk, zero_smul, add_zero] at hF
  exact exists_eq_gaugeTransform_zero hπ hAc hflatA hirr

/-- **All perturbations near zero are small** on an integral homology three-sphere. -/
theorem exists_pos_isSmall (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ r > 0, ∀ π : P.Element, P.norm π < r → IsSmall P π := by
  have := P.compactSpace
  obtain ⟨x₁⟩ : Nonempty M := inferInstance
  obtain ⟨r, hr, h⟩ := exists_pos_hasOnlyTrivialReducible P
    (commutator_eq_top_of_isIntegralHomologySphere hM x₁)
  exact ⟨r, hr, fun π hπ => ⟨r, hπ, h⟩⟩

end FarTopology.InstantonClosed

end
