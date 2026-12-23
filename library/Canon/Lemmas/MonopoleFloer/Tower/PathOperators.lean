/-
The operators along reducible paths over a flat connection.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.VariationTerm
import Canon.Lemmas.MonopoleFloer.Tower.ModelTerm
import Canon.Lemmas.MonopoleFloer.Tower.Path
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectoryTerm

/-!
# The operators along reducible paths

The extended Hessians along a path of reducible points over a flat connection converge with the
path.  So the equations which orient the trajectories between the eigenvectors of the Dirac operator
are of the kind that has signs.

## Main results

* `MonopoleFloer.HasOneZero.exists_haveOperators`: the operators along a path.
* `MonopoleFloer.HasOneZero.exists_extended_path`: the path over a solution of the linear equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter Topology
open FarTopology.InstantonClosed.Cylinder
open SeibergWitten (direction imQ spinorSMul)
open Manifold.FrameHodge (codifferential)
open FurtherProofs.MonopoleKnot
open SpectralFlow (SolvableOperator)
open InstantonFloer.Closed (OrientedFrame)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- Bounded solutions of a smooth equation are bounded with all derivatives. -/
theorem isBddSmooth_of_hasDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] {x : ℝ → X} {G : X → X} (hG : ContDiff ℝ ∞ G)
    (hx : ∀ t, HasDerivAt x (G (x t)) t) {C : ℝ} (hC : ∀ t, ‖x t‖ ≤ C) (j : ℕ) :
    IsBddSmooth j x := by
  induction j with
  | zero => exact ⟨continuous_iff_continuousAt.2 fun t => (hx t).continuousAt, C, hC⟩
  | succ j ih =>
    refine ⟨⟨C, hC⟩, _, hx, isBddSmooth_comp ih hG fun k => ?_⟩
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : X) C).exists_bound_of_continuousOn
      (hG.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).continuousOn
    exact ⟨D, fun t => hD _ (mem_closedBall_zero_iff.2 (hC t))⟩

/-- Sums of exponential functions, divided by a norm of all of them, are bounded with all
derivatives. -/
theorem isBddSmooth_exp_div_sqrt {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ι → ℝ) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (j : ℕ) : IsBddSmooth j fun (t : ℝ) (i : ι) =>
      Real.exp (-(μ i * t)) / √(∑ k, Real.exp (-(μ k * t)) ^ 2 * c k) := by
  set S : ℝ → ℝ := fun t => ∑ k, Real.exp (-(μ k * t)) ^ 2 * c k with hS
  have hE (t : ℝ) (i : ι) : 0 < Real.exp (-(μ i * t)) ^ 2 * c i := by have := hc i; positivity
  have hS0 (t : ℝ) : 0 < S t := Finset.sum_pos (fun i _ => hE t i) Finset.univ_nonempty
  have he (i : ι) (t : ℝ) : HasDerivAt (fun t => Real.exp (-(μ i * t)))
      (-(μ i) * Real.exp (-(μ i * t))) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (μ i)).neg.exp
  have hS' (t : ℝ) : HasDerivAt S (-2 * ∑ k, μ k * (Real.exp (-(μ k * t)) ^ 2 * c k)) t := by
    refine (HasDerivAt.fun_sum fun k _ => ((he k t).pow 2).mul_const (c k)).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring
  refine isBddSmooth_of_hasDerivAt (G := fun x i => (∑ k, μ k * c k * x k ^ 2 - μ i) * x i)
    (contDiff_pi.2 fun i => by fun_prop) (fun t => hasDerivAt_pi.2 fun i => ?_)
      (C := ∑ i, (√(c i))⁻¹) (fun t => ?_) j
  · have h1 := Real.sqrt_pos.2 (hS0 t)
    have h2 := Real.sq_sqrt (hS0 t).le
    refine ((he i t).div ((hS' t).sqrt (hS0 t).ne') h1.ne').congr_deriv ?_
    have h3 : ∑ k, μ k * c k * (Real.exp (-(μ k * t)) / √(S t)) ^ 2 =
        (∑ k, μ k * (Real.exp (-(μ k * t)) ^ 2 * c k)) / S t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow, h2]
      ring
    rw [h3]
    generalize √(S t) = r at h1 h2
    rw [← h2]
    field_simp
    ring
  · refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)).2 fun i => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => (√(c i))⁻¹) (fun i _ => by positivity)
      (Finset.mem_univ i))
    have h1 : Real.exp (-(μ i * t)) * √(c i) ≤ √(S t) := by
      rw [← Real.sqrt_sq (Real.exp_pos (-(μ i * t))).le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => Real.exp (-(μ k * t)) ^ 2 * c k)
        (fun k _ => (hE t k).le) (Finset.mem_univ i))
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (Real.sqrt_pos.2 (hS0 t)),
      ← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.2 (hc i))]
    exact h1

section Oriented

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (h : HasOneZero e.isFrame u q a)

include h

/-- The operators along spinors that converge in every order. -/
theorem HasOneZero.exists_haveOperators_spinorField {φ : EReal → Y → ℍ[ℝ]}
    (hφ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ t))
    (hc : IsConvergingFamily hT fun t => spinorField e (hφ t)) :
    ∃ K ∈ convergingTerms hT, HaveOperators q (fun t => ⟨a, 0, φ t⟩) hn 0 K := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨h.contMDiff, contMDiff_const⟩
  let S := fieldMul e (contMDiff_const (c := sectionSpinor))
  have hS : (fun _ => S) ∈ convergingTerms hT :=
    const_mem_convergingTerms (fieldMul_mem_adjointableTerms hJ contMDiff_const)
  let L := sliceOperator hn h.isTame.isSmoothMap hx
  have hL : L + freeOperator hn ∈ adjointableTerms hT :=
    sliceOperator_add_mem_adjointableTerms hu hu0 hn h.isTame hT hx
  obtain ⟨V, hV, hVv⟩ := exists_variationFamily hu hu0 h.isTame (hT := hT) h.contMDiff
  have hD : IsConvergingFamily hT fun t => L (spinorField e (hφ t)) := by
    obtain ⟨_, h1, -⟩ := hL
    convert (hc.map fun n => ⟨n, (h1 n).1⟩).add ((hc.map fun n => ⟨n + 1,
      hT.isScaleBounded_self n⟩).smul (.const (-1))) using 2 with t
    simp
  have hI : IsConvergingFamily hT fun t => spinorField e (contMDiff_spinorSMul (he := e.isFrame)
      (u := u) hn (contMDiff_const (c := Complex.I)) (hφ t)) := by
    obtain ⟨J, ⟨_, hJ, -⟩, -, -, hI⟩ := exists_extendedI_eq hu hu0 hn hT
    convert hc.map fun n => ⟨n, (hJ n).1⟩ using 2 with t
    refine FrameFields.ext' ((congrArg extendedSection ?_).trans
      (hI (0, 0, φ t) (spinorField e (hφ t)) rfl))
    refine Prod.ext (by ext; simp [extendedI]) (Prod.ext ?_ rfl)
    ext y k
    fin_cases k <;> simp [extendedI]
  have hN : IsConvergingFamily hT fun t => tripleField e (w := (fun y => ‖φ t y‖ ^ 2, 0))
      ⟨(contDiff_norm_sq ℝ).contMDiff.comp (hφ t), contMDiff_const, contMDiff_const⟩ := by
    let σ := WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]
    let κ := (extendedValue : _ →L[ℝ] SpinorPair) ∘L
      ContinuousLinearMap.inl ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])
    convert hc.bilin hJ hc (ContinuousLinearMap.compL ℝ SpinorPair ℝ SpinorPair κ ∘L
      (innerSL ℝ).bilinearComp σ σ) using 2 with t
    refine FrameFields.ext' (funext fun y => ?_)
    refine congrArg (fun r : ℝ => extendedValue (r, (0 : (Fin 3 → ℝ) × ℍ[ℝ]))) ?_
    exact (real_inner_self_eq_norm_sq _).symm
  have hΛ : IsConverging fun t => ⟪spinorField e (hφ t), L (spinorField e (hφ t))⟫ := by
    convert (hc 0).bilinear (hD 0) (innerSL ℝ) using 2 with t
    exact (UniformSpace.Completion.inner_coe _ _).symm
  have hP := smulRight_mem_convergingTerms hc hc
  refine ⟨_, add_mem (add_mem
    (sub_mem (const_mem_convergingTerms hL) (smul_mem_convergingTerms hΛ hS))
    (add_mem (hV _ hc) (smulRight_mem_convergingTerms hI hN)))
      (sub_mem (sub_mem (smul_mem_convergingTerms (hΛ.map (3 • ContinuousLinearMap.id ℝ ℝ)) hP)
        (mul_mem hP (hV _ hc))) (smul_mem_convergingTerms (.const 2)
          (smulRight_mem_convergingTerms hD hc))), fun t v => ?_⟩
  set w := extendedSection.symm ⇑v with hw
  have hws : IsSmoothExtended w := isSmoothExtended_symm v.contMDiff
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  have hDs := contMDiff_reducibleDirac hu hu0 h.isTame h.contMDiff (hφ t)
  have e1 : L (spinorField e (hφ t)) = spinorField e hDs := by
    refine FrameFields.ext' ((congrArg extendedSection (congrArg (pairHessian e.isFrame u q (a, 0))
      (extendedSection.symm_apply_apply (0, 0, φ t)))).trans ?_)
    rw [h.pairHessian_eq ⟨contMDiff_const, contMDiff_const, hφ t⟩]
    refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y =>
      funext fun k => ?_) rfl))
    · simp [codifferential, Manifold.frameDeriv_fun_const]
    · have h1 (k : Fin 3) : frameDeriv e.toFun k (0 : Y → ℝ) y = 0 :=
        frameDeriv_fun_const _ _ 0 y
      simp [frameCurl, Manifold.frameDeriv_fun_const, h1]
  have e2 : ⇑(S v) = extendedSection (0, 0, w.2.2) := by
    funext y
    have h1 : v y = extendedSection w y := by rw [hw, LinearEquiv.apply_symm_apply]
    rw [fieldMul_apply, h1, extendedSection_apply, extendedSection_apply, sectionSpinor_apply]
    simp [h0]
  have e3 {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (v : FrameFields e.isFrame SpinorPair) : ⟪spinorField e hψ, v⟫ =
        ∫ y, ⟪ψ y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume e.toFun :=
    inner_tripleField _ v
  have e4 : ⟪spinorField e (hφ t), V (spinorField e (hφ t)) v⟫ =
      ∫ y, ⟪φ t y, diracVariation e.isFrame u q a w.2.1 (φ t) y⟫ ∂frameVolume e.toFun := by
    rw [e3, hVv, LinearEquiv.symm_apply_apply]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [inner_add_right, real_inner_smul_right, inner_spinorSMul_I, hw]
  have e5 : ⟪spinorField e (hφ t), spinorField e hDs⟫ = rate e.isFrame u q ⟨a, 0, φ t⟩ := by
    rw [e3, rate, spinorGradient_reducible]
    exact integral_congr_ae (ae_of_all _ fun y => rfl)
  have e6 : deformedHessian e.isFrame u q 0 ⟨a, 0, φ t⟩ w =
    extendedHessian e.isFrame u q ⟨a, 0, φ t⟩ w := by simp [deformedHessian]
  rw [e6, h.extendedHessian_eq (hφ t) hws]
  have e7 : ⇑(L v) = extendedSection (pairHessian e.isFrame u q (a, 0) w) := rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.mul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
  simp only [e4, e1]
  simp only [e5, e3, e2, hVv, e7, h.pairHessian_eq hws, FrameFields.coe_add, FrameFields.coe_sub,
    FrameFields.coe_smul, ← hw]
  simp only [spinorField, tripleField, FrameFields.coe_mk, ← map_smul]
  have e9 (A T B C D : Y → SpinorPair) : A + T - B + C + D - T = A - B + C + D := by abel
  rw [e9]
  simp only [← map_add, ← map_sub]
  refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y =>
    funext fun k => ?_) (funext fun y => ?_)))
  · simp [mul_comm]
  · simp
  · simp
    module

end Oriented

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator hn)} (h : HasOneZero he u q a)

include h

/-- **The operators along a path** of reducible points over the flat connection converge. -/
theorem HasOneZero.exists_haveOperators {ι : Type} [Fintype ι] {f : ι → Y → ℍ[ℝ]}
    (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f i)) {x : EReal → ι → ℝ} (hx : IsConverging x) :
    ∃ K ∈ convergingTerms hT,
      HaveOperators q (fun t => ⟨a, 0, ∑ i, x t i • f i⟩) hn 0 K := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h1 (t : EReal) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ i, x t i • f i) := by
    simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun i _ =>
      (x t i • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hf i)
  let A : FrameFields e.isFrame SpinorPair →+ Y → SpinorPair :=
    { toFun := fun v => ⇑v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let B : (Y → ℍ[ℝ]) →ₗ[ℝ] Y → SpinorPair :=
    extendedSection.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _
  have h2 (t : EReal) : spinorField e (h1 t) = ∑ i, x t i • spinorField e (hf i) :=
    FrameFields.ext' (((map_sum B _ _).trans (Finset.sum_congr rfl fun i _ => map_smul B _ _)).trans
      (map_sum A (fun i => x t i • spinorField e (hf i)) _).symm)
  refine h.exists_haveOperators_spinorField h1 fun n => ?_
  convert hx.map (∑ i, (ContinuousLinearMap.proj i).smulRight (hT.embed n (spinorField e (hf i))))
    using 2 with t
  simp [h2]

/-- **The path over a solution** of the linear flow equation extends to the closed line. -/
theorem HasOneZero.exists_extended_path (F : DiracBasis he u q a) {z : ℤ →₀ ℂ}
    (hz : z.support.Nonempty) : ∃ γ : EReal → BlownUp Y, (∀ t : ℝ, γ t = F.path z t) ∧
      γ ⊥ = ⟨a, 0, F.line (z.support.max' hz)
        (‖z (z.support.max' hz)‖⁻¹ • z (z.support.max' hz))⟩ ∧
      γ ⊤ = ⟨a, 0, F.line (z.support.min' hz)
        (‖z (z.support.min' hz)‖⁻¹ • z (z.support.min' hz))⟩ ∧
      ∃ K ∈ convergingTerms hT, HaveOperators q γ hn 0 K := by
  have : Nonempty z.support := hz.to_subtype
  have h0 (i : z.support) : 0 < ‖z i‖ := norm_pos_iff.2 (Finsupp.mem_support_iff.1 i.2)
  let N (t : ℝ) : ℝ := √(∑ k : z.support, Real.exp (-(F.value k * t)) ^ 2 * ‖z k‖ ^ 2)
  have hN (t : ℝ) : √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) = N t := by
    have h1 := F.integral_inner_flow h z z t t
    simp only [real_inner_self_eq_norm_sq] at h1
    rw [h1, ← Finset.sum_coe_sort]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  let c (n : ℤ) (i : z.support) : ℝ := if i = n then ‖z n‖⁻¹ else 0
  let x (t : EReal) : z.support → ℝ := EReal.rec (motive := fun _ => z.support → ℝ)
    (c (z.support.max' hz)) (fun t i => Real.exp (-(F.value i * t)) / N t)
      (c (z.support.min' hz)) t
  have hl {l : Filter ℝ} [l.IsCountablyGenerated] {n : ℤ} (hn : n ∈ z.support)
      (hl : ∀ k ∈ z.support, k ≠ n →
        Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0)) :
      Tendsto (fun (t : ℝ) (i : z.support) => Real.exp (-(F.value i * t)) / N t) l (𝓝 (c n)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h1 : Tendsto (fun t => Real.exp (-((F.value i - F.value n) * t))) l
        (𝓝 (if (i : ℤ) = n then 1 else 0)) := by
      split_ifs with hi
      · simpa [hi] using tendsto_const_nhds
      · exact hl i i.2 hi
    have h2 := h1.div (F.tendsto_norm_flow h hl) (h0 ⟨n, hn⟩).ne'
    have h3 : c n i = (if (i : ℤ) = n then 1 else 0) / ‖z n‖ := by
      simp only [c]
      split_ifs <;> simp
    rw [h3]
    refine h2.congr fun t => ?_
    rw [Pi.div_apply, hN, ← div_div, ← Real.exp_sub]
    congr 2
    ring
  have hx : IsConverging x := ⟨isBddSmooth_exp_div_sqrt _ fun i => pow_pos (h0 i) 2,
    hl (z.support.max'_mem hz) (F.tendsto_exp_atBot z.support.le_max'),
    hl (z.support.min'_mem hz) (F.tendsto_exp_atTop fun k hk => z.support.min'_le k hk)⟩
  have hc {n : ℤ} (hn : n ∈ z.support) : (⟨a, 0, ∑ i, c n i • F.line i (z i)⟩ : BlownUp Y) =
      ⟨a, 0, F.line n (‖z n‖⁻¹ • z n)⟩ := by
    rw [F.line_smul, Finset.sum_eq_single ⟨n, hn⟩ (fun i _ hi => ?_) (by simp)]
    · simp [c]
    · simp [c, Subtype.coe_ne_coe.2 hi]
  obtain ⟨K, hK, hKx⟩ := h.exists_haveOperators (hT := hT)
    (fun i : z.support => F.contMDiff_line h i (z i)) hx
  refine ⟨_, fun t => ?_, hc (z.support.max'_mem hz), hc (z.support.min'_mem hz), K, hK, hKx⟩
  rw [DiracBasis.path, hN, F.flow_eq, Finset.smul_sum, ← Finset.sum_coe_sort z.support]
  refine congrArg (fun φ => (⟨a, 0, φ⟩ : BlownUp Y)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_smul, ← div_eq_inv_mul]
  rfl

end MonopoleFloer
