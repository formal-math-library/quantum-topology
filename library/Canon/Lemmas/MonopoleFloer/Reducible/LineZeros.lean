/-
The zeros of sections on the trajectories between neighbouring eigenvectors.
-/
import Canon.Lemmas.HeegaardFloer.ZeroSum
import Canon.Lemmas.MonopoleFloer.BlownUp.ConstantTrajectory
import Canon.Lemmas.MonopoleFloer.Reducible.LineSolutions

/-!
# Zeros of sections between neighbouring eigenvectors

A generic section of the basepoint bundle does not vanish at reducible critical points.  On the
directions of `φ + z ψ`, for two neighbouring eigenvectors, it has finitely many zeros, and these,
counted with signs, add up to one.

## Main results

* `MonopoleFloer.hasFDerivAt_sumPoint`: the derivative of a section.
* `MonopoleFloer.IsGenericSection.ne_zero`: critical points.
* `MonopoleFloer.finsum_sign_sumPoint`: the number of zeros.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter Bornology FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {φ ψ : Y → ℍ[ℝ]} {A : Y → Fin 3 → ℝ} {p : Y}
  {σ : BlownUp Y → ℂ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

section Plane

variable (hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
  (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hσ : IsBasepointSection e (direction he u) p σ)

include hA hφ hψ hσ

/-- Sections are smooth on the plane of two spinors. -/
private theorem contDiff_spinorSum :
    ContDiff ℝ ∞ fun w : ℂ × ℂ => σ ⟨A, 0, spinorSum he u φ ψ w⟩ := by
  have hr : Module.finrank ℝ (Fin 4 → ℝ) = Module.finrank ℝ (ℂ × ℂ) := by
    simp [Complex.finrank_real_complex]
  let T : (Fin 4 → ℝ) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq hr
  have h := (hσ.2 4 (fun x => ⟨A, 0, spinorSum he u φ ψ (T x)⟩) ⟨⟨hA.comp contMDiff_snd,
    contMDiff_spinorSum_family (contMDiff_direction he u hu hu0) hφ hψ T.contDiff⟩,
      contDiff_const⟩).comp T.symm.contDiff
  simpa only [Function.comp_def, T.apply_symm_apply] using h

/-- **The derivative of a section** along the variations of the trajectories. -/
theorem hasFDerivAt_sumPoint (δ : ℝ) :
    Differentiable ℝ (fun z => σ (sumPoint he u A φ ψ z)) ∧ ∀ z v,
      fderiv ℝ (fun z => σ (sumPoint he u A φ ψ z)) z v =
        sectionDeriv σ (linePath he u A φ ψ δ z) (lineVariation he u φ ψ δ z v) := by
  have hG := contDiff_spinorSum hu hu0 hA hφ hψ hσ
  have hG' (w : ℂ × ℂ) := (hG.differentiable (by simp) w).hasFDerivAt
  have hU (z : ℂ) := (contDiff_unitPair.differentiable (by simp) z).hasFDerivAt
  refine ⟨(hG.comp contDiff_unitPair).differentiable (by simp), fun z v => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => unitPair z + s • unitDeriv z v) (unitDeriv z v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitDeriv z v)).const_add (unitPair z)
  have h2 := (hG' (unitPair z + (0 : ℝ) • unitDeriv z v)).comp_hasDerivAt 0 h1
  rw [zero_smul, add_zero] at h2
  have h3 : fderiv ℝ (fun z => σ (sumPoint he u A φ ψ z)) z v = _ :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) ((hG' (unitPair z)).comp z (hU z)).fderiv
  rw [h3, ContinuousLinearMap.comp_apply, fderiv_unitPair, ← h2.deriv]
  refine congrArg (fun f : ℝ → ℂ => deriv f 0) (funext fun s => congrArg σ ?_)
  simp [linePath, sumPoint, lineVariation, BlownUp.move]

end Plane

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {q : Field Y → Field Y} (hq : IsTame he u q)

include hq

/-- **Generic sections do not vanish** at non-degenerate reducible critical points. -/
theorem IsGenericSection.ne_zero (hσ : IsGenericSection he u q p σ)
    (hN : IsNondegenerate he u q ⟨A, 0, φ⟩) : σ ⟨A, 0, φ⟩ ≠ 0 := by
  intro h0
  obtain ⟨hc, -⟩ := id hN
  have hn := contMDiff_direction he u hu hu0
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  set c : BlownUp Y := ⟨A, 0, φ⟩
  set a : CriticalClass he u q := Quot.mk _ ⟨c, hc⟩
  have hac : a.IsRepresentedBy he u q c := ⟨hc, rfl⟩
  have hγ := hac.isTrajectory_const
  obtain ⟨w, hw, hd, h1, h2⟩ := ((hσ.2 a a _ hγ h0).2 fun _ => rfl) 1
  obtain ⟨f, x, R, hf, hx, h3, h4, h5⟩ := exists_isDiracFlow hu hu0 hq hγ (fun _ => rfl)
    (fun _ => rfl) (hc.gradient_eq_zero hu hu0 hq) hw hd h1
  have hx0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (x 0) :=
    hx.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨z, hz⟩ := exists_eq_spinorSMul hu hu0 hq hN hx0 fun χ hχ n0 =>
    hx.integral_inner_eq_zero hu hu0 hq hac hac hγ (fun _ => rfl) (fun _ => rfl) hχ
      (lt_or_gt_of_ne n0) (h5 χ hχ.1.1.2 fun t => integral_inner_eq_zero_of_ne hu hu0 hq hc.1.1.1
        hχ.1.1.2 hφ n0 hχ.reducibleDirac_eq hc.reducibleDirac_eq) 0
  have h6 : z.re + R 0 = 0 := by
    have h7 := h4 0
    rw [hz] at h7
    refine Eq.trans ?_ h7
    have h8 (y : Y) : ⟪φ y, ((fun y => spinorSMul (direction he u y) z (φ y)) + R 0 • φ) y⟫ =
        (z.re + R 0) * ‖φ y‖ ^ 2 := by
      rw [Pi.add_apply, spinorSMul_re_add_im, Pi.smul_apply, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, inner_spinorSMul_I,
        real_inner_self_eq_norm_sq]
      ring
    exact ((integral_congr_ae (ae_of_all _ h8)).trans ((integral_const_mul _ _).trans
      ((congrArg (_ * ·) hc.1.2.2).trans (mul_one _)))).symm
  have h7 : w 0 = gaugeDirection (e := e) he u c (f + fun _ => z.im) := by
    rw [h3, gaugeDirection_add _ hf contMDiff_const, add_comm]
    refine congrArg (_ + ·) (Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl
      (funext fun y => ?_)))
    · exact ((congrArg (-2 * ·) (FrameHodge.frameDeriv_constant _ _ _)).trans (mul_zero _)).symm
    · change x 0 y + R 0 • φ y = z.im • spinorSMul _ Complex.I (φ y)
      rw [congrFun hz y, spinorSMul_re_add_im _ z, add_right_comm, ← add_smul, h6, zero_smul,
        zero_add]
  have h8 := hf.add (contMDiff_const (c := z.im))
  refine one_ne_zero (h2.symm.trans ?_)
  rw [sectionDeriv, h7]
  exact hσ.1.deriv_move_gaugeDirection he u hc.1.1 h8
    (isSmoothField_gaugeDirection he hn hc.1.1 h8) h0

variable (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q}
  (hac : a.IsRepresentedBy he u q ⟨A, 0, φ⟩) (hbc : b.IsRepresentedBy he u q ⟨A, 0, ψ⟩)
  (hlt : rate he u q ⟨A, 0, ψ⟩ < rate he u q ⟨A, 0, φ⟩)
  (hgap : ∀ c, IsCriticalPoint he u q c → c.radius = 0 → c.form = A →
    rate he u q c ≤ rate he u q ⟨A, 0, ψ⟩ ∨ rate he u q ⟨A, 0, φ⟩ ≤ rate he u q c)

include ha hac hbc hlt hgap

/-- **The number of zeros** of a generic section on the directions between two neighbouring
eigenvectors is one. -/
theorem finsum_sign_sumPoint (hσ : IsGenericSection he u q p σ) :
    (∀ z, σ (sumPoint he u A φ ψ z) = 0 → z ≠ 0 ∧
      (fderiv ℝ (fun z => σ (sumPoint he u A φ ψ z)) z).det ≠ 0) ∧
    {z | σ (sumPoint he u A φ ψ z) = 0}.Finite ∧
    ∑ᶠ z ∈ {z | σ (sumPoint he u A φ ψ z) = 0}, (SignType.sign
      (fderiv ℝ (fun z => σ (sumPoint he u A φ ψ z)) z).det : ℤ) = 1 := by
  have hc := hac.1
  have hc' := hbc.1
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc'.1.1.2
  have hn := contMDiff_direction he u hu hu0
  have hs := contMDiff_spinorSum hn hφ hψ
  have hG := contDiff_spinorSum hu hu0 hA hφ hψ hσ.1
  set δ := rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩
  obtain ⟨hd, hd'⟩ := hasFDerivAt_sumPoint hu hu0 hA hφ hψ hσ.1 δ
  have h1 (z : ℂ) (h0 : σ (sumPoint he u A φ ψ z) = 0) : z ≠ 0 ∧
      (fderiv ℝ (fun z => σ (sumPoint he u A φ ψ z)) z).det ≠ 0 := by
    have hz : z ≠ 0 := by
      rintro rfl
      refine hσ.ne_zero hu hu0 hq (ha.1 _ hc) (Eq.trans ?_ h0)
      exact congrArg (fun η => σ ⟨A, 0, η⟩) (funext fun y => by
        simp [unitPair, spinorSum_apply, spinorSMul])
    refine ⟨hz, fun h => ?_⟩
    have hγ := isTrajectory_linePath hu hu0 hq hc hc' hlt hac hbc hz
    have h2 : Function.Surjective (fderiv ℝ (fun z => σ (sumPoint he u A φ ψ z)) z) := fun c => by
      obtain ⟨w, hw, h3, h4, h5⟩ := ((hσ.2 a b _ hγ (by simpa [linePath] using h0)).2
        fun _ => rfl) c
      obtain ⟨v, f, hf, h6⟩ := exists_eq_lineVariation hu hu0 hq ha hac hbc hlt hgap hz hw h3 h4
      refine ⟨v, (hd' z v).trans (Eq.trans ?_ h5)⟩
      have hg := isSmoothField_gaugeDirection he hn (hγ.2.1 0).1 hf
      have h7 := hσ.1.deriv_move_add_smul he u (hγ.2.1 0).1
        (v := lineVariation he u φ ψ δ z v 0) ⟨contMDiff_const, hs _⟩ hg 1 1
      rw [one_smul, one_smul, one_smul, one_smul, hσ.1.deriv_move_gaugeDirection he u (hγ.2.1 0).1
        hf hg (by simpa [linePath] using h0), add_zero] at h7
      rw [sectionDeriv, sectionDeriv, h6]
      exact h7.symm
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2
      (LinearMap.injective_iff_surjective.2 h2))
  refine ⟨h1, HeegaardFloer.ModelDisk.finsum_sign_det_eq_one hd (fun z hz => (h1 z hz).2)
    (hσ.ne_zero hu hu0 hq (ha.1 _ hc')) ?_⟩
  -- far out the direction of `ψ` remains
  have h2 {ζ : ℂ} (hζ : ‖ζ‖ = 1) (w : ℂ × ℂ) : σ ⟨A, 0, spinorSum he u φ ψ (ζ * w.1, ζ * w.2)⟩ =
      ζ * σ ⟨A, 0, spinorSum he u φ ψ w⟩ := by
    rw [← hσ.1.1 _ _ (const_mem_gaugeGroup hζ) ⟨hA, hs w⟩]
    refine congrArg σ (BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_))
    · simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]
    · have h3 := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
      change spinorSum he u φ ψ _ y = spinorSMul _ ζ (spinorSum he u φ ψ w y)
      rw [spinorSum_apply, spinorSum_apply, SeibergWitten.spinorSMul_add,
        SeibergWitten.spinorSMul_spinorSMul h3, SeibergWitten.spinorSMul_spinorSMul h3, mul_comm ζ,
        mul_comm ζ]
  have h3 : Tendsto (fun z : ℂ => (‖z‖ / z * (unitPair (‖z‖ • (1 : ℂ))).1,
      (unitPair (‖z‖ • (1 : ℂ))).2)) (cobounded ℂ) (𝓝 (0, 1)) := by
    have h4 := (tendsto_unitPair one_ne_zero).comp (tendsto_norm_cobounded_atTop (E := ℂ))
    rw [norm_one, inv_one, one_smul] at h4
    have h5 := ((continuous_fst.tendsto _).comp h4).norm
    rw [norm_zero] at h5
    refine (squeeze_zero_norm (fun z => ?_) h5).prodMk_nhds ((continuous_snd.tendsto _).comp h4)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simp [div_self_le_one])
  have h4 := (hG.continuous.tendsto (0, 1)).comp h3
  rw [show spinorSum he u φ ψ (0, 1) = ψ from
    funext fun y => by simp [spinorSum_apply, spinorSMul]] at h4
  refine h4.congr' ((eventually_ne_cobounded 0).mono fun z hz => ?_)
  have h5 : ‖(‖z‖ / z : ℂ)‖ = 1 := by simp [hz]
  refine Eq.trans ?_ ((h2 h5 (unitPair z)).trans (mul_comm _ _))
  refine congrArg (fun w => σ ⟨A, 0, spinorSum he u φ ψ w⟩) ?_
  simp [unitPair]
  field_simp

end MonopoleFloer
