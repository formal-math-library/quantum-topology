import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Straightening maps of the solid torus along its core

A map of the cover of the solid torus which keeps the axis and is, along the axis, upper
triangular with positive diagonal agrees near the axis with a diffeomorphism which commutes with
the translation and is the identity far from the axis. The reparametrisation of the axis is done
by a cutoff, the linear parts by finitely many small displacements.

## Main results

* `Canon.TubeStraightening.exists_move_of_triangular`
* `Canon.TubeStraightening.IsTubeMove.exists_diffeomorph`
-/

noncomputable section

open Function Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace Canon.TubeStraightening

open UnknotTube (V)

/-- The point at `t` on the axis of the cover of the solid torus. -/
def axisPoint (t : ℝ) : V := EuclideanSpace.single 0 t

/-- The translation of the cover. -/
def shiftVec : V := axisPoint (2 * Real.pi)

/-- The disc coordinate on the cover. -/
def discPart : V →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ)

theorem discPart_apply (v : V) : discPart v = ⟨v 1, v 2⟩ := rfl

theorem solidTorusCoord_eq (v : V) : solidTorusCoord v = (Circle.exp (v 0), discPart v) := rfl

theorem discPart_axisPoint (t : ℝ) : discPart (axisPoint t) = 0 := by
  apply Complex.ext <;> simp [discPart_apply, axisPoint]

theorem axisPoint_zero_apply (t : ℝ) : axisPoint t 0 = t := by simp [axisPoint]

theorem eq_axisPoint {v : V} (h : discPart v = 0) : v = axisPoint (v 0) := by
  rw [discPart_apply, Complex.ext_iff] at h
  ext i
  fin_cases i <;> simp [axisPoint]
  exacts [h.1, h.2]

theorem norm_discPart (v : V) : ‖discPart v‖ = ‖v - axisPoint (v 0)‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, discPart_apply]
  simp [axisPoint, sq]

theorem norm_discPart_le (v : V) : ‖discPart v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Complex.sq_norm, Complex.normSq_apply, discPart_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 0)]

theorem discPart_add_shiftVec (v : V) : discPart (v + shiftVec) = discPart v := by
  rw [map_add, shiftVec, discPart_axisPoint, add_zero]

theorem axisPoint_add (s t : ℝ) : axisPoint (s + t) = axisPoint s + axisPoint t := by
  ext i; fin_cases i <;> simp [axisPoint]

theorem hasDerivAt_axisPoint (t : ℝ) : HasDerivAt axisPoint (axisPoint 1) t :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight (axisPoint 1)).hasDerivAt (x := t)).congr_of_eventuallyEq
    (.of_forall fun s => by ext i; simp [axisPoint]) |>.congr_deriv (by simp)

/-- The derivative of a periodic map is periodic. -/
theorem periodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F}
    (hf : Periodic f shiftVec) : Periodic (fderiv ℝ f) shiftVec := fun v => by
  rw [← fderiv_comp_add_right (f := f) shiftVec,
    show (fun x => f (x + shiftVec)) = f from funext hf]

/-- A strict bound on the axis on a periodic function holds near the whole axis. -/
theorem exists_radius {g : V → ℝ} (hg : Continuous g) (hp : Periodic g shiftVec) {b : ℝ}
    (h : ∀ t, g (axisPoint t) < b) : ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖discPart v‖ ≤ δ → g v < b := by
  let mk : ℝ → ℂ → V := fun t w => UnknotTube.splitEquiv.symm (t, w)
  have hmk : Continuous fun q : ℂ × ℝ => mk q.2 q.1 :=
    UnknotTube.splitEquiv.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), g (mk t w) < b := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hg.comp hmk).continuousAt.eventually (gt_mem_nhds ?_)
    have : mk t 0 = axisPoint t := by ext i; fin_cases i <;> simp [mk, axisPoint,
      UnknotTube.splitEquiv]
    simpa [this] using h t
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, half_pos hδ, fun v hv => ?_⟩
  have hper : Periodic (fun t => g (mk t (discPart v))) (2 * Real.pi) := fun t => by
    have : mk (t + 2 * Real.pi) (discPart v) = mk t (discPart v) + shiftVec := by
      ext i; fin_cases i <;> simp [mk, shiftVec, axisPoint, UnknotTube.splitEquiv]
    simp only [this, hp _]
  obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos (v 0)
  have hv' : mk (v 0) (discPart v) = v := UnknotTube.splitEquiv.symm_apply_apply v
  dsimp only at e
  rw [← hv', e]
  exact hball (by rw [dist_zero_right]; linarith) s ⟨hs.1, hs.2.le⟩

/-- A diffeomorphism of the cover that commutes with the translation and fixes all points far
from the axis. -/
def IsTubeMove (T : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) : Prop :=
  (∀ v, T (v + shiftVec) = T v + shiftVec) ∧ ∃ R : ℝ, ∀ v, R ≤ ‖discPart v‖ → T v = v

namespace IsTubeMove

variable {T S : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}

theorem refl : IsTubeMove (Diffeomorph.refl (𝓡 3) V ∞) :=
  ⟨fun _ => rfl, 0, fun _ _ => rfl⟩

theorem symm (hT : IsTubeMove T) : IsTubeMove T.symm := by
  obtain ⟨hs, R, hR⟩ := hT
  refine ⟨fun v => ?_, R, fun v hv => ?_⟩
  · apply T.injective
    show T (T.symm (v + shiftVec)) = T (T.symm v + shiftVec)
    rw [hs, T.apply_symm_apply, T.apply_symm_apply]
  · apply T.injective
    show T (T.symm v) = T v
    rw [T.apply_symm_apply, hR v hv]

theorem trans (hT : IsTubeMove T) (hS : IsTubeMove S) : IsTubeMove (T.trans S) := by
  obtain ⟨hs, R, hR⟩ := hT
  obtain ⟨hs', R', hR'⟩ := hS
  refine ⟨fun v => ?_, max R R', fun v hv => ?_⟩
  · simp [hs, hs']
  · simp [hR v (le_trans (le_max_left _ _) hv), hR' v (le_trans (le_max_right _ _) hv)]

theorem periodic_sub (hT : IsTubeMove T) : Periodic (fun v => T v - v) shiftVec := fun v => by
  simp [hT.1 v]

/-- A move of the cover is the lift of a diffeomorphism of the solid torus that fixes all points
far from the core. -/
theorem exists_diffeomorph (hT : IsTubeMove T) :
    ∃ D : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ),
      (∀ v, D (solidTorusCoord v) = solidTorusCoord (T v)) ∧
      ∃ R : ℝ, ∀ q : Circle × ℂ, R ≤ ‖q.2‖ → D q = q := by
  have hsurj : Surjective solidTorusCoord := fun q =>
    ⟨UnknotTube.splitEquiv.symm ((q.1 : ℂ).arg, q.2),
      Prod.ext (by simp [solidTorusCoord, UnknotTube.splitEquiv, Circle.exp_arg])
        (Complex.ext (by simp [solidTorusCoord, UnknotTube.splitEquiv])
          (by simp [solidTorusCoord, UnknotTube.splitEquiv]))⟩
  have hfib : ∀ {S : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}, IsTubeMove S → ∀ v w,
      solidTorusCoord v = solidTorusCoord w →
      solidTorusCoord (S v) = solidTorusCoord (S w) := by
    intro S hS v w h
    simp only [solidTorusCoord_eq, Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.1
    have hv : v = w + n • shiftVec := by
      have h1 := congrArg Complex.re h.2
      have h2 := congrArg Complex.im h.2
      simp only [discPart_apply] at h1 h2
      ext i
      fin_cases i <;> simp [shiftVec, axisPoint, hn, h1, h2]
    have hper : S v - v = S w - w := hv ▸ (hS.periodic_sub.zsmul n) w
    rw [show S v = S w + n • shiftVec by rw [← sub_add_cancel (S v) v, hper, hv]; abel]
    simp only [solidTorusCoord_eq, map_add, map_zsmul]
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨n, ?_⟩) ?_ <;> simp [shiftVec, axisPoint]
    exact .inr (by rw [show (EuclideanSpace.single 0 (2 * Real.pi) : V) = axisPoint (2 * Real.pi)
      from rfl, discPart_axisPoint])
  let desc : (V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) → Circle × ℂ → Circle × ℂ := fun S q =>
    solidTorusCoord (S (surjInv hsurj q))
  have hdesc : ∀ {S : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}, IsTubeMove S → ∀ v,
      desc S (solidTorusCoord v) = solidTorusCoord (S v) := fun hS v =>
    hfib hS _ _ (surjInv_eq hsurj _)
  have hsm : ∀ {S : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}, IsTubeMove S →
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (desc S) := fun {S} hS q => by
    obtain ⟨v, rfl⟩ := hsurj q
    refine (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).contMDiffAt_comp_iff_o.1 ?_
    rw [show desc S ∘ solidTorusCoord = solidTorusCoord ∘ S from funext (hdesc hS)]
    exact (TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff.comp S.contMDiff) v
  refine ⟨{ toFun := desc T
            invFun := desc T.symm
            left_inv := fun q => ?_
            right_inv := fun q => ?_
            contMDiff_toFun := hsm hT
            contMDiff_invFun := hsm hT.symm }, hdesc hT, ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj q
    rw [hdesc hT, hdesc hT.symm, T.symm_apply_apply]
  · obtain ⟨v, rfl⟩ := hsurj q
    rw [hdesc hT.symm, hdesc hT, T.apply_symm_apply]
  · obtain ⟨-, R, hR⟩ := hT
    refine ⟨R, fun q hq => ?_⟩
    obtain ⟨v, rfl⟩ := hsurj q
    show desc T (solidTorusCoord v) = _
    rw [hdesc ⟨‹_›, R, hR⟩, hR v hq]

end IsTubeMove

/-- A smooth bijection of the cover with injective derivatives is a diffeomorphism. -/
theorem exists_diffeomorph_of_bijective {f : V → V} (hf : ContDiff ℝ ∞ f) (hb : Bijective f)
    (hd : ∀ v, Injective (fderiv ℝ f v)) : ∃ T : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, ∀ v, T v = f v := by
  let A : V → V ≃L[ℝ] V := fun v =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f v).toLinearMap (hd v)).toContinuousLinearEquiv
  have hA : ∀ v, HasFDerivAt f (A v : V →L[ℝ] V) v := fun v =>
    (hf.differentiable (by simp) v).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hopen : IsOpenMap f := IsLocalHomeomorph.isOpenMap (f := f) fun v =>
    ⟨hf.contDiffAt.toOpenPartialHomeomorph f (hA v) (by simp),
      hf.contDiffAt.mem_toOpenPartialHomeomorph_source (hA v) (by simp), rfl⟩
  let Φ : V ≃ₜ V := (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hf.continuous hopen
  exact ⟨⟨Φ.toEquiv, hf.contMDiff, (Φ.contDiff_symm (f₀' := A) hA hf).contMDiff⟩, fun _ => rfl⟩

/-- A periodic displacement which vanishes on the axis and has small derivative there agrees
near the axis with a move. -/
theorem exists_small_step : ∃ c : ℝ, 0 < c ∧ ∀ {Y : V → V}, ContDiff ℝ ∞ Y →
    Periodic Y shiftVec → (∀ t, Y (axisPoint t) = 0) →
    (∀ t, ‖fderiv ℝ Y (axisPoint t)‖ ≤ c) →
    ∃ T, IsTubeMove T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖discPart v‖ ≤ δ → T v = v + Y v := by
  let f : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hfs : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hfs.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  set c := 1 / (4 * (1 + 2 * C)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun {Y} hY hYp hY0 hYd => ?_⟩
  obtain ⟨ε, hε, hsmall⟩ := exists_radius (hY.continuous_fderiv (by simp)).norm
    (fun v => by simp only [periodic_fderiv hYp v]) (b := 2 * c) fun t => by linarith [hYd t]
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  -- on the small tube the displacement is small
  have hval : ∀ v, ‖discPart v‖ ≤ 2 * δ → ‖Y v‖ ≤ 2 * c * (2 * δ) := by
    intro v hv
    have hs : Convex ℝ (discPart ⁻¹' Metric.closedBall (0 : ℂ) (2 * δ)) :=
      (convex_closedBall _ _).linear_preimage discPart.toLinearMap
    have := hs.norm_image_sub_le_of_norm_fderiv_le (f := Y) (C := 2 * c)
      (fun p _ => hY.differentiable (by simp) p)
      (fun p hp => (hsmall p (by linarith [mem_closedBall_zero_iff.1 hp])).le)
      (x := axisPoint (v 0)) (y := v) (by simp [discPart_axisPoint, hδ0.le])
      (mem_closedBall_zero_iff.2 hv)
    rw [hY0, sub_zero, ← norm_discPart] at this
    exact this.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  let X : V → V := fun v => f (δ⁻¹ • discPart v) • Y v
  have hX : ContDiff ℝ ∞ X := (hfs.comp (discPart.contDiff.const_smul δ⁻¹)).smul hY
  have hX0 : ∀ v, 2 * δ < ‖discPart v‖ → X v = 0 := fun v hv => by
    have : f (δ⁻¹ • discPart v) = 0 := f.zero_of_le_dist <| by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le,
        show f.rOut = 2 from rfl, le_inv_mul_iff₀ hδ0]
      linarith
    show f (δ⁻¹ • discPart v) • Y v = 0
    rw [this, zero_smul]
  have hbound : ∀ v, ‖fderiv ℝ X v‖₊ ≤ 1 / 2 := by
    intro v
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    rcases le_or_gt ‖discPart v‖ (2 * δ) with hv | hv
    · have hl : HasFDerivAt (fun p : V => f (δ⁻¹ • discPart p))
          ((fderiv ℝ f (δ⁻¹ • discPart v)).comp (δ⁻¹ • discPart)) v :=
        (hfs.differentiable (by simp) _).hasFDerivAt.comp v
          (discPart.hasFDerivAt.const_smul δ⁻¹)
      rw [(hl.fun_smul ((hY.differentiable (by simp) v).hasFDerivAt)).fderiv]
      have h1 : ‖f (δ⁻¹ • discPart v) • fderiv ℝ Y v w‖ ≤ 2 * c * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg f.nonneg]
        calc _ ≤ 1 * (‖fderiv ℝ Y v‖ * ‖w‖) :=
              mul_le_mul f.le_one ((fderiv ℝ Y v).le_opNorm w) (norm_nonneg _) zero_le_one
          _ ≤ _ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right (hsmall v (by linarith)).le (norm_nonneg _)
      have h2 : ‖fderiv ℝ f (δ⁻¹ • discPart v) (δ⁻¹ • discPart w) • Y v‖ ≤ 4 * c * C * ‖w‖ := by
        rw [norm_smul]
        calc _ ≤ (C * (δ⁻¹ * ‖w‖)) * (2 * c * (2 * δ)) := by
              refine mul_le_mul (((fderiv ℝ f _).le_opNorm _).trans
                (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)) (hval v hv) (norm_nonneg _)
                (by positivity)
              rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le]
              exact mul_le_mul_of_nonneg_left (norm_discPart_le w) (by positivity)
          _ = _ := by field_simp; ring
      calc _ ≤ 2 * c * ‖w‖ + 4 * c * C * ‖w‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = 1 / 2 * ‖w‖ := by rw [hc]; field_simp; ring
    · have : X =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const discPart.continuous.norm).mem_nhds hv]
          with p hp using hX0 p hp
      rw [this.fderiv_eq]
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, norm_zero]
      positivity
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, -⟩ := exists_displacement_isotopy hX hbound
  refine ⟨⟨⟨T 1, U 1, hUT 1, hTU 1⟩, (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩,
    ⟨fun v => ?_, 2 * δ + 1, fun v hv => ?_⟩, δ, hδ0, fun v hv => ?_⟩
  · show T 1 (v + shiftVec) = T 1 v + shiftVec
    simp only [hT1, X, discPart_add_shiftVec, hYp v]
    abel
  · show T 1 v = v
    rw [hT1, hX0 v (by linarith), add_zero]
  · show T 1 v = v + Y v
    rw [hT1]
    simp only [X]
    rw [f.one_of_mem_closedBall, one_smul]
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le,
      show f.rIn = 1 from rfl, inv_mul_le_iff₀ hδ0, mul_one]
    exact hv

/-- An increasing change of parameter of the axis is the restriction of a move which keeps the
disc coordinate. -/
theorem exists_axis_move {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hp : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) :
    ∃ T, IsTubeMove T ∧ (∀ v, discPart (T v) = discPart v) ∧
      ∀ t, T (axisPoint t) = axisPoint (φ t) := by
  let f : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let h : ℂ → ℝ → ℝ := fun w s => s + f w * (φ s - s)
  let F : V → V := fun v => v + axisPoint (h (discPart v) (v 0) - v 0)
  have hF0 : ∀ v, F v 0 = h (discPart v) (v 0) := fun v => by simp [F, axisPoint]
  have hFd : ∀ v, discPart (F v) = discPart v := fun v => by
    simp [F, discPart_axisPoint]
  have hsm : ContDiff ℝ ∞ F := by
    have h0 : ContDiff ℝ ∞ fun v : V => v 0 := UnknotTube.contDiff_coord 0
    refine contDiff_id.add ?_
    have : (fun v : V => axisPoint (h (discPart v) (v 0) - v 0)) = fun v =>
        (f (discPart v) * (φ (v 0) - v 0)) • axisPoint 1 := funext fun v => by
      ext i; fin_cases i <;> simp [h, axisPoint]
    rw [this]
    exact ((f.contDiff.comp discPart.contDiff).mul ((hφ.comp h0).sub h0)).smul contDiff_const
  have hhd : ∀ w s, HasDerivAt (h w) ((1 - f w) + f w * deriv φ s) s := fun w s =>
    ((hasDerivAt_id s).add (((hφ.differentiable (by simp) s).hasDerivAt.sub
      (hasDerivAt_id s)).const_mul (f w))).congr_deriv (by ring)
  have hpos : ∀ w s, 0 < (1 - f w) + f w * deriv φ s := fun w s => by
    rcases (f.nonneg (x := w)).lt_or_eq with h0 | h0
    · linarith [f.le_one (x := w), mul_pos h0 (hd s)]
    · simp [← h0]
  have hmono : ∀ w, StrictMono (h w) := fun w =>
    strictMono_of_deriv_pos fun s => (hhd w s).deriv ▸ hpos w s
  obtain ⟨B, hB⟩ : ∃ B, ∀ s, |φ s - s| ≤ B := by
    have hper : Periodic (fun s => φ s - s) (2 * Real.pi) := fun s => by simp [hp s]
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      (hφ.continuous.sub continuous_id).continuousOn
    refine ⟨B, fun s => ?_⟩
    obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos s
    rw [show φ s - s = φ u - u from e]
    exact hB u ⟨hu.1, hu.2.le⟩
  have hsurj : ∀ w, Surjective (h w) := fun w y => by
    have hc : Continuous (h w) := continuous_iff_continuousAt.2 fun s => (hhd w s).continuousAt
    have hb : ∀ s, |f w * (φ s - s)| ≤ B := fun s => by
      rw [abs_mul, abs_of_nonneg f.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) f.le_one).trans (hB s)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := y - B) (b := y + B)
      (by linarith [abs_nonneg (φ 0 - 0), hB 0]) hc.continuousOn (show y ∈ Icc _ _ from
        ⟨by show y - B + _ ≤ y; linarith [(abs_le.1 (hb (y - B))).2],
          by show y ≤ y + B + _; linarith [(abs_le.1 (hb (y + B))).1]⟩)
    exact ⟨s, hs⟩
  have hbij : Bijective F := by
    refine ⟨fun v w e => ?_, fun u => ?_⟩
    · have e1 : discPart v = discPart w := by rw [← hFd v, ← hFd w, e]
      have e0 := congrArg (fun u : V => u 0) e
      simp only [hF0, e1] at e0
      have e2 := (hmono _).injective e0
      simpa [F, e1, e2] using e
    · obtain ⟨s, hs⟩ := hsurj (discPart u) (u 0)
      refine ⟨u + axisPoint (s - u 0), ?_⟩
      have : (u + axisPoint (s - u 0)) 0 = s := by simp [axisPoint]
      simp only [F, this, map_add, discPart_axisPoint, add_zero, hs]
      rw [add_assoc, ← axisPoint_add]
      simp [axisPoint]
  have hinj : ∀ v, Injective (fderiv ℝ F v) := fun v => by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have hdF := (hsm.differentiable (by simp) v).hasFDerivAt
    have hdu : discPart u = 0 := by
      have := (discPart.hasFDerivAt.comp v hdF).unique
        (discPart.hasFDerivAt.congr_of_eventuallyEq (.of_forall hFd))
      have := DFunLike.congr_fun this u
      simpa [hu] using this.symm
    have hline := hdF.comp_hasDerivAt_of_eq (v 0)
      ((hasDerivAt_axisPoint (v 0)).const_add (v - axisPoint (v 0))) (by simp)
    have h0 : fderiv ℝ F v (axisPoint 1) 0 = (1 - f (discPart v)) + f (discPart v) * deriv φ (v 0) :=
      ((UnknotTube.coord 0).hasFDerivAt.comp_hasDerivAt (v 0) hline).unique
        ((hhd (discPart v) (v 0)).congr_of_eventuallyEq (.of_forall fun s => by
          show F (v - axisPoint (v 0) + axisPoint s) 0 = _
          rw [hF0, map_add, map_sub, discPart_axisPoint, discPart_axisPoint, sub_zero, add_zero]
          simp [axisPoint]))
    have e : fderiv ℝ F v u 0 = u 0 * fderiv ℝ F v (axisPoint 1) 0 := by
      conv_lhs => rw [eq_axisPoint hdu]
      rw [show axisPoint (u 0) = u 0 • axisPoint 1 by ext i; fin_cases i <;> simp [axisPoint],
        map_smul]
      simp
    rw [hu, h0] at e
    have : u 0 = 0 := by simpa [(hpos _ _).ne'] using e.symm
    rw [eq_axisPoint hdu, this]
    simp [axisPoint]
  obtain ⟨T, hT⟩ := exists_diffeomorph_of_bijective hsm hbij hinj
  refine ⟨T, ⟨fun v => ?_, 2, fun v hv => ?_⟩, fun v => by rw [hT, hFd], fun t => ?_⟩
  · simp only [hT, F, discPart_add_shiftVec]
    have : (v + shiftVec) 0 = v 0 + 2 * Real.pi := by simp [shiftVec, axisPoint]
    simp only [h, this, hp]
    rw [show φ (v 0) + 2 * Real.pi - (v 0 + 2 * Real.pi) = φ (v 0) - v 0 by ring]
    simp only [add_sub_cancel_left]
    abel
  · have : f (discPart v) = 0 := f.zero_of_le_dist (by simpa using hv)
    simp [hT, F, h, this, axisPoint]
  · have : f (0 : ℂ) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp only [hT, F, h, discPart_axisPoint, axisPoint_zero_apply, this]
    rw [← axisPoint_add]
    congr 1
    ring

/-- The straight path from the identity to an upper triangular map with positive diagonal
consists of injective maps. -/
theorem eq_zero_of_triangular {D : V →L[ℝ] V} (h0 : D (axisPoint 1) = axisPoint 1)
    (h21 : D (EuclideanSpace.single 1 1) 2 = 0) (h11 : 0 < D (EuclideanSpace.single 1 1) 1)
    (h22 : 0 < D (EuclideanSpace.single 2 1) 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u : V}
    (hu : (ContinuousLinearMap.id ℝ V + s • (D - ContinuousLinearMap.id ℝ V)) u = 0) : u = 0 := by
  have hdec : u = axisPoint (u 0) + u 1 • EuclideanSpace.single 1 1 +
      u 2 • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [axisPoint]
  have hDu : D u = u 0 • axisPoint 1 + u 1 • D (EuclideanSpace.single 1 1) +
      u 2 • D (EuclideanSpace.single 2 1) := by
    conv_lhs => rw [hdec]
    rw [show axisPoint (u 0) = u 0 • axisPoint 1 by ext i; fin_cases i <;> simp [axisPoint]]
    simp only [map_add, map_smul, h0]
  have e : ∀ i : Fin 3, (1 - s) * u i + s * D u i = 0 := fun i => by
    have := congrArg (fun x : V => x i) hu
    simp at this
    linear_combination this
  have a1 : (axisPoint 1 : V) 1 = 0 := by simp [axisPoint]
  have a2 : (axisPoint 1 : V) 2 = 0 := by simp [axisPoint]
  have e2 := e 2
  simp [hDu, h21, a2] at e2
  have p2 : 0 < (1 - s) + s * D (EuclideanSpace.single 2 1) 2 := by
    rcases hs.1.lt_or_eq with h | h
    · nlinarith [mul_pos h h22, hs.2]
    · simp [← h]
  have u2 : u 2 = 0 := (mul_eq_zero.1 (show ((1 - s) + s * D
    (EuclideanSpace.single 2 1) 2) * u 2 = 0 by linear_combination e2)).resolve_left p2.ne'
  have e1 := e 1
  simp [hDu, u2, a1] at e1
  have p1 : 0 < (1 - s) + s * D (EuclideanSpace.single 1 1) 1 := by
    rcases hs.1.lt_or_eq with h | h
    · nlinarith [mul_pos h h11, hs.2]
    · simp [← h]
  have u1 : u 1 = 0 := (mul_eq_zero.1 (show ((1 - s) + s * D
    (EuclideanSpace.single 1 1) 1) * u 1 = 0 by linear_combination e1)).resolve_left p1.ne'
  have e0 := e 0
  simp [hDu, u1, u2, axisPoint_zero_apply] at e0
  have u0 : u 0 = 0 := by linear_combination e0
  rw [hdec, u0, u1, u2]
  simp [axisPoint]

/-- A move near the axis is followed, by one small step, to a nearby map fixing the axis. -/
theorem exists_move_next {c : ℝ} (hstep : ∀ {Y : V → V}, ContDiff ℝ ∞ Y → Periodic Y shiftVec →
      (∀ t, Y (axisPoint t) = 0) → (∀ t, ‖fderiv ℝ Y (axisPoint t)‖ ≤ c) →
      ∃ T, IsTubeMove T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖discPart v‖ ≤ δ → T v = v + Y v)
    (hc : 0 ≤ c) {P Q : V → V} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hQp : ∀ v, Q (v + shiftVec) = Q v + shiftVec) (hPa : ∀ t, P (axisPoint t) = axisPoint t)
    (hQa : ∀ t, Q (axisPoint t) = axisPoint t)
    (hclose : ∀ t v, ‖fderiv ℝ Q (axisPoint t) v - fderiv ℝ P (axisPoint t) v‖ ≤
      c * ‖fderiv ℝ P (axisPoint t) v‖)
    {T : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hT : IsTubeMove T) {δ : ℝ} (hδ : 0 < δ)
    (hTeq : ∀ v, ‖discPart v‖ ≤ δ → T v = P v) :
    ∃ S, IsTubeMove S ∧ ∃ δ' : ℝ, 0 < δ' ∧ ∀ v, ‖discPart v‖ ≤ δ' → S v = Q v := by
  let Y : V → V := fun v => Q (T.symm v) - v
  have hY : ContDiff ℝ ∞ Y := (hQ.comp T.symm.contMDiff.contDiff).sub contDiff_id
  have hYp : Periodic Y shiftVec := fun v => by simp [Y, hT.symm.1, hQp]
  have hTa : ∀ t, T (axisPoint t) = axisPoint t := fun t => by
    rw [hTeq _ (by simp [discPart_axisPoint, hδ.le]), hPa]
  have hTsa : ∀ t, T.symm (axisPoint t) = axisPoint t := fun t => by
    conv_lhs => rw [← hTa t, T.symm_apply_apply]
  have hY0 : ∀ t, Y (axisPoint t) = 0 := fun t => by simp [Y, hTsa, hQa]
  have hYd : ∀ t, ‖fderiv ℝ Y (axisPoint t)‖ ≤ c := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
    have hS : HasFDerivAt T.symm (fderiv ℝ T.symm (axisPoint t)) (axisPoint t) :=
      (T.symm.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt
    have hTd : HasFDerivAt T (fderiv ℝ P (axisPoint t)) (axisPoint t) := by
      refine (hP.differentiable (by simp) _).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt discPart.continuous.norm continuous_const).mem_nhds
        (show ‖discPart (axisPoint t)‖ < δ by simpa [discPart_axisPoint] using hδ)] with v hv
        using hTeq v (le_of_lt hv)
    have hYD : HasFDerivAt Y ((fderiv ℝ Q (axisPoint t)).comp (fderiv ℝ T.symm (axisPoint t)) -
        ContinuousLinearMap.id ℝ V) (axisPoint t) :=
      ((((hTsa t).symm ▸ (hQ.differentiable (by simp) _).hasFDerivAt :
        HasFDerivAt Q (fderiv ℝ Q (axisPoint t)) (T.symm (axisPoint t))).comp _ hS).sub
        (hasFDerivAt_id _))
    set v := fderiv ℝ T.symm (axisPoint t) w with hv
    have hw : fderiv ℝ P (axisPoint t) v = w := by
      have hTd' : HasFDerivAt T (fderiv ℝ P (axisPoint t)) (T.symm (axisPoint t)) := by
        rwa [hTsa]
      have h' := (hTd'.comp (axisPoint t) hS).unique
        ((hasFDerivAt_id (axisPoint t)).congr_of_eventuallyEq
          (.of_forall fun x => T.apply_symm_apply x))
      exact DFunLike.congr_fun h' w
    rw [hYD.fderiv]
    show ‖fderiv ℝ Q (axisPoint t) v - w‖ ≤ c * ‖w‖
    rw [← hw]
    exact hclose t v
  obtain ⟨S, hS, δ', hδ', hSeq⟩ := hstep hY hYp hY0 hYd
  obtain ⟨δ'', hδ'', hδT⟩ := exists_radius (g := fun v => ‖discPart (T v)‖)
    (discPart.continuous.comp T.contMDiff.continuous).norm
    (fun v => by simp only [hT.1, discPart_add_shiftVec])
    (b := δ') fun t => by simpa [hTa, discPart_axisPoint] using hδ'
  refine ⟨T.trans S, hT.trans hS, δ'', hδ'', fun v hv => ?_⟩
  show S (T v) = Q v
  rw [hSeq _ (hδT v hv).le]
  simp [Y]

/-- A periodic continuous family of injective linear maps, parametrised by a compact interval,
is bounded below uniformly. -/
theorem exists_lower_bound {A : ℝ → ℝ → V →L[ℝ] V} (hc : Continuous fun q : ℝ × ℝ => A q.1 q.2)
    (hp : ∀ s, Periodic (A s) (2 * Real.pi))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u, A s t u = 0 → u = 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u, m * ‖u‖ ≤ ‖A s t u‖ := by
  have hQ : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Metric.sphere (0 : V) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  have hcont : Continuous fun q : (ℝ × ℝ) × V => ‖A q.1.1 q.1.2 q.2‖ :=
    ((hc.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨m, hm, hmb⟩ := hQ.exists_forall_le' hcont.continuousOn (a := (0 : ℝ))
    fun q hq => norm_pos_iff.2 fun h => by
      have hv := mem_sphere_zero_iff_norm.1 hq.2
      rw [hinj _ hq.1.1 _ _ h, norm_zero] at hv
      exact zero_ne_one hv
  refine ⟨m, hm, fun s hs t u => ?_⟩
  obtain ⟨t', ht', e⟩ := (hp s).exists_mem_Ico₀ Real.two_pi_pos t
  rw [e]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have := hmb ((s, t'), ‖u‖⁻¹ • u)
    ⟨⟨hs, ht'.1, ht'.2.le⟩, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)⟩
  simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
  rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hu), mul_comm] at this

/-- A map which fixes the axis agrees near it with a move, if the straight path from the identity
to it is regular along the axis. -/
theorem exists_move_of_fixed {H : V → V} (hH : ContDiff ℝ ∞ H)
    (hHp : ∀ v, H (v + shiftVec) = H v + shiftVec) (hHa : ∀ t, H (axisPoint t) = axisPoint t)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t u, (ContinuousLinearMap.id ℝ V +
      s • (fderiv ℝ H (axisPoint t) - ContinuousLinearMap.id ℝ V)) u = 0 → u = 0) :
    ∃ T, IsTubeMove T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖discPart v‖ ≤ δ → T v = H v := by
  let H' : ℝ → V → V := fun s v => v + s • (H v - v)
  let L : ℝ → V →L[ℝ] V := fun t => fderiv ℝ H (axisPoint t) - ContinuousLinearMap.id ℝ V
  have hH' : ∀ s, ContDiff ℝ ∞ (H' s) := fun s =>
    contDiff_id.add ((hH.sub contDiff_id).const_smul s)
  have hH'd : ∀ s t, fderiv ℝ (H' s) (axisPoint t) = ContinuousLinearMap.id ℝ V + s • L t :=
    fun s t => ((hasFDerivAt_id _).add ((((hH.differentiable (by simp) _).hasFDerivAt).sub
      (hasFDerivAt_id _)).const_smul s)).fderiv
  have hH'a : ∀ s t, H' s (axisPoint t) = axisPoint t := fun s t => by simp [H', hHa]
  have hH'p : ∀ s v, H' s (v + shiftVec) = H' s v + shiftVec := fun s v => by
    simp only [H', hHp, add_sub_add_right_eq_sub]
    abel
  have hLp : Periodic L (2 * Real.pi) := fun t => by
    have := periodic_fderiv (f := fun v => H v - v) (fun v => by simp [hHp v]) (axisPoint t)
    rw [fderiv_fun_sub (hH.differentiable (by simp) _) differentiableAt_fun_id,
      fderiv_fun_sub (hH.differentiable (by simp) _) differentiableAt_fun_id, fderiv_fun_id,
      fderiv_fun_id, shiftVec, ← axisPoint_add] at this
    exact this
  have hLc : Continuous L := ((hH.continuous_fderiv (by simp)).comp
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_axisPoint t).continuousAt)).sub
      continuous_const
  obtain ⟨m, hm, hmA⟩ := exists_lower_bound
    (A := fun s t => ContinuousLinearMap.id ℝ V + s • L t)
    (continuous_const.add (continuous_fst.smul (hLc.comp continuous_snd)))
    (fun s t => by simp only [hLp t]) hinj
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hLc.continuousOn
  have hCt : ∀ t, ‖L t‖ ≤ C := fun t => by
    obtain ⟨t', ht', e⟩ := hLp.exists_mem_Ico₀ Real.two_pi_pos t
    exact e ▸ hC t' ⟨ht'.1, ht'.2.le⟩
  obtain ⟨c, hc, hstep⟩ := exists_small_step
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (m * c))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCt 0)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hnC : C ≤ c * (m * n) := by
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  -- follow the path by small steps
  have key : ∀ k : ℕ, k ≤ n → ∃ T, IsTubeMove T ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖discPart v‖ ≤ δ → T v = H' ((k : ℝ) / n) v := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨_, IsTubeMove.refl, 1, one_pos, fun v _ => by simp [H']⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hT, δ, hδ, hTeq⟩ := ih (Nat.le_of_succ_le hk)
      have haI : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one hn0]; exact_mod_cast Nat.le_of_succ_le hk⟩
      refine exists_move_next hstep hc.le (hH' _) (hH' _) (hH'p _) (hH'a _) (hH'a _)
        (fun t v => ?_) hT hδ hTeq
      rw [hH'd, hH'd]
      have e : (ContinuousLinearMap.id ℝ V + (((k + 1 : ℕ) : ℝ) / n) • L t) v -
          (ContinuousLinearMap.id ℝ V + ((k : ℝ) / n) • L t) v = (n : ℝ)⁻¹ • L t v := by
        push_cast
        simp [add_div, add_smul]
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_le_iff₀ hn0]
      calc _ ≤ C * ‖v‖ := ((L t).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hCt t) (norm_nonneg _))
        _ ≤ c * (m * n) * ‖v‖ := mul_le_mul_of_nonneg_right hnC (norm_nonneg _)
        _ = n * (c * (m * ‖v‖)) := by ring
        _ ≤ _ := by
          gcongr
          exact hmA _ haI t v
  obtain ⟨T, hT, δ, hδ, hTeq⟩ := key n le_rfl
  refine ⟨T, hT, δ, hδ, fun v hv => ?_⟩
  rw [hTeq v hv, div_self hn0.ne']
  simp [H']

/-- A map of the cover which keeps the axis and is, along the axis, upper triangular with
positive diagonal agrees near the axis with a move. -/
theorem exists_move_of_triangular {G : V → V} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ v, G (v + shiftVec) = G v + shiftVec) (haxis : ∀ t, discPart (G (axisPoint t)) = 0)
    (h21 : ∀ t, fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 2 = 0)
    (h00 : ∀ t, 0 < fderiv ℝ G (axisPoint t) (axisPoint 1) 0)
    (h11 : ∀ t, 0 < fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 1)
    (h22 : ∀ t, 0 < fderiv ℝ G (axisPoint t) (EuclideanSpace.single 2 1) 2) :
    ∃ T, IsTubeMove T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖discPart v‖ ≤ δ → T v = G v := by
  -- the change of parameter of the axis
  let φ : ℝ → ℝ := fun t => G (axisPoint t) 0
  have hGd : ∀ v, HasFDerivAt G (fderiv ℝ G v) v := fun v =>
    (hG.differentiable (by simp) v).hasFDerivAt
  have hφd : ∀ t, HasDerivAt φ (fderiv ℝ G (axisPoint t) (axisPoint 1) 0) t := fun t =>
    (UnknotTube.coord 0).hasFDerivAt.comp_hasDerivAt t
      ((hGd _).comp_hasDerivAt t (hasDerivAt_axisPoint t))
  have hφp : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi := fun t => by
    simp only [φ, axisPoint_add, show axisPoint (2 * Real.pi) = shiftVec from rfl, hper]
    simp [shiftVec, axisPoint]
  have hGaxis : ∀ t, G (axisPoint t) = axisPoint (φ t) := fun t => eq_axisPoint (haxis t)
  have hφsm : ContDiff ℝ ∞ φ := by
    have hs : ContDiff ℝ ∞ axisPoint := by
      rw [show axisPoint = fun t : ℝ => t • axisPoint 1 from funext fun t => by
        ext i; fin_cases i <;> simp [axisPoint]]
      exact contDiff_id.smul contDiff_const
    exact (UnknotTube.contDiff_coord 0).comp (hG.comp hs)
  obtain ⟨T₁, hT₁, hT₁d, hT₁a⟩ := exists_axis_move hφsm
    (fun t => (hφd t).deriv ▸ h00 t) hφp
  let H : V → V := fun v => T₁.symm (G v)
  have hH : ContDiff ℝ ∞ H := T₁.symm.contMDiff.contDiff.comp hG
  have hHp : ∀ v, H (v + shiftVec) = H v + shiftVec := fun v => by
    simp only [H, hper, hT₁.symm.1]
  have hHa : ∀ t, H (axisPoint t) = axisPoint t := fun t => by
    simp only [H, hGaxis, ← hT₁a, T₁.symm_apply_apply]
  have hHd : ∀ v, discPart (H v) = discPart (G v) := fun v => by
    rw [← hT₁d (H v)]
    simp [H]
  have hHD : ∀ v, HasFDerivAt H (fderiv ℝ H v) v := fun v =>
    (hH.differentiable (by simp) v).hasFDerivAt
  have hHdD : ∀ v u, discPart (fderiv ℝ H v u) = discPart (fderiv ℝ G v u) := fun v u =>
    DFunLike.congr_fun ((discPart.hasFDerivAt.comp v (hHD v)).unique
      ((discPart.hasFDerivAt.comp v (hGd v)).congr_of_eventuallyEq (.of_forall hHd))) u
  have he0 : ∀ t, fderiv ℝ H (axisPoint t) (axisPoint 1) = axisPoint 1 := fun t =>
    ((hHD _).comp_hasDerivAt t (hasDerivAt_axisPoint t)).unique
      ((hasDerivAt_axisPoint t).congr_of_eventuallyEq (.of_forall hHa))
  obtain ⟨T, hT, δ, hδ, hTeq⟩ := exists_move_of_fixed hH hHp hHa fun s hs t u hu =>
    eq_zero_of_triangular (he0 t)
      ((congrArg Complex.im (hHdD _ _)).trans (h21 t))
      ((h11 t).trans_eq (congrArg Complex.re (hHdD _ _)).symm)
      ((h22 t).trans_eq (congrArg Complex.im (hHdD _ _)).symm) hs hu
  refine ⟨T.trans T₁, hT.trans hT₁, δ, hδ, fun v hv => ?_⟩
  show T₁ (T v) = G v
  rw [hTeq v hv]
  simp [H]

end Canon.TubeStraightening
