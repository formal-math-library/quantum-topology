import Canon.Other.Proofs.Lemmas.Skein.Slide.SquashProfiles
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.Shell
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial shifts of the open solid torus

Off the core of the open solid torus a positive increasing profile of the distance from the core
moves points along the radii of the meridian discs, preserving the orientation.

## Main results

* `Canon.SolidTorus.preservesOrientationAt_radialShift`
* `Canon.SolidTorus.IsRadialProfile.blend`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

/-- Moving along the radii of the meridian discs by a profile of the distance from the core. -/
def radialShift (ρ : ℝ → ℝ) (p : Circle × ℂ) : Circle × ℂ := (p.1, (ρ ‖p.2‖ / ‖p.2‖) • p.2)

/-- A profile that is smooth, increasing and above a bound at all positive distances. -/
structure IsRadialProfile (b : ℝ) (ρ : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ b
  contDiffAt : ∀ r, 0 < r → ContDiffAt ℝ ∞ ρ r
  lt : ∀ r, 0 < r → b < ρ r
  deriv_pos : ∀ r, 0 < r → 0 < deriv ρ r

namespace IsRadialProfile

variable {b : ℝ} {ρ ρ' : ℝ → ℝ}

lemma pos (h : IsRadialProfile b ρ) {r : ℝ} (hr : 0 < r) : 0 < ρ r :=
  h.nonneg.trans_lt (h.lt r hr)

lemma mono (h : IsRadialProfile b ρ) {b' : ℝ} (hb' : 0 ≤ b') (hle : b' ≤ b) :
    IsRadialProfile b' ρ :=
  ⟨hb', h.contDiffAt, fun r hr => hle.trans_lt (h.lt r hr), h.deriv_pos⟩

lemma strictMonoOn (h : IsRadialProfile b ρ) : StrictMonoOn ρ (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun r hr => (h.contDiffAt r hr).continuousAt.continuousWithinAt) fun r hr =>
      h.deriv_pos r (interior_Ioi.subset hr)

/-- Profiles compose. -/
lemma comp {c : ℝ} (h : IsRadialProfile c ρ) (h' : IsRadialProfile b ρ') :
    IsRadialProfile c (ρ ∘ ρ') := by
  refine ⟨h.nonneg, fun r hr => (h.contDiffAt _ (h'.pos hr)).comp r (h'.contDiffAt r hr),
    fun r hr => h.lt _ (h'.pos hr), fun r hr => ?_⟩
  rw [((h.contDiffAt _ (h'.pos hr)).differentiableAt (by simp)).hasDerivAt.comp r
    ((h'.contDiffAt r hr).differentiableAt (by simp)).hasDerivAt |>.deriv]
  exact mul_pos (h.deriv_pos _ (h'.pos hr)) (h'.deriv_pos r hr)

/-- A positive multiple of a profile is one. -/
lemma const_mul (h : IsRadialProfile b ρ) {c : ℝ} (hc : 0 < c) :
    IsRadialProfile 0 fun r => c * ρ r :=
  ⟨le_rfl, fun r hr => contDiffAt_const.mul (h.contDiffAt r hr), fun r hr => mul_pos hc (h.pos hr),
    fun r hr => by
      rw [(((h.contDiffAt r hr).differentiableAt (by simp)).hasDerivAt.const_mul c).deriv]
      exact mul_pos hc (h.deriv_pos r hr)⟩

end IsRadialProfile

/-- The distance itself is a profile. -/
lemma isRadialProfile_id : IsRadialProfile 0 id :=
  ⟨le_rfl, fun _ _ => contDiffAt_id, fun _ hr => hr, fun r _ => by simp⟩

/-- The profile of the tube. -/
def tubeProfile (r : ℝ) : ℝ := r / √(r ^ 2 + 2)

lemma isRadialProfile_tubeProfile : IsRadialProfile 0 tubeProfile := by
  have hq : ∀ r : ℝ, 0 < r ^ 2 + 2 := fun r => by positivity
  refine ⟨le_rfl, fun r _ => contDiffAt_id.div (((contDiff_id.pow 2).add
    contDiff_const).contDiffAt.sqrt (hq r).ne') (Real.sqrt_pos.2 (hq r)).ne',
    fun r hr => div_pos hr (Real.sqrt_pos.2 (hq r)), fun r _ => ?_⟩
  have hd := (hasDerivAt_id r).fun_div
    (((hasDerivAt_pow 2 r).add_const 2).sqrt (hq r).ne') (Real.sqrt_pos.2 (hq r)).ne'
  rw [show deriv tubeProfile r = _ from hd.deriv]
  have hs : 0 < √(r ^ 2 + 2) := Real.sqrt_pos.2 (hq r)
  have hsq : √(r ^ 2 + 2) ^ 2 = r ^ 2 + 2 := Real.sq_sqrt (hq r).le
  refine div_pos ?_ (pow_pos hs 2)
  simp only [id, one_mul]
  rw [show √(r ^ 2 + 2) - r * (↑(2 : ℕ) * r ^ (2 - 1) / (2 * √(r ^ 2 + 2))) =
    2 / √(r ^ 2 + 2) by field_simp; push_cast; nlinarith]
  positivity

lemma tubeProfile_lt_one (r : ℝ) : tubeProfile r < 1 := by
  rw [tubeProfile, div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The profile of the lower half of the shell. -/
def lowerProfile (r : ℝ) : ℝ := √(2 * r ^ 2 + 1)

lemma isRadialProfile_lowerProfile : IsRadialProfile 1 lowerProfile := by
  refine ⟨zero_le_one, fun r _ => ((contDiff_const.mul (contDiff_id.pow 2)).add
    contDiff_const).contDiffAt.sqrt (by positivity), fun r hr => ?_, fun r hr => ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · have hd := (((hasDerivAt_pow 2 r).const_mul 2).add_const 1).sqrt
      (show (2 : ℝ) * r ^ 2 + 1 ≠ 0 by positivity)
    rw [show deriv lowerProfile r = _ from hd.deriv]
    positivity

/-- The push of the distances above `12 / 5` is a profile. -/
lemma isRadialProfile_push : IsRadialProfile (12 / 5) Skein.Torus.push :=
  ⟨by norm_num, fun _ _ => Skein.Torus.contDiff_push.contDiffAt,
    fun _ hr => Skein.Torus.lt_push hr, fun r _ => Skein.Torus.deriv_push_pos r⟩

variable {b : ℝ} {ρ ρ' : ℝ → ℝ}

@[simp] lemma radialShift_fst (ρ : ℝ → ℝ) (p : Circle × ℂ) : (radialShift ρ p).1 = p.1 := rfl

lemma norm_radialShift_snd (h : IsRadialProfile b ρ) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    ‖(radialShift ρ p).2‖ = ρ ‖p.2‖ := by
  have hr := norm_pos_iff.2 hp
  rw [radialShift, norm_smul, Real.norm_of_nonneg (div_pos (h.pos hr) hr).le,
    div_mul_cancel₀ _ hr.ne']

lemma radialShift_snd_ne_zero (h : IsRadialProfile b ρ) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    (radialShift ρ p).2 ≠ 0 :=
  norm_pos_iff.1 ((norm_radialShift_snd h hp).symm ▸ h.pos (norm_pos_iff.2 hp))

lemma radialShift_comp (h : IsRadialProfile b ρ) (ρ' : ℝ → ℝ) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    radialShift ρ' (radialShift ρ p) = radialShift (ρ' ∘ ρ) p := by
  have hr := norm_pos_iff.2 hp
  refine Prod.ext rfl ?_
  show (ρ' ‖(radialShift ρ p).2‖ / ‖(radialShift ρ p).2‖) • (ρ ‖p.2‖ / ‖p.2‖) • p.2 = _
  rw [norm_radialShift_snd h hp, smul_smul]
  refine congrArg (· • p.2) ?_
  have := (h.pos hr).ne'
  simp only [comp_apply]
  field_simp

lemma radialShift_eq_self {p : Circle × ℂ} (h : ρ ‖p.2‖ = ‖p.2‖) : radialShift ρ p = p := by
  refine Prod.ext rfl ?_
  show (ρ ‖p.2‖ / ‖p.2‖) • p.2 = p.2
  rcases eq_or_ne p.2 0 with hp | hp
  · simp [hp]
  · rw [h, div_self (norm_ne_zero_iff.2 hp), one_smul]

lemma radialShift_id (p : Circle × ℂ) : radialShift id p = p := radialShift_eq_self rfl

lemma radialShift_injOn (h : IsRadialProfile b ρ) :
    InjOn (radialShift ρ) {p | p.2 ≠ 0} := fun p hp q hq e => by
  have hn := congrArg (fun x : Circle × ℂ => ‖x.2‖) e
  simp only [norm_radialShift_snd h hp, norm_radialShift_snd h hq] at hn
  have hpq : ‖p.2‖ = ‖q.2‖ := h.strictMonoOn.injOn (norm_pos_iff.2 hp) (norm_pos_iff.2 hq) hn
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
  refine Prod.ext h₁ ?_
  simp only [radialShift, hpq] at h₂
  exact smul_right_injective ℂ (div_pos (h.pos (norm_pos_iff.2 hq)) (norm_pos_iff.2 hq)).ne' h₂

/-- A family of profiles, smooth in both variables, gives a smooth family of shifts. -/
lemma contMDiffAt_radialShift_family {P : ℝ × ℝ → ℝ} {x : ℝ × (Circle × ℂ)} (hx : x.2.2 ≠ 0)
    (hP : ContDiffAt ℝ ∞ P (x.1, ‖x.2.2‖)) :
    ContMDiffAt (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun y : ℝ × (Circle × ℂ) => radialShift (fun r => P (y.1, r)) y.2) x := by
  refine (contMDiff_fst.comp contMDiff_snd).contMDiffAt.prodMk ?_
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) (x.1, x.2.2) :=
    (contDiffAt_norm ℝ hx).comp (f := Prod.snd) (x.1, x.2.2) contDiffAt_snd
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (P (q.1, ‖q.2‖) / ‖q.2‖) • q.2) (x.1, x.2.2) :=
    ((hP.comp (f := fun q : ℝ × ℂ => (q.1, ‖q.2‖)) (x.1, x.2.2)
      (contDiffAt_fst.prodMk hn)).div hn (norm_ne_zero_iff.2 hx)).smul contDiffAt_snd
  have hpr : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℂ) ∞
      fun y : ℝ × (Circle × ℂ) => (y.1, y.2.2) :=
    contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
  exact hg.contMDiffAt.comp (f := fun y : ℝ × (Circle × ℂ) => (y.1, y.2.2)) x (hpr x)

lemma contMDiffAt_radialShift (h : IsRadialProfile b ρ) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (radialShift ρ) p :=
  (contMDiffAt_radialShift_family (P := fun q => ρ q.2) (x := (0, p)) hp
    ((h.contDiffAt _ (norm_pos_iff.2 hp)).comp (f := Prod.snd) ((0 : ℝ), ‖p.2‖)
      contDiffAt_snd)).comp (f := fun q : Circle × ℂ => ((0 : ℝ), q)) p
        (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The derivative of the norm of the plane away from the origin. -/
lemma hasFDerivAt_norm_plane {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have h2 := ((hasFDerivAt_id z).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).congr_fderiv
    (f' := _) (g' := (‖z‖⁻¹) • innerSL ℝ z) (by
      ext v
      simp
      field_simp)
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2

/-- A radial shift preserves the orientation off the core. -/
theorem preservesOrientationAt_radialShift (h : IsRadialProfile b ρ) {p : Circle × ℂ}
    (hp : p.2 ≠ 0) : PreservesOrientationAt orientation orientation (radialShift ρ) p := by
  obtain ⟨x, rfl⟩ := surjective_cover p
  change x.2 ≠ 0 at hp
  have hr := norm_pos_iff.2 hp
  let g : ℝ × ℂ → ℝ × ℂ := fun w => (w.1, (ρ ‖w.2‖ / ‖w.2‖) • w.2)
  have hn := hasFDerivAt_norm_plane hp
  set a := ρ ‖x.2‖ / ‖x.2‖ with ha
  set c := (deriv ρ ‖x.2‖ - a) / ‖x.2‖ with hc
  have hdiv : HasDerivAt (fun r => ρ r / r) c ‖x.2‖ :=
    (((h.contDiffAt _ hr).differentiableAt (by simp)).hasDerivAt.fun_div
      (hasDerivAt_id _) hr.ne').congr_deriv (by simp [hc, ha]; field_simp)
  have hd : HasFDerivAt (fun z : ℂ => (ρ ‖z‖ / ‖z‖) • z)
      (a • ContinuousLinearMap.id ℝ ℂ + ((c / ‖x.2‖) • innerSL ℝ x.2).smulRight x.2) x.2 :=
    ((HasDerivAt.comp_hasFDerivAt (h₂ := fun r => ρ r / r) x.2 hdiv hn).fun_smul
      (hasFDerivAt_id x.2)).congr_fderiv (by
        rw [smul_smul, div_eq_mul_inv c]
        rfl)
  have hgd : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((a • ContinuousLinearMap.id ℝ ℂ + ((c / ‖x.2‖) • innerSL ℝ x.2).smulRight x.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    hasFDerivAt_fst.prodMk (hd.comp x hasFDerivAt_snd)
  refine PreservesOrientationAt.of_comp_right (f := cover) (x := x) (o := coverManifoldOrientation)
    (preserves_orientation_cover x) ?_
    ((contMDiffAt_radialShift h hp).mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp))
  rw [show radialShift ρ ∘ cover = cover ∘ g from rfl]
  refine PreservesOrientationAt.comp (o' := coverManifoldOrientation)
    (preserves_orientation_cover _) ?_ (contMDiff_cover.mdifferentiableAt (by simp))
    hgd.differentiableAt.mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) g x).toLinearMap
    coverOrientation coverOrientation
  rw [differential, hgd.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ coverOrientation).2 ?_
  have e : ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((a • ContinuousLinearMap.id ℝ ℂ + ((c / ‖x.2‖) • innerSL ℝ x.2).smulRight x.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap =
      LinearMap.id.prodMap
        (a • ContinuousLinearMap.id ℝ ℂ + ((c / ‖x.2‖) • innerSL ℝ x.2).smulRight x.2).toLinearMap
            :=
    by ext v <;> simp
  show 0 < LinearMap.det (ContinuousLinearMap.toLinearMap _)
  rw [e, LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_smul_id_add_smulRight,
    show a + c / ‖x.2‖ * ‖x.2‖ ^ 2 = deriv ρ ‖x.2‖ by rw [hc]; field_simp; ring]
  exact mul_pos (div_pos (h.pos hr) hr) (h.deriv_pos _ hr)

/-- The tube is a radial shift off the core. -/
lemma tube_eq_radialShift {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    tube p = radialShift tubeProfile p := by
  refine Prod.ext rfl ?_
  show _ = (tubeProfile ‖p.2‖ / ‖p.2‖) • p.2
  rw [tubeProfile, tube, div_right_comm, div_self (norm_ne_zero_iff.2 hp), one_div]

lemma shell_snd_ne_zero (p : Torus × openUnitInterval) : (shell p).2 ≠ 0 :=
  norm_pos_iff.1 ((norm_shell_snd p).symm ▸ shellRadius_pos p.2.2)

/-- The lower half of the shell is a radial shift of the shell. -/
lemma shell_lower_eq_radialShift (p : Torus × openUnitInterval) :
    shell (Skein.lower p) = radialShift lowerProfile (shell p) := by
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  have hr := (shellRadius_pos p.2.2)
  have e : lowerProfile (shellRadius p.2) = shellRadius ((p.2 : ℝ) / 2) := by
    rw [lowerProfile, shellRadius, shellRadius,
      Real.sq_sqrt (div_pos (by linarith) h0).le]
    congr 1
    field_simp
    ring
  refine Prod.ext rfl ?_
  show shellRadius ((p.2 : ℝ) / 2) • (p.1.2 : ℂ) =
    (lowerProfile ‖(shell p).2‖ / ‖(shell p).2‖) • shellRadius p.2 • (p.1.2 : ℂ)
  rw [norm_shell_snd, e, smul_smul, div_mul_cancel₀ _ hr.ne']

/-- The blend of two profiles by a parameter. -/
def blendProfile (ρ ρ' : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition q.1) * ρ q.2 + Real.smoothTransition q.1 * ρ' q.2

lemma contDiffAt_blendProfile (h : IsRadialProfile b ρ) (h' : IsRadialProfile b ρ') {s r : ℝ}
    (hr : 0 < r) : ContDiffAt ℝ ∞ (blendProfile ρ ρ') (s, r) := by
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.smoothTransition q.1) (s, r) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
  exact ((contDiffAt_const.sub hw).mul ((h.contDiffAt r hr).comp (f := Prod.snd) (s, r)
    contDiffAt_snd)).add (hw.mul ((h'.contDiffAt r hr).comp (f := Prod.snd) (s, r) contDiffAt_snd))

/-- Between two profiles above a bound lie profiles above the same bound. -/
theorem IsRadialProfile.blend (h : IsRadialProfile b ρ) (h' : IsRadialProfile b ρ') (s : ℝ) :
    IsRadialProfile b fun r => blendProfile ρ ρ' (s, r) := by
  have hw0 := Real.smoothTransition.nonneg s
  have hw1 := Real.smoothTransition.le_one s
  refine ⟨h.nonneg, fun r hr => (contDiffAt_blendProfile h h' hr).comp r
    (contDiffAt_const.prodMk contDiffAt_id), fun r hr => ?_, fun r hr => ?_⟩
  · refine (lt_min (h.lt r hr) (h'.lt r hr)).trans_le ?_
    simp only [blendProfile]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (ρ r) (ρ' r)) (sub_nonneg.2 hw1),
      mul_le_mul_of_nonneg_left (min_le_right (ρ r) (ρ' r)) hw0]
  · have hd := (((h.contDiffAt r hr).differentiableAt (by simp)).hasDerivAt.const_mul
      (1 - Real.smoothTransition s)).add
      (((h'.contDiffAt r hr).differentiableAt (by simp)).hasDerivAt.const_mul
      (Real.smoothTransition s))
    rw [show deriv (fun r => blendProfile ρ ρ' (s, r)) r = _ from hd.deriv]
    refine (lt_min (h.deriv_pos r hr) (h'.deriv_pos r hr)).trans_le ?_
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (deriv ρ r) (deriv ρ' r)) (sub_nonneg.2 hw1),
      mul_le_mul_of_nonneg_left (min_le_right (deriv ρ r) (deriv ρ' r)) hw0]

lemma blendProfile_zero (ρ ρ' : ℝ → ℝ) : (fun r => blendProfile ρ ρ' (0, r)) = ρ := by
  funext r
  simp [blendProfile, Real.smoothTransition.zero]

lemma blendProfile_one (ρ ρ' : ℝ → ℝ) : (fun r => blendProfile ρ ρ' (1, r)) = ρ' := by
  funext r
  simp [blendProfile, Real.smoothTransition.one]

end Canon.SolidTorus

end
