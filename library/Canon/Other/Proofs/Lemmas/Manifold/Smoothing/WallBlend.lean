import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CellWallExists
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellLevel

/-!
# A chart of the middle of a wall continued by the shell

Let a chart of the middle of a band about the round cylinder follow the levels of a function on
the image of the shell and be the given map on the wall beyond some height. Blended in the source
with the identity, and brought back to its radius, it is a chart of a whole band which is the
given map far out.

## Main results

* `Canon.Smoothing.exists_wallChart_of_middle`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point at the height of `p` and with its angle, at the radius `r`. -/
private def radialFix (r : ℝ) (p : E3) : E3 :=
  !₂[p 0, r / cylinderRadius p * p 1, r / cylinderRadius p * p 2]

private theorem radialFix_self {p : E3} (hp : 0 < cylinderRadius p) :
    radialFix (cylinderRadius p) p = p := by
  ext i
  fin_cases i <;> simp [radialFix, div_self hp.ne']

private theorem cylinderRadius_radialFix {r : ℝ} (hr : 0 ≤ r) {p : E3}
    (hp : 0 < cylinderRadius p) : cylinderRadius (radialFix r p) = r := by
  have h : p 1 ^ 2 + p 2 ^ 2 = cylinderRadius p ^ 2 := (Real.sq_sqrt (by positivity)).symm
  show √((r / cylinderRadius p * p 1) ^ 2 + (r / cylinderRadius p * p 2) ^ 2) = r
  rw [mul_pow, mul_pow, ← mul_add, h, div_pow, div_mul_cancel₀ _ (by positivity),
    Real.sqrt_sq hr]

private theorem contDiffAt_radialFix {f : E3 → ℝ} {g : E3 → E3} {x : E3}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hp : 0 < cylinderRadius (g x)) :
    ContDiffAt ℝ ∞ (fun y => radialFix (f y) (g y)) x := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : E3 => g y i) x := fun i =>
    (contDiff_piLp_apply (p := 2)).contDiffAt.comp x hg
  have hq : ContDiffAt ℝ ∞ (fun y => f y / cylinderRadius (g y)) x :=
    hf.div ((contDiffAt_cylinderRadius hp).comp x hg) hp.ne'
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact hc 0
  · exact hq.mul (hc 1)
  · exact hq.mul (hc 2)

/-- Moving to the round cylinder fixes to first order the directions that keep the radius. -/
private theorem fderiv_radialFix_apply {x : E3} {c : ℝ} (hc : 0 < c) (hx : cylinderRadius x = c)
    {v : E3} (hv : fderiv ℝ cylinderRadius x v = 0) :
    fderiv ℝ (fun y => radialFix c y) x v = v := by
  have hx0 : 0 < cylinderRadius x := hx.symm ▸ hc
  have hd := ((contDiffAt_cylinderRadius hx0).differentiableAt (by simp)).hasFDerivAt
  have hq := ((hasFDerivAt_const c x).fun_mul ((hasFDerivAt_inv hx0.ne').comp x hd))
  have hP : HasFDerivAt (fun y => radialFix c y) (fderiv ℝ (fun y => radialFix c y) x) x :=
    ((contDiffAt_radialFix contDiffAt_const contDiffAt_id hx0).differentiableAt
      (by simp)).hasFDerivAt
  ext i
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hP
  fin_cases i
  · exact DFunLike.congr_fun (hcomp.unique
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt)) v
  · have h := DFunLike.congr_fun
      (hcomp.unique (hq.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt)) v
    simp [hv, hx, mul_inv_cancel₀ hc.ne'] at h
    simpa using h
  · have h := DFunLike.congr_fun
      (hcomp.unique (hq.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt)) v
    simp [hv, hx, mul_inv_cancel₀ hc.ne'] at h
    simpa using h

/-- The weight of the identity in the blend: nought up to height `a`, one from height `b`. -/
private def blendWeight (a b : ℝ) (x : E3) : ℝ :=
  Real.smoothTransition ((x 0 - a) / (b - a)) + Real.smoothTransition ((-x 0 - a) / (b - a))

private theorem blendWeight_of_le {a b : ℝ} (hab : a < b) {x : E3} (hx : |x 0| ≤ a) :
    blendWeight a b x = 0 := by
  have h := abs_le.1 hx
  rw [blendWeight, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos,
    add_zero] <;> exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

private theorem blendWeight_of_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {x : E3}
    (hx : b ≤ |x 0|) : blendWeight a b x = 1 := by
  rcases le_abs.1 hx with h | h
  · rw [blendWeight, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2
      (by linarith)), Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), add_zero]
  · rw [blendWeight, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), zero_add]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [T2Space N]
  {e : E3 → N}

/-- A chart of the middle of a band, following the levels and equal to the given map on the wall
beyond some height, gives a chart of a whole band equal to the given map far out. -/
theorem exists_wallChart_of_middle (he : IsOpenEmbedding (shellCylinder.domRestrict e))
    (hreg : ∀ x ∈ shellCylinder, 1 ≤ |x 0| → x ∈ regularSet e) {H : N → ℝ}
    (hend : ∀ x ∈ shellCylinder, 2 ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2) {η₀ T : ℝ}
    (hη₀ : 0 < η₀) (hT : 2 < T) (hT' : T < 11 / 5) {w₀ : E3 → N}
    (hw : ∀ x ∈ wallBand η₀, |x 0| < 11 / 5 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ w₀ x ∧
      w₀ x ∈ e '' shellCylinder ∧ H (w₀ x) = cylinderRadius x - 3 / 2)
    (hbij : BijOn w₀ {x | cylinderRadius x = 3 / 2 ∧ |x 0| < 11 / 5}
      (shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5}))
    (hwall : ∀ x, cylinderRadius x = 3 / 2 → T ≤ |x 0| → |x 0| < 11 / 5 → w₀ x = e x) :
    ∃ (η : ℝ) (w : E3 → N), 0 < η ∧ η ≤ 1 / 2 ∧ IsOpenEmbedding ((wallBand η).domRestrict w) ∧
      wallBand η ⊆ regularSet w ∧ MapsTo w (wallBand η) (e '' shellCylinder) ∧
      (∀ x ∈ wallBand η, 11 / 5 ≤ |x 0| → w x = e x) ∧
      (∀ x ∈ wallBand η, H (w x) = cylinderRadius x - 3 / 2) ∧
      w '' {x | cylinderRadius x = 3 / 2} = shellZeros e H := by
  set a := (2 * T + 11 / 5) / 3 with ha
  set b := (T + 2 * (11 / 5)) / 3 with hb
  have hTa : T < a := by rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hb5 : b < 11 / 5 := by rw [hb]; linarith
  -- the blend in the source
  set v : E3 → E3 := fun x => shellInverse e (w₀ x)
  set p : E3 → E3 := fun x => (1 - blendWeight a b x) • v x + blendWeight a b x • x
  set R : E3 → E3 := fun x => radialFix (cylinderRadius x) (p x)
  set w : E3 → N := fun x => if |x 0| ≤ a then w₀ x else e (R x)
  set C : Set E3 := {x | cylinderRadius x = 3 / 2}
  have hCs : C ⊆ shellCylinder := fun x hx => by
    show 1 < cylinderRadius x ∧ cylinderRadius x < 2
    rw [show cylinderRadius x = 3 / 2 from hx]
    norm_num
  have hCρ : ∀ x ∈ C, 0 < cylinderRadius x := fun x hx => pos_of_mem_shellCylinder (hCs hx)
  have habs : Continuous fun x : E3 => |x 0| := (PiLp.continuous_apply 2 _ 0).abs
  have hvwall : ∀ x ∈ C, T ≤ |x 0| → |x 0| < 11 / 5 → v x = x := fun x hx hx1 hx2 => by
    simp only [v, hwall x hx hx1 hx2]
    exact shellInverse_apply he (hCs hx)
  have hRfar : ∀ x, b ≤ |x 0| → 0 < cylinderRadius x → R x = x := fun x hx hρ => by
    simp only [R, p, blendWeight_of_ge (by linarith) hab hx, sub_self, zero_smul, zero_add,
      one_smul]
    exact radialFix_self hρ
  have hwfar : ∀ x, b ≤ |x 0| → 0 < cylinderRadius x → w x = e x := fun x hx hρ => by
    simp only [w, if_neg (not_le.2 (lt_of_lt_of_le hab hx)), hRfar x hx hρ]
  have hwmid : ∀ x, |x 0| ≤ a → w x = w₀ x := fun x hx => if_pos hx
  have hRwall : ∀ x ∈ C, T ≤ |x 0| → R x = x := fun x hx hx1 => by
    rcases lt_or_ge |x 0| (11 / 5) with h | h
    · simp only [R, p, hvwall x hx hx1 h, ← add_smul, sub_add_cancel, one_smul]
      exact radialFix_self (hCρ x hx)
    · exact hRfar x (by linarith) (hCρ x hx)
  have hwwall : ∀ x ∈ C, T ≤ |x 0| → w x = e x := fun x hx hx1 => by
    rcases le_or_gt |x 0| a with h | h
    · rw [hwmid x h, hwall x hx hx1 (by linarith)]
    · simp only [w, if_neg (not_le.2 h), hRwall x hx hx1]
  -- near a point of the wall
  have hloc : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, w y ∈ e '' shellCylinder ∧
      H (w y) = cylinderRadius y - 3 / 2 := fun x hx => by
    rcases lt_or_ge |x 0| a with hxa | hxa
    · filter_upwards [(isOpen_lt habs continuous_const).mem_nhds hxa,
        (isOpen_wallBand η₀).mem_nhds (roundWall_subset_wallBand hη₀ hx)] with y hy hyb
      rw [hwmid y (le_of_lt hy)]
      exact (hw y hyb (lt_trans hy (by linarith))).2
    · have hxT : T < |x 0| := by linarith
      have hRc : ContinuousAt R x ∧ R x = x := by
        refine ⟨?_, hRwall x hx hxT.le⟩
        rcases lt_or_ge b |x 0| with h | h
        · refine (continuousAt_id (x := x)).congr ?_
          filter_upwards [(isOpen_lt continuous_const habs).mem_nhds h,
            continuous_cylinderRadius.continuousAt.eventually (lt_mem_nhds (hCρ x hx))] with y hy hρ
          exact (hRfar y (le_of_lt hy) hρ).symm
        · have hd := (hw x (roundWall_subset_wallBand hη₀ hx) (by linarith)).1
          have hvc : ContinuousAt v x := by
            refine ContinuousAt.comp_of_eq (continuousAt_shellInverse he (hCs hx))
              hd.contMDiffAt.continuousAt ?_
            rw [hwall x hx hxT.le (by linarith)]
          have hpx : p x = x := by
            simp only [p, hvwall x hx hxT.le (by linarith), ← add_smul, sub_add_cancel, one_smul]
          have hpc : ContinuousAt p x := by
            have hχ : Continuous (blendWeight a b) := by
              unfold blendWeight
              fun_prop
            exact ((continuousAt_const.sub hχ.continuousAt).smul hvc).add
              (hχ.continuousAt.smul continuousAt_id)
          have hρp : ContinuousAt (fun y => cylinderRadius (p y)) x :=
            continuous_cylinderRadius.continuousAt.comp hpc
          have hq : ContinuousAt (fun y => cylinderRadius y / cylinderRadius (p y)) x :=
            continuous_cylinderRadius.continuousAt.div hρp
              (by rw [hpx]; exact (hCρ x hx).ne')
          refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
          fin_cases i
          · exact ((PiLp.continuous_apply 2 _ 0).continuousAt).comp hpc
          · exact hq.mul (((PiLp.continuous_apply 2 _ 1).continuousAt).comp hpc)
          · exact hq.mul (((PiLp.continuous_apply 2 _ 2).continuousAt).comp hpc)
      obtain ⟨hRc, hRx⟩ := hRc
      have hR0 : ∀ᶠ y in 𝓝 x, 2 < |R y 0| ∧ R y ∈ shellCylinder :=
        hRc.eventually (((isOpen_lt continuous_const habs).inter
          isOpen_shellCylinder).mem_nhds ⟨by rw [mem_ofPred_eq, hRx]; linarith,
            by rw [hRx]; exact hCs hx⟩)
      have hsign : ∀ᶠ y in 𝓝 x, |x 0| < 11 / 5 → |y 0| < 11 / 5 := by
        rcases lt_or_ge |x 0| (11 / 5) with h | h
        · filter_upwards [(isOpen_lt habs continuous_const).mem_nhds h] with y hy using fun _ => hy
        · exact Eventually.of_forall fun y h' => absurd h' (not_lt.2 h)
      filter_upwards [hR0, hsign, (isOpen_wallBand η₀).mem_nhds (roundWall_subset_wallBand hη₀ hx),
        (isOpen_shellCylinder).mem_nhds (hCs hx)] with y hy hy5 hyb hys
      rcases le_or_gt |y 0| a with h | h
      · rw [hwmid y h]
        exact (hw y hyb (by linarith)).2
      · simp only [w, if_neg (not_le.2 h)]
        refine ⟨mem_image_of_mem e hy.2, ?_⟩
        rw [hend _ hy.2 hy.1.le]
        rcases lt_or_ge |y 0| b with h' | h'
        · have hpos : 0 < cylinderRadius (p y) := by
            by_contra h0
            have hz : cylinderRadius (p y) = 0 :=
              le_antisymm (not_lt.1 h0) (Real.sqrt_nonneg _)
            have : cylinderRadius (R y) = 0 := by
              simp [R, radialFix, cylinderRadius, show √(p y 1 ^ 2 + p y 2 ^ 2) = 0 from hz]
            linarith [hy.2.1]
          rw [cylinderRadius_radialFix (pos_of_mem_shellCylinder hys).le hpos]
        · rw [hRfar y h' (pos_of_mem_shellCylinder hys)]
  have hregular : ∀ x ∈ C, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ w x := fun x hx => by
    rcases lt_or_ge |x 0| a with hxa | hxa
    · refine ((hw x (roundWall_subset_wallBand hη₀ hx) (by linarith)).1).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt habs continuous_const).mem_nhds hxa] with y hy
      exact hwmid y (le_of_lt hy)
    have hxT : T < |x 0| := by linarith
    have hRx := hRwall x hx hxT.le
    rcases lt_or_ge b |x 0| with hxb | hxb
    · refine (hreg x (hCs hx) (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const habs).mem_nhds hxb,
        isOpen_shellCylinder.mem_nhds (hCs hx)] with y hy hys
      exact hwfar y (le_of_lt hy) (pos_of_mem_shellCylinder hys)
    have hx5 : |x 0| < 11 / 5 := by linarith
    obtain ⟨hd, -⟩ := hw x (roundWall_subset_wallBand hη₀ hx) hx5
    have hwx : w₀ x = e x := hwall x hx hxT.le hx5
    have hχ : ContDiffAt ℝ ∞ (blendWeight a b) x := by
      have h0 : ContDiffAt ℝ ∞ (fun y : E3 => y 0) x := (contDiff_piLp_apply (p := 2)).contDiffAt
      exact ((Real.smoothTransition.contDiffAt.comp x ((h0.sub contDiffAt_const).div_const _))).add
        (Real.smoothTransition.contDiffAt.comp x ((h0.neg.sub contDiffAt_const).div_const _))
    have hv : ContDiffAt ℝ ∞ v x := by
      refine contMDiffAt_iff_contDiffAt.1 ?_
      exact (hwx ▸ contMDiffAt_shellInverse he hreg (hCs hx) (by linarith)).comp x hd.contMDiffAt
    have hpx : p x = x := by
      simp only [p, hvwall x hx hxT.le hx5, ← add_smul, sub_add_cancel, one_smul]
    have hRs : ContDiffAt ℝ ∞ R x :=
      contDiffAt_radialFix (contDiffAt_cylinderRadius (hCρ x hx))
        (((contDiffAt_const.sub hχ).smul hv).add (hχ.smul contDiffAt_id))
        (by show 0 < cylinderRadius (p x)
            rw [hpx]
            exact hCρ x hx)
    have hinj : Injective (fderiv ℝ R x) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have hρ : (fun y => cylinderRadius (R y)) =ᶠ[𝓝 x] cylinderRadius := by
        filter_upwards [continuous_cylinderRadius.continuousAt.eventually
          (lt_mem_nhds (hCρ x hx)), ((continuous_cylinderRadius.continuousAt.comp (f := p)
            (((contDiffAt_const.sub hχ).smul hv).add (hχ.smul contDiffAt_id)).continuousAt)
              ).eventually (lt_mem_nhds (show 0 < cylinderRadius (p x) by
                rw [hpx]; exact hCρ x hx))] with y hy hyp
        exact cylinderRadius_radialFix hy.le hyp
      have hdρ : fderiv ℝ cylinderRadius x u = 0 := by
        rw [← hρ.fderiv_eq, fderiv_fun_comp x (by
          rw [hRx]; exact (contDiffAt_cylinderRadius (hCρ x hx)).differentiableAt (by simp))
          (hRs.differentiableAt (by simp))]
        simp [hu]
      set P : E3 → E3 := fun y => radialFix (3 / 2) y
      have hPd : DifferentiableAt ℝ P x :=
        (contDiffAt_radialFix contDiffAt_const contDiffAt_id (hCρ x hx)).differentiableAt (by simp)
      have hPu : fderiv ℝ P x u = u :=
        fderiv_radialFix_apply (by norm_num) hx hdρ
      have hPx : P x = x := by
        show radialFix (3 / 2) x = x
        rw [← (hx : cylinderRadius x = 3 / 2)]
        exact radialFix_self (hCρ x hx)
      have hRP : R ∘ P =ᶠ[𝓝 x] P := by
        filter_upwards [(isOpen_lt continuous_const habs).mem_nhds hxT,
          continuous_cylinderRadius.continuousAt.eventually (lt_mem_nhds (hCρ x hx))] with y hy hρy
        exact hRwall (P y) (cylinderRadius_radialFix (by norm_num) hρy) (le_of_lt hy)
      have h1 := congrArg (fun L : E3 →L[ℝ] E3 => L u) (hRP.fderiv_eq (𝕜 := ℝ))
      simp only [fderiv_comp x (hPx.symm ▸ hRs.differentiableAt (by simp) :
        DifferentiableAt ℝ R (P x)) hPd, ContinuousLinearMap.comp_apply, hPu, hPx, hu] at h1
      exact h1.symm
    have hRd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ R x := by
      obtain ⟨U, hU, hUo, hxU⟩ : ∃ U, ContDiffOn ℝ ∞ R U ∧ IsOpen U ∧ x ∈ U := by
        have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ R y := by
          filter_upwards [(isOpen_lt continuous_const habs).mem_nhds hxT,
            (isOpen_lt habs continuous_const).mem_nhds hx5,
            (isOpen_wallBand η₀).mem_nhds (roundWall_subset_wallBand hη₀ hx),
            continuous_cylinderRadius.continuousAt.eventually (lt_mem_nhds (hCρ x hx)),
            (hv.continuousAt.eventually (((isOpen_lt continuous_const habs).inter
              isOpen_shellCylinder).mem_nhds (show v x ∈ {z : E3 | 1 < |z 0|} ∩ shellCylinder by
                rw [hvwall x hx hxT.le hx5]; exact ⟨show 1 < |x 0| by linarith, hCs hx⟩))),
            ((continuous_cylinderRadius.continuousAt.comp (f := p)
              (((contDiffAt_const.sub hχ).smul hv).add (hχ.smul contDiffAt_id)).continuousAt)
                ).eventually (lt_mem_nhds (show 0 < cylinderRadius (p x) by
                  rw [hpx]; exact hCρ x hx))] with y _ hy5 hyb hρy hvy hpy
          obtain ⟨hdy, hmem, -⟩ := hw y hyb hy5
          have hvy' : ContDiffAt ℝ ∞ v y := by
            have hey : w₀ y = e (v y) := (shellInverse_mem hmem).2.symm
            exact contMDiffAt_iff_contDiffAt.1
              ((hey ▸ contMDiffAt_shellInverse he hreg hvy.2 (le_of_lt hvy.1)).comp y
                hdy.contMDiffAt)
          have hχy : ContDiffAt ℝ ∞ (blendWeight a b) y := by
            have h0 : ContDiffAt ℝ ∞ (fun z : E3 => z 0) y :=
              (contDiff_piLp_apply (p := 2)).contDiffAt
            exact ((Real.smoothTransition.contDiffAt.comp y
              ((h0.sub contDiffAt_const).div_const _))).add
              (Real.smoothTransition.contDiffAt.comp y ((h0.neg.sub contDiffAt_const).div_const _))
          exact contDiffAt_radialFix (contDiffAt_cylinderRadius hρy)
            (((contDiffAt_const.sub hχy).smul hvy').add (hχy.smul contDiffAt_id)) hpy
        obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 hev
        exact ⟨U, fun y hy => (hU y hy).contDiffWithinAt, hUo, hxU⟩
      refine isLocalDiffeomorphAt_of_bijective_mfderiv hUo (contMDiffOn_iff_contDiffOn.2 hU) hxU ?_
      rw [mfderiv_eq_fderiv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ R x).toLinearMap)).1 hinj⟩
    refine (IsLocalDiffeomorphAt.comp (𝓡 3) N hRd (g := e)
      (by rw [hRx]; exact hreg x (hCs hx) (by linarith))).congr_of_eventuallyEq ?_
    -- below `a` the two definitions agree
    filter_upwards [hRd.contMDiffAt.continuousAt.eventually (((isOpen_lt continuous_const
        habs).inter isOpen_shellCylinder).mem_nhds (show R x ∈ {z : E3 | 2 < |z 0|} ∩ shellCylinder
          by rw [hRx]; exact ⟨show 2 < |x 0| by linarith, hCs hx⟩)),
      (isOpen_wallBand η₀).mem_nhds (roundWall_subset_wallBand hη₀ hx),
      (isOpen_lt habs continuous_const).mem_nhds hx5,
      hv.continuousAt.eventually ((isOpen_lt continuous_const habs).mem_nhds
        (show v x ∈ {z : E3 | 2 < |z 0|} by
          rw [hvwall x hx hxT.le hx5]; show 2 < |x 0|; linarith))] with y hy hyb hy5 hvy
    simp only [comp_apply, w]
    split_ifs with hle
    · obtain ⟨-, hmem, hHy⟩ := hw y hyb hy5
      obtain ⟨hvs, hev⟩ := shellInverse_mem hmem
      rw [← hev, hend _ hvs (le_of_lt hvy)] at hHy
      have hρv : cylinderRadius y = cylinderRadius (v y) := by
        simp only [v]
        linarith
      simp only [R, p, blendWeight_of_le hab hle, sub_zero, one_smul, zero_smul, add_zero, hρv]
      rw [radialFix_self (pos_of_mem_shellCylinder hvs)]
      exact hev.symm
    · rfl
  -- on the wall
  have hout : ∀ x ∈ C, 11 / 5 ≤ |x 0| → w x = e x := fun x hx h =>
    hwfar x (by linarith) (hCρ x hx)
  have hin : ∀ x ∈ C, |x 0| < 11 / 5 → w x = w₀ x := fun x hx h => by
    rcases le_or_gt |x 0| a with h' | h'
    · exact hwmid x h'
    · rw [hwwall x hx (by linarith), hwall x hx (by linarith) h]
  have himg : ∀ x ∈ C, |x 0| < 11 / 5 → w x ∈ e '' ({x | |x 0| < 11 / 5} ∩ shellCylinder) := by
    intro x hx h
    obtain ⟨-, z, ⟨hzs, hz⟩, hze⟩ := hbij.mapsTo ⟨hx, h⟩
    exact ⟨z, ⟨hz, hzs⟩, by rw [hze, hin x hx h]⟩
  have hinjC : InjOn w C := by
    intro x hx y hy hxy
    rcases lt_or_ge |x 0| (11 / 5) with h | h <;> rcases lt_or_ge |y 0| (11 / 5) with h' | h'
    · rw [hin x hx h, hin y hy h'] at hxy
      exact hbij.injOn ⟨hx, h⟩ ⟨hy, h'⟩ hxy
    · obtain ⟨-, z, ⟨hzs, hz⟩, hze⟩ := hbij.mapsTo ⟨hx, h⟩
      rw [hin x hx h, ← hze, hout y hy h'] at hxy
      rw [injOn_shell he hzs (hCs hy) hxy] at hz
      linarith
    · obtain ⟨-, z, ⟨hzs, hz⟩, hze⟩ := hbij.mapsTo ⟨hy, h'⟩
      rw [hin y hy h', ← hze, hout x hx h] at hxy
      rw [← injOn_shell he (hCs hx) hzs hxy] at hz
      linarith
    · rw [hout x hx h, hout y hy h'] at hxy
      exact injOn_shell he (hCs hx) (hCs hy) hxy
  -- a thin band
  have hK : IsCompact {x : E3 | cylinderRadius x = 3 / 2 ∧ |x 0| ≤ 11 / 5} := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq continuous_cylinderRadius continuous_const).inter
        (isClosed_le habs continuous_const)) (isBounded_iff_forall_norm_le.2 ⟨5, fun x hx => ?_⟩)
    have hr := Real.sq_sqrt (show 0 ≤ x 1 ^ 2 + x 2 ^ 2 by positivity)
    rw [show √(x 1 ^ 2 + x 2 ^ 2) = 3 / 2 from hx.1] at hr
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (x 0), abs_nonneg (x 0), hx.2, norm_nonneg x]
  obtain ⟨U, hUo, hKU, hUinj⟩ := (hinjC.mono fun x hx => hx.1).exists_isOpen_superset hK
    (fun x hx => (hregular x hx.1).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hregular x hx.1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, hΦ.injOn_iff.2 Φ.injOn⟩
  obtain ⟨ε, hε, hband⟩ : ∃ ε, 0 < ε ∧ ∀ x ∈ wallBand ε, |x 0| ≤ 11 / 5 → x ∈ U ∧
      (|x 0| ≤ b → w x ∈ e '' ({x | |x 0| < 11 / 5} ∩ shellCylinder)) ∧
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ w x ∧ w x ∈ e '' shellCylinder ∧
        H (w x) = cylinderRadius x - 3 / 2 := by
    obtain ⟨ε, hε, h⟩ := exists_band_subset (O := interior {x | x ∈ U ∧
        (|x 0| ≤ b → w x ∈ e '' ({x | |x 0| < 11 / 5} ∩ shellCylinder)) ∧
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ w x ∧ w x ∈ e '' shellCylinder ∧
        H (w x) = cylinderRadius x - 3 / 2}) isOpen_interior fun x hx hρ => by
      rw [mem_interior_iff_mem_nhds]
      have himg' : ∀ᶠ y in 𝓝 x,
          |y 0| ≤ b → w y ∈ e '' ({x | |x 0| < 11 / 5} ∩ shellCylinder) := by
        rcases lt_or_ge b |x 0| with h | h
        · filter_upwards [(isOpen_lt continuous_const habs).mem_nhds h] with y hy
          exact fun hy' => absurd hy' (not_le.2 hy)
        · filter_upwards [(hregular x hρ).contMDiffAt.continuousAt.eventually
            ((isOpen_image_shell he (isOpen_lt habs continuous_const)).mem_nhds
              (himg x hρ (by linarith)))] with y hy using fun _ => hy
      filter_upwards [hUo.mem_nhds (hKU ⟨hρ, hx⟩), himg',
        (isOpen_regularSet w).mem_nhds (show x ∈ regularSet w from hregular x hρ), hloc x hρ]
        with y h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4.1, h4.2⟩
    refine ⟨ε, hε, fun x hx hx0 => ?_⟩
    have hh := interior_subset (h x hx hx0)
    exact hh
  set η := min (1 / 2) ε
  have hη : 0 < η := lt_min (by norm_num) hε
  have hηε : wallBand η ⊆ wallBand ε := fun x hx =>
    lt_of_lt_of_le (show |cylinderRadius x - 3 / 2| < η from hx) (min_le_right _ _)
  have hηs : wallBand η ⊆ shellCylinder := fun x hx => by
    have := abs_lt.1 (lt_of_lt_of_le (show |cylinderRadius x - 3 / 2| < η from hx)
      (min_le_left _ _))
    exact ⟨by linarith, by linarith⟩
  have hfar : ∀ x ∈ wallBand η, b ≤ |x 0| → w x = e x := fun x hx h =>
    hwfar x h (pos_of_mem_shellCylinder (hηs hx))
  have hgood : ∀ x ∈ wallBand η, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ w x ∧
      w x ∈ e '' shellCylinder ∧ H (w x) = cylinderRadius x - 3 / 2 := fun x hx => by
    rcases le_or_gt |x 0| (11 / 5) with h | h
    · exact (hband x (hηε hx) h).2.2
    · rw [hfar x hx (by linarith)]
      refine ⟨(hreg x (hηs hx) (by linarith)).congr_of_eventuallyEq ?_,
        mem_image_of_mem e (hηs hx), hend x (hηs hx) (by linarith)⟩
      filter_upwards [(isOpen_wallBand η).mem_nhds hx,
        (isOpen_lt continuous_const habs).mem_nhds (show b < |x 0| by linarith)] with y hy hy0
      exact hfar y hy (le_of_lt hy0)
  have hinj : InjOn w (wallBand η) := by
    have key : ∀ x ∈ wallBand η, ∀ y ∈ wallBand η, |x 0| ≤ b → w x = w y → x = y := by
      intro x hx y hy h hxy
      obtain ⟨hxU, hximg, -⟩ := hband x (hηε hx) (by linarith)
      rcases le_or_gt |y 0| (11 / 5) with h' | h'
      · exact hUinj hxU (hband y (hηε hy) h').1 hxy
      · obtain ⟨z, ⟨hz, hzs⟩, hze⟩ := hximg h
        rw [hfar y hy (by linarith), ← hze] at hxy
        rw [injOn_shell he hzs (hηs hy) hxy] at hz
        linarith [show |y 0| < 11 / 5 from hz]
    intro x hx y hy hxy
    rcases le_or_gt |x 0| b with h | h
    · exact key x hx y hy h hxy
    rcases le_or_gt |y 0| b with h' | h'
    · exact (key y hy x hx h' hxy.symm).symm
    · rw [hfar x hx h.le, hfar y hy h'.le] at hxy
      exact injOn_shell he (hηs hx) (hηs hy) hxy
  refine ⟨η, w, hη, min_le_left _ _, ?_, fun x hx => (hgood x hx).1,
    fun x hx => (hgood x hx).2.1, fun x hx h => hfar x hx (by linarith),
    fun x hx => (hgood x hx).2.2, Subset.antisymm ?_ ?_⟩
  · refine .of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 fun x hx =>
        (hgood x hx).1.contMDiffAt.continuousAt.continuousWithinAt)
      (injOn_iff_injective.1 hinj) fun V hV => isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hxV, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := (hgood x x.2).1
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    have ho : IsOpen (Φ '' (Φ.source ∩ (V' ∩ wallBand η))) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_source_inter (hV'.inter (isOpen_wallBand η))
    refine mem_of_superset (ho.mem_nhds ⟨x, ⟨hxΦ, hxV, x.2⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hyΦ, hyV, hyb⟩, rfl⟩
    exact ⟨⟨y, hyb⟩, hyV, hΦ hyΦ⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hb' := hgood x (roundWall_subset_wallBand hη hx)
    exact ⟨hb'.2.1, by rw [hb'.2.2, show cylinderRadius x = 3 / 2 from hx, sub_self]⟩
  · rintro y ⟨⟨z, hzs, rfl⟩, h0⟩
    rcases lt_or_ge |z 0| (11 / 5) with h | h
    · obtain ⟨x, ⟨hx, hx0⟩, hxe⟩ := hbij.surjOn
        (show e z ∈ shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5} from
          ⟨⟨mem_image_of_mem e hzs, h0⟩, mem_image_of_mem e ⟨hzs, h⟩⟩)
      exact ⟨x, hx, by rw [hin x hx hx0, hxe]⟩
    · rw [hend z hzs (by linarith)] at h0
      have hz : cylinderRadius z = 3 / 2 := by linarith
      exact ⟨z, hz, hout z hz h⟩

end Canon.Smoothing

end
