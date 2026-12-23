/-
The exchange loop of the thickened half-plane is isotopic to a flat trivial loop.
-/
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Lemmas.Skein.HalfPlaneBall

/-!
# The exchange loop is a trivial loop

The exchange loop of the thickened half-plane (`Skein.exchangeLoop`) is the vertical ribbon over
a closed curve which is symmetric in the axis `x₁ = 0` and meets each line `x₀ = const` in at
most two points.  The curves

`θ ↦ ((1 - λ) (11/4 + 5/4 cos θ) + λ exp (3/2 cos θ), sin θ ((1 - λ) 5/4 w θ + λ 3/2))`,

for `0 ≤ λ ≤ 1`, have the same two properties; they join the curve of the exchange loop, at
`λ = 0`, to the image of the circle of radius `3/2` under the chart `(u, v) ↦ (exp u, v)` of the
open half-plane, at `λ = 1`.  The vertical ribbons over them form an isotopy, and tilting the
last ribbon about its middle line until it lies flat gives the image of the standard annulus
under the coordinate ball `Skein.HalfPlaneBand.halfPlaneBall`.

## Main definitions and statements

* `Skein.morphCurve lam`: the closed curve with the weight `λ = lam`.
* `Skein.flatLoop L`: the image of the standard annulus under the coordinate ball, as a stated
  tangle without ends.
* `Skein.class_exchangeLoop`: the exchange loop and the flat loop have the same isotopy class.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBand (pt band halfPlaneBall)

/-- A mean of two positive numbers with weights in `[0, 1]` is positive. -/
theorem mean_pos {lam a b : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - lam) * a + lam * b := by
  rcases hl.1.eq_or_lt with rfl | h
  · simpa using ha
  · have h1 : 0 ≤ (1 - lam) * a := mul_nonneg (by linarith [hl.2]) ha.le
    have h2 : 0 < lam * b := mul_pos h hb
    linarith

/-- The function `loopWeight` takes the same value at `π - θ` and at `θ`. -/
theorem loopWeight_pi_sub (θ : ℝ) : loopWeight (Real.pi - θ) = loopWeight θ := by
  rw [loopWeight, loopWeight, Real.cos_pi_sub, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-! ### The curves between the exchange loop and the round loop -/

/-- The first coordinate of the curve with the weight `lam`, as a function of `c = cos θ`. -/
def morphX (lam c : ℝ) : ℝ :=
  (1 - lam) * (11 / 4 + 5 / 4 * c) + lam * Real.exp (3 / 2 * c)

/-- The factor of `sin θ` in the second coordinate of the curve with the weight `lam`. -/
def morphW (lam θ : ℝ) : ℝ :=
  (1 - lam) * (5 / 4 * loopWeight θ) + lam * (3 / 2)

/-- The closed curve with the weight `lam`, run through once for `s ∈ [0, 1)`, with
`θ = 2 π s`. -/
def morphCurve (lam s : ℝ) : EuclideanHalfSpace 2 :=
  pt (morphX lam (Real.cos (2 * Real.pi * s)))
    (Real.sin (2 * Real.pi * s) * morphW lam (2 * Real.pi * s))

section Morph

variable {lam : ℝ}

/-- For a weight `lam` in `[0, 1]` the first coordinate `morphX lam c` is positive for every `c ≥
-1`. -/
theorem morphX_pos (hl : lam ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : -1 ≤ c) : 0 < morphX lam c :=
  mean_pos hl (by linarith) (Real.exp_pos _)

/-- For a weight `lam` in `[0, 1]` the first coordinate `morphX lam c` is strictly increasing in
`c`. -/
theorem morphX_lt (hl : lam ∈ Icc (0 : ℝ) 1) {c c' : ℝ} (h : c < c') :
    morphX lam c < morphX lam c' := by
  have h1 : (0 : ℝ) < 5 / 4 * (c' - c) := by linarith
  have h2 : 0 < Real.exp (3 / 2 * c') - Real.exp (3 / 2 * c) :=
    sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have h3 := mean_pos hl h1 h2
  have e : morphX lam c' - morphX lam c =
      (1 - lam) * (5 / 4 * (c' - c)) + lam * (Real.exp (3 / 2 * c') - Real.exp (3 / 2 * c)) := by
    rw [morphX, morphX]
    ring
  linarith

/-- For a weight `lam` in `[0, 1]` the factor `morphW lam θ` is positive. -/
theorem morphW_pos (hl : lam ∈ Icc (0 : ℝ) 1) (θ : ℝ) : 0 < morphW lam θ :=
  mean_pos hl (mul_pos (by norm_num) (loopWeight_pos θ)) (by norm_num)

/-- The factor `morphW lam θ` depends only on `cos θ`. -/
theorem morphW_eq_of_cos_eq (lam : ℝ) {θ θ' : ℝ} (h : Real.cos θ = Real.cos θ') :
    morphW lam θ = morphW lam θ' := by
  rw [morphW, morphW, loopWeight_eq_of_cos_eq h]

/-- For a weight `lam` in `[0, 1]` the first coordinate of the point `morphCurve lam s` is `morphX
lam (cos (2 π s))`. -/
theorem morphCurve_val_zero (hl : lam ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (morphCurve lam s).val 0 = morphX lam (Real.cos (2 * Real.pi * s)) := by
  rw [morphCurve, HalfPlaneBand.pt_val_zero,
    max_eq_left (morphX_pos hl (Real.neg_one_le_cos _)).le]

/-- The second coordinate of the point `morphCurve lam s` is `sin (2 π s)` times `morphW lam (2 π
s)`. -/
theorem morphCurve_val_one (lam s : ℝ) :
    (morphCurve lam s).val 1 = Real.sin (2 * Real.pi * s) * morphW lam (2 * Real.pi * s) := by
  rw [morphCurve, HalfPlaneBand.pt_val_one]

/-- The first coordinate `morphX lam c` is a smooth function of the pair `(lam, c)`. -/
theorem contDiff_morphX : ContDiff ℝ ∞ (fun p : ℝ × ℝ => morphX p.1 p.2) := by
  unfold morphX
  fun_prop

/-- The factor `morphW lam θ` is a smooth function of the pair `(lam, θ)`. -/
theorem contDiff_morphW : ContDiff ℝ ∞ (fun p : ℝ × ℝ => morphW p.1 p.2) := by
  unfold morphW
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => loopWeight p.2) := contDiff_loopWeight.comp contDiff_snd
  fun_prop

/-- For a weight `lam` in `[0, 1]` the curve `morphCurve lam` is a smooth map from the line to the
half-plane. -/
theorem contMDiff_morphCurve (hl : lam ∈ Icc (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (morphCurve lam) := by
  have hx : ContDiff ℝ ∞ (fun s : ℝ => morphX lam (Real.cos (2 * Real.pi * s))) :=
    contDiff_morphX.comp (contDiff_const.prodMk (Real.contDiff_cos.comp (by fun_prop)))
  have hy : ContDiff ℝ ∞
      (fun s : ℝ => Real.sin (2 * Real.pi * s) * morphW lam (2 * Real.pi * s)) :=
    (Real.contDiff_sin.comp (by fun_prop)).mul
      (contDiff_morphW.comp (contDiff_const.prodMk (by fun_prop)))
  rw [← contMDiffOn_univ]
  exact HalfPlaneBand.contMDiffOn_pt hx.contDiffOn hy.contDiffOn
    fun s _ => (morphX_pos hl (Real.neg_one_le_cos _)).le

/-- The curve `morphCurve lam` has the period `1`. -/
theorem periodic_morphCurve (lam : ℝ) : Function.Periodic (morphCurve lam) 1 := by
  intro s
  have e : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  have hc : Real.cos (2 * Real.pi * (s + 1)) = Real.cos (2 * Real.pi * s) := by
    rw [e, Real.cos_add_two_pi]
  have hs : Real.sin (2 * Real.pi * (s + 1)) = Real.sin (2 * Real.pi * s) := by
    rw [e, Real.sin_add_two_pi]
  rw [morphCurve, morphCurve, hc, hs, morphW_eq_of_cos_eq lam hc]

/-- For a weight `lam` in `[0, 1]` the derivative of the curve `morphCurve lam` vanishes nowhere. -/
theorem mfderiv_morphCurve_ne_zero (hl : lam ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (morphCurve lam) s ≠ 0 := by
  rw [← mfderivWithin_univ]
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (morphCurve lam) univ s :=
    (((contMDiff_morphCurve hl).mdifferentiable (by simp)) s).mdifferentiableWithinAt
  have hu : UniqueDiffWithinAt ℝ (univ : Set ℝ) s := uniqueDiffWithinAt_univ
  have hθ : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  by_cases hs : Real.sin (2 * Real.pi * s) = 0
  · have hw : DifferentiableAt ℝ (fun u : ℝ => morphW lam (2 * Real.pi * u)) s :=
      ((contDiff_morphW.comp (contDiff_const.prodMk
        (contDiff_const.mul contDiff_id))).differentiable (by simp)) s
    have h2 := hθ.sin.mul hw.hasDerivAt
    have e : (fun y : EuclideanHalfSpace 2 => y.val 1) ∘ morphCurve lam =
        fun u => Real.sin (2 * Real.pi * u) * morphW lam (2 * Real.pi * u) :=
      funext fun u => morphCurve_val_one lam u
    refine Manifold.mfderivWithin_ne_zero_of_comp
      (π := fun y : EuclideanHalfSpace 2 => y.val 1)
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _) hd hu
      (c := Real.cos (2 * Real.pi * s) * (2 * Real.pi) * morphW lam (2 * Real.pi * s) +
        Real.sin (2 * Real.pi * s) * deriv (fun u => morphW lam (2 * Real.pi * u)) s) ?_ ?_
    · have h3 := h2.hasDerivWithinAt (s := univ)
      exact h3.congr (fun u _ => congrFun e u) (congrFun e s)
    · have hc : Real.cos (2 * Real.pi * s) ≠ 0 := by
        intro hc
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
        rw [hs, hc] at this
        norm_num at this
      rw [hs, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero hc hpi) (morphW_pos hl _).ne'
  · have h1 : HasDerivAt (fun u : ℝ => morphX lam (Real.cos (2 * Real.pi * u)))
        ((1 - lam) * (5 / 4 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi))) +
          lam * (Real.exp (3 / 2 * Real.cos (2 * Real.pi * s)) *
            (3 / 2 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi))))) s := by
      unfold morphX
      exact (((hθ.cos.const_mul (5 / 4)).const_add (11 / 4)).const_mul (1 - lam)).add
        ((hθ.cos.const_mul (3 / 2)).exp.const_mul lam)
    have e : (fun y : EuclideanHalfSpace 2 => y.val 0) ∘ morphCurve lam =
        fun u => morphX lam (Real.cos (2 * Real.pi * u)) :=
      funext fun u => morphCurve_val_zero hl u
    refine Manifold.mfderivWithin_ne_zero_of_comp
      (π := fun y : EuclideanHalfSpace 2 => y.val 0)
      (Manifold.mdifferentiableAt_halfSpace_coord 0 _) hd hu
      ((h1.hasDerivWithinAt (s := univ)).congr (fun u _ => congrFun e u) (congrFun e s)) ?_
    have hpos := mean_pos hl (by norm_num : (0 : ℝ) < 5 / 4)
      (mul_pos (Real.exp_pos (3 / 2 * Real.cos (2 * Real.pi * s))) (by norm_num : (0 : ℝ) < 3 / 2))
    have e2 : (1 - lam) * (5 / 4 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi))) +
        lam * (Real.exp (3 / 2 * Real.cos (2 * Real.pi * s)) *
          (3 / 2 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)))) =
        -(Real.sin (2 * Real.pi * s) * (2 * Real.pi) *
          ((1 - lam) * (5 / 4) +
            lam * (Real.exp (3 / 2 * Real.cos (2 * Real.pi * s)) * (3 / 2)))) := by
      ring
    rw [e2]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs hpi) hpos.ne')

/-- The curve with the weight `lam` is run through once in each period. -/
theorem exists_int_of_morphCurve_eq (hl : lam ∈ Icc (0 : ℝ) 1) {s s' : ℝ}
    (e : morphCurve lam s = morphCurve lam s') : ∃ k : ℤ, s' = s + k := by
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [morphCurve_val_zero hl, morphCurve_val_one] at e0 e1
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by
    rcases lt_trichotomy (Real.cos (2 * Real.pi * s)) (Real.cos (2 * Real.pi * s')) with h | h | h
    · exact absurd e0 (morphX_lt hl h).ne
    · exact h
    · exact absurd e0 (morphX_lt hl h).ne'
  rw [morphW_eq_of_cos_eq lam hc] at e1
  have hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') :=
    mul_right_cancel₀ (morphW_pos hl (2 * Real.pi * s')).ne' e1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-k, ?_⟩
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have h2 : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
  have h3 := mul_left_cancel₀ hpi h2
  push_cast
  linarith

/-- For a weight `lam` in `[0, 1]` the curve `morphCurve lam` runs in the interior of the
half-plane. -/
theorem isInteriorPoint_morphCurve (hl : lam ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (𝓡∂ 2).IsInteriorPoint (morphCurve lam s) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have h0 := (Manifold.mem_boundary_euclideanHalfSpace_iff (morphCurve lam s)).1 hb
  rw [morphCurve_val_zero hl] at h0
  exact (morphX_pos hl (Real.neg_one_le_cos _)).ne' h0

/-- The vertical ribbon of half-width `r > 0` over the curve with the weight `lam ∈ [0, 1]` is a
family of one closed band. -/
theorem isBandFamily_morphCurve (hl : lam ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand (morphCurve lam) (fun _ => 0) r) :=
  isBandFamily_verticalBand_fin_one hr (contMDiff_morphCurve hl) contDiff_const
    (periodic_morphCurve lam) (fun _ => rfl) (mfderiv_morphCurve_ne_zero hl)
    (fun _ _ e => Or.inl (exists_int_of_morphCurve_eq hl e)) (isInteriorPoint_morphCurve hl)

end Morph

/-- The curve with the weight `0` is the curve of the exchange loop, run through backwards from
the point `(4, 0)`. -/
theorem morphCurve_zero (s : ℝ) : morphCurve 0 s = loopCurve (1 / 2 - s) := by
  have e : 2 * Real.pi * (1 / 2 - s) = Real.pi - 2 * Real.pi * s := by ring
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine halfPlane_ext ?_ ?_
  · rw [morphCurve_val_zero h0, loopCurve_val_zero, e, Real.cos_pi_sub, morphX]
    ring
  · rw [morphCurve_val_one, loopCurve_val_one, e, Real.sin_pi_sub, loopWeight_pi_sub, morphW]
    ring

/-- The vertical ribbon of half-width `1/2` over the curve with the weight `1` is the image under
the coordinate ball of the standard annulus turned upright. -/
theorem verticalBand_morphCurve_one :
    verticalBand (morphCurve 1) (fun _ => 0) (1 / 2) =
      fun p : ℝ × ℝ => halfPlaneBall (tiltedBand (Real.pi / 2) p) := by
  funext p
  rw [tiltedBand_pi_div_two, HalfPlaneBand.halfPlaneBall_eq_band]
  refine Prod.ext ?_ ?_
  · simp [verticalBand, morphCurve, morphX, morphW, band]
    rw [mul_comm (Real.sin _)]
  · simp [verticalBand, band]
    ring

/-! ### The isotopies -/

/-- The ribbons over the curves with the weights `smoothTransition u`, with half-widths going
from `1/4` to `1/2`, depend smoothly on `u` and on the point of the band. -/
theorem contMDiff_morphFamily :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ =>
      verticalBand (morphCurve (Real.smoothTransition p.1)) (fun _ => 0)
        ((1 - Real.smoothTransition p.1) * (1 / 4) + Real.smoothTransition p.1 * (1 / 2))
        p.2) := by
  have hσ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 2 * Real.pi * p.2.1) := by fun_prop
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      morphX (Real.smoothTransition p.1) (Real.cos (2 * Real.pi * p.2.1))) :=
    contDiff_morphX.comp (hσ.prodMk (Real.contDiff_cos.comp hθ))
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin (2 * Real.pi * p.2.1) *
      morphW (Real.smoothTransition p.1) (2 * Real.pi * p.2.1)) :=
    (Real.contDiff_sin.comp hθ).mul (contDiff_morphW.comp (hσ.prodMk hθ))
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (0 : ℝ) +
      ((1 - Real.smoothTransition p.1) * (1 / 4) + Real.smoothTransition p.1 * (1 / 2)) *
        p.2.2) := by
    fun_prop
  rw [← contMDiffOn_univ]
  exact HalfPlaneBand.contMDiffOn_band hx.contDiffOn hy.contDiffOn hz.contDiffOn
    fun p _ => (morphX_pos ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      (Real.neg_one_le_cos _)).le

variable {L : Type*}

/-- The exchange loop is isotopic to the image under the coordinate ball of the standard annulus
turned upright. -/
theorem isotopic_exchangeLoop_tiltedBand :
    (exchangeLoop L).IsotopicB
      (linkTangle ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L
        (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand (Real.pi / 2))) := by
  have hmem : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hr : ∀ u : ℝ,
      0 < (1 - Real.smoothTransition u) * (1 / 4) + Real.smoothTransition u * (1 / 2) :=
    fun u => mean_pos (hmem u) (by norm_num) (by norm_num)
  refine ⟨1, 0, fun u _ => verticalBand (morphCurve (Real.smoothTransition u)) (fun _ => 0)
      ((1 - Real.smoothTransition u) * (1 / 4) + Real.smoothTransition u * (1 / 2)),
    fun _ j => j.elim0, fun j => j.elim0, ⟨fun _ => contMDiff_morphFamily, fun j => j.elim0⟩,
    fun u _ => isTangleParam_of_isBandFamily (isBandFamily_morphCurve (hmem u) (hr u)) _,
    ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSet _ = bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [bandSet_verticalBand_fin_one, bandSet_verticalBand_fin_one]
      ext p
      constructor
      · rintro ⟨t, e, h⟩
        refine ⟨1 / 2 - t, ?_, h⟩
        rw [morphCurve_zero, e]
        congr 1
        ring
      · rintro ⟨t, e, h⟩
        exact ⟨1 / 2 - t, by rw [e, morphCurve_zero], h⟩
    · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
      rw [bandEnds_fin_zero]
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (tiltedBand (Real.pi / 2) p)) =
        bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
      rw [verticalBand_morphCurve_one]
    · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
      rw [bandEnds_fin_zero]

/-- The images under the coordinate ball of the standard annulus tilted by any two angles are
isotopic: the annulus is turned about its middle line. -/
theorem isotopic_linkTangle_tiltedBand (a b : ℝ) :
    (linkTangle ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L
      (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand a)).IsotopicB
      (linkTangle ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L
        (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand b)) := by
  refine ⟨1, 0, fun u _ p => halfPlaneBall (tiltedBand ((1 - u) * a + u * b) p),
    fun _ j => j.elim0, fun j => j.elim0, ⟨fun _ => ?_, fun j => j.elim0⟩,
    fun u _ => isTangleParam_of_isBandFamily
      (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand _) _, ?_, ?_⟩
  · have h0 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ((1 - q.1) * a + q.1 * b, q.2)) := by
      fun_prop
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => tiltedBand ((1 - q.1) * a + q.1 * b) q.2) :=
      contDiff_tiltedBand.comp h0
    exact HalfPlaneBand.isOrientedBall_halfPlaneBall.1.comp h1.contMDiff
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (tiltedBand a p)) =
        bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
    · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
      rw [bandEnds_fin_zero]
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (tiltedBand b p)) =
        bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      simp only [sub_self, zero_mul, one_mul, zero_add]
    · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
      rw [bandEnds_fin_zero]

/-! ### The flat loop -/

variable (L) in
/-- The flat loop of the thickened half-plane: the image of the standard flat annulus under the
coordinate ball `(u, v, w) ↦ ((exp u, v), w)`, as a stated tangle without ends. -/
def flatLoop : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand 0)

/-- The bands of the flat loop are the image of the standard annulus. -/
theorem flatLoop_bands : (flatLoop L).1.1 = halfPlaneBall '' standardAnnulus :=
  HalfPlaneBand.bandSet_halfPlaneBall_tiltedBand_zero

/-- **The exchange loop is a trivial loop.**  The exchange loop and the flat loop have the same
isotopy class. -/
theorem class_exchangeLoop :
    (Quot.mk _ (exchangeLoop L) :
      StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L) =
      Quot.mk _ (flatLoop L) :=
  (Quot.sound isotopic_exchangeLoop_tiltedBand).trans
    (Quot.sound (isotopic_linkTangle_tiltedBand _ 0))

end Skein
