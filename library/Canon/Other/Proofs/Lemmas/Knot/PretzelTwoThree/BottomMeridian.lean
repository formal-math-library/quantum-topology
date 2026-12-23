import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.BottomSlide

/-!
# The circle between the two sides at the bottom is a meridian

At the angle `1/2` around the inner circle the disc below the bottom level meets the model knot
once, in the middle of the bottom arc. So the circle that bounds it is, beside every link above
it, a meridian of the knot up to a power of `-A³`.

## Main definitions

* `Canon.PretzelTwoThree.arcChart`

## Main results

* `Canon.PretzelTwoThree.exists_isMeridianExtension_union_bottomCircle`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable (n : ℤ)

/-- The two first coordinates of the knot at a time. -/
def arcCoord (F : ℝ → ℝ) (θ : ℝ) : ℝ := √(1 - knotRadius θ ^ 2) * F (2 * π * longAngle n θ)

lemma contDiff_arcCoord {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (arcCoord n F) :=
  ((contDiff_const.sub (contDiff_knotRadius.pow 2)).sqrt fun t =>
    (sub_pos.2 (knotRadius_sq_lt_one t)).ne').mul
    (hF.comp (contDiff_const.mul (contDiff_longAngle n)))

/-- Coordinates of the disc and the angle in which the bottom arc is vertical. -/
def arcCoords (v : E) : ℝ × ℝ × ℝ :=
  (v 0 + arcCoord n cos (v 2), v 1 + arcCoord n sin (v 2), shortAngle (v 2))

/-- Space near the bottom arc in these coordinates. -/
def arcChart (v : E) : E := discPoint (arcCoords n v)

/-- The coordinates near the bottom arc above the distance `r`. -/
def arcDomain (r : ℝ) : Set E :=
  {v | v 2 ∈ Ioo (9 / 20 : ℝ) (11 / 20)} ∩
    {v | (arcCoords n v).1 ^ 2 + (arcCoords n v).2.1 ^ 2 < 1 - r ^ 2}

lemma contDiff_arcCoords : ContDiff ℝ ∞ (arcCoords n) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((h 0).add ((contDiff_arcCoord n contDiff_cos).comp (h 2))).prodMk
    (((h 1).add ((contDiff_arcCoord n contDiff_sin).comp (h 2))).prodMk
      (contDiff_shortAngle.comp (h 2)))

lemma deriv_shortAngle_pos {θ : ℝ} (h : θ ∈ Ioo (9 / 20 : ℝ) (11 / 20)) :
    0 < deriv shortAngle θ := by
  set x := (θ - 9 / 20) / (11 / 20 - 9 / 20) with hx
  have hl : HasDerivAt (fun t : ℝ => (t - 9 / 20) / (11 / 20 - 9 / 20)) 10 θ :=
    (((hasDerivAt_id _).sub_const _).div_const _).congr_deriv (by norm_num)
  have hpos := deriv_smoothTransition_pos (x := x) (div_pos (by linarith [h.1]) (by norm_num))
    (by rw [hx, div_lt_one (by norm_num)]; linarith [h.2])
  have hs : HasDerivAt capShare (deriv smoothTransition x * 10) θ :=
    HasDerivAt.comp (h₂ := smoothTransition) θ
      ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) x).hasDerivAt hl
  have hw : HasDerivAt shortAngle (deriv smoothTransition x * 10 / 2) θ :=
    ((hs.div_const 2).const_add (1 / 4 + 2)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds h] with t ht using
        shortAngle_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [hw.deriv]
  positivity

/-- Angles equal modulo one come from one time of the bottom arc. -/
lemma eq_of_shortAngle_eq {a b : ℝ} (ha : a ∈ Ioo (37 / 100 : ℝ) (63 / 100))
    (hb : b ∈ Ioo (9 / 20 : ℝ) (11 / 20)) {k : ℤ} (h : shortAngle a = shortAngle b + k) :
    a = b := by
  rw [shortAngle_of_mem (Ioo_subset_Icc_self ha),
    shortAngle_of_mem ⟨by linarith [hb.1], by linarith [hb.2]⟩] at h
  have h1 : 0 ≤ capShare a := step_nonneg _ _ _
  have h2 : capShare a ≤ 1 := step_le_one _ _ _
  have h3 : 0 ≤ capShare b := step_nonneg _ _ _
  have h4 : capShare b ≤ 1 := step_le_one _ _ _
  have hk : ((-1 : ℤ) : ℝ) < (k : ℝ) ∧ (k : ℝ) < ((1 : ℤ) : ℝ) :=
    ⟨by push_cast; linarith, by push_cast; linarith⟩
  have := Int.cast_lt.1 hk.1
  have := Int.cast_lt.1 hk.2
  obtain rfl : k = 0 := by omega
  have he : capShare a = capShare b := by push_cast at h; linarith
  have ha' : a ∈ Icc (9 / 20 : ℝ) (11 / 20) := by
    refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
    · exact (step_pos (by norm_num : (9 : ℝ) / 20 < 11 / 20) hb.1).ne'
        (he.symm.trans (step_of_le (by norm_num) hlt.le))
    · exact (step_lt_one (by norm_num : (9 : ℝ) / 20 < 11 / 20) hb.2).ne
        (he.symm.trans (step_of_ge (by norm_num) hlt.le))
  exact (step_strictMonoOn (by norm_num)).injOn ha' (Ioo_subset_Icc_self hb) he

variable {n} {r : ℝ}

lemma isOpen_arcDomain (r : ℝ) : IsOpen (arcDomain n r) := by
  have h := (contDiff_arcCoords n).continuous
  exact (isOpen_Ioo.preimage (by fun_prop : Continuous fun v : E => v 2)).inter
    (isOpen_lt ((h.fst.pow 2).add (h.snd.fst.pow 2)) continuous_const)

lemma arcCoords_mem_discDomain {v : E} (hv : v ∈ arcDomain n r) : arcCoords n v ∈ discDomain := by
  have h2 : (arcCoords n v).1 ^ 2 + (arcCoords n v).2.1 ^ 2 < 1 - r ^ 2 := hv.2
  refine ⟨show (arcCoords n v).1 ^ 2 + (arcCoords n v).2.1 ^ 2 < 1 by linarith [sq_nonneg r],
    fun (h : √(1 - (arcCoords n v).1 ^ 2 - (arcCoords n v).2.1 ^ 2) *
      sin (2 * π * (arcCoords n v).2.2) = 1) => ?_⟩
  have hlt : sin (2 * π * shortAngle (v 2)) < 1 := by
    rw [shortAngle_of_mem ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩,
      show 2 * π * (1 / 4 + 2 + capShare (v 2) / 2) =
        π * capShare (v 2) + π / 2 + (2 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi, sin_add_pi_div_two, ← cos_zero]
    exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
      ⟨mul_nonneg pi_pos.le (step_nonneg _ _ _), mul_le_of_le_one_right pi_pos.le (step_le_one _ _ _)⟩
      (mul_pos pi_pos (step_pos (by norm_num) hv.1.1))
  have hq : √(1 - (arcCoords n v).1 ^ 2 - (arcCoords n v).2.1 ^ 2) ≤ 1 :=
    sqrt_le_one.2 (by linarith [sq_nonneg (arcCoords n v).1, sq_nonneg (arcCoords n v).2.1])
  have hq1 := le_antisymm hq (h.symm.le.trans (mul_le_of_le_one_right (sqrt_nonneg _) (sin_le_one _)))
  rw [hq1, one_mul] at h
  exact hlt.ne h

lemma contDiffOn_arcChart (r : ℝ) : ContDiffOn ℝ ∞ (arcChart n) (arcDomain n r) := fun v hv =>
  ((contDiffAt_discPoint (arcCoords_mem_discDomain hv)).comp v
    (contDiff_arcCoords n).contDiffAt).contDiffWithinAt

/-- Equal points of the chart have equal coordinates. -/
lemma arcCoords_eq {v : E} (hv : v ∈ arcDomain n r) {x : ℝ × ℝ × ℝ} (hx : x ∈ discDomain)
    (e : discPoint x = arcChart n v) :
    x.1 = (arcCoords n v).1 ∧ x.2.1 = (arcCoords n v).2.1 ∧
      ∃ k : ℤ, x.2.2 = shortAngle (v 2) + k := by
  have e' : discVector x = discVector (arcCoords n v) := by
    rw [← coe_toSphereThree_discPoint hx,
      ← coe_toSphereThree_discPoint (arcCoords_mem_discDomain hv), e]
    rfl
  have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) e'
  have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) e'
  have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) e'
  have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) e'
  simp [discVector] at e0 e1 e2 e3
  rw [← e0, ← e1] at e2 e3
  have hq := (sqrt_pos.2 (by linarith [sq_add_sq_lt_one hx] :
    0 < 1 - x.1 ^ 2 - x.2.1 ^ 2)).ne'
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hq e2) (mul_left_cancel₀ hq e3)
  exact ⟨e0, e1, k, hk⟩

lemma injOn_arcChart (r : ℝ) : InjOn (arcChart n) (arcDomain n r) := fun v hv w hw e => by
  obtain ⟨e0, e1, k, hk⟩ := arcCoords_eq hw (arcCoords_mem_discDomain hv) e
  have h2 : v 2 = w 2 :=
    eq_of_shortAngle_eq ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩ hw.1 hk
  simp only [arcCoords, h2, add_left_inj] at e0 e1
  ext i
  fin_cases i <;> assumption

lemma fderiv_discPoint_add_int (x : ℝ × ℝ × ℝ) (k : ℤ) :
    fderiv ℝ discPoint (x + (0, 0, (k : ℝ))) = fderiv ℝ discPoint x := by
  rw [← fderiv_comp_add_right ((0 : ℝ), (0 : ℝ), (k : ℝ))]
  simp only [discPoint_add_int]

lemma hasDerivAt_components {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun s => (f s).1) f'.1 x ∧
      HasDerivAt (fun s => (f s).2.1) f'.2.1 x ∧ HasDerivAt (fun s => (f s).2.2) f'.2.2 x :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x h,
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x h,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x h⟩

lemma fderiv_arcChart_injective {v : E} (hv : v ∈ arcDomain n r) :
    Injective (fderiv ℝ (arcChart n) v) := by
  have hc := ((contDiff_arcCoords n).differentiable (by simp) v).hasFDerivAt
  have hd : HasFDerivAt (arcChart n) _ v :=
    ((contDiffAt_discPoint (arcCoords_mem_discDomain hv)).differentiableAt
      (by simp)).hasFDerivAt.comp v hc
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h0 := fderiv_discPoint_eq_zero (arcCoords_mem_discDomain hv) hu
  have hp : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (v + s • u) i) (u i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (v i)
  have hl : HasDerivAt (fun s : ℝ => arcCoords n (v + s • u)) 0 0 :=
    (hc.comp_hasDerivAt_of_eq (0 : ℝ) (by simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v) (by simp)).congr_deriv h0
  have hW : HasDerivAt (fun s : ℝ => shortAngle ((v + s • u) 2)) _ 0 :=
    (contDiff_shortAngle.differentiable (by simp) (v 2)).hasDerivAt.comp_of_eq
      (h₂ := shortAngle) (0 : ℝ) (hp 2) (by simp)
  have u2 : u 2 = 0 := (mul_eq_zero.1 ((hW.unique (hasDerivAt_components hl).2.2).trans rfl)).resolve_left
    (deriv_shortAngle_pos hv.1).ne'
  have hu' : ∀ i : Fin 3, i ≠ 2 → HasDerivAt (fun s : ℝ => v i + s * u i) (u i) 0 := fun i _ => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (v i)
  have u0 : u 0 = 0 := by
    refine ((hu' 0 (by decide)).add_const (arcCoord n cos (v 2))).unique ?_
    simpa [arcCoords, u2] using (hasDerivAt_components hl).1
  have u1 : u 1 = 0 := by
    refine ((hu' 1 (by decide)).add_const (arcCoord n sin (v 2))).unique ?_
    simpa [arcCoords, u2] using (hasDerivAt_components hl).2.1
  ext i
  fin_cases i <;> assumption

/-- In the chart the knot is the vertical through the origin. -/
theorem arcChart_mem_image_iff (hr : 9 / 10 ≤ r) {v : E} (hv : v ∈ arcDomain n r) :
    arcChart n v ∈ (modelKnot n).1.image ↔ v 0 = 0 ∧ v 1 = 0 := by
  have hv2 : v 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
  have key : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ knotRadius θ := fun θ hθ =>
    mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hθ.1)
      (mul_le_of_le_one_right pi_pos.le hθ.2))
  rw [image_modelKnot]
  constructor
  · rintro ⟨t, ht⟩
    set θ := Int.fract t
    have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have e := congrArg (fun p => (toSphereThree p).1) ht
    simp only [modelCurve, toSphereThree_ofSphereThree (modelPoint_ne_northPole n t), arcChart,
      coe_toSphereThree_discPoint (arcCoords_mem_discDomain hv)] at e
    replace e : modelVector n θ = discVector (arcCoords n v) := e
    set a := (arcCoords n v).1 with ha
    set b := (arcCoords n v).2.1 with hb
    have hab : a ^ 2 + b ^ 2 < 1 - r ^ 2 := hv.2
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) e
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) e
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) e
    have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) e
    simp [modelVector, torusVector, discVector, ← ha, ← hb] at e0 e1 e2 e3
    set q := √(1 - a ^ 2 - b ^ 2)
    have hq : r ≤ q := le_sqrt_of_sq_le (by linarith)
    have hR : knotRadius θ = q := (sq_eq_sq₀ (key θ hθ) (sqrt_nonneg _)).1 (by
      linear_combination (knotRadius θ * cos (2 * π * shortAngle θ) +
          q * cos (2 * π * (arcCoords n v).2.2)) * e2
        + (knotRadius θ * sin (2 * π * shortAngle θ) + q * sin (2 * π * (arcCoords n v).2.2)) * e3
        - knotRadius θ ^ 2 * sin_sq_add_cos_sq (2 * π * shortAngle θ)
        + q ^ 2 * sin_sq_add_cos_sq (2 * π * (arcCoords n v).2.2))
    have hmem := mem_Ioo_of_le_knotRadius hθ (by linarith)
    rw [← hR] at e2 e3
    have hR0 : knotRadius θ ≠ 0 := by linarith
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hR0 e2) (mul_left_cancel₀ hR0 e3)
    have hθv := eq_of_shortAngle_eq hmem hv.1 hk
    rw [hθv] at e0 e1
    simp only [ha, hb, arcCoords, arcCoord] at e0 e1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨v 2, ?_⟩
    show stereographicExtension (modelVector n (Int.fract (v 2))) =
      stereographicExtension (discVector (arcCoords n v))
    rw [Int.fract_eq_self.2 ⟨hv2.1, by linarith [hv.1.2]⟩]
    refine congrArg stereographicExtension ?_
    simp only [modelVector, torusVector, discVector, arcCoords, arcCoord, h0, h1, zero_add]
    have hs := sq_sqrt (sub_nonneg.2 (knotRadius_sq_lt_one (v 2)).le)
    rw [show 1 - (√(1 - knotRadius (v 2) ^ 2) * cos (2 * π * longAngle n (v 2))) ^ 2 -
        (√(1 - knotRadius (v 2) ^ 2) * sin (2 * π * longAngle n (v 2))) ^ 2 = knotRadius (v 2) ^ 2 by
      linear_combination (-(√(1 - knotRadius (v 2) ^ 2)) ^ 2) *
        sin_sq_add_cos_sq (2 * π * longAngle n (v 2)) - hs, sqrt_sq (key _ hv2)]

lemma shortAngle_half : shortAngle (1 / 2) = 5 / 2 := by
  rw [shortAngle_of_mem (by norm_num), capShare, step,
    show ((1 : ℝ) / 2 - 9 / 20) / (11 / 20 - 9 / 20) = 1 / 2 by norm_num, smoothTransition_half]
  norm_num

lemma arcCoord_half (n : ℤ) : arcCoord n cos (1 / 2) = -√(1 - (19 / 20 : ℝ) ^ 2) ∧
    arcCoord n sin (1 / 2) = 0 := by
  have hc : capShare (1 / 2) = 1 / 2 := by
    rw [capShare, step, show ((1 : ℝ) / 2 - 9 / 20) / (11 / 20 - 9 / 20) = 1 / 2 by norm_num,
      smoothTransition_half]
  have hU : 2 * π * longAngle n (1 / 2) = π + (1 + n : ℤ) * (2 * π) := by
    simp only [longAngle, hc]
    rw [step_of_ge (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num)]
    push_cast; ring
  simp only [arcCoord, knotRadius_half, hU, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_pi,
    sin_pi]
  constructor <;> ring

/-- A circle in a level of the angle, framed transversally, is a framed knot. -/
lemma isSpaceKnot_levelCircle {c ρ w : ℝ} {δ : ℝ × ℝ × ℝ} (hρ : ρ ≠ 0) (hδ : δ.2.2 ≠ 0)
    (hd : ∀ t, (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w) ∈ discDomain) :
    Skein.IsSpaceKnot (fun t => discPoint (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w))
      fun t => fderiv ℝ discPoint (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w) δ where
  smooth := contDiff_iff_contDiffAt.2 fun t => (contDiffAt_discPoint (hd t)).comp
    (f := fun t => (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w)) t (by fun_prop)
  smooth_framing :=
    ((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_discPoint hx).contDiffWithinAt)
      isOpen_discDomain le_rfl).clm_apply contDiffOn_const).comp_contDiff
        (f := fun t => (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w)) (by fun_prop) hd
  periodic t := by simp [mul_add]
  injective s t h := by
    have e : discVector (c + ρ * cos (2 * π * s), ρ * sin (2 * π * s), w) =
        discVector (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w) := by
      rw [← coe_toSphereThree_discPoint (hd s), ← coe_toSphereThree_discPoint (hd t)]
      exact congrArg (fun p => (toSphereThree p).1) h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) e
    simp [discVector, hρ] at e0 e1
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin e0 e1
    exact ⟨-k, by push_cast; linarith⟩
  independent t := by
    have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hc' : HasDerivAt (fun t => (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w))
        (ρ * (-sin (2 * π * t) * (2 * π)), ρ * (cos (2 * π * t) * (2 * π)), 0) t :=
      ((ha.cos.const_mul ρ).const_add c).prodMk
        ((ha.sin.const_mul ρ).prodMk (hasDerivAt_const t w))
    have hcd : HasDerivAt
        (fun t => discPoint (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w)) _ t :=
      ((contDiffAt_discPoint (hd t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun t => (c + ρ * cos (2 * π * t), ρ * sin (2 * π * t), w)) t hc'
    rw [hcd.deriv, LinearIndependent.pair_iff]
    intro x y hxy
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    have hv := fderiv_discPoint_eq_zero (hd t) hxy
    have h0 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) hv
    have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hv
    have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
      zero_add, Prod.fst_zero, Prod.snd_zero] at h0 h1 h2
    obtain rfl : y = 0 := (mul_eq_zero.1 h2).resolve_right hδ
    have hx : x * (ρ * (2 * π)) = 0 := by
      linear_combination (-sin (2 * π * t)) * h0 + cos (2 * π * t) * h1 -
        x * (ρ * (2 * π)) * sin_sq_add_cos_sq (2 * π * t)
    exact ⟨(mul_eq_zero.1 hx).resolve_right (mul_ne_zero hρ two_pi_pos.ne'), rfl⟩

/-- The circle around the inner circle's direction at the angle `1/2` on a torus near the bottom is,
beside every link above it, a meridian of the model knot up to a power of `-A³`. -/
theorem exists_isMeridianExtension_union_bottomCircle
    (hr : r ∈ Ico (9 / 10 : ℝ) (19 / 20))
    {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < r ^ 2)
    (hν : IsTorusBand n ν fun t => (t, 1 / 2, r)) (hd : Disjoint L.image ν.image) {R : Type*}
    [CommRing R] (A : Rˣ) :
    ∃ U, (modelKnot n).IsMeridianExtension L U ∧
      Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
        (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
        (SkeinModule.mk (modelKnot n).complementOrientation R A U) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hρ2 : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
  set ρ₀ := √(1 - r ^ 2)
  set c := √(1 - (19 / 20 : ℝ) ^ 2)
  have hρs : ρ₀ ^ 2 = 1 - r ^ 2 := sq_sqrt hρ2.le
  have hc0 : 0 < c := sqrt_pos.2 (by norm_num)
  have hcρ : c < ρ₀ := sqrt_lt_sqrt (by norm_num) (by nlinarith [hr.2])
  set ε := (ρ₀ - c) / 2 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨hA, hB⟩ := arcCoord_half n
  set q₀ : E := !₂[0, 0, 1 / 2] with hq₀
  set δ : ℝ × ℝ × ℝ := fderiv ℝ (arcCoords n) q₀ Skein.vertical with hδdef
  have hcirc : ∀ z : ℂ,
      arcCoords n (q₀ + Skein.horizontalVec z) = (z.re - c, z.im, 1 / 2 + ((2 : ℤ) : ℝ)) := fun z => by
    have e2 : (q₀ + Skein.horizontalVec z) 2 = 1 / 2 := by simp [q₀]
    simp only [arcCoords, e2, hA, hB, shortAngle_of_mem (θ := 1 / 2) (by norm_num), capShare, step,
      show ((1 : ℝ) / 2 - 9 / 20) / (11 / 20 - 9 / 20) = 1 / 2 by norm_num, smoothTransition_half]
    simp [q₀]
    exact ⟨by ring, by norm_num⟩
  -- the field of the chart along the circle
  have hfield : ∀ z : ℂ, fderiv ℝ (arcCoords n) (q₀ + Skein.horizontalVec z) Skein.vertical = δ :=
      fun z => by
    have hp : ∀ v : E, fderiv ℝ (arcCoords n) v Skein.vertical =
        (deriv (arcCoord n cos) (v 2), deriv (arcCoord n sin) (v 2), deriv shortAngle (v 2)) :=
        fun v => by
      have hline : HasDerivAt (fun s : ℝ => v + s • Skein.vertical) Skein.vertical 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Skein.vertical).const_add v
      have h1 := ((contDiff_arcCoords n).differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp)
      have hid : HasDerivAt (fun s : ℝ => v 2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 2)
      have hcomp : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F →
          HasDerivAt (fun s : ℝ => F (v 2 + s)) (deriv F (v 2)) 0 := fun F hF =>
        (((hF.differentiable (by simp)) (v 2)).hasDerivAt.comp_of_eq (h₂ := F) (0 : ℝ) hid
          (by simp)).congr_deriv (mul_one _)
      refine h1.unique ((((hcomp _ (contDiff_arcCoord n contDiff_cos)).const_add (v 0)).prodMk
        (((hcomp _ (contDiff_arcCoord n contDiff_sin)).const_add (v 1)).prodMk
          (hcomp _ contDiff_shortAngle))).congr_of_eventuallyEq (.of_forall fun s => ?_))
      simp [arcCoords, Skein.vertical]
    rw [hδdef, hp, hp]
    simp [q₀]
  have hδ : δ.2.2 ≠ 0 := by
    have h1 := hfield 0
    have hline : HasDerivAt (fun s : ℝ => q₀ + s • Skein.vertical) Skein.vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Skein.vertical).const_add q₀
    have h2 := (hasDerivAt_components
      (((contDiff_arcCoords n).differentiable (by simp) q₀).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp))).2.2
    have h3 : HasDerivAt (fun s : ℝ => shortAngle (1 / 2 + s)) (deriv shortAngle (1 / 2)) 0 :=
      ((contDiff_shortAngle.differentiable (by simp) (1 / 2)).hasDerivAt.comp_of_eq
        (h₂ := shortAngle) (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2))
          (by simp)).congr_deriv (mul_one _)
    have h4 : δ.2.2 = deriv shortAngle (1 / 2) := h2.unique (h3.congr_of_eventuallyEq
      (.of_forall fun s => by simp [arcCoords, q₀, Skein.vertical]))
    rw [h4]
    exact (deriv_shortAngle_pos (by norm_num)).ne'
  -- the family of circles
  set σ : ℝ → ℝ := smoothTransition
  have hσ0 : ∀ s, 0 ≤ σ s := smoothTransition.nonneg
  have hσ1 : ∀ s, σ s ≤ 1 := smoothTransition.le_one
  set ρ : ℝ → ℝ := fun s => (1 - σ s) * ρ₀ + σ s * ε with hρdef
  set cc : ℝ → ℝ := fun s => -(σ s * c) with hccdef
  set G : ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (cc x.1 + ρ x.1 * cos (2 * π * x.2), ρ x.1 * sin (2 * π * x.2), 1 / 2) with hGdef
  have hρpos : ∀ s, 0 < ρ s := fun s => by
    simp only [hρdef]; nlinarith [hσ0 s, hσ1 s]
  have hin : ∀ x, (G x).1 ^ 2 + (G x).2.1 ^ 2 ≤ ρ₀ ^ 2 := fun x => by
    have h1 : (σ x.1 * c + ρ x.1) ≤ ρ₀ := by simp only [hρdef]; nlinarith [hσ0 x.1, hσ1 x.1]
    have h2 := sin_sq_add_cos_sq (2 * π * x.2)
    have h3 := abs_cos_le_one (2 * π * x.2)
    have h4 : 0 ≤ σ x.1 * c * ρ x.1 := mul_nonneg (mul_nonneg (hσ0 _) hc0.le) (hρpos _).le
    have h5 : (σ x.1 * c + ρ x.1) ^ 2 ≤ ρ₀ ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (mul_nonneg (hσ0 _) hc0.le) (hρpos _).le) h1 2
    simp only [hGdef, hccdef]
    have key : (-(σ x.1 * c) + ρ x.1 * cos (2 * π * x.2)) ^ 2 + (ρ x.1 * sin (2 * π * x.2)) ^ 2 =
        (σ x.1 * c + ρ x.1) ^ 2 - 2 * (σ x.1 * c * ρ x.1 * (1 + cos (2 * π * x.2))) := by
      linear_combination ρ x.1 ^ 2 * h2
    linarith [mul_nonneg h4 (show 0 ≤ 1 + cos (2 * π * x.2) by linarith [(abs_le.1 h3).1])]
  have hdom : ∀ x, G x ∈ discDomain := fun x => by
    refine ⟨show (G x).1 ^ 2 + (G x).2.1 ^ 2 < 1 by linarith [hin x, sq_pos_of_pos hr0],
      show √_ * sin (2 * π * (G x).2.2) ≠ 1 from ?_⟩
    rw [show 2 * π * (G x).2.2 = π by simp [hGdef]; ring, sin_pi, mul_zero]
    norm_num
  have hGs : ContDiff ℝ ∞ G := by
    have h : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 := smoothTransition.contDiff.comp contDiff_fst
    simp only [hGdef, hρdef, hccdef]
    fun_prop
  have hknot : ∀ s, Skein.IsSpaceKnot (fun t => discPoint (G (s, t)))
      fun t => fderiv ℝ discPoint (G (s, t)) δ := fun s =>
    isSpaceKnot_levelCircle (c := cc s) (w := 1 / 2) (hρpos s).ne' hδ fun t => hdom (s, t)
  have hoff : ∀ x, discPoint (G x) ∉ (modelKnot n).1.image := fun x h => by
    rw [image_modelKnot] at h
    obtain ⟨u, hu⟩ := h
    have e := congrArg (fun p => (toSphereThree p).1) hu
    simp only [coe_toSphereThree_discPoint (hdom x), modelCurve,
      toSphereThree_ofSphereThree (modelPoint_ne_northPole n u)] at e
    replace e : modelVector n (Int.fract u) = discVector (G x) := e
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) e
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) e
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) e
    have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) e
    simp [modelVector, torusVector, discVector] at e0 e1 e2 e3
    set θ := Int.fract u
    set q := √(1 - (G x).1 ^ 2 - (G x).2.1 ^ 2)
    have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    have hq : r ≤ q := le_sqrt_of_sq_le (by linarith [hin x])
    have hR0 : 0 ≤ knotRadius θ := mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg pi_pos.le hθ.1) (mul_le_of_le_one_right pi_pos.le hθ.2))
    have hw : sin (2 * π * (G x).2.2) = 0 ∧ cos (2 * π * (G x).2.2) = -1 := by
      rw [show 2 * π * (G x).2.2 = π by simp [hGdef]; ring]
      exact ⟨sin_pi, cos_pi⟩
    rw [hw.1] at e3
    rw [hw.2] at e2
    have hR : knotRadius θ = q := (sq_eq_sq₀ hR0 (sqrt_nonneg _)).1 (by
      linear_combination (knotRadius θ * cos (2 * π * shortAngle θ) + q * (-1)) * e2
        + (knotRadius θ * sin (2 * π * shortAngle θ)) * e3
        - knotRadius θ ^ 2 * sin_sq_add_cos_sq (2 * π * shortAngle θ))
    have hmem := mem_Ioo_of_le_knotRadius hθ (by linarith [hr.1])
    rw [hR] at e2 e3
    have hq0 : q ≠ 0 := by linarith
    have hπ : 2 * π * shortAngle (1 / 2) = π + (2 : ℕ) * (2 * π) := by
      rw [shortAngle_half]; push_cast; ring
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin (a := shortAngle θ) (b := shortAngle (1 / 2))
      (by rw [mul_left_cancel₀ hq0 e2, hπ, cos_add_nat_mul_two_pi, cos_pi])
      (by rw [mul_left_cancel₀ hq0 e3, hπ, sin_add_nat_mul_two_pi, sin_pi])
    have hθh := eq_of_shortAngle_eq hmem (by norm_num) hk
    change arcCoord n cos θ = _ at e0
    change arcCoord n sin θ = _ at e1
    rw [hθh, hA] at e0
    rw [hθh, hB] at e1
    simp only [hGdef, hccdef, hρdef] at e0 e1
    have hR' := hρpos x.1
    simp only [hρdef] at hR'
    have hS := (mul_eq_zero.1 e1.symm).resolve_left hR'.ne'
    have hsq : ((1 - σ x.1) * ρ₀ + σ x.1 * ε) ^ 2 = ((1 - σ x.1) * c) ^ 2 := by
      have hC : cos (2 * π * x.2) ^ 2 = 1 := by
        simpa [hS] using sin_sq_add_cos_sq (2 * π * x.2)
      have hRC : ((1 - σ x.1) * ρ₀ + σ x.1 * ε) * cos (2 * π * x.2) = -((1 - σ x.1) * c) := by
        linear_combination -e0
      linear_combination (((1 - σ x.1) * ρ₀ + σ x.1 * ε) * cos (2 * π * x.2) -
        (1 - σ x.1) * c) * hRC - ((1 - σ x.1) * ρ₀ + σ x.1 * ε) ^ 2 * hC
    have hlt : (1 - σ x.1) * c < (1 - σ x.1) * ρ₀ + σ x.1 * ε := by
      nlinarith [hσ0 x.1, hσ1 x.1]
    exact (pow_lt_pow_left₀ hlt (mul_nonneg (by linarith [hσ1 x.1]) hc0.le) two_ne_zero).ne'
      hsq
  have hLc : ∀ x, ∀ p ∈ L.image, toSphereThree (discPoint (G x)) ≠ p.1 := fun x p hp e => by
    have h := hL p hp
    rw [← e, coe_toSphereThree_discPoint (hdom x)] at h
    simp only [discVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
    rw [← mul_add, cos_sq_add_sin_sq, mul_one,
      sq_sqrt (by linarith [hin x, sq_nonneg r])] at h
    linarith [hin x]
  obtain ⟨μ₀, hμ₀⟩ := (modelKnot n).exists_isSpaceBand (hknot 0) fun t => hoff (0, t)
  obtain ⟨μ₁, hμ₁⟩ := (modelKnot n).exists_isSpaceBand (hknot 1) fun t => hoff (1, t)
  have hiso := (modelKnot n).isIsotopic_union_of_family (fun x => discPoint (G x))
    (fun x => fderiv ℝ discPoint (G x) δ)
    (contDiff_iff_contDiffAt.2 fun x => (contDiffAt_discPoint (hdom x)).comp x hGs.contDiffAt)
    (((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_discPoint hx).contDiffWithinAt)
      isOpen_discDomain le_rfl).clm_apply contDiffOn_const).comp_contDiff hGs hdom)
    (fun u _ => hknot u) (fun u _ t => hoff (u, t)) (fun u _ t => hLc (u, t)) hμ₀ hμ₁
    (hμ₀.disjoint fun t => hLc (0, t)) (hμ₁.disjoint fun t => hLc (1, t))
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ ε → q₀ + Skein.horizontalVec z ∈ arcDomain n r := fun z hz => by
    refine ⟨by simp [q₀]; norm_num, ?_⟩
    show (arcCoords n _).1 ^ 2 + (arcCoords n _).2.1 ^ 2 < 1 - r ^ 2
    rw [hcirc]
    have hz2 : z.re ^ 2 + z.im ^ 2 ≤ ε ^ 2 := by
      rw [← Complex.normSq_apply z |>.trans (by ring : z.re * z.re + z.im * z.im =
        z.re ^ 2 + z.im ^ 2), Complex.normSq_eq_norm_sq]
      gcongr
    have hre := (Complex.abs_re_le_norm z).trans hz
    simp only
    rw [← hρs]
    nlinarith [abs_le.1 hre, hε, hcρ, hc0]
  have hend : ∀ t, arcCoords n (q₀ + Skein.horizontalVec ((ε : ℂ) * Skein.unitLoop t)) =
      G (1, t) + (0, 0, ((2 : ℤ) : ℝ)) := fun t => by
    rw [hcirc]
    have hre : (Skein.unitLoop t).re = cos (2 * π * t) := by
      rw [Skein.unitLoop_eq, Complex.exp_ofReal_mul_I_re]
    have him : (Skein.unitLoop t).im = sin (2 * π * t) := by
      rw [Skein.unitLoop_eq, Complex.exp_ofReal_mul_I_im]
    simp [hGdef, hccdef, hρdef, σ, hre, him]
    ring
  obtain ⟨U, hU, hisoU⟩ := (modelKnot n).exists_isMeridianExtension_union_chartCircle
    (isOpen_arcDomain r) (contDiffOn_arcChart r) (injOn_arcChart r)
    (fun v hv => fderiv_arcChart_injective hv) hε0 hdisc
    (fun v hv => by
      rw [arcChart_mem_image_iff hr.1 hv, Skein.horizontalPart_apply, Complex.ext_iff]
      simp [q₀])
    (L := L) (μ := μ₁) (fun p hp v hv e => by
      have h := hL p hp
      rw [← e, arcChart, coe_toSphereThree_discPoint (arcCoords_mem_discDomain hv)] at h
      have h2 : (arcCoords n v).1 ^ 2 + (arcCoords n v).2.1 ^ 2 < 1 - r ^ 2 := hv.2
      simp only [discVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
      rw [← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt (by linarith [sq_nonneg r])] at h
      linarith) (by
      refine hμ₁.image_support.trans (congrArg range (funext fun t => congrArg _ ?_))
      have hmem := hdisc ((ε : ℂ) * Skein.unitLoop t)
        (by simp [Skein.norm_unitLoop, abs_of_pos hε0])
      have hd' : HasFDerivAt (arcChart n) _ _ :=
        ((contDiffAt_discPoint (arcCoords_mem_discDomain hmem)).differentiableAt
          (by simp)).hasFDerivAt.comp _
            ((contDiff_arcCoords n).differentiable (by simp)
              (q₀ + Skein.horizontalVec ((ε : ℂ) * Skein.unitLoop t))).hasFDerivAt
      rw [hd'.fderiv, ContinuousLinearMap.comp_apply, hfield, arcChart, hend,
        discPoint_add_int, fderiv_discPoint_add_int])
    (hμ₁.disjoint fun t => hLc (1, t))
  have e₀ : (fun t => torusPoint (t, 1 / 2, r)) = fun t => discPoint (G (0, t)) := funext fun t => by
    refine congrArg stereographicExtension ?_
    simp only [hGdef, hccdef, hρdef, σ, smoothTransition.zero, torusVector, discVector]
    rw [show 1 - (-(0 * c) + ((1 - 0) * ρ₀ + 0 * ε) * cos (2 * π * t)) ^ 2 -
      (((1 - 0) * ρ₀ + 0 * ε) * sin (2 * π * t)) ^ 2 = r ^ 2 by
        linear_combination (-ρ₀ ^ 2) * sin_sq_add_cos_sq (2 * π * t) - hρs, sqrt_sq hr0.le]
    simp [ρ₀]
  have hν' : (modelKnot n).IsSpaceBand ν (fun t => discPoint (G (0, t)))
      fun t => radialVector (t, 1 / 2, r) := e₀ ▸ hν
  exact ⟨U, hU, (hν'.mk_union_isFramingMultiple hμ₀ hd (hμ₀.disjoint fun t => hLc (0, t)) A).trans
    (.of_eq ((SkeinModule.mk_eq_mk_of_isIsotopic hiso).trans
      (SkeinModule.mk_eq_mk_of_isIsotopic hisoU)))⟩

end Canon.PretzelTwoThree

end
