import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint
import Canon.Other.Proofs.Lemmas.Topology.BoundedDisplacement

/-!
# Levels at the end of a finger

In level coordinates, the depth in units of the parameter of the legs and the point seen along the
finger, a piecewise linear shear along the finger makes the four legs descend alike: at time `t`
a leg is at the level `t` and its cross section there is linear in that of the node.

## Main definitions

* `Canon.CraneYetter.depthPoint`: the level coordinates at the end of a finger;
* `Canon.CraneYetter.shearHeight`: the shear;
* `Canon.CraneYetter.meetMap`, `sectionMap`: the cross sections of a leg in levels.

## Main results

* `Canon.CraneYetter.shearHeight_eq`: near the legs the shear is that of the leg;
* `Canon.CraneYetter.legChart_eq_depthPoint`: the legs before they are upright;
* `Canon.CraneYetter.exists_shear`: the shear as a homeomorphism of compact support.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The level coordinates at the end of a finger. -/
def depthPoint : ℝ × ℂ ≃ₜ E where
  toFun q := !₂[q.2.re, -q.1 / 75, q.2.im]
  invFun x := (-75 * x 1, ⟨x 0, x 2⟩)
  left_inv q := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp
    ring
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (by fun_prop) ?_
    have : Continuous fun x : E => Complex.equivRealProdCLM.symm (x 0, x 2) := by fun_prop
    exact this

/-- The point with given level coordinates. -/
theorem depthPoint_apply (q : ℝ × ℂ) : depthPoint q = !₂[q.2.re, -q.1 / 75, q.2.im] := rfl

/-- Where a leg reaches its strand, as a number seen along the finger. -/
def sideAim (m : Fin 4) : ℂ := ⟨(legAim m).1, (legAim m).2⟩

/-- The shear along the finger that makes all legs descend alike, a fan. -/
def shearHeight (F : ℂ) : ℝ :=
  -(2 / 75) * (max 0 (min (-(2000 / 9) * F.im) (-(2000 / 7) * F.re)) +
    max 0 ((F.re + 2 * F.im) * (1000 / 29)))

/-- The height of the shear is continuous. -/
theorem continuous_shearHeight : Continuous shearHeight := by
  unfold shearHeight
  fun_prop

/-- The height of the shear is nowhere positive. -/
theorem shearHeight_nonpos (F : ℂ) : shearHeight F ≤ 0 := by
  have h1 := le_max_left 0 (min (-(2000 / 9) * F.im) (-(2000 / 7) * F.re))
  have h2 := le_max_left 0 ((F.re + 2 * F.im) * (1000 / 29))
  simp only [shearHeight]
  linarith

/-- The height of the shear is positively homogeneous. -/
theorem shearHeight_smul {r : ℝ} (hr : 0 ≤ r) (F : ℂ) :
    shearHeight (r • F) = r * shearHeight F := by
  simp only [shearHeight, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [show -(2000 / 9 : ℝ) * (r * F.im) = r * (-(2000 / 9) * F.im) by ring,
    show -(2000 / 7 : ℝ) * (r * F.re) = r * (-(2000 / 7) * F.re) by ring,
    ← mul_min_of_nonneg _ _ hr,
    show (r * F.re + 2 * (r * F.im)) * (1000 / 29) = r * ((F.re + 2 * F.im) * (1000 / 29)) by ring]
  conv_lhs => rw [show (0 : ℝ) = r * 0 by ring, ← mul_max_of_nonneg _ _ hr,
    ← mul_max_of_nonneg _ _ hr]
  ring

/-- Near a leg the shear is linear, that of the leg. -/
theorem shearHeight_eq (m : Fin 4) {F : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖F - r • sideAim m‖ ≤ r / 2000) :
    shearHeight F = (legShear m).1 * F.re + (legShear m).2 * F.im := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have him := abs_le.1 ((Complex.abs_im_le_norm _).trans h)
  fin_cases m <;> simp [sideAim, legAim, strandPlace] at hre him <;>
    simp [shearHeight, legShear]
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), max_eq_left (by linarith)]
    ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), max_eq_right (by linarith)]
    ring

/-- The columns of the cross section of a straight leg in the levels of the shear. -/
def meetColumns : Fin 4 → ℂ × ℂ :=
  ![(⟨54 / 4000, 0⟩, ⟨-54 / 12000 * √3, 36 / 12000 * √3⟩),
    (⟨-56 / 4000, -18 / 4000⟩, ⟨52 / 12000 * √3, -18 / 12000 * √3⟩),
    (⟨0, 18 / 4000⟩, ⟨108 / 12000 * √3, -18 / 12000 * √3⟩),
    (⟨-2034 / 116000, -288 / 116000⟩, ⟨-846 / 348000 * √3, 684 / 348000 * √3⟩)]

/-- The cross section of a straight leg in the levels of the shear. -/
def meetMap (m : Fin 4) (v : ℂ) : ℂ := v.re • (meetColumns m).1 + v.im • (meetColumns m).2

/-- The cross section of an upright strand. -/
def strandMap (m : Fin 4) (v : ℂ) : ℂ :=
  ⟨(if m < 2 then -1 else 1) * (2 * tubeRadius * v.im), 2 * tubeRadius * v.re⟩

/-- The cross sections in levels from the straight to the upright one. -/
def sectionMap (m : Fin 4) (q : ℝ) (v : ℂ) : ℂ := (1 - q) • meetMap m v + q • strandMap m v

/-- Seventy-five times the tilt of a cross section. -/
def levelTilt (m : Fin 4) (v : ℂ) : ℝ := 75 * legTilt m v

/-- The tilt of a cross section in its coordinates. -/
theorem levelTilt_eq (m : Fin 4) (v : ℂ) : levelTilt m v =
    ![-1 / 3, 5 / 3, -1 / 3, -77 / 87] m * v.re + ![1 / 3, 1 / 3, 1 / 3, 3 / 29] m * √3 * v.im := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  fin_cases m <;>
    simp [levelTilt, legTilt, legShear, endLinear, legSection, nodeVector, triangleLift, strandFace,
      Fin.insertNth, Fin.succAboveCases, Fin.castPred, Fin.castLT] <;>
    field_simp <;> ring_nf <;> simp [Real.sq_sqrt] <;> ring

/-- The tilt of a level is at most three times the cross section. -/
theorem abs_levelTilt_le (m : Fin 4) (v : ℂ) : |levelTilt m v| ≤ 3 * ‖v‖ := by
  have hr := abs_le.1 (Complex.abs_re_le_norm v)
  have hi := abs_le.1 (Complex.abs_im_le_norm v)
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h : |√3 * v.im| ≤ 2 * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    exact mul_le_mul h3 (Complex.abs_im_le_norm v) (abs_nonneg _) zero_le_two
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hn := norm_nonneg v
  rw [levelTilt_eq, abs_le]
  fin_cases m <;> simp [mul_assoc] <;> constructor <;> linarith

/-- The tilt of a level is linear. -/
theorem levelTilt_smul (m : Fin 4) (r : ℝ) (v : ℂ) :
    levelTilt m (r • v) = r * levelTilt m v := by
  simp only [levelTilt_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The cross section of a node leg, slid along the leg into a level. -/
theorem endLinear_legSection (m : Fin 4) (v : ℂ) :
    endLinear (legSection m v) 0 + levelTilt m v * (legAim m).1 = (meetMap m v).re ∧
      endLinear (legSection m v) 2 + levelTilt m v * (legAim m).2 = (meetMap m v).im := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  rw [levelTilt_eq]
  fin_cases m <;> constructor <;>
    simp [meetMap, meetColumns, endLinear, legSection, nodeVector, triangleLift, strandFace, legAim,
      strandPlace, Fin.insertNth, Fin.succAboveCases, Fin.castPred, Fin.castLT] <;>
    field_simp <;> ring_nf <;> simp [Real.sq_sqrt] <;> ring

/-- The map of cross sections at the meeting shrinks at least tenfold. -/
theorem norm_meetMap_le (m : Fin 4) (v : ℂ) : ‖meetMap m v‖ ≤ 1 / 10 * ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h30 := Real.sqrt_nonneg 3
  have hc : ‖(meetColumns m).1‖ ≤ 1 / 20 ∧ ‖(meetColumns m).2‖ ≤ 1 / 20 := by
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_,
      (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩ <;>
    fin_cases m <;> simp [meetColumns, abs_mul, abs_of_nonneg h30] <;> linarith
  have := mul_le_mul (Complex.abs_re_le_norm v) hc.1 (norm_nonneg _) (norm_nonneg v)
  have := mul_le_mul (Complex.abs_im_le_norm v) hc.2 (norm_nonneg _) (norm_nonneg v)
  linarith

/-- The map of cross sections onto a strand is a similarity. -/
theorem norm_strandMap (m : Fin 4) (v : ℂ) : ‖strandMap m v‖ = 2 * tubeRadius * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by unfold tubeRadius; positivity), mul_pow, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  by_cases hm : m < 2 <;> simp [strandMap, hm] <;> ring

/-- All maps of cross sections between the meeting and the strand shrink at least tenfold. -/
theorem norm_sectionMap_le (m : Fin 4) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (v : ℂ) :
    ‖sectionMap m q v‖ ≤ 1 / 10 * ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_strandMap,
    abs_of_nonneg (sub_nonneg.2 hq.2), abs_of_nonneg hq.1]
  have h1 := mul_le_mul_of_nonneg_left (norm_meetMap_le m v) (sub_nonneg.2 hq.2)
  have h2 : 0 ≤ q * ‖v‖ := mul_nonneg hq.1 (norm_nonneg _)
  simp only [tubeRadius]
  linarith

/-- Before it is upright a leg is in level coordinates, once sheared, at the level of its time less
the rest of its tilt. -/
theorem legChart_eq_depthPoint (m : Fin 4) {t : ℝ} (ht : t ≤ 2) (v : ℂ) :
    ∃ F : ℂ, F = legReach t • sideAim m + sectionMap m (legQuarterTurn t) v -
        ((1 - legQuarterTurn t) * (1 - legLevel t) * levelTilt m v) • sideAim m ∧
      legChart m (t, v) = depthPoint
        (t - (1 - legLevel t) * levelTilt m v +
          75 * ((legShear m).1 * F.re + (legShear m).2 * F.im), F) := by
  refine ⟨_, rfl, ?_⟩
  have hu : legUnshear t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨h0, h2⟩ := endLinear_legSection m v
  have ht' : levelTilt m v = 75 * legTilt m v := rfl
  rw [ht'] at h0 h2
  set F := legReach t • sideAim m + sectionMap m (legQuarterTurn t) v -
    ((1 - legQuarterTurn t) * (1 - legLevel t) * levelTilt m v) • sideAim m with hF
  have f0 : (legFootprint m t v).1 = F.re := by
    simp only [hF, ht', legFootprint, sectionMap, strandMap, sideAim, Complex.add_re,
        Complex.sub_re,
      Complex.smul_re, smul_eq_mul]
    linear_combination (1 - legQuarterTurn t) * h0
  have f2 : (legFootprint m t v).2 = F.im := by
    simp only [hF, ht', legFootprint, sectionMap, strandMap, sideAim, Complex.add_im,
        Complex.sub_im,
      Complex.smul_im, smul_eq_mul]
    linear_combination (1 - legQuarterTurn t) * h2
  rw [depthPoint_apply]
  ext i
  fin_cases i <;> simp [legChart, legRiseAt, hu, f0, f2, ht']
  ring

/-- The cut of the shear along the finger. -/
private def depthCut (l : ℝ) : ℝ := max 0 (min 1 ((25 / 2 - |l|) * (2 / 15)))

/-- The cut of the shear across the finger. -/
private def sideCut (F : ℂ) : ℝ := max 0 (min 1 (2 - 20 * ‖F‖))

/-- **The shear.** It is linear along each vertical line, moves nothing outside a box round the
node and makes the legs descend alike. -/
theorem exists_shear : ∃ G : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ q, (G q).2 = q.2) ∧
    (∀ q : ℝ × ℂ, |q.1| ≤ 5 → ‖q.2‖ ≤ 1 / 20 → -1 / 20 ≤ shearHeight q.2 →
      G q = (q.1 - 75 * shearHeight q.2, q.2)) ∧
    ∀ q : ℝ × ℂ, 25 / 2 ≤ |q.1| ∨ 1 / 10 ≤ ‖q.2‖ → G q = q := by
  set h : ℂ → ℝ := fun F => max (-1 / 20) (shearHeight F) * sideCut F with hh
  have hb : ∀ F, |h F| ≤ 1 / 20 := fun F => by
    have h1 : |max (-1 / 20) (shearHeight F)| ≤ 1 / 20 := abs_le.2 ⟨le_max_of_le_left (by norm_num),
      max_le (by norm_num) ((shearHeight_nonpos F).trans (by norm_num))⟩
    have h2 : |sideCut F| ≤ 1 := abs_le.2 ⟨le_trans (by norm_num) (le_max_left _ _),
      max_le zero_le_one (min_le_left _ _)⟩
    rw [hh, abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hlip : ∀ a b, |depthCut a - depthCut b| ≤ 2 / 15 * |a - b| := fun a b => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, ← sub_mul, sub_sub_sub_cancel_left, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 15)]
    refine max_le (by positivity) ?_
    rw [abs_sub_comm a, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num)
  have hd : ∀ a, |depthCut a| ≤ 1 := fun a => abs_le.2
    ⟨le_trans (by norm_num) (le_max_left _ _), max_le zero_le_one (min_le_left _ _)⟩
  set g : ℝ × ℂ → ℝ × ℂ := fun q => (q.1 - 75 * depthCut q.1 * h q.2, q.2) with hg
  have hc : Continuous g := by
    have : Continuous h := by rw [hh]; unfold sideCut; have := continuous_shearHeight; fun_prop
    rw [hg]; unfold depthCut; fun_prop
  have hinj : Function.Injective g := fun ⟨a, F⟩ ⟨b, F'⟩ he => by
    simp only [hg, Prod.mk.injEq] at he
    obtain ⟨he, rfl⟩ := he
    refine Prod.ext ?_ rfl
    have h1 : |a - b| ≤ 75 * (2 / 15 * |a - b|) * (1 / 20) := by
      calc |a - b| = 75 * |depthCut a - depthCut b| * |h F| := by
            rw [show a - b = 75 * (depthCut a - depthCut b) * h F by linarith, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 75)]
        _ ≤ _ := mul_le_mul (by linarith [hlip a b]) (hb F) (abs_nonneg _) (by positivity)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
  obtain ⟨G, hG⟩ := exists_homeomorph_of_bounded_displacement hc hinj (C := 4) fun q => by
    simp only [hg, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      sub_sub_cancel_left, norm_neg, Real.norm_eq_abs]
    refine max_le ?_ (by norm_num)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 75)]
    calc 75 * |depthCut q.1| * |h q.2| ≤ 75 * 1 * (1 / 20) :=
          mul_le_mul (by linarith [hd q.1]) (hb q.2) (abs_nonneg _) (by norm_num)
      _ ≤ 4 := by norm_num
  refine ⟨G, fun q => by rw [hG], fun q h1 h2 h3 => ?_, fun q hq => ?_⟩
  · have e1 : depthCut q.1 = 1 := by
      rw [depthCut, min_eq_left (by linarith), max_eq_right zero_le_one]
    have e2 : sideCut q.2 = 1 := by
      rw [sideCut, min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [hG, hg, hh, e1, e2, max_eq_right h3]
  · rcases hq with hq | hq
    · have e : depthCut q.1 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [hG, hg, e]
    · have e : sideCut q.2 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [hG, hg, hh, e]

end Canon.CraneYetter

end
