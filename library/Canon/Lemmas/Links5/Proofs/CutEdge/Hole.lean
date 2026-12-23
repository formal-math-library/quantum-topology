/-
The map that widens the hole of a new leaf.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackEnd
import Canon.Lemmas.Links5.Proofs.CutEdge.Embedding
import Canon.Lemmas.Links5.Proofs.TwistedStar.RayMap

/-!
# Widening the hole of a leaf

The hole of a leaf in a star chart has the radius `1/2`, and the map back to the box of the leaf
pushes it to an oval.  The new leaves at a cut are narrower: their hole has the radius `19/10`.  The
map `Links5.CutEdge.holeMap` carries the narrow annulus onto the pushed one.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Clasper Clasper.ModelBridge TwistedStar Published5.SpecialLeaf

/-- The square of the distance from the axis of a leaf, as the push measures it. -/
def ovalNorm (ζ : ℂ) : ℝ := ζ.re ^ 2 + (ζ.im / breadth) ^ 2

/-- The distance from the origin of the pushed circle of radius `1/2`, in the direction of `ζ`. -/
def ovalRadius (ζ : ℂ) : ℝ := √(1 / 8 + ‖ζ‖ ^ 2 / (4 * ovalNorm ζ))

/-- The factor of the map that widens the hole. -/
def holeStretch (ζ : ℂ) : ℝ :=
  3 / 10 + cutOff ‖ζ‖ * (ovalRadius ζ / (19 / 10) - 3 / 10) +
    step (19 / 10) (39 / 20) ‖ζ‖ * (1 - ovalRadius ζ / (19 / 10))

/-- The map that widens the hole. -/
def holeMap (q : V) : V := planeChart.symm (rayMap holeStretch (planeChart q))

variable {ζ : ℂ} {t : ℝ}

theorem ovalNorm_bounds (ζ : ℂ) : ovalNorm ζ ≤ ‖ζ‖ ^ 2 ∧ ‖ζ‖ ^ 2 ≤ breadth ^ 2 * ovalNorm ζ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ovalNorm, div_pow, breadth,
    show ζ.im ^ 2 / (249 / 200) ^ 2 = 40000 / 62001 * ζ.im ^ 2 by ring]
  constructor <;> nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im]

theorem ovalNorm_pos (h : ζ ≠ 0) : 0 < ovalNorm ζ := by
  have h1 := (ovalNorm_bounds ζ).2
  have h2 : 0 < ‖ζ‖ ^ 2 := by positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) (sq_nonneg _)

theorem ovalNorm_mul (t : ℝ) (ζ : ℂ) : ovalNorm (t * ζ) = t ^ 2 * ovalNorm ζ := by
  simp [ovalNorm]
  ring

theorem ovalRadius_mul (ht : 0 < t) (ζ : ℂ) : ovalRadius (t * ζ) = ovalRadius ζ := by
  rw [ovalRadius, ovalNorm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow,
    show 4 * (t ^ 2 * ovalNorm ζ) = t ^ 2 * (4 * ovalNorm ζ) by ring,
    mul_div_mul_left _ _ (pow_pos ht 2).ne', ovalRadius]

theorem ovalRadius_sq (ζ : ℂ) : ovalRadius ζ ^ 2 = 1 / 8 + ‖ζ‖ ^ 2 / (4 * ovalNorm ζ) := by
  refine Real.sq_sqrt (add_nonneg (by norm_num) (div_nonneg (sq_nonneg _) ?_))
  have : 0 ≤ ovalNorm ζ := add_nonneg (sq_nonneg _) (sq_nonneg _)
  positivity

theorem ovalRadius_nonneg (ζ : ℂ) : 0 ≤ ovalRadius ζ := Real.sqrt_nonneg _

theorem ovalRadius_bounds (h : ζ ≠ 0) : 57 / 100 < ovalRadius ζ ∧ ovalRadius ζ < 18 / 25 := by
  have h0 := ovalNorm_pos h
  obtain ⟨h1, h2⟩ := ovalNorm_bounds ζ
  have h3 : 1 / 4 ≤ ‖ζ‖ ^ 2 / (4 * ovalNorm ζ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h4 : ‖ζ‖ ^ 2 / (4 * ovalNorm ζ) ≤ breadth ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h5 := ovalRadius_sq ζ
  have h6 : 0 ≤ ovalRadius ζ := Real.sqrt_nonneg _
  rw [breadth] at h4
  constructor <;> nlinarith

theorem contDiff_holeStretch : ContDiff ℝ ∞ holeStretch := by
  refine contDiff_iff_contDiffAt.2 fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | hζ
  · refine (contDiffAt_const (c := (3 / 10 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : ℂ)‖ < 1 / 2 by simp)] with z (hz : ‖z‖ < 1 / 2)
    simp [holeStretch, cutOff_of_le hz.le,
      step_eq_zero (by norm_num : (19 / 10 : ℝ) < 39 / 20) (by linarith : ‖z‖ ≤ 19 / 10)]
  · have hn := contDiffAt_norm ℝ (n := ∞) hζ
    have h0 := ovalNorm_pos hζ
    have ho : ContDiff ℝ ∞ ovalNorm :=
      (Complex.reCLM.contDiff.pow 2).add ((Complex.imCLM.contDiff.div_const _).pow 2)
    have h1 : 0 < 4 * ovalNorm ζ := by positivity
    have hr : ContDiffAt ℝ ∞ ovalRadius ζ :=
      (contDiffAt_const.add ((hn.pow 2).div (contDiffAt_const.mul ho.contDiffAt) h1.ne')).sqrt
        (add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (sq_nonneg _) h1.le)).ne'
    exact (contDiffAt_const.add ((Real.smoothTransition.contDiff.contDiffAt.comp ζ
      ((contDiffAt_const.mul hn).sub contDiffAt_const)).mul
        ((hr.div_const _).sub contDiffAt_const))).add
      ((contDiff_step.contDiffAt.comp ζ hn).mul (contDiffAt_const.sub (hr.div_const _)))

theorem holeStretch_bounds (ζ : ℂ) : 3 / 10 ≤ holeStretch ζ ∧ holeStretch ζ ≤ 1 := by
  obtain ⟨a, a'⟩ := cutOff_mem ‖ζ‖
  have b : 0 ≤ step (19 / 10) (39 / 20) ‖ζ‖ := step_nonneg
  have b' : step (19 / 10) (39 / 20) ‖ζ‖ ≤ 1 := step_le_one
  rcases eq_or_ne ζ 0 with rfl | hζ
  · norm_num [holeStretch, cutOff_of_le, step_eq_zero]
  · obtain ⟨c, c'⟩ := ovalRadius_bounds hζ
    rw [holeStretch]
    constructor <;> nlinarith

theorem monotoneOn_holeStretch (hζ : ζ ≠ 0) :
    MonotoneOn (fun s : ℝ => holeStretch (s * ζ)) (Ioi 0) := by
  intro s (hs : 0 < s) s' (hs' : 0 < s') hss
  obtain ⟨c, c'⟩ := ovalRadius_bounds hζ
  have hle : ‖(s : ℂ) * ζ‖ ≤ ‖(s' : ℂ) * ζ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hs'.le]
    exact mul_le_mul_of_nonneg_right hss (norm_nonneg ζ)
  have h1 := monotone_cutOff hle
  have h2 := monotone_step (by norm_num : (19 / 10 : ℝ) < 39 / 20) hle
  simp only [holeStretch, ovalRadius_mul hs, ovalRadius_mul hs']
  nlinarith

theorem isPosEmbedding_holeMap : IsPosEmbedding univ holeMap := by
  have hs : ContDiff ℝ ∞ holeMap :=
    planeChart.symm.contDiff.comp ((contDiff_rayMap contDiff_holeStretch).comp planeChart.contDiff)
  have h0 : ∀ ζ, 0 < holeStretch ζ := fun ζ => by linarith [(holeStretch_bounds ζ).1]
  refine ⟨fun p _ => hs.contDiffAt, fun p _ => posDerivAt_of_injective hs (fun p => ?_)
    (p₀ := 0) ?_ p, injOn_univ.2 (planeChart.symm.injective.comp ((injective_rayMap h0
      fun ζ hζ => monotoneOn_holeStretch hζ).comp planeChart.injective))⟩
  · have h1 : HasFDerivAt (rayMap holeStretch) (fderiv ℝ (rayMap holeStretch) (planeChart p))
        (planeChart p) :=
      ((contDiff_rayMap contDiff_holeStretch).differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt holeMap _ p :=
      planeChart.symm.hasFDerivAt.comp p (h1.comp p planeChart.hasFDerivAt)
    rw [h2.fderiv]
    exact planeChart.symm.injective.comp ((injective_fderiv_rayMap contDiff_holeStretch h0
      (fun ζ hζ => monotoneOn_holeStretch hζ) _).comp planeChart.injective)
  · have he : holeMap =ᶠ[𝓝 0] fun q : V => !₂[3 / 10 * q 0, 3 / 10 * q 1, q 2] := by
      have hc : Continuous fun q : V => ‖(planeChart q).2‖ :=
        (continuous_snd.comp planeChart.continuous).norm
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show ‖(planeChart (0 : V)).2‖ < 1 / 2 by rw [map_zero]; simp)] with q
          (hq : ‖(planeChart q).2‖ < 1 / 2)
      have h3 : holeStretch (planeChart q).2 = 3 / 10 := by
        rw [holeStretch, cutOff_of_le hq.le, step_eq_zero (by norm_num) (by linarith)]
        ring
      rw [holeMap, rayMap, h3, ContinuousLinearEquiv.symm_apply_eq]
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp
    refine PosDerivAt.congr ?_ he
    let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
      { toFun := fun q => !₂[3 / 10 * q 0, 3 / 10 * q 1, q 2]
        map_add' := fun q r => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c q => by ext i; fin_cases i <;> simp <;> ring }
    refine ⟨L, L.hasFDerivAt, ?_⟩
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]

/-! ### Along the half lines -/

/-- Far from the axis nothing is moved. -/
theorem holeStretch_eq_one (h : 39 / 20 ≤ ‖ζ‖) : holeStretch ζ = 1 := by
  rw [holeStretch, cutOff_of_ge (by linarith), step_eq_one (by norm_num) h]
  ring

theorem holeMap_eq_self {q : V} (h : 39 / 20 ≤ ‖(planeChart q).2‖) : holeMap q = q := by
  rw [holeMap, rayMap, holeStretch_eq_one h, Complex.ofReal_one, one_mul]
  exact planeChart.symm_apply_apply q

/-- The distance from the axis does not grow. -/
theorem norm_holeMap_le (q : V) : ‖(planeChart (holeMap q)).2‖ ≤ ‖(planeChart q).2‖ := by
  obtain ⟨h, h'⟩ := holeStretch_bounds (planeChart q).2
  rw [holeMap, ContinuousLinearEquiv.apply_symm_apply, rayMap, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (planeChart q).2]

/-- A function with values `t` far out takes every value from its first one on. -/
theorem exists_ray_eq {φ : ℝ → ℝ} {a r : ℝ} (ha : a ≤ 39 / 20) (hφ : ContinuousOn φ (Ici a))
    (h : ∀ t, 39 / 20 ≤ t → φ t = t) (hr : φ a ≤ r) : ∃ t, a ≤ t ∧ φ t = r := by
  rcases le_total (39 / 20) r with h1 | h1
  · exact ⟨r, ha.trans h1, h r h1⟩
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc ha (hφ.mono Icc_subset_Ici_self)
      ⟨hr, by rwa [h _ le_rfl]⟩
    exact ⟨t, ht.1, e⟩

theorem surjective_holeMap : Surjective holeMap := by
  intro q
  set w := (planeChart q).2 with hw
  obtain ⟨e, he, hwe⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ w = ‖w‖ * e := by
    rcases eq_or_ne w 0 with h | h
    · exact ⟨1, norm_one, by simp [h]⟩
    · exact ⟨w / ‖w‖, by simp [h], (mul_div_cancel₀ w (by simpa using h)).symm⟩
  have hn : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * e‖ = t := fun t ht => by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  obtain ⟨t, ht, h⟩ := exists_ray_eq (φ := fun t => holeStretch (t * e) * t) (a := 0) (r := ‖w‖)
    (by norm_num) ((contDiff_holeStretch.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const)).mul continuous_id).continuousOn
    (fun t ht => by
      show holeStretch (t * e) * t = t
      rw [holeStretch_eq_one (by rw [hn t (by linarith)]; exact ht), one_mul])
    (by simp)
  refine ⟨planeChart.symm ((planeChart q).1, (t : ℂ) * e), ?_⟩
  rw [holeMap, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_eq, rayMap]
  refine Prod.ext rfl ?_
  rw [← hw, hwe, ← h]
  push_cast
  ring

/-- The middle of the plane goes into the hole of the box of a leaf. -/
theorem holeDist_holeMap_lt {q : V} (h : ‖(planeChart q).2‖ ≤ 11 / 10) :
    holeDist (holeMap q) < 1 / 4 := by
  set ζ := (planeChart q).2 with hζ
  have h1 : holeDist (holeMap q) = ovalNorm (holeStretch ζ * ζ) := rfl
  have h2 : holeStretch ζ ≤ 2 / 5 := by
    rw [holeStretch, step_eq_zero (by norm_num) (by linarith), zero_mul, add_zero]
    rcases eq_or_ne ζ 0 with h0 | h0
    · norm_num [h0, cutOff_of_le]
    · obtain ⟨a, a'⟩ := cutOff_mem ‖ζ‖
      obtain ⟨b, b'⟩ := ovalRadius_bounds h0
      nlinarith
  have h3 := (holeStretch_bounds ζ).1
  have h4 := (ovalNorm_bounds ζ).1
  have h5 : ‖ζ‖ ^ 2 ≤ (11 / 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [h1, ovalNorm_mul]
  have h6 : holeStretch ζ ^ 2 ≤ (2 / 5) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h7 : 0 ≤ ovalNorm ζ := add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith

/-- The flat annulus over the standard disc with a hole of radius `r`. -/
def flatLeaf (r : ℝ) : Set V := {q | planeChart q ∈ stdDisc ∧ r ≤ ‖(planeChart q).2‖}

theorem mem_stdDisc_of_norm_le (h : ‖ζ‖ ≤ 2) : ((0 : ℝ), ζ) ∈ stdDisc := by
  refine ⟨rfl, by show ‖ζ‖ ≤ 29 / 10; linarith, fun k => (Complex.re_le_norm _).trans ?_⟩
  have hk : ‖slotDir k‖ = 1 := by rw [slotDir, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, RCLike.norm_conj, hk, one_mul]
  exact h

/-- Two maps which stretch the half lines by `g` and `h`, both the identity far out, have the same
image of a disc with holes, if they carry the boundaries of the holes to one curve. -/
theorem exists_stretch_eq {g h : ℂ → ℝ} {a b : ℝ} (hb0 : 0 < b) (hb : b ≤ 39 / 20)
    (hg : ∀ e : ℂ, ‖e‖ = 1 → ∀ t : ℝ, a ≤ t → ovalRadius e ≤ g (t * e) * t)
    (hh : ∀ ζ : ℂ, 39 / 20 ≤ ‖ζ‖ → h ζ = 1)
    (hh' : ∀ e : ℂ, ‖e‖ = 1 → h (b * e) * b = ovalRadius e)
    (hc : ∀ ζ : ℂ, ζ ≠ 0 → ContinuousAt h ζ) (hζ : ((0 : ℝ), ζ) ∈ stdDisc) (h0 : ζ ≠ 0)
    (ha : a ≤ ‖ζ‖) (hg1 : 39 / 20 ≤ ‖ζ‖ → g ζ = 1) (hg2 : ‖ζ‖ ≤ 39 / 20 → g ζ * ‖ζ‖ ≤ 39 / 20) :
    ∃ ξ : ℂ, ((0 : ℝ), ξ) ∈ stdDisc ∧ b ≤ ‖ξ‖ ∧ (h ξ : ℂ) * ξ = g ζ * ζ := by
  rcases le_total (39 / 20) ‖ζ‖ with h1 | h1
  · exact ⟨ζ, hζ, hb.trans h1, by rw [hh ζ h1, hg1 h1]⟩
  have hn0 : (‖ζ‖ : ℂ) ≠ 0 := by simpa using h0
  set e : ℂ := ζ / ‖ζ‖ with he
  have he1 : ‖e‖ = 1 := by simp [he, h0]
  have hζe : ζ = ‖ζ‖ * e := (mul_div_cancel₀ ζ hn0).symm
  have hn : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * e‖ = t := fun t ht => by
    rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have hφ : ContinuousOn (fun t : ℝ => h (t * e) * t) (Icc b (39 / 20)) := fun t ht => by
    have h2 : (t : ℂ) * e ≠ 0 := norm_ne_zero_iff.1 (by
      rw [hn t (hb0.le.trans ht.1)]; exact (hb0.trans_le ht.1).ne')
    exact ((ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * e) (hc _ h2)
      (Complex.continuous_ofReal.mul continuous_const).continuousAt).mul
        continuousAt_id).continuousWithinAt
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hb hφ
    (show g ζ * ‖ζ‖ ∈ Icc _ _ from ⟨by
      rw [hh' e he1]
      exact (hg e he1 ‖ζ‖ ha).trans_eq (by rw [← hζe]), by
      rw [hh _ (by rw [hn _ (by norm_num)]), one_mul]
      exact hg2 h1⟩)
  have ht0 := hb0.le.trans ht.1
  refine ⟨t * e, mem_stdDisc_of_norm_le (by rw [hn t ht0]; linarith [ht.2]),
    by rw [hn t ht0]; exact ht.1, ?_⟩
  have h3 : (h (t * e) : ℂ) * t = g ζ * ‖ζ‖ := by exact_mod_cast ht'
  rw [← mul_assoc, h3, mul_assoc, ← hζe]

theorem planeChart_holePush (q : V) : planeChart (holePush q) =
    ((planeChart q).1, (holeFactor (ovalNorm (planeChart q).2) : ℂ) * (planeChart q).2) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [holePush, holeDist, ovalNorm]

theorem monotone_holeLift : Monotone holeLift :=
  (strictMono_of_exists_hasDerivAt exists_hasDerivAt_holeLift).monotone

theorem holeLift_eq_self {s : ℝ} (h : 16 / 25 ≤ s) : holeLift s = s := mix_eq_right (by norm_num) h

theorem holeFactor_eq_one {s : ℝ} (h : 16 / 25 ≤ s) : holeFactor s = 1 := by
  rw [holeFactor, holeLift_eq_self h, div_self (by linarith), Real.sqrt_one]

theorem holeFactor_nonneg (s : ℝ) : 0 ≤ holeFactor s := Real.sqrt_nonneg _

theorem holeFactor_mul_sq (h : ζ ≠ 0) :
    (holeFactor (ovalNorm ζ) * ‖ζ‖) ^ 2 * ovalNorm ζ = holeLift (ovalNorm ζ) * ‖ζ‖ ^ 2 := by
  rw [← holeFactor_sq (ovalNorm_pos h)]
  ring

/-- The narrow annulus goes onto the annulus pushed to the box of a leaf. -/
theorem image_holeMap : holeMap '' flatLeaf (19 / 10) = holePush '' flatLeaf (1 / 2) := by
  have hD : ∀ e : ℂ, ‖e‖ = 1 → 0 < ovalNorm e ∧ ovalNorm e ≤ 1 ∧
      ovalRadius e ^ 2 * ovalNorm e = 1 / 4 + ovalNorm e / 8 := fun e he => by
    have h0 : 0 < ovalNorm e := ovalNorm_pos (norm_ne_zero_iff.1 (by rw [he]; norm_num))
    refine ⟨h0, by simpa [he] using (ovalNorm_bounds e).1, ?_⟩
    rw [ovalRadius_sq, he]
    field_simp
    ring
  have hL : ∀ e : ℂ, ‖e‖ = 1 → holeLift (ovalNorm e / 4) = ovalRadius e ^ 2 * ovalNorm e :=
    fun e he => by
      obtain ⟨-, h1, h2⟩ := hD e he
      rw [h2, holeLift, mix_eq_left (by norm_num) (by linarith)]
      ring
  have hF : ∀ (e : ℂ), ‖e‖ = 1 → ∀ t : ℝ, 0 < t →
      (holeFactor (ovalNorm (t * e)) * t) ^ 2 * ovalNorm e = holeLift (t ^ 2 * ovalNorm e) := by
    intro e he t ht
    have h0 := (hD e he).1
    rw [ovalNorm_mul, ← holeFactor_sq (s := t ^ 2 * ovalNorm e) (by positivity)]
    ring
  have hpos : ∀ (e : ℂ) (t : ℝ), 0 < t → 0 ≤ holeFactor (ovalNorm (t * e)) * t := fun e t ht =>
    mul_nonneg (holeFactor_nonneg _) ht.le
  have hone : ∀ ζ : ℂ, 39 / 20 ≤ ‖ζ‖ → holeFactor (ovalNorm ζ) = 1 := fun ζ h => by
    refine holeFactor_eq_one ?_
    have h1 := (ovalNorm_bounds ζ).2
    have h2 : (39 / 20 : ℝ) ^ 2 ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    rw [breadth] at h1
    nlinarith
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
    have hp0 : planeChart p = (0, (planeChart p).2) := Prod.ext hp.1 rfl
    obtain ⟨ξ, h1, h2, h3⟩ := exists_stretch_eq (g := holeStretch)
      (h := fun ζ => holeFactor (ovalNorm ζ)) (a := 19 / 10) (b := 1 / 2) (by norm_num)
      (by norm_num) (fun e he t ht => by
        have h0 : 0 < t := by linarith
        have hn : ‖(t : ℂ) * e‖ = t := by
          rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
        obtain ⟨b1, b2⟩ := ovalRadius_bounds (ζ := e) (norm_ne_zero_iff.1 (by rw [he]; norm_num))
        have hs : 0 ≤ step (19 / 10) (39 / 20) t := step_nonneg
        rw [holeStretch, hn, cutOff_of_ge (by linarith), ovalRadius_mul h0]
        nlinarith [mul_nonneg hs (by linarith : 0 ≤ 1 - ovalRadius e / (19 / 10))])
      hone (fun e he => by
        refine (sq_eq_sq₀ (hpos e _ (by norm_num)) (ovalRadius_nonneg e)).1 ?_
        have h0 := (hD e he).1
        refine mul_right_cancel₀ h0.ne' ?_
        rw [← hL e he, hF e he _ (by norm_num)]
        ring_nf)
      (fun ζ hζ => (contDiffAt_holeFactor (ovalNorm_pos hζ)).continuousAt.comp
        (((Complex.continuous_re.pow 2).add ((Complex.continuous_im.div_const _).pow 2) :
          Continuous ovalNorm).continuousAt))
      (ζ := (planeChart p).2) (by rw [← hp0]; exact hp)
      (norm_ne_zero_iff.1 (by linarith)) hr holeStretch_eq_one
      fun h => by nlinarith [(holeStretch_bounds (planeChart p).2).2, norm_nonneg (planeChart p).2]
    refine ⟨planeChart.symm (0, ξ), ⟨by simpa using h1, by simpa using h2⟩, ?_⟩
    refine planeChart.injective ?_
    rw [planeChart_holePush, holeMap, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hp0]
    exact Prod.ext rfl h3
  · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
    have hp0 : planeChart p = (0, (planeChart p).2) := Prod.ext hp.1 rfl
    have hne : (planeChart p).2 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    obtain ⟨ξ, h1, h2, h3⟩ := exists_stretch_eq (h := holeStretch)
      (g := fun ζ => holeFactor (ovalNorm ζ)) (a := 1 / 2) (b := 19 / 10) (by norm_num)
      (by norm_num) (fun e he t ht => by
        have h0 : 0 < t := by linarith
        refine (pow_le_pow_iff_left₀ (ovalRadius_nonneg e) (hpos e t h0) two_ne_zero).1 ?_
        refine le_of_mul_le_mul_right ?_ (hD e he).1
        rw [← hL e he, hF e he _ h0]
        refine monotone_holeLift ?_
        have h1 : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
        nlinarith [(hD e he).1])
      (fun ζ h => holeStretch_eq_one h) (fun e he => by
        have hn : ‖((19 / 10 : ℝ) : ℂ) * e‖ = 19 / 10 := by
          rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        rw [holeStretch, hn, cutOff_of_ge (by norm_num), step_eq_zero (by norm_num) le_rfl,
          ovalRadius_mul (by norm_num)]
        ring)
      (fun ζ _ => contDiff_holeStretch.continuous.continuousAt)
      (ζ := (planeChart p).2) (by rw [← hp0]; exact hp) hne hr (hone _) fun h => by
        refine (pow_le_pow_iff_left₀ (mul_nonneg (holeFactor_nonneg _) (norm_nonneg _))
          (by norm_num) two_ne_zero).1 (le_of_mul_le_mul_right ?_ (ovalNorm_pos hne))
        obtain ⟨b1, b2⟩ := ovalNorm_bounds (planeChart p).2
        have h0 := ovalNorm_pos hne
        have hn0 : 0 < ‖(planeChart p).2‖ ^ 2 := by positivity
        set s := (39 / 20 : ℝ) ^ 2 * ovalNorm (planeChart p).2 / ‖(planeChart p).2‖ ^ 2 with hs
        have e1 : s * ‖(planeChart p).2‖ ^ 2 = (39 / 20 : ℝ) ^ 2 * ovalNorm (planeChart p).2 :=
          div_mul_cancel₀ _ hn0.ne'
        have h4 : 16 / 25 ≤ s := by
          rw [hs, le_div_iff₀ hn0]
          rw [breadth] at b2
          nlinarith
        have h5 : ovalNorm (planeChart p).2 ≤ s := by
          rw [hs, le_div_iff₀ hn0]
          have : ‖(planeChart p).2‖ ^ 2 ≤ (39 / 20) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
          nlinarith
        rw [holeFactor_mul_sq hne, ← e1]
        exact mul_le_mul_of_nonneg_right ((monotone_holeLift h5).trans_eq (holeLift_eq_self h4))
          hn0.le
    refine ⟨planeChart.symm (0, ξ), ⟨by simpa using h1, by simpa using h2⟩, ?_⟩
    refine planeChart.injective ?_
    rw [planeChart_holePush, holeMap, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hp0]
    exact Prod.ext rfl h3

end Links5.CutEdge
