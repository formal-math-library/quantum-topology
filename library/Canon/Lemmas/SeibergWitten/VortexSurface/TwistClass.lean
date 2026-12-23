/-
The class of a field that is twisted along a closed orbit.
-/
import Canon.Lemmas.EulerStructure.SegmentHomologous
import Canon.Lemmas.EulerStructure.TranslateTwist
import Canon.Lemmas.FurtherTheory.ChargeChern.TwistExists
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexSurface.CoreClass
import Canon.Lemmas.SeibergWitten.VortexSurface.KnotTube
import Canon.Lemmas.SeibergWitten.VortexSurface.TwistModel

/-!
# The class of a twisted field

A field that is opposite to the flow in a linear tube is changed there to the twisted field. This
adds the class of the closed orbit to the class of the field.

## Main results

* `SeibergWitten.VortexSurface.mk_eq_of_direction_eq`: fields with the same direction.
* `SeibergWitten.VortexSurface.isTranslate_of_twistDirection`: the class of a twisted field.
-/

open Complex FurtherTheory Manifold Set SmoothEulerStructure
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

/-- Two vectors are not opposite if their first coordinates have the same sign and they point in the
same direction where these vanish. -/
private theorem combination_ne_zero {x x' : Fin 3 → ℝ} {z : ℂ} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h0 : 0 ≤ x 0 * x' 0) (h : x 0 = 0 → ∃ κ : ℝ, 0 ≤ κ ∧ x = κ • ![0, z.re, z.im])
    (h' : x' 0 = 0 → ∃ κ : ℝ, 0 ≤ κ ∧ x' = κ • ![0, z.re, z.im]) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • x + s • x' ≠ 0 := by
  intro h1
  have h2 : (1 - s) * x 0 + s * x' 0 = 0 := congrFun h1 0
  obtain ⟨hs0, hs1⟩ := hs
  rcases hs0.eq_or_lt with rfl | hs0
  · exact hx (by simpa using h1)
  rcases hs1.eq_or_lt with rfl | hs1
  · exact hx' (by simpa using h1)
  have hs1' := sub_pos.2 hs1
  have h3 : x 0 = 0 := by
    have h4 := mul_nonneg hs0.le h0
    have h5 : (1 - s) * (x 0 * x 0) ≤ 0 := by linear_combination x 0 * h2 + h4
    exact mul_self_eq_zero.1 ((nonpos_of_mul_nonpos_right h5 hs1').antisymm (mul_self_nonneg _))
  have h4 : x' 0 = 0 := by simpa [h3, hs0.ne'] using h2
  obtain ⟨κ, hκ, rfl⟩ := h h3
  obtain ⟨κ', hκ', rfl⟩ := h' h4
  rw [smul_smul, smul_smul, ← add_smul] at h1
  rcases smul_eq_zero.1 h1 with h5 | h5
  · refine hx ?_
    have h6 : κ = 0 := by nlinarith [mul_nonneg hs0.le hκ', mul_nonneg hs1'.le hκ]
    rw [h6, zero_smul]
  · exact hx (by rw [h5, smul_zero])

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u v : (y : Y) → TangentSpace (𝓡 3) y}

/-- The coordinates of a field in the frame. -/
private def coords (u : (y : Y) → TangentSpace (𝓡 3) y) (y : Y) : Fin 3 → ℝ :=
  fun k => he.coeff k y (u y)

private theorem coords_ne_zero {y : Y} (hu : u y ≠ 0) : coords he u y ≠ 0 := fun h =>
  sum_sq_coeff_ne_zero he hu (Finset.sum_eq_zero fun k _ => by
    rw [show he.coeff k y (u y) = 0 from congrFun h k, sq, zero_mul])

/-- The coordinates are a multiple of the direction. -/
private theorem exists_coords_eq {y : Y} (hu : u y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ coords he u y = r • direction he u y := by
  have h : 0 < √(∑ j, he.coeff j y (u y) ^ 2) := Real.sqrt_pos.2
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).lt_of_ne' (sum_sq_coeff_ne_zero he hu))
  exact ⟨_, h, (smul_inv_smul₀ h.ne' _).symm⟩

/-- Fields are homologous if their first coordinates have the same signs and they point in the same
directions where these vanish. -/
private theorem mk_eq_of_coords [T2Space Y] (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v)
    (h : ∀ y, ∃ z : ℂ, 0 ≤ coords he u y 0 * coords he v y 0 ∧
      (coords he u y 0 = 0 → ∃ κ : ℝ, 0 ≤ κ ∧ coords he u y = κ • ![0, z.re, z.im]) ∧
      (coords he v y 0 = 0 → ∃ κ : ℝ, 0 ≤ κ ∧ coords he v y = κ • ![0, z.re, z.im])) :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk v hv := by
  refine Quotient.sound (ChargeChern.homologous_of_segment_ne_zero hu hv fun s hs y h0 => ?_)
  obtain ⟨z, h1, h2, h3⟩ := h y
  refine combination_ne_zero (coords_ne_zero he (hu.2.1 y)) (coords_ne_zero he (hv.2.1 y))
    h1 h2 h3 hs (funext fun k => ?_)
  have h5 := congrArg (he.coeff k y) h0
  rwa [map_add, map_smul, map_smul, map_zero] at h5

/-- Multiples of one vector are not opposite. -/
private theorem exists_of_smul {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (x : Fin 3 → ℝ) :
    ∃ z : ℂ, 0 ≤ (c • x) 0 * (c' • x) 0 ∧
      ((c • x) 0 = 0 → ∃ κ : ℝ, 0 ≤ κ ∧ c • x = κ • ![0, z.re, z.im]) ∧
      ((c' • x) 0 = 0 → ∃ κ : ℝ, 0 ≤ κ ∧ c' • x = κ • ![0, z.re, z.im]) := by
  have h (h0 : x 0 = 0) : x = ![0, x 1, x 2] := by
    ext k
    fin_cases k
    exacts [h0, rfl, rfl]
  refine ⟨⟨x 1, x 2⟩, ?_, fun h0 => ⟨c, hc.le, congrArg (c • ·) (h ?_)⟩,
    fun h0 => ⟨c', hc'.le, congrArg (c' • ·) (h ?_)⟩⟩
  · have := mul_nonneg (mul_pos hc hc').le (mul_self_nonneg (x 0))
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · simpa [hc.ne'] using h0
  · simpa [hc'.ne'] using h0

/-- Fields with the same direction represent the same class. -/
theorem mk_eq_of_direction_eq [T2Space Y] (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) (h : ∀ y, direction he u y = direction he v y) :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk v hv := by
  refine mk_eq_of_coords he hu hv fun y => ?_
  obtain ⟨r, hr, h1⟩ := exists_coords_eq he (hu.2.1 y)
  obtain ⟨s, hs, h2⟩ := exists_coords_eq he (hv.2.1 y)
  rw [h1, h2, ← h]
  exact exists_of_smul hr hs _

/-- The coordinates in the frame of vectors in a linear tube. -/
private theorem coeff_mfderiv_apply {T : LinearTube e} {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius)
    (q : ℝ × ℂ) (k : Fin 3) :
    he.coeff k (T p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p q) =
      (q.1 • ![1, -(T.field 0 p).2.re, -(T.field 0 p).2.im] + ![0, q.2.re, q.2.im]) k := by
  have h : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p q = q.1 • e 0 (T p) +
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p ((0, q.2 - q.1 • (T.field 0 p).2) : ℝ × ℂ) := by
    rw [← LinearTube.mfderiv_field hp 0]
    set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
    change L q = q.1 • L _ + L _
    rw [← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [LinearTube.field]
  rw [h, map_add, map_smul, he.coeff_self (mem_univ _), LinearTube.coeff_mfderiv hp]
  fin_cases k <;> simp <;> ring

variable {T : LinearTube e} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ T.radius)
include hδ hδ'

/-- A field that is opposite to the flow in a linear tube is homotopic to one that runs against the
lines of the tube near the orbit. -/
private theorem exists_straight [T2Space Y] {c : ℝ} (hc : 0 < c)
    (hu : IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (huT : ∀ p : ℝ × ℂ, ‖p.2‖ < δ → direction he u (T p) = ![-1, 0, 0]) :
    ∃ (w : (y : Y) → TangentSpace (𝓡 3) y) (hw : IsRelativeVectorField (𝓡 3) w),
      SmoothEulerStructure.mk w hw = SmoothEulerStructure.mk u hu ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < δ → coords he w (T p) 0 = -c) ∧
      (∀ p : ℝ × ℂ, 2 * ‖p.2‖ ^ 2 ≤ δ ^ 2 →
        coords he w (T p) = c • ![-1, (T.field 0 p).2.re, (T.field 0 p).2.im]) ∧
      ∀ y ∉ T.image δ, coords he w y = c • direction he u y := by
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (3 - 4 * (‖z‖ / δ) ^ 2) with hχ
  have hχs : ContDiff ℝ ∞ χ := by
    simp only [hχ, div_pow]
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      ((contDiff_norm_sq ℝ).div_const _)))
  have h2 := (LinearTube.contDiff_field (T := T) 0).snd
  set F : ℝ × ℂ → Fin 3 → ℝ := fun p =>
    χ p.2 • ![0, (T.field 0 p).2.re, (T.field 0 p).2.im] with hFdef
  have hF : ContDiff ℝ ∞ F := (hχs.comp contDiff_snd).smul (contDiff_pi.2 fun k => by
    fin_cases k
    exacts [contDiff_const, reCLM.contDiff.comp h2, imCLM.contDiff.comp h2])
  have hFl (t : ℝ) (z : ℂ) : F (t + T.period, z) = F (t, z) := by
    simp [hFdef, LinearTube.field, T.rotation_add, T.shear_add]
  have hF0 (p : ℝ × ℂ) (hp : 7 / 8 * δ ≤ ‖p.2‖) : F p = 0 := by
    have h1 : 7 / 8 ≤ ‖p.2‖ / δ := (le_div_iff₀ hδ).2 hp
    simp only [hFdef, hχ]
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_smul]
  have hδ1 : 7 / 8 * δ < δ := by linarith
  set n : Y → Fin 3 → ℝ := fun y => c • (direction he u y + T.extend F y) with hndef
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n :=
    (c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      ((contMDiff_direction he u hus hu.2.1).add
      (T.contMDiff_extend he hF hFl (hδ1.trans_le hδ') hF0))
  set w : (y : Y) → TangentSpace (𝓡 3) y := fun y => ∑ k, n y k • e k y
  have hwn (y : Y) : coords he w y = n y := funext fun k => he.coeff_sum_smul (mem_univ y) (n y) k
  have hT (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) : n (T p) = c • (![-1, 0, 0] + F p) := by
    simp only [hndef, huT p hp, T.extend_apply hFl (hp.trans_le hδ')]
  have hT' (y : Y) (hy : y ∉ T.image δ) : n y = c • direction he u y := by
    have h1 : T.extend F y = 0 := by
      by_cases h2 : y ∈ T.image T.radius
      · obtain ⟨p, hp, rfl⟩ := h2
        rw [T.extend_apply hFl hp]
        exact hF0 p (hδ1.le.trans (not_lt.1 fun h => hy ⟨p, h, rfl⟩))
      · exact T.extend_eq_zero h2
    simp only [hndef, h1, add_zero]
  have hw0 (y : Y) : w y ≠ 0 := fun h0 => by
    have h1 : n y = 0 := (hwn y).symm.trans (funext fun k => by
      rw [coords, h0, map_zero]
      rfl)
    by_cases hy : y ∈ T.image δ
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hT p hp] at h1
      simpa [hFdef, hc.ne'] using congrFun h1 0
    · rw [hT' y hy] at h1
      have h2 := dotProduct_direction_self he u (hu.2.1 y)
      rw [(smul_eq_zero.1 h1).resolve_left hc.ne'] at h2
      simp at h2
  refine ⟨w, isRelativeVectorField_of_contMDiff (ContMDiff.sum_section fun k _ =>
      (contMDiff_pi_space.1 hn k).smul_section (contMDiff_totalSpace_of_isLocalFrameOn he k)) hw0,
    mk_eq_of_coords he _ hu fun y => ?_, fun p hp => ?_, fun p hp => ?_, fun y hy => ?_⟩
  · obtain ⟨r, hr, h1⟩ := exists_coords_eq he (hu.2.1 y)
    by_cases hy : y ∈ T.image δ
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [h1, hwn, hT p hp, huT p hp]
      refine ⟨0, ?_, ?_, ?_⟩
      all_goals simp [hFdef, hc.ne', hr.ne']
      positivity
    · rw [h1, hwn, hT' y hy]
      exact exists_of_smul hc hr _
  · rw [hwn, hT p hp]
    simp [hFdef]
  · have h1 : (‖p.2‖ / δ) ^ 2 ≤ 1 / 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos hδ 2)]
      linarith
    have h2 : χ p.2 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hwn, hT p (by nlinarith [norm_nonneg p.2]), hFdef]
    ext k
    fin_cases k <;> simp [h2]
  · rw [hwn, hT' y hy]

/-- **The class of a twisted field** differs from that of the field by the class of the orbit. -/
theorem isTranslate_of_twistDirection [T2Space Y] {h} (hh : HasCoreClass T h)
    (hu : IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hv : IsRelativeVectorField (𝓡 3) v)
    (huT : ∀ p : ℝ × ℂ, ‖p.2‖ < δ → direction he u (T p) = ![-1, 0, 0])
    (hvT : ∀ p : ℝ × ℂ, ‖p.2‖ < δ → direction he v (T p) = twistDirection δ p.2)
    (huv : ∀ y ∉ T.image δ, direction he v y = direction he u y) :
    IsTranslate h (SmoothEulerStructure.mk u hu) (SmoothEulerStructure.mk v hv) := by
  set c := T.period / (2 * Real.pi) with hcdef
  have hc : 0 < c := div_pos T.period_pos Real.two_pi_pos
  obtain ⟨w, hw, hwu, hw0, hwT, hwu'⟩ := exists_straight he hδ hδ' hc hu hus huT
  obtain ⟨K, V, hV⟩ := T.exists_knotTube he hδ hδ'
  have hp0 (p : ℝ × ℂ) := T.norm_knotPoint_lt hδ p
  have hp1 (p : ℝ × ℂ) : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
  have hp2 (p : ℝ × ℂ) := T.sq_norm_knotPoint (δ := δ) p
  -- the coordinates of vectors in the tube of the knot
  have hVT (p q : ℝ × ℂ) {u : (y : Y) → TangentSpace (𝓡 3) y}
      (hu : u (V 0 p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) p q) : coords he u (T (T.knotPoint δ p)) =
        (c * q.1) • ![1, -(T.field 0 (T.knotPoint δ p)).2.re, -(T.field 0 (T.knotPoint δ p)).2.im] +
          ![0, (δ • fderiv ℝ (Knot.radialShrink 1) p.2 q.2).re,
            (δ • fderiv ℝ (Knot.radialShrink 1) p.2 q.2).im] := by
    have h1 : (u (T (T.knotPoint δ p)) : EuclideanSpace ℝ (Fin 3)) = _ :=
      (congrArg (fun y => (u y : EuclideanSpace ℝ (Fin 3))) (hV p).1).symm.trans
        (hu.trans ((hV p).2 q))
    funext k
    exact (congrArg (he.coeff k (T (T.knotPoint δ p))) h1).trans
      (coeff_mfderiv_apply he ((hp0 p).trans_le hδ') _ k)
  have hwV (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ 1) :
      w (V 0 p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) p ((-1, 0) : ℝ × ℂ) := by
    refine (congrArg (fun y => (w y : EuclideanSpace ℝ (Fin 3))) (hV p).1).trans
      (Eq.trans (he.eq_of_coeff_eq (mem_univ _) (t := w) (t' := fun _ => _) fun k => ?_)
        ((hV p).2 (-1, 0)).symm)
    refine (congrFun (hwT _ ?_) k).trans
      (Eq.trans ?_ (coeff_mfderiv_apply he ((hp0 p).trans_le hδ') _ k).symm)
    · refine sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := 1 + ‖p.2‖ ^ 2) ?_ (hp1 p))
      have h1 := mul_nonneg (sq_nonneg δ) (sub_nonneg.2 (pow_le_one₀ (norm_nonneg p.2) hp (n := 2)))
      linarith [hp2 p]
    · fin_cases k <;> simp [← hcdef]
  obtain ⟨v', hv', htw⟩ := ChargeChern.exists_isTwist (IsEulerChernClass.isSolidTorus_tube V) hw hwV
  obtain ⟨σ, hσ, hσh⟩ := hh
  refine ⟨V 0, σ, w, v', hw, hv', isRegularNeighborhood_of_isSolidTorus htw.1, fun s => ?_, hσh,
    htw.2.1, htw.2.2, hwu, mk_eq_of_coords he hv' hv fun y => ?_⟩
  · rw [hσ, (hV _).1]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [LinearTube.knotPoint]
    field_simp
  obtain ⟨r, hr, h1⟩ := exists_coords_eq he (hv.2.1 y)
  have hout (h2 : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → V 0 p ≠ y) : coords he v' y = coords he w y := by
    funext k
    rw [coords, htw.2.2 y h2, coords]
  by_cases hy : y ∈ T.image δ
  · obtain ⟨q, hq, rfl⟩ := hy
    obtain ⟨p, rfl⟩ := T.exists_knotPoint_eq hq
    obtain ⟨a, b, h3, hb, ha, ha'⟩ := exists_twistDirection_eq (z := (T.knotPoint δ p).2) hδ
    have h4 (h0 : (r • ![a, b * (T.knotPoint δ p).2.re, b * (T.knotPoint δ p).2.im]) 0 = 0) :
        ∃ κ : ℝ, 0 ≤ κ ∧ r • ![a, b * (T.knotPoint δ p).2.re, b * (T.knotPoint δ p).2.im] =
          κ • ![0, (T.knotPoint δ p).2.re, (T.knotPoint δ p).2.im] := by
      have h5 : a = 0 := by simpa [hr.ne'] using h0
      refine ⟨r * b, by positivity, ?_⟩
      ext k
      fin_cases k <;> simp [h5, mul_assoc]
    have h5 (h : 1 / 2 ≤ ‖p.2‖) : a ≤ 0 := ha' (by
      refine sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := 1 + ‖p.2‖ ^ 2) ?_ (hp1 p))
      have := mul_nonneg (sq_nonneg δ) (show 0 ≤ 4 * ‖p.2‖ ^ 2 - 1 by nlinarith)
      linarith [hp2 p])
    rw [h1, hvT _ hq, h3]
    refine ⟨(T.knotPoint δ p).2, ?_⟩
    rcases le_or_gt ‖p.2‖ 1 with hp | hp
    · obtain ⟨κ, hκ, h6⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ δ • fderiv ℝ (Knot.radialShrink 1) p.2
          (((Real.sin (Real.pi * ‖p.2‖) / ‖p.2‖ : ℝ) : ℂ) * p.2) = κ • (T.knotPoint δ p).2 := by
        refine ⟨Real.sin (Real.pi * ‖p.2‖) / ‖p.2‖ / (1 + ‖p.2‖ ^ 2), div_nonneg (div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (mul_le_of_le_one_right Real.pi_pos.le hp))
            (norm_nonneg _)) (hp1 p).le, ?_⟩
        rw [← Complex.real_smul, map_smul, ChargeChern.fderiv_radialShrink_self zero_le_one,
          LinearTube.knotPoint, Knot.radialShrink, Complex.normSq_eq_norm_sq, one_mul, mul_inv]
        simp only [smul_smul]
        congr 1
        ring
      rw [hVT p _ (htw.2.1 p.1 p.2 hp).2, h6]
      refine ⟨?_, fun h7 => ⟨κ, hκ, ?_⟩, h4⟩
      · have h7 : 0 ≤ Real.cos (Real.pi * ‖p.2‖) * a := by
          have hπ := Real.pi_pos
          rcases le_total ‖p.2‖ (1 / 2) with h8 | h8
          · refine mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_) (ha ?_)
            · nlinarith [norm_nonneg p.2]
            · nlinarith
            · refine sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := 1 + ‖p.2‖ ^ 2) ?_ (hp1 p))
              have := mul_nonneg (sq_nonneg δ)
                (show 0 ≤ 1 - 4 * ‖p.2‖ ^ 2 by nlinarith [norm_nonneg p.2])
              linarith [hp2 p]
          · refine mul_nonneg_of_nonpos_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
              (h5 h8)
            · nlinarith
            · nlinarith
        have h8 := mul_nonneg (mul_pos hc hr).le h7
        simp
        linarith
      · have h8 : Real.cos (Real.pi * ‖p.2‖) = 0 := by simpa [hc.ne'] using h7
        ext k
        fin_cases k <;> simp [h8]
    · rw [hout fun p' hp' h => not_le.2 hp
        ((V.injective (h.trans (hV p).1.symm)).2.1 ▸ hp' : ‖p.2‖ ≤ 1), hw0 _ hq]
      refine ⟨?_, fun h7 => absurd h7 (neg_ne_zero.2 hc.ne'), h4⟩
      have h8 := mul_nonneg (mul_pos hc hr).le (neg_nonneg.2 (h5 (by linarith)))
      simp
      linarith
  · rw [h1, huv y hy, hout fun p hp h => hy ⟨_, hp0 p, (hV p).1.symm.trans h⟩, hwu' y hy]
    exact exists_of_smul hc hr _

end SeibergWitten.VortexSurface
