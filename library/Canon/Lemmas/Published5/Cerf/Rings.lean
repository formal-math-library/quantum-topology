/-
Rings in three-space, and the ring that arises when one slides over another one.
-/
import Canon.Lemmas.Kirby.BandSumChart
import Canon.Lemmas.Published5.Cerf.Patch

/-!
# Rings

We describe solid tori in three-space by cylindrical coordinates: the logarithm of the distance from
an axis, the angle and the height.

## Main definitions

* `Published5.Cerf.Rings.polar`: the cylindrical coordinates.
* `Published5.Cerf.Rings.ringTubes`: solid tori about two circles of the radii one and two.
* `Published5.Cerf.Rings.slidTubes`: the solid tori after the first circle has been slid over the
  second one.
* `Published5.Cerf.Rings.halfAnnuli`: the thickened square of this slide.
* `Published5.Cerf.Rings.ring`: an unknotted solid torus about the unit circle.

## Main results

* `Published5.Cerf.Rings.isSolidTori_slidTubes`: the solid tori after the slide are disjoint.
-/

open Manifold Metric Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Published5.Cerf.Rings

/-! ### Cylindrical coordinates -/

/-- The point of three-space with the distance `exp x` from the axis, the angle `y` and the height
`z`. -/
def polar (q : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (Complex.exp (Complex.equivRealProdCLM.symm (q.1, q.2.1)), q.2.2)

/-- The cylindrical coordinates are smooth. -/
theorem contDiff_polar : ContDiff ℝ ∞ polar :=
  ((Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).cexp).prodMk
      (contDiff_snd.comp contDiff_snd)

/-- The cylindrical coordinates are immersed. -/
theorem fderiv_polar_injective (q : ℝ × ℝ × ℝ) : Function.Injective (fderiv ℝ polar q) := by
  set A : ℝ × ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hA
  set B : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hB
  have h : HasFDerivAt polar ((Complex.exp (A q) • A).prod B) q :=
    A.hasFDerivAt.cexp.prodMk B.hasFDerivAt
  rw [h.fderiv]
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have e1 : Complex.exp (A q) * A (x, y, z) = Complex.exp (A q) * A (x', y', z') :=
    congrArg Prod.fst h
  have e2 : z = z' := congrArg Prod.snd h
  have e3 : (x, y) = (x', y') :=
    Complex.equivRealProdCLM.symm.injective (mul_left_cancel₀ (Complex.exp_ne_zero _) e1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
  rw [e2]

/-- Two triples with the same point differ by a number of turns about the axis. -/
theorem polar_eq_polar {x y z x' y' z' : ℝ} (h : polar (x, y, z) = polar (x', y', z')) :
    x = x' ∧ z = z' ∧ ∃ k : ℤ, y - y' = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h)
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp at hre him
  exact ⟨hre, congrArg Prod.snd h, k, by linarith⟩

/-- A turn about the axis does not change the point. -/
theorem polar_add_turn (x y z : ℝ) (k : ℤ) : polar (x, y + k * (2 * π), z) = polar (x, y, z) := by
  unfold polar
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, Complex.ext ?_ ?_⟩ <;> simp

/-- An immersion into cylindrical coordinates gives an immersion into three-space. -/
theorem fderiv_polar_comp_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ × ℝ} {g' : E →L[ℝ] ℝ × ℝ × ℝ} {p : E} (hg : HasFDerivAt g g' p)
    (hinj : Function.Injective g') : Function.Injective (fderiv ℝ (fun p => polar (g p)) p) := by
  have h : HasFDerivAt (fun p => polar (g p)) ((fderiv ℝ polar (g p)).comp g') p :=
    ((contDiff_polar.differentiable (by simp)) (g p)).hasFDerivAt.comp p hg
  rw [h.fderiv]
  exact (fderiv_polar_injective _).comp hinj

/-- The real and the imaginary part of a point of the unit disc are between `-1` and `1`. -/
theorem disc_bounds {w : ℂ} (hw : ‖w‖ ≤ 1) : (-1 ≤ w.re ∧ w.re ≤ 1) ∧ -1 ≤ w.im ∧ w.im ≤ 1 :=
  ⟨abs_le.1 ((Complex.abs_re_le_norm w).trans hw), abs_le.1 ((Complex.abs_im_le_norm w).trans hw)⟩

/-- A number of turns that is less than one turn in size vanishes. -/
theorem turns_eq_zero {k : ℤ} {x : ℝ} (h : x = k * (2 * π)) (h1 : -(2 * π) < x)
    (h2 : x < 2 * π) : k = 0 := by
  have hpi := pi_pos
  have h3 : (k : ℝ) < 1 := by
    by_contra hk
    push Not at hk
    nlinarith
  have h4 : (-1 : ℝ) < k := by
    by_contra hk
    push Not at hk
    nlinarith
  have h5 : k < 1 := by exact_mod_cast h3
  have h6 : -1 < k := by exact_mod_cast h4
  omega

/-! ### The two rings -/

/-- The solid torus about the circle of radius one at the height two, in coordinates. -/
def inner (p : ℝ × ℂ) : ℝ × ℝ × ℝ := (p.2.im / 8, p.1, 2 + p.2.re)

/-- The solid torus of the width `r` about the circle of radius two at the height zero, in
coordinates; the circle runs in the other direction. -/
def outer (r : ℝ) (p : ℝ × ℂ) : ℝ × ℝ × ℝ := (log 2 + r * p.2.im / 8, -p.1, 3 * r * p.2.re)

/-- The first solid torus is smooth. -/
theorem contDiff_inner : ContDiff ℝ ∞ inner := by
  unfold inner
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  fun_prop

/-- The second solid torus is smooth. -/
theorem contDiff_outer (r : ℝ) : ContDiff ℝ ∞ (outer r) := by
  unfold outer
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  fun_prop

/-- The first solid torus is immersed. -/
theorem fderiv_inner_injective (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun p => polar (inner p)) p) := by
  refine fderiv_polar_comp_injective ((contDiff_inner.differentiable (by simp)) p).hasFDerivAt
    (fderiv_injective_of_leftInverse
      (h := fun q => (q.2.1, Complex.equivRealProdCLM.symm (q.2.2 - 2, 8 * q.1)))
      (contDiff_inner.differentiable (by simp) p) (by fun_prop) fun p => ?_)
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp [inner]
  · simp [inner]
    ring

/-- The second solid torus is immersed. -/
theorem fderiv_outer_injective {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun p => polar (outer r p)) p) := by
  refine fderiv_polar_comp_injective ((contDiff_outer r).differentiable (by simp) p).hasFDerivAt
    (fderiv_injective_of_leftInverse
      (h := fun q => (-q.2.1, Complex.equivRealProdCLM.symm
        (q.2.2 / (3 * r), 8 * (q.1 - log 2) / r)))
      ((contDiff_outer r).differentiable (by simp) p) (by fun_prop) fun p => ?_)
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [outer]
  · simp [outer]
    field_simp
  · simp [outer]
    field_simp

/-- The first solid torus closes up. -/
theorem polar_inner_periodic (t : ℝ) (w : ℂ) :
    polar (inner (t + 2 * π, w)) = polar (inner (t, w)) := by
  simpa [inner] using polar_add_turn (w.im / 8) t (2 + w.re) 1

/-- The second solid torus closes up. -/
theorem polar_outer_periodic (r t : ℝ) (w : ℂ) :
    polar (outer r (t + 2 * π, w)) = polar (outer r (t, w)) := by
  rw [← polar_add_turn _ _ _ 1]
  simp [outer]

/-- The solid tori about the circles of the radii one and two. -/
def ringTubes : Fin 2 → ℝ × ℂ → ℂ × ℝ := ![fun p => polar (inner p), fun p => polar (outer 1 p)]

/-- The two solid tori are disjoint. -/
theorem isSolidTori_ringTubes : IsSolidTori ringTubes := by
  have hlog : 1 / 2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (zero_lt_two' ℝ)]
  refine ⟨fun i => ?_, fun i t w => ?_, fun i t w hw => ?_, fun i j s t w w' hw hw' h => ?_⟩
  · fin_cases i
    · exact contDiff_polar.comp contDiff_inner
    · exact contDiff_polar.comp (contDiff_outer 1)
  · fin_cases i
    · exact polar_inner_periodic t w
    · exact polar_outer_periodic 1 t w
  · fin_cases i
    · exact fderiv_inner_injective _
    · exact fderiv_outer_injective one_ne_zero _
  · have hb := disc_bounds hw
    have hb' := disc_bounds hw'
    fin_cases i <;> fin_cases j
    · obtain ⟨h1, h2, h3⟩ := polar_eq_polar h
      refine ⟨rfl, Complex.ext ?_ ?_, h3⟩
      · simpa using h2
      · simp at h1
        linarith
    · obtain ⟨h1, -⟩ := polar_eq_polar h
      simp at h1
      linarith [hb.2.1, hb.2.2, hb'.2.1, hb'.2.2]
    · obtain ⟨h1, -⟩ := polar_eq_polar h
      simp at h1
      linarith [hb.2.1, hb.2.2, hb'.2.1, hb'.2.2]
    · obtain ⟨h1, h2, k, hk⟩ := polar_eq_polar h
      refine ⟨rfl, Complex.ext ?_ ?_, -k, ?_⟩
      · simpa using h2
      · simp at h1
        linarith
      · push_cast
        linarith

/-! ### The slid ring -/

/-- The solid torus about the band sum of the two circles, in coordinates: the circle runs about a
strip between the radii one and two. -/
def slid (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  (log 2 * (1 / 2 + (1 + p.2.im / 8) * (Kirby.stadiumX p.1 - 1 / 2)),
    π * (3 / 2 + (1 + p.2.im / 8) * (Kirby.stadiumY p.1 - 3 / 2)), 2 + p.2.re)

/-- The slid solid torus is smooth. -/
theorem contDiff_slid : ContDiff ℝ ∞ slid := by
  unfold slid
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Kirby.stadiumX p.1 :=
    Kirby.contDiff_stadiumX.comp contDiff_fst
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Kirby.stadiumY p.1 :=
    Kirby.contDiff_stadiumY.comp contDiff_fst
  fun_prop

/-- The position of the stadium curve about its centre and its velocity are not parallel. -/
theorem stadium_det_pos (t : ℝ) : 0 < deriv Kirby.stadiumX t * (Kirby.stadiumY t - 3 / 2) -
    cos t / √2 * (Kirby.stadiumX t - 1 / 2) := by
  have h2 := Kirby.sqrt_two_pos
  have hY : Kirby.stadiumY t - 3 / 2 = sin t / √2 := by unfold Kirby.stadiumY; ring
  rw [hY]
  have key : 0 < deriv Kirby.stadiumX t * sin t - cos t * (Kirby.stadiumX t - 1 / 2) := by
    have h1 : 0 ≤ deriv Kirby.stadiumX t * sin t := by
      rcases le_total 0 (sin t) with h | h
      · exact mul_nonneg (Kirby.deriv_stadiumX_nonneg h) h
      · exact mul_nonneg_of_nonpos_of_nonpos (Kirby.deriv_stadiumX_nonpos h) h
    by_cases hc : cos t = 0
    · rw [(Kirby.hasDerivAt_stadiumX hc).deriv, hc]
      have := sin_sq_add_cos_sq t
      rw [hc] at this
      nlinarith
    · have := Kirby.stadium_mul_cos_pos hc
      nlinarith
  have : deriv Kirby.stadiumX t * (sin t / √2) - cos t / √2 * (Kirby.stadiumX t - 1 / 2) =
      (deriv Kirby.stadiumX t * sin t - cos t * (Kirby.stadiumX t - 1 / 2)) / √2 := by ring
  rw [this]
  exact div_pos key h2

/-- The slid solid torus is immersed. -/
theorem fderiv_slid_injective (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Function.Injective (fderiv ℝ (fun p => polar (slid p)) (t, w)) := by
  have hX : HasDerivAt Kirby.stadiumX (deriv Kirby.stadiumX t) t :=
    ((Kirby.contDiff_stadiumX.differentiable (by simp)) t).hasDerivAt
  have hY := Kirby.hasDerivAt_stadiumY t
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have h0 := (him.mul_const (8⁻¹ : ℝ)).const_add 1
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => Kirby.stadiumX p.1 - 1 / 2)
      (deriv Kirby.stadiumX t • ContinuousLinearMap.fst ℝ ℝ ℂ) (t, w) :=
    (HasDerivAt.comp_hasFDerivAt (t, w) (f := Prod.fst) hX hasFDerivAt_fst).sub_const _
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => Kirby.stadiumY p.1 - 3 / 2)
      ((cos t / √2) • ContinuousLinearMap.fst ℝ ℝ ℂ) (t, w) :=
    (HasDerivAt.comp_hasFDerivAt (t, w) (f := Prod.fst) hY hasFDerivAt_fst).sub_const _
  have h3 := (((h0.mul h1).const_add (1 / 2)).const_mul (log 2)).prodMk
    ((((h0.mul h2).const_add (3 / 2)).const_mul π).prodMk (hre.const_add 2))
  refine fderiv_polar_comp_injective (g := slid) h3 ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, z⟩ h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun q => q.2.1) h
  have e3 := congrArg (fun q => q.2.2) h
  simp at e1 e2 e3
  rw [← mul_add] at e1 e2
  have e1' := (mul_eq_zero.1 e1).resolve_left (log_pos (by norm_num)).ne'
  have e2' := (mul_eq_zero.1 e2).resolve_left pi_ne_zero
  have hdet := stadium_det_pos t
  have hv := (disc_bounds hw).2
  have ha : a = 0 := by
    have h4 : (1 + w.im * 8⁻¹) * a * (deriv Kirby.stadiumX t * (Kirby.stadiumY t - 3 / 2) -
        cos t / √2 * (Kirby.stadiumX t - 1 / 2)) = 0 := by
      linear_combination (Kirby.stadiumY t - 3 / 2) * e1' - (Kirby.stadiumX t - 1 / 2) * e2'
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hdet.ne')).resolve_left
      (by linarith [hv.1])
  subst ha
  have hz : z.im = 0 := by
    by_contra hz
    have h5 : Kirby.stadiumX t - 1 / 2 = 0 := by
      have := e1'
      simp at this
      rcases this with h | h
      · linarith
      · exact absurd h hz
    have h6 : Kirby.stadiumY t - 3 / 2 = 0 := by
      have := e2'
      simp at this
      exact this.resolve_right hz
    rw [h5, h6] at hdet
    simp at hdet
  exact Prod.ext rfl (Complex.ext e3 hz)

/-- Where the cosine is nonnegative the stadium curve is on the side `x ≤ 1 / 2`. -/
theorem stadiumX_le_half {a : ℝ} (h : 0 ≤ cos a) : Kirby.stadiumX a ≤ 1 / 2 := by
  have h2 := Kirby.sqrt_two_pos
  rw [← smoothTransition_half]
  exact smoothTransition.monotone (by nlinarith)

/-- Where the cosine is nonpositive the stadium curve is on the side `1 / 2 ≤ x`. -/
theorem half_le_stadiumX {a : ℝ} (h : cos a ≤ 0) : 1 / 2 ≤ Kirby.stadiumX a := by
  have h2 := Kirby.sqrt_two_pos
  rw [← smoothTransition_half]
  exact smoothTransition.monotone (by nlinarith)

/-- The rays from the centre of the stadium curve meet it once: a point of the curve that is moved
away from the centre is not on the curve. -/
theorem not_stadium_lt {s t l m : ℝ} (hl : 0 < l) (hlm : l < m)
    (hX : l * (Kirby.stadiumX s - 1 / 2) = m * (Kirby.stadiumX t - 1 / 2))
    (hY : l * (Kirby.stadiumY s - 3 / 2) = m * (Kirby.stadiumY t - 3 / 2)) : False := by
  have h2 := Kirby.sqrt_two_pos
  have hsin : l * sin s = m * sin t := by
    have h : ∀ a, Kirby.stadiumY a - 3 / 2 = sin a / √2 := fun a => by
      unfold Kirby.stadiumY; ring
    rw [h, h, mul_div_assoc', mul_div_assoc'] at hY
    exact (div_left_inj' h2.ne').1 hY
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have hmono : ∀ {a b : ℝ}, cos a ≤ cos b → Kirby.stadiumX b ≤ Kirby.stadiumX a := fun hab =>
    smoothTransition.monotone (by nlinarith)
  -- the sine grows, so that the cosine shrinks
  have hsq : l ^ 2 * sin s ^ 2 = m ^ 2 * sin t ^ 2 := by
    rw [← mul_pow, ← mul_pow, hsin]
  have hle : cos s ^ 2 ≤ cos t ^ 2 := by
    have : sin t ^ 2 ≤ sin s ^ 2 := by
      by_contra hlt
      push Not at hlt
      have h1 : l ^ 2 * sin s ^ 2 < l ^ 2 * sin t ^ 2 := by
        exact mul_lt_mul_of_pos_left hlt (by positivity)
      have h3 : l ^ 2 * sin t ^ 2 ≤ m ^ 2 * sin t ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      linarith
    linarith
  have hct : cos t ≠ 0 := fun h0 => by
    rw [h0] at ht hle
    have h1 : sin t ^ 2 = 1 := by linarith
    have h3 : sin s ^ 2 ≤ 1 := by nlinarith
    rw [h1] at hsq
    nlinarith
  rcases lt_or_gt_of_ne hct with h | h
  · -- both on the side `1 / 2 < x`
    have hXt := Kirby.stadium_mul_cos_pos hct
    have hXt' : 0 < Kirby.stadiumX t - 1 / 2 := by nlinarith
    have hXs' : Kirby.stadiumX t - 1 / 2 < Kirby.stadiumX s - 1 / 2 := by
      by_contra hlt
      push Not at hlt
      have : l * (Kirby.stadiumX s - 1 / 2) ≤ l * (Kirby.stadiumX t - 1 / 2) :=
        mul_le_mul_of_nonneg_left hlt hl.le
      nlinarith
    have hcs : cos s < 0 := by
      by_contra hn
      push Not at hn
      linarith [stadiumX_le_half hn]
    have hst : cos t ≤ cos s := by nlinarith
    linarith [hmono hst]
  · have hXt := Kirby.stadium_mul_cos_pos hct
    have hXt' : Kirby.stadiumX t - 1 / 2 < 0 := by nlinarith
    have hXs' : Kirby.stadiumX s - 1 / 2 < Kirby.stadiumX t - 1 / 2 := by
      by_contra hlt
      push Not at hlt
      have : l * (Kirby.stadiumX t - 1 / 2) ≤ l * (Kirby.stadiumX s - 1 / 2) :=
        mul_le_mul_of_nonneg_left hlt hl.le
      nlinarith
    have hcs : 0 < cos s := by
      by_contra hn
      push Not at hn
      linarith [half_le_stadiumX hn]
    have hst : cos s ≤ cos t := by nlinarith
    linarith [hmono hst]

/-- Distinct points of the slid solid torus have distinct images. -/
theorem slid_injective {s t : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : polar (slid (s, w)) = polar (slid (t, w'))) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨h1, h2, k, hk⟩ := polar_eq_polar h
  have hv := (disc_bounds hw).2
  have hv' := (disc_bounds hw').2
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  have hX : (1 + w.im / 8) * (Kirby.stadiumX s - 1 / 2) =
      (1 + w'.im / 8) * (Kirby.stadiumX t - 1 / 2) := by
    have := mul_left_cancel₀ hlog h1
    simpa using this
  have hbd : ∀ (a : ℝ) {v : ℝ}, -1 ≤ v → v ≤ 1 →
      |(1 + v / 8) * (Kirby.stadiumY a - 3 / 2)| < 1 := by
    intro a v hv1 hv2
    have h2 := Kirby.sqrt_two_pos
    have h22 := Kirby.sqrt_two_sq
    have hs : Kirby.stadiumY a - 3 / 2 = sin a / √2 := by unfold Kirby.stadiumY; ring
    rw [hs, abs_mul, abs_div, abs_of_pos h2, abs_of_pos (by linarith : 0 < 1 + v / 8),
      mul_div_assoc', div_lt_one h2]
    have h3 := abs_sin_le_one a
    have h4 := abs_nonneg (sin a)
    have h5 : (9 : ℝ) / 8 < √2 := by nlinarith
    nlinarith
  have hk0 : k = 0 := by
    have ha := abs_lt.1 (hbd s hv.1 hv.2)
    have hb := abs_lt.1 (hbd t hv'.1 hv'.2)
    have hpi := pi_pos
    refine turns_eq_zero hk ?_ ?_ <;> nlinarith
  have hY : (1 + w.im / 8) * (Kirby.stadiumY s - 3 / 2) =
      (1 + w'.im / 8) * (Kirby.stadiumY t - 3 / 2) := by
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    have := mul_left_cancel₀ pi_ne_zero hk
    simpa using this
  have hpos : 0 < 1 + w.im / 8 := by linarith [hv.1]
  have hpos' : 0 < 1 + w'.im / 8 := by linarith [hv'.1]
  have him : 1 + w.im / 8 = 1 + w'.im / 8 := by
    rcases lt_trichotomy (1 + w.im / 8) (1 + w'.im / 8) with h | h | h
    · exact (not_stadium_lt hpos h hX hY).elim
    · exact h
    · exact (not_stadium_lt hpos' h hX.symm hY.symm).elim
  rw [him] at hX hY
  have eX := mul_left_cancel₀ hpos'.ne' hX
  have eY := mul_left_cancel₀ hpos'.ne' hY
  exact ⟨Complex.ext (by simpa using h2) (by linarith),
    Kirby.stadium_injective (by linarith) (by linarith)⟩

/-- The slid solid torus closes up. -/
theorem polar_slid_periodic (t : ℝ) (w : ℂ) :
    polar (slid (t + 2 * π, w)) = polar (slid (t, w)) := by
  simp only [slid, Kirby.stadiumX_add_two_pi, Kirby.stadiumY_add_two_pi]

/-- The solid tori after the slide: the first one is about a band sum of the two circles, and the
second one is thinner than before. -/
def slidTubes : Fin 2 → ℝ × ℂ → ℂ × ℝ :=
  ![fun p => polar (slid p), fun p => polar (outer (1 / 4) p)]

/-- The solid tori after the slide are disjoint. -/
theorem isSolidTori_slidTubes : IsSolidTori slidTubes := by
  refine ⟨fun i => ?_, fun i t w => ?_, fun i t w hw => ?_, fun i j s t w w' hw hw' h => ?_⟩
  · fin_cases i
    · exact contDiff_polar.comp contDiff_slid
    · exact contDiff_polar.comp (contDiff_outer _)
  · fin_cases i
    · exact polar_slid_periodic t w
    · exact polar_outer_periodic _ t w
  · fin_cases i
    · exact fderiv_slid_injective t hw
    · exact fderiv_outer_injective (by norm_num) _
  · have hb := disc_bounds hw
    have hb' := disc_bounds hw'
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, slid_injective hw hw' h⟩
    · obtain ⟨-, h1, -⟩ := polar_eq_polar h
      simp at h1
      linarith [hb.1.1, hb.1.2, hb'.1.1, hb'.1.2]
    · obtain ⟨-, h1, -⟩ := polar_eq_polar h
      simp at h1
      linarith [hb.1.1, hb.1.2, hb'.1.1, hb'.1.2]
    · obtain ⟨h1, h2, k, hk⟩ := polar_eq_polar h
      refine ⟨rfl, Complex.ext ?_ ?_, -k, ?_⟩
      · simpa using h2
      · simp at h1
        linarith
      · push_cast
        linarith

/-! ### The thickened square -/

/-- The thickened square of the slide, in coordinates: its slices are half annuli between the two
circles. -/
def halfAnnuli (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (log 2 * q.2.1, π * q.2.2, 2 + q.1)

/-- The thickened square is smooth. -/
theorem contDiff_halfAnnuli : ContDiff ℝ ∞ halfAnnuli := by
  unfold halfAnnuli
  fun_prop

/-- The thickened square is immersed. -/
theorem fderiv_halfAnnuli_injective (q : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ halfAnnuli q) := by
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  refine fderiv_injective_of_leftInverse (h := fun q => (q.2.2 - 2, q.1 / log 2, q.2.1 / π))
    (contDiff_halfAnnuli.differentiable (by simp) q) (by fun_prop) fun q => ?_
  simp [halfAnnuli, hlog, pi_ne_zero]

/-- The thickened square is embedded. -/
theorem halfAnnuli_injOn {p q : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (h : polar (halfAnnuli p) = polar (halfAnnuli q)) : p = q := by
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  obtain ⟨h1, h2, k, hk⟩ := polar_eq_polar h
  have hpi := pi_pos
  have hp2 := hp.1.2.2
  have hp3 := hp.2.2.2
  have hq2 := hq.1.2.2
  have hq3 := hq.2.2.2
  simp at hp2 hp3 hq2 hq3
  have hk0 : k = 0 := turns_eq_zero hk (by nlinarith) (by nlinarith)
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact Prod.ext (by linarith) (Prod.ext (mul_left_cancel₀ hlog h1) (mul_left_cancel₀ hpi.ne' hk))

/-! ### An unknotted ring -/

/-- The solid torus about the unit circle, in coordinates; the parallels at the real points of the
disc lie in the plane of the circle. -/
def circle (p : ℝ × ℂ) : ℝ × ℝ × ℝ := (-p.2.re / 2, p.1, p.2.im)

/-- The solid torus about the unit circle. -/
def ring (p : ℝ × ℂ) : ℂ × ℝ := polar (circle p)

/-- The solid torus about the unit circle is smooth. -/
theorem contDiff_circle : ContDiff ℝ ∞ circle := by
  unfold circle
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  fun_prop

/-- The solid torus about the unit circle is a solid torus. -/
theorem isSolidTori_ring : IsSolidTori fun _ : Fin 1 => ring := by
  refine ⟨fun _ => contDiff_polar.comp contDiff_circle, fun _ t w => ?_, fun _ t w _ => ?_,
    fun i j s t w w' _ _ h => ?_⟩
  · simpa [ring, circle] using polar_add_turn (-w.re / 2) t w.im 1
  · refine fderiv_polar_comp_injective
      ((contDiff_circle.differentiable (by simp)) (t, w)).hasFDerivAt
      (fderiv_injective_of_leftInverse
        (h := fun q => (q.2.1, Complex.equivRealProdCLM.symm (-2 * q.1, q.2.2)))
        (contDiff_circle.differentiable (by simp) _) (by fun_prop) fun p => ?_)
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp [circle]
      ring
    · simp [circle]
  · obtain ⟨h1, h2, h3⟩ := polar_eq_polar h
    exact ⟨Subsingleton.elim _ _, Complex.ext (by linarith) h2, h3⟩

/-- The core of the solid torus is the unit circle. -/
theorem ring_core (t : ℝ) : ring (t, 0) = (Complex.exp (t * Complex.I), 0) := by
  simp [ring, polar, circle, Complex.equivRealProdCLM_symm_apply]

/-- The parallels at the real points of the disc lie in the unit disc. -/
theorem exists_ring_eq (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ z ∈ closedBall (0 : ℂ) 1, ring (t, u) = (z, 0) := by
  refine ⟨Complex.exp (Complex.equivRealProdCLM.symm (-u / 2, t)), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_exp]
    simp
    linarith
  · simp [ring, polar, circle]

end Published5.Cerf.Rings
