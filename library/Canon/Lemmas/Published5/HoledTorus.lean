/-
The torus with one hole.
-/
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.TorusType

/-!
# The torus with one hole

The points `(exp (i x), exp (i y))` of the torus with `cos x + cos y ≤ 1` form a surface of genus
one with one boundary circle.  The map `(a, b) ↦ (exp (i x), exp (i y))` with `cos x = 1 - a ^ 2`
and `cos y = 1 - b ^ 2` is a disc chart of the hole.

## Main results

* `Published5.HoledTorus.isOfType`: the type of the surface.
* `Published5.HoledTorus.frontier_eq`: its boundary.
-/

open Set Metric Topology

namespace Published5.HoledTorus

/-- The point of the unit circle with the real part `1 - x ^ 2`, on the side of the sign of `x`. -/
noncomputable def arcPoint (x : ℝ) : Circle := Circle.exp (2 * Real.arcsin (x / √2))

/-- The map `arcPoint` is continuous. -/
theorem continuous_arcPoint : Continuous arcPoint := by
  unfold arcPoint
  fun_prop

/-- The coordinate of a point of the unit circle: the inverse of `arcPoint`. -/
noncomputable def arcCoord (z : Circle) : ℝ := (z : ℂ).im / √(1 + (z : ℂ).re)

/-- Sine and arcsine cancel on the domain of `arcPoint`. -/
theorem sin_arcsin_div {x : ℝ} (hx : x ^ 2 ≤ 2) : Real.sin (Real.arcsin (x / √2)) = x / √2 := by
  have h : |x| ≤ √2 := Real.abs_le_sqrt hx
  have h2 : (0 : ℝ) < √2 := by positivity
  refine Real.sin_arcsin ?_ ?_
  · rw [le_div_iff₀ h2]
    linarith [(abs_le.1 h).1]
  · rw [div_le_one h2]
    exact (abs_le.1 h).2

/-- The real part of `arcPoint x`. -/
theorem re_arcPoint {x : ℝ} (hx : x ^ 2 ≤ 2) : (arcPoint x : ℂ).re = 1 - x ^ 2 := by
  rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul',
    Real.cos_sq', sin_arcsin_div hx, div_pow, Real.sq_sqrt zero_le_two]
  ring

/-- The imaginary part of `arcPoint x`. -/
theorem im_arcPoint {x : ℝ} (hx : x ^ 2 ≤ 2) : (arcPoint x : ℂ).im = x * √(2 - x ^ 2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2' : √2 ≠ 0 := by positivity
  have h : √(2 - x ^ 2) = √2 * √(1 - (x / √2) ^ 2) := by
    rw [← Real.sqrt_mul zero_le_two, div_pow, Real.sq_sqrt zero_le_two]
    congr 1
    ring
  rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul, sin_arcsin_div hx,
    Real.cos_arcsin, h]
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- The coordinate of `arcPoint x` is `x`. -/
theorem arcCoord_arcPoint {x : ℝ} (hx : x ^ 2 < 2) : arcCoord (arcPoint x) = x := by
  rw [arcCoord, re_arcPoint hx.le, im_arcPoint hx.le, show 1 + (1 - x ^ 2) = 2 - x ^ 2 by ring]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (by linarith)).ne'

/-- The square of the coordinate of a point. -/
theorem arcCoord_sq {z : Circle} (hz : -1 < (z : ℂ).re) : arcCoord z ^ 2 = 1 - (z : ℂ).re := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [arcCoord, div_pow, Real.sq_sqrt (by linarith), div_eq_iff (by linarith)]
  linear_combination h

/-- A point other than `-1` is determined by its coordinate. -/
theorem arcPoint_arcCoord {z : Circle} (hz : -1 < (z : ℂ).re) : arcPoint (arcCoord z) = z := by
  have h := arcCoord_sq hz
  have h' : arcCoord z ^ 2 ≤ 2 := by linarith
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [re_arcPoint h', h]
    ring
  · rw [im_arcPoint h', h, show 2 - (1 - (z : ℂ).re) = 1 + (z : ℂ).re by ring, arcCoord]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (by linarith)).ne'

/-- The square root of two exceeds one. -/
theorem one_lt_sqrt_two : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)

/-- The disc chart of the hole. -/
noncomputable def disc (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (arcPoint (Surface.radialShrinkTo √2 v 0), arcPoint (Surface.radialShrinkTo √2 v 1))

/-- The squared norm of a contracted vector in coordinates. -/
theorem norm_shrink_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖Surface.radialShrinkTo √2 v‖ ^ 2 =
    Surface.radialShrinkTo √2 v 0 ^ 2 + Surface.radialShrinkTo √2 v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- The contracted vectors lie in the open disc of radius `√2`. -/
theorem norm_shrink_sq_lt (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Surface.radialShrinkTo √2 v‖ ^ 2 < 2 := by
  have h := Surface.norm_radialShrinkTo_lt one_lt_sqrt_two v
  rw [← Real.lt_sqrt (norm_nonneg _)]
  exact h

/-- The sum of the real parts of a point of the disc chart. -/
theorem re_disc (v : EuclideanSpace ℝ (Fin 2)) :
    ((disc v).1 : ℂ).re + ((disc v).2 : ℂ).re = 2 - ‖Surface.radialShrinkTo √2 v‖ ^ 2 := by
  have h := norm_shrink_sq_lt v
  rw [norm_shrink_sq] at h ⊢
  rw [disc, re_arcPoint (by nlinarith), re_arcPoint (by nlinarith)]
  ring

/-- The disc chart is an open embedding of the plane, onto the points with `cos x + cos y > 0`. -/
theorem isOpenEmbedding_disc_and : IsOpenEmbedding disc ∧
    ∀ p : Circle × Circle, 0 < (p.1 : ℂ).re + (p.2 : ℂ).re → ∃ v, disc v = p := by
  have hcoord : ∀ p ∈ {p : Circle × Circle | 0 < (p.1 : ℂ).re + (p.2 : ℂ).re},
      -1 < (p.1 : ℂ).re ∧ -1 < (p.2 : ℂ).re := by
    intro p hp
    have h₁ := (Complex.abs_re_le_norm (p.1 : ℂ)).trans_eq (Circle.norm_coe _)
    have h₂ := (Complex.abs_re_le_norm (p.2 : ℂ)).trans_eq (Circle.norm_coe _)
    have hp : 0 < (p.1 : ℂ).re + (p.2 : ℂ).re := hp
    constructor <;> linarith [(abs_le.1 h₁).2, (abs_le.1 h₂).2]
  have hnorm : ∀ p ∈ {p : Circle × Circle | 0 < (p.1 : ℂ).re + (p.2 : ℂ).re},
      ‖(!₂[arcCoord p.1, arcCoord p.2] : EuclideanSpace ℝ (Fin 2))‖ < √2 := by
    intro p hp
    rw [Real.lt_sqrt (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [arcCoord_sq (hcoord p hp).1, arcCoord_sq (hcoord p hp).2]
    linarith [show 0 < (p.1 : ℂ).re + (p.2 : ℂ).re from hp]
  have hright : ∀ p ∈ {p : Circle × Circle | 0 < (p.1 : ℂ).re + (p.2 : ℂ).re},
      disc (Surface.radialStretchFrom √2 !₂[arcCoord p.1, arcCoord p.2]) = p := by
    intro p hp
    rw [disc, Surface.radialShrinkTo_radialStretchFrom one_lt_sqrt_two (hnorm p hp)]
    exact Prod.ext (arcPoint_arcCoord (hcoord p hp).1) (arcPoint_arcCoord (hcoord p hp).2)
  refine ⟨Surface.isOpenEmbedding_of_continuousOn_leftInverse
    (g := fun p => Surface.radialStretchFrom √2 !₂[arcCoord p.1, arcCoord p.2])
    (W := {p : Circle × Circle | 0 < (p.1 : ℂ).re + (p.2 : ℂ).re})
    (isOpen_lt continuous_const (by fun_prop)) ?_ ?_ (fun v => ?_) (fun v => ?_) hright,
    fun p hp => ⟨_, hright p hp⟩⟩
  · have h := Surface.continuous_radialShrinkTo (V := EuclideanSpace ℝ (Fin 2)) one_lt_sqrt_two
    exact (continuous_arcPoint.comp (by fun_prop)).prodMk (continuous_arcPoint.comp (by fun_prop))
  · refine Surface.continuousOn_radialStretchFrom.comp ?_ fun p hp =>
      mem_ball_zero_iff.2 (hnorm p hp)
    have h : ∀ f : Circle × Circle → Circle, Continuous f →
        (∀ p ∈ {p : Circle × Circle | 0 < (p.1 : ℂ).re + (p.2 : ℂ).re}, -1 < (f p : ℂ).re) →
        ContinuousOn (fun p => arcCoord (f p))
          {p : Circle × Circle | 0 < (p.1 : ℂ).re + (p.2 : ℂ).re} := fun f hf hf' =>
      ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
        (Real.sqrt_pos.2 (by linarith [hf' p hp])).ne'
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact h _ continuous_fst fun p hp => (hcoord p hp).1
    · exact h _ continuous_snd fun p hp => (hcoord p hp).2
  · rw [Set.mem_ofPred_eq, re_disc]
    linarith [norm_shrink_sq_lt v]
  · have h := norm_shrink_sq_lt v
    rw [norm_shrink_sq] at h
    have e : (!₂[arcCoord (disc v).1, arcCoord (disc v).2] : EuclideanSpace ℝ (Fin 2)) =
        Surface.radialShrinkTo √2 v := by
      ext i
      fin_cases i
      · exact arcCoord_arcPoint (by nlinarith)
      · exact arcCoord_arcPoint (by nlinarith)
    simp only [e]
    exact Surface.radialStretchFrom_radialShrinkTo one_lt_sqrt_two v

/-- The chart carries the open unit disc onto the hole. -/
theorem image_disc_ball :
    disc '' ball 0 1 = {p : Circle × Circle | 1 < (p.1 : ℂ).re + (p.2 : ℂ).re} := by
  have key : ∀ v, 1 < ((disc v).1 : ℂ).re + ((disc v).2 : ℂ).re ↔ ‖v‖ < 1 := fun v => by
    rw [re_disc, ← Surface.norm_radialShrinkTo_lt_one_iff one_lt_sqrt_two v]
    constructor <;> intro h <;> nlinarith [norm_nonneg (Surface.radialShrinkTo √2 v)]
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (key v).2 (mem_ball_zero_iff.1 hv)
  · intro hp
    obtain ⟨v, rfl⟩ := isOpenEmbedding_disc_and.2 p (zero_lt_one.trans hp)
    exact ⟨v, mem_ball_zero_iff.2 ((key v).1 hp), rfl⟩

/-- The torus with one hole is a surface of genus one with one boundary circle. -/
theorem isOfType :
    Surface.IsOfType ↥{p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re ≤ 1} 1 1 0 := by
  have h : ((⋃ _ : Fin 1, (Surface.torusHomeomorphStandard ∘ disc) '' ball 0 1) ∪
      ((∅ : Finset (Surface.standard 1)) : Set (Surface.standard 1)))ᶜ =
        Surface.torusHomeomorphStandard ''
          {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re ≤ 1} := by
    rw [Finset.coe_empty, union_empty, iUnion_const, image_comp, image_disc_ball,
      ← image_compl_eq Surface.torusHomeomorphStandard.bijective]
    congr 1
    ext p
    simp
  exact ⟨fun _ => Surface.torusHomeomorphStandard ∘ disc, ∅,
    fun _ => Surface.torusHomeomorphStandard.isOpenEmbedding.comp isOpenEmbedding_disc_and.1,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, Finset.card_empty,
    ⟨(Surface.torusHomeomorphStandard.image _).trans (Homeomorph.setCongr h.symm)⟩⟩

/-- The boundary of the torus with one hole. -/
theorem frontier_eq : frontier {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re ≤ 1} =
    {p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} := by
  refine Subset.antisymm (frontier_le_subset_eq (by fun_prop) continuous_const) fun p hp => ?_
  have hp : (p.1 : ℂ).re + (p.2 : ℂ).re = 1 := hp
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp.le, ?_⟩
  obtain ⟨v, rfl⟩ := isOpenEmbedding_disc_and.2 p (hp ▸ zero_lt_one)
  have hv : v ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    have h1 : ‖Surface.radialShrinkTo √2 v‖ = 1 := by
      rw [re_disc] at hp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
    have h2 := one_lt_sqrt_two
    rw [Surface.norm_radialShrinkTo h2, div_eq_one_iff_eq (by linarith [norm_nonneg v])] at h1
    nlinarith
  refine closure_mono ?_ (image_closure_subset_closure_image
    isOpenEmbedding_disc_and.1.continuous ⟨v, hv, rfl⟩)
  rw [image_disc_ball]
  intro p hp
  simpa using hp

end Published5.HoledTorus
