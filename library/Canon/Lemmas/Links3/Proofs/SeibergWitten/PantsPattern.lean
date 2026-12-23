import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.Pants
import Canon.Skein.Surface.Pants

/-!
# The two holes of a cable space and the standard pair of pants

The cable space with two holes is cut from the solid torus by the pattern `PlanePattern.pants`, of
which one hole is centred at the core.  A diffeomorphism of the plane that fixes the unit circle
carries the unit disc less these holes onto the standard pair of pants, and respects the
coordinates of the boundary circles.
-/

open Set Metric PlaneDiffeo SeibergWitten.TorsionSide

noncomputable section

namespace Published3.Links.PantsPattern

/-- A disc about `a` can be moved to `b` and rescaled by a diffeomorphism of the plane that is the
identity away from the path of the disc and from its image. -/
theorem exists_isOrientedDiffeo_moveDisc (a b : ℝ) {c r R R' : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hR : r < R) (hR' : r < R') (hcr : c * r < R') :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z, ‖z‖ ≤ r → F (a + z) = b + c • z) ∧
      ∀ z : ℂ, (∀ x ∈ uIcc a b, R ≤ ‖z - x‖) → R' ≤ ‖z - b‖ → F z = z := by
  obtain ⟨F, hF, hFb, hFo⟩ := exists_isOrientedDiffeo_translate (a : ℂ) (b - a) hr hR
  obtain ⟨G, hG, hGb, hGo⟩ := exists_isOrientedDiffeo_dilation (b : ℂ) hc hr hR' hcr
  refine ⟨F.trans G, hF.trans hG, fun z hz => ?_, fun z h h' => ?_⟩
  · have e : F (a + z) = b + z := by
      rw [hFb _ (by simpa [dist_eq_norm] using hz)]
      ring
    rw [Homeomorph.trans_apply, e, hGb _ (by simpa [dist_eq_norm] using hz), add_sub_cancel_left]
  · rw [Homeomorph.trans_apply, hFo z fun t ht => ?_, hGo z (by rwa [dist_eq_norm])]
    have e : (a : ℂ) + t • ((b : ℂ) - a) = ((a + t * (b - a) : ℝ) : ℂ) := by
      rw [Complex.real_smul]
      push_cast
      rfl
    rw [dist_eq_norm, e]
    refine h _ (mem_uIcc.2 ?_)
    rcases le_total a b with hab | hab
    · exact .inl ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · exact .inr ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩

/-- The radius of the image of a disc in the unit disc. -/
theorem norm_discShrink_sq_mul (w : ℂ) :
    ‖Clasper.discShrink w‖ ^ 2 * (1 + ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
  have h : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow,
    Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt h.le]
  field_simp

/-- The unit disc is mapped onto a disc of radius a quarter. -/
theorem image_ball_discShrink (b : ℂ) :
    (fun w => b + (√2 / 4) • Clasper.discShrink w) '' ball 0 1 = ball b (1 / 4) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖w‖ ^ 2 < 1 := by
      rw [mem_ball_zero_iff] at hw
      nlinarith [norm_nonneg w]
    have h := norm_discShrink_sq_mul w
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [mul_pow, div_pow, h2]
    nlinarith
  · intro hy
    rw [mem_ball, dist_eq_norm] at hy
    have hd : ‖(2 * √2) • (y - b)‖ ^ 2 < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, h2]
      nlinarith [norm_nonneg (y - b)]
    have hd' : (2 * √2) • (y - b) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      linarith
    have e : Clasper.discShrink (OpenPartialHomeomorph.univUnitBall.symm ((2 * √2) • (y - b))) =
        (2 * √2) • (y - b) := OpenPartialHomeomorph.univUnitBall.right_inv hd'
    have h := norm_discShrink_sq_mul (OpenPartialHomeomorph.univUnitBall.symm ((2 * √2) • (y - b)))
    rw [e] at h
    refine ⟨_, ?_, (congrArg (fun d => b + (√2 / 4) • d) e).trans ?_⟩
    · rw [mem_ball_zero_iff]
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      nlinarith
    · show b + (√2 / 4) • (2 * √2) • (y - b) = y
      rw [smul_smul, show √2 / 4 * (2 * √2) = √2 ^ 2 / 2 by ring, h2]
      norm_num

/-- The circle is scaled. -/
theorem smul_discShrink_coe (θ : Circle) : (√2 / 4) • Clasper.discShrink θ = (θ : ℂ) / 4 := by
  rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe, smul_smul,
    one_pow, one_add_one_eq_two, show √2 / 4 * (√2)⁻¹ = 1 / 4 by field_simp, Complex.real_smul]
  push_cast
  ring

/-- **The pattern of the pair of pants.** A diffeomorphism of the plane that preserves the
orientation and fixes the unit circle and its outside carries the unit disc less the open unit discs
of the holes onto the standard pair of pants, the circle of the second hole to the first boundary
circle and that of the first hole to the second one. -/
theorem exists_isOrientedDiffeo_pants :
    ∃ H : ℂ ≃ₜ ℂ, IsOrientedDiffeo H ∧ (∀ z, 1 ≤ ‖z‖ → H z = z) ∧
      H '' (closedBall 0 1 \ ⋃ j, PlanePattern.pants.plug j '' ball 0 1) = standardPants ∧
      ∀ θ : Circle, H (PlanePattern.pants.plug 1 (-θ : Circle)) = standardPantsBoundary 0 θ ∧
        H (PlanePattern.pants.plug 0 θ) = standardPantsBoundary 1 θ ∧
        H (Complex.I * θ) = standardPantsBoundary 2 θ := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2' : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨L, hL, hLb, hLo⟩ := exists_isOrientedDiffeo_moveDisc 0 (-(1 / 2)) (c := √2) (r := 3 / 16)
    (R := 1 / 4) (R' := 3 / 8) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)
  obtain ⟨R, hR, hRb, hRo⟩ := exists_isOrientedDiffeo_moveDisc (1 / 3) (1 / 2) (c := 3 * √2)
    (r := 1 / 16) (R := 1 / 12) (R' := 3 / 8) (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by linarith)
  -- the discs of the two holes, and the points far from them
  have hd : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Clasper.discShrink w‖ ≤ 3 / 4 := fun w hw => by
    have h := norm_discShrink_sq_mul w
    refine le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [norm_nonneg w]
  have hre : ∀ (z : ℂ) (x : ℝ), |z.re - x| ≤ ‖z - x‖ := fun z x => by
    simpa using Complex.abs_re_le_norm (z - x)
  have h0 : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (L.trans R) (PlanePattern.pants.plug 0 w) = -(1 / 2) + (√2 / 4) • Clasper.discShrink w := by
    intro w hw
    have hn : ‖(1 / 4 : ℝ) • Clasper.discShrink w‖ ≤ 3 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hd w hw]
    have e : L (PlanePattern.pants.plug 0 w) = -(1 / 2) + (√2 / 4) • Clasper.discShrink w := by
      have h := hLb _ hn
      rw [Complex.ofReal_zero, zero_add, smul_smul] at h
      refine h.trans ?_
      push_cast
      ring_nf
    rw [Homeomorph.trans_apply, e]
    have hr : (-(1 / 2) + (√2 / 4) • Clasper.discShrink w : ℂ).re ≤ -(1 / 8) := by
      have h := (Complex.re_le_norm ((√2 / 4) • Clasper.discShrink w)).trans_eq (norm_smul _ _)
      rw [Real.norm_of_nonneg (by positivity)] at h
      have h' : (-(1 / 2) : ℂ).re = -(1 / 2) := by norm_num
      rw [Complex.add_re, h']
      nlinarith [hd w hw, norm_nonneg (Clasper.discShrink w)]
    refine hRo _ (fun x hx => ?_) ?_
    · rw [uIcc_of_le (by norm_num)] at hx
      refine le_trans ?_ (hre _ x)
      rw [abs_sub_comm]
      exact le_trans (by linarith [hx.1]) (le_abs_self _)
    · refine le_trans ?_ (hre _ _)
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have h1 : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (L.trans R) (PlanePattern.pants.plug 1 w) = 1 / 2 + (√2 / 4) • Clasper.discShrink w := by
    intro w hw
    have hn : ‖(1 / 12 : ℝ) • Clasper.discShrink w‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hd w hw]
    have e : PlanePattern.pants.plug 1 w =
        (1 / 3 : ℝ) + (1 / 12 : ℝ) • Clasper.discShrink w := by
      show (1 / 3 : ℝ) • ((1 : ℂ) + (1 / 4 : ℝ) • Clasper.discShrink w) = _
      rw [smul_add, smul_smul, Complex.real_smul, mul_one]
      norm_num
    have hr : 1 / 4 ≤ (PlanePattern.pants.plug 1 w).re := by
      have h := (abs_le.1 ((Complex.abs_re_le_norm _).trans hn)).1
      rw [e, Complex.add_re, Complex.ofReal_re]
      linarith
    have hL' : L (PlanePattern.pants.plug 1 w) = PlanePattern.pants.plug 1 w := by
      refine hLo _ (fun x hx => ?_) (le_trans (by linarith) ((le_abs_self _).trans (hre _ _)))
      rw [uIcc_of_ge (by norm_num)] at hx
      exact le_trans (by linarith [hx.2]) ((le_abs_self _).trans (hre _ x))
    rw [Homeomorph.trans_apply, hL', e, hRb _ hn, smul_smul]
    push_cast
    ring_nf
  have ho : ∀ z, 1 ≤ ‖z‖ → (L.trans R) z = z := fun z hz => by
    have h : ∀ x : ℝ, |x| ≤ 1 / 2 → 1 / 2 ≤ ‖z - x‖ := fun x hx => by
      have := norm_sub_norm_le z x
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have hL' : L z = z := by
      refine hLo z (fun x hx => ?_) (le_trans (by norm_num) (h _ (by norm_num [abs_of_pos])))
      rw [uIcc_of_ge (by norm_num)] at hx
      exact le_trans (by norm_num) (h x (abs_le.2 ⟨hx.1, by linarith [hx.2]⟩))
    rw [Homeomorph.trans_apply, hL']
    refine hRo z (fun x hx => ?_) (le_trans (by norm_num) (h _ (by norm_num [abs_of_pos])))
    rw [uIcc_of_le (by norm_num)] at hx
    exact le_trans (by norm_num) (h x (abs_le.2 ⟨by linarith [hx.1], hx.2⟩))
  refine ⟨L.trans R, hL.trans hR, ho, ?_, fun θ => ⟨?_, ?_, ho _ ?_⟩⟩
  · have hj : ∀ (j : Fin 2) (b : ℂ), (∀ w : ℂ, ‖w‖ ≤ 1 →
        (L.trans R) (PlanePattern.pants.plug j w) = b + (√2 / 4) • Clasper.discShrink w) →
          (L.trans R) '' (PlanePattern.pants.plug j '' ball 0 1) = ball b (1 / 4) := by
      intro j b h
      rw [image_image, ← image_ball_discShrink]
      exact image_congr fun w hw => h w (mem_ball_zero_iff.1 hw).le
    have hc : (L.trans R) '' closedBall 0 1 = closedBall 0 1 := by
      rw [← compl_inj_iff, ← image_compl_eq (L.trans R).bijective]
      refine (image_congr fun z hz => ho z ?_).trans (image_id' _)
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      exact hz.le
    rw [image_sdiff (L.trans R).injective, image_iUnion, hc, standardPants, ← hj 0 _ h0,
      ← hj 1 _ h1]
    congr 1
    ext z
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  · rw [h1 _ (Circle.norm_coe _).le, smul_discShrink_coe]
    show 1 / 2 + ((-θ : Circle) : ℂ) / 4 = 1 / 2 - (θ : ℂ) / 4
    rw [Circle.coe_neg]
    ring
  · rw [h0 _ (Circle.norm_coe _).le, smul_discShrink_coe]
    rfl
  · rw [norm_mul, Complex.norm_I, one_mul, Circle.norm_coe]

end Published3.Links.PantsPattern
