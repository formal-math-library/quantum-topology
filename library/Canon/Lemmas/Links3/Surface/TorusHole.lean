/-
The torus without an open square or a round disc about the neutral element.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.UnlinkFrobenius
import Canon.Lemmas.Surface.StandardSum
import Canon.Lemmas.Surface.TorusType
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Holes of the torus about its neutral element

The coordinate `t ↦ exp (2 i arctan t)` of the circle identifies the line with the circle without
`-1`, and the point of the parameter `t` has distance `2 |t| / √(1 + t²)` from `1`.  In two such
coordinates the points of the torus at distance less than `1` from the neutral element, in the
maximum of the distances of the two factors, form an open square.

## Main results

* `Published3.isOfType_compl_ball_one`: the torus without this square is a surface of genus one
  with one boundary circle.
-/

open Set Topology Metric

namespace Published3

/-- The coordinate `t ↦ exp (2 i arctan t)` of the circle is an open embedding of the line. -/
theorem isOpenEmbedding_exp_two_mul_arctan :
    IsOpenEmbedding fun t : ℝ => Circle.exp (2 * Real.arctan t) := by
  have h : IsOpenEmbedding Real.arctan :=
    Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  have h2 : IsOpenEmbedding fun t : ℝ => 2 * Real.arctan t :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenEmbedding.comp h
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp h2.continuous) (fun s t hst => h2.injective ?_)
    (isLocalHomeomorph_circleExp.isOpenMap.comp h2.isOpenMap)
  have harg : ∀ u : ℝ, Complex.arg (Circle.exp (2 * Real.arctan u) : ℂ) = 2 * Real.arctan u :=
    fun u => Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan u])
      (by linarith [Real.arctan_lt_pi_div_two u])
  exact (harg s).symm.trans ((congrArg (fun z : Circle => Complex.arg (z : ℂ)) hst).trans (harg t))

/-- The point `exp (i s)` of the circle, with `|s| ≤ π`, has distance at least `1` from `1` exactly
for `|s| ≥ π / 3`. -/
theorem one_le_dist_exp_one_iff {s : ℝ} (hs : |s| ≤ Real.pi) :
    1 ≤ dist (Circle.exp s) 1 ↔ Real.pi / 3 ≤ |s| := by
  have h : dist (Circle.exp s) 1 = 2 * Real.sin (|s| / 2) := by
    change dist ((Circle.exp s : Circle) : ℂ) ((1 : Circle) : ℂ) = _
    rw [dist_eq_norm, Circle.coe_exp, Circle.coe_one, mul_comm _ Complex.I,
      Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat, Real.norm_eq_abs,
      Real.abs_sin_eq_sin_abs_of_abs_le_pi, abs_div, abs_two]
    rw [abs_div, abs_two]
    linarith [abs_nonneg s]
  have h6 : (1 : ℝ) = 2 * Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
  have h0 := abs_nonneg s
  have hp := Real.pi_pos
  rw [h, h6, mul_le_mul_iff_right₀ two_pos, Real.strictMonoOn_sin.le_iff_le
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-- The square of the distance of the point `exp (2 i arctan t)` of the circle from `1` is
`4 t² / (1 + t²)`. -/
theorem dist_exp_two_mul_arctan_one_sq (t : ℝ) :
    dist (Circle.exp (2 * Real.arctan t)) 1 ^ 2 = 4 * (t ^ 2 / (1 + t ^ 2)) := by
  change dist ((Circle.exp (2 * Real.arctan t) : Circle) : ℂ) ((1 : Circle) : ℂ) ^ 2 = _
  rw [dist_eq_norm, Circle.coe_exp, Circle.coe_one, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero, norm_mul,
    Real.norm_ofNat, mul_pow, Real.norm_eq_abs, sq_abs, Real.sin_sq_arctan]
  norm_num

/-- The point `exp (2 i arctan t)` of the circle has distance less than `1` from `1` exactly for
`3 t² < 1`. -/
theorem dist_exp_two_mul_arctan_one_lt_one (t : ℝ) :
    dist (Circle.exp (2 * Real.arctan t)) 1 < 1 ↔ 3 * t ^ 2 < 1 := by
  rw [← abs_of_nonneg dist_nonneg, ← sq_lt_one_iff_abs_lt_one, dist_exp_two_mul_arctan_one_sq,
    ← mul_div_assoc, div_lt_one (by positivity)]
  constructor <;> intro h <;> linarith

/-- Every point of the circle at distance less than `1` from `1` is `exp (2 i arctan t)` for some
`t`. -/
theorem exists_exp_two_mul_arctan_eq {z : Circle} (hz : dist z 1 < 1) :
    ∃ t : ℝ, Circle.exp (2 * Real.arctan t) = z := by
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 : Complex.arg (z : ℂ) < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_
    have hz' : z = Circle.exp Real.pi := by rw [← h, Circle.exp_arg]
    rw [hz'] at hz
    change dist ((Circle.exp Real.pi : Circle) : ℂ) ((1 : Circle) : ℂ) < 1 at hz
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one, dist_eq_norm] at hz
    norm_num at hz
  refine ⟨Real.tan (Complex.arg (z : ℂ) / 2), ?_⟩
  rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

/-- The points of the torus at distance less than `1` from the neutral element, in the maximum of
the distances of the two factors, are the image of the open unit disc under an open embedding of the
plane. -/
theorem exists_isOpenEmbedding_image_ball : ∃ D : EuclideanSpace ℝ (Fin 2) → Circle × Circle,
    IsOpenEmbedding D ∧ D '' ball 0 1 = ball 1 1 := by
  set s : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋂ i, EuclideanSpace.proj (𝕜 := ℝ) i ⁻¹' ball (0 : ℝ) (√3)⁻¹ with hs
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ s ↔ ∀ i, 3 * v i ^ 2 < 1 := by
    intro v
    rw [hs, mem_iInter]
    refine forall_congr' fun i => ?_
    rw [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs,
      ← abs_of_pos (a := (√3)⁻¹) (by positivity),
      ← sq_lt_sq, inv_pow, Real.sq_sqrt (by norm_num)]
    change v i ^ 2 < 3⁻¹ ↔ _
    constructor <;> intro h <;> linarith
  have hso : IsOpen s :=
    isOpen_iInter_of_finite fun i =>
      isOpen_ball.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hsc : Convex ℝ s :=
    convex_iInter fun i =>
      (convex_ball (0 : ℝ) _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  have hsb : Bornology.IsBounded s := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, fun v hv => ?_⟩
    rw [hmem] at hv
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs]
    linarith [hv 0, hv 1]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ s := (hmem 0).2 fun i => by simp
  obtain ⟨h, h1, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hsc
    (by rw [hso.interior_eq]; exact ⟨0, h0⟩) hsb
  rw [hso.interior_eq] at h1
  have hc : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 2) =>
      (Circle.exp (2 * Real.arctan (v 0)), Circle.exp (2 * Real.arctan (v 1))) :=
    (isOpenEmbedding_exp_two_mul_arctan.prodMap isOpenEmbedding_exp_two_mul_arctan).comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
        (Homeomorph.piFinTwo fun _ => ℝ)).isOpenEmbedding
  have hD := hc.comp h.symm.isOpenEmbedding
  have himg : (fun v : EuclideanSpace ℝ (Fin 2) =>
      (Circle.exp (2 * Real.arctan (v 0)), Circle.exp (2 * Real.arctan (v 1)))) ∘ h.symm ''
        ball 0 1 =
      ball (1 : Circle × Circle) 1 := by
    ext x
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← h1] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [hmem] at hv
      change dist (Circle.exp (2 * Real.arctan (h.symm (h v) 0))) 1 < 1 ∧
        dist (Circle.exp (2 * Real.arctan (h.symm (h v) 1))) 1 < 1
      rw [h.symm_apply_apply]
      exact ⟨(dist_exp_two_mul_arctan_one_lt_one _).2 (hv 0),
        (dist_exp_two_mul_arctan_one_lt_one _).2 (hv 1)⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨a, ha⟩ := exists_exp_two_mul_arctan_eq hx0
      obtain ⟨b, hb⟩ := exists_exp_two_mul_arctan_eq hx1
      rw [← ha] at hx0
      rw [← hb] at hx1
      refine ⟨h !₂[a, b], ?_, ?_⟩
      · rw [← h1]
        refine ⟨_, (hmem _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), rfl⟩
        · exact (dist_exp_two_mul_arctan_one_lt_one a).1 hx0
        · exact (dist_exp_two_mul_arctan_one_lt_one b).1 hx1
      · change (Circle.exp (2 * Real.arctan (h.symm (h !₂[a, b]) 0)),
          Circle.exp (2 * Real.arctan (h.symm (h !₂[a, b]) 1))) = x
        rw [h.symm_apply_apply]
        exact Prod.ext ha hb
  exact ⟨_, hD, himg⟩

/-- The torus without the open square of the points at distance less than `1` from the neutral
element, in the maximum of the distances of the two factors, is a surface of genus one with one
boundary circle and no puncture. -/
theorem isOfType_compl_ball_one : Surface.IsOfType ↥(ball (1 : Circle × Circle) 1)ᶜ 1 1 0 := by
  obtain ⟨D, hD, himg⟩ := exists_isOpenEmbedding_image_ball
  rw [← himg]
  exact Surface.isOfType_compl_image_ball Surface.torusHomeomorphStandard hD

/-- The boundary of this open square in the torus is a circle. -/
theorem nonempty_frontier_ball_one_homeomorph :
    Nonempty
      (frontier (ball (1 : Circle × Circle) 1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨D, hD, himg⟩ := exists_isOpenEmbedding_image_ball
  have hcl : closure (D '' ball 0 1) = D '' closedBall 0 1 := by
    refine subset_antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 1).image hD.continuous).isClosed) ?_
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact image_closure_subset_closure_image hD.continuous
  have hfr : frontier (ball (1 : Circle × Circle) 1) = D '' sphere 0 1 := by
    rw [← himg, frontier, hcl, (hD.isOpenMap _ isOpen_ball).interior_eq, ← image_sdiff hD.injective,
      closedBall_sdiff_ball]
  rw [hfr]
  exact ⟨(hD.isEmbedding.homeomorphImage _).symm⟩

/-- The map `x ↦ x / √(1 - x²)` of the open interval from `-1` to `1` onto the line is inverse to
`t ↦ t / √(1 + t²)`. -/
theorem univUnitBall_symm_sq_div {x : ℝ} (hx : x ∈ ball (0 : ℝ) 1) :
    OpenPartialHomeomorph.univUnitBall.symm x ^ 2 /
      (1 + OpenPartialHomeomorph.univUnitBall.symm x ^ 2) = x ^ 2 := by
  have h := OpenPartialHomeomorph.univUnitBall.right_inv (x := x) hx
  generalize OpenPartialHomeomorph.univUnitBall.symm x = t at h
  rw [← h, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
  ring

/-- An identification of the plane with the open square of the coordinates `t₁`, `t₂` of the torus
that carries the open unit disc to the points at distance less than `1 / 2` from the neutral element
of `S¹ × S¹ ⊆ ℂ²`: a disc of radius `√2 / 2` in the coordinates `2 tᵢ / √(1 + tᵢ²)`. -/
noncomputable def discCoordinates :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) :=
  (OpenPartialHomeomorph.univUnitBall.trans
    ((Homeomorph.smulOfNeZero (√2 / 4) (by positivity)).trans
      ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
        (Homeomorph.piFinTwo fun _ => ℝ))).toOpenPartialHomeomorph).trans
    (OpenPartialHomeomorph.univUnitBall.symm.prod OpenPartialHomeomorph.univUnitBall.symm)

/-- The torus with a hole is a surface of genus one with one boundary circle and no puncture. -/
theorem isOfType_torusWithHole : Surface.IsOfType ↥InstantonFloer.torusWithHole 1 1 0 := by
  have hy : ∀ v : EuclideanSpace ℝ (Fin 2), ∀ i,
      √2 / 4 * (OpenPartialHomeomorph.univUnitBall v) i ∈ ball (0 : ℝ) 1 := by
    intro v i
    have h1 : ‖OpenPartialHomeomorph.univUnitBall v‖ < 1 :=
      mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v))
    have h2 := (PiLp.norm_apply_le (OpenPartialHomeomorph.univUnitBall v) i).trans h1.le
    rw [mem_ball_zero_iff, norm_mul, Real.norm_of_nonneg (by positivity)]
    have h3 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h4 := norm_nonneg (OpenPartialHomeomorph.univUnitBall v i)
    nlinarith [Real.sqrt_nonneg 2]
  have hs : discCoordinates.source = univ := by
    refine eq_univ_of_forall fun v => ?_
    rw [discCoordinates, OpenPartialHomeomorph.trans_source]
    refine ⟨?_, hy v 0, hy v 1⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, mem_univ _⟩
  have hc := (isOpenEmbedding_exp_two_mul_arctan.prodMap isOpenEmbedding_exp_two_mul_arctan).comp
    (discCoordinates.isOpenEmbedding hs)
  have hdist : ∀ v : EuclideanSpace ℝ (Fin 2),
      dist (Circle.exp (2 * Real.arctan (discCoordinates v).1)) 1 ^ 2 +
        dist (Circle.exp (2 * Real.arctan (discCoordinates v).2)) 1 ^ 2 =
      ‖v‖ ^ 2 / (2 * (1 + ‖v‖ ^ 2)) := by
    intro v
    rw [dist_exp_two_mul_arctan_one_sq, dist_exp_two_mul_arctan_one_sq]
    refine (congrArg₂ (fun a b => 4 * a + 4 * b) (univUnitBall_symm_sq_div (hy v 0))
      (univUnitBall_symm_sq_div (hy v 1))).trans ?_
    have h1 : OpenPartialHomeomorph.univUnitBall v 0 ^ 2 +
        OpenPartialHomeomorph.univUnitBall v 1 ^ 2 = ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
      have h2 := EuclideanSpace.real_norm_sq_eq (OpenPartialHomeomorph.univUnitBall v)
      rw [Fin.sum_univ_two] at h2
      rw [← h2, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow, norm_inv, inv_pow,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
      ring
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    rw [mul_comm 2, ← div_div, ← h1]
    ring
  have hlt : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 / (2 * (1 + ‖v‖ ^ 2)) < 1 / 4 ↔ ‖v‖ < 1 := by
    intro v
    rw [div_lt_iff₀ (by positivity), ← sq_lt_one_iff₀ (norm_nonneg v)]
    constructor <;> intro h <;> linarith
  have himg : (Prod.map (fun t : ℝ => Circle.exp (2 * Real.arctan t))
      (fun t : ℝ => Circle.exp (2 * Real.arctan t)) ∘ discCoordinates) '' ball 0 1 =
      InstantonFloer.torusWithHoleᶜ := by
    ext x
    have hx : x ∈ InstantonFloer.torusWithHoleᶜ ↔ dist x.1 1 ^ 2 + dist x.2 1 ^ 2 < 1 / 4 := by
      change ¬ 1 / 4 ≤ ‖(x.1 : ℂ) - 1‖ ^ 2 + ‖(x.2 : ℂ) - 1‖ ^ 2 ↔ _
      rw [not_le, ← dist_eq_norm, ← dist_eq_norm]
      rfl
    rw [hx]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hdist v).trans_lt ((hlt v).2 (mem_ball_zero_iff.1 hv))
    · intro h
      have h1 : dist x.1 1 < 1 := by
        nlinarith [sq_nonneg (dist x.2 1), dist_nonneg (x := x.1) (y := 1)]
      have h2 : dist x.2 1 < 1 := by
        nlinarith [sq_nonneg (dist x.1 1), dist_nonneg (x := x.2) (y := 1)]
      obtain ⟨a, ha⟩ := exists_exp_two_mul_arctan_eq h1
      obtain ⟨b, hb⟩ := exists_exp_two_mul_arctan_eq h2
      have hab : (a, b) ∈ discCoordinates.target := by
        rw [discCoordinates, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target]
        refine ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _, ?_⟩
        change (√2 / 4)⁻¹ • !₂[OpenPartialHomeomorph.univUnitBall a,
          OpenPartialHomeomorph.univUnitBall b] ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
        have hU : ∀ t : ℝ, OpenPartialHomeomorph.univUnitBall t ^ 2 = t ^ 2 / (1 + t ^ 2) := by
          intro t
          rw [OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul, mul_pow, inv_pow,
            Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
          ring
        rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_smul, mul_pow,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, inv_pow,
          div_pow, Real.sq_sqrt (by norm_num)]
        change _ * (OpenPartialHomeomorph.univUnitBall a ^ 2 +
          OpenPartialHomeomorph.univUnitBall b ^ 2) < 1
        rw [hU, hU]
        rw [← ha, ← hb, dist_exp_two_mul_arctan_one_sq, dist_exp_two_mul_arctan_one_sq] at h
        linarith
      have hv := discCoordinates.right_inv hab
      refine ⟨discCoordinates.symm (a, b), ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← hlt, ← hdist, hv, ha, hb]
        exact h
      · rw [Function.comp_apply, hv]
        exact Prod.ext ha hb
  rw [← compl_compl InstantonFloer.torusWithHole, ← himg]
  exact Surface.isOfType_compl_image_ball Surface.torusHomeomorphStandard hc

end Published3
