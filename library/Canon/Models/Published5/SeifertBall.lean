import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Knot.SeifertSurface.Sanity
import Canon.Published5.SeifertComplement
import Canon.Sutured.Basic.Sanity
import Canon.Sutured.Models.BallDrum

/-!
# The complement of a disc in the three-sphere

The unknot `x₂ = x₃ = 0` of the three-sphere bounds the half `x₂ = 0`, `x₃ ≥ 0` of a great sphere.
The half `x₃ ≥ 0` of the three-sphere is a thickening of this disc, and the other half is a ball
with one suture.

## Main results

* `lower`: the ball as the half `x₃ ≤ 0` of the three-sphere.
* `isSeifertComplement_page`: by this map the ball with one suture is the complement of the disc.
-/

open Knot.OpenBook Manifold Metric Set Sutured Sutured.Test Topology
open scoped ContDiff

noncomputable section

namespace Published5.SeifertBall

/-- The three-sphere. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The number `i` on the unit circle. -/
def up : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- The ball as the lower half of the three-sphere. -/
def lower (x : ClosedBall 3) : Sphere := Knot.stereoInv x.val

/-- The ball as the upper half of the three-sphere. -/
def upper (x : ClosedBall 3) : Sphere :=
  ⟨!₂[x.val 0, x.val 1, x.val 2, Real.sqrt (1 - ‖x.val‖ ^ 2)], by
    have h := pow_le_one₀ (n := 2) (norm_nonneg _) x.norm_val_le
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    show x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 + Real.sqrt (1 - ‖x.val‖ ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt (sub_nonneg.2 h), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring⟩

/-- The disc times an interval as a ball. -/
def ball (p : page up × Icc (-1 : ℝ) 1) : ClosedBall 3 :=
  ClosedBall.mk (drumPoint (z₁ (p.1 : Sphere), -p.2)) (norm_drumPoint_le (norm_z₁_le _)
    (by rw [abs_neg]; exact abs_le.2 p.2.2))

/-- The thickening of the disc. -/
def thick (p : page up × Icc (-1 : ℝ) 1) : Sphere := upper (ball p)

theorem continuous_upper : Continuous upper := by
  have h := ClosedBall.continuous_val (n := 3)
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

theorem continuous_drumPoint : Continuous drumPoint := by
  have h : Continuous fun p : ℂ × ℝ => (Real.sqrt (1 + p.2 ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun p => (Real.sqrt_pos.2 (by positivity)).ne'
  refine h.smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

theorem continuous_thick : Continuous thick := by
  have h := continuous_z₁
  exact continuous_upper.comp (Continuous.subtype_mk (continuous_drumPoint.comp (by fun_prop)) _)

theorem upper_injective : Function.Injective upper := fun x y h => by
  have h (i : Fin 4) := congrArg (fun z : Sphere => (z : EuclideanSpace ℝ (Fin 4)) i) h
  refine ClosedBall.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h 0, h 1, h 2]

theorem sq_add_sq (y : Sphere) : (y : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
    (y : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  rw [← Fin.sum_univ_four fun i => (y : EuclideanSpace ℝ (Fin 4)) i ^ 2,
    ← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 y.2, one_pow]

theorem range_upper : range upper = {x : Sphere | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} := by
  refine subset_antisymm (range_subset_iff.2 fun x => Real.sqrt_nonneg _) fun y hy => ?_
  have h1 := sq_add_sq y
  set v : EuclideanSpace ℝ (Fin 3) := !₂[(y : EuclideanSpace ℝ (Fin 4)) 0,
    (y : EuclideanSpace ℝ (Fin 4)) 1, (y : EuclideanSpace ℝ (Fin 4)) 2] with hv
  have h2 : ‖v‖ ^ 2 = 1 - (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [hv, PiLp.toLp_apply, Matrix.cons_val]
    linarith
  refine ⟨ClosedBall.mk v ((sq_le_one_iff₀ (norm_nonneg v)).1 (h2.trans_le (by nlinarith))),
    Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i
  · rfl
  · rfl
  · rfl
  · show Real.sqrt (1 - ‖v‖ ^ 2) = _
    rw [h2, sub_sub_cancel, Real.sqrt_sq hy]
    rfl

theorem range_lower : range lower = {x : Sphere | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} := by
  have key (x : EuclideanSpace ℝ (Fin 3)) :
      (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0 ↔ ‖x‖ ≤ 1 := by
    rw [Knot.stereoInv_apply]
    show (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) ≤ 0 ↔ _
    rw [div_le_iff₀ (by positivity), zero_mul, sub_nonpos, sq_le_one_iff₀ (norm_nonneg x)]
  refine subset_antisymm (range_subset_iff.2 fun x => (key _).2 x.norm_val_le) fun y hy => ?_
  have h1 := Knot.stereoInv_stereoProj (mem_sphere_zero_iff_norm.1 y.2)
    (ne_of_lt (lt_of_le_of_lt hy one_pos))
  exact ⟨ClosedBall.mk (Knot.stereoProj y) ((key _).1 (by rwa [h1])), Subtype.ext h1⟩

theorem interior_upper : interior {x : Sphere | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} =
    {x : Sphere | 0 < (x : EuclideanSpace ℝ (Fin 4)) 3} := by
  have h3 : Continuous fun x : Sphere => (x : EuclideanSpace ℝ (Fin 4)) 3 := by fun_prop
  refine subset_antisymm (fun x hx => ?_) (interior_maximal
    (fun x (hx : 0 < (x : EuclideanSpace ℝ (Fin 4)) 3) => hx.le)
    (isOpen_lt continuous_const h3))
  have hx0 : x ∈ {x : Sphere | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} := interior_subset hx
  refine lt_of_le_of_ne (a := (0 : ℝ)) hx0 fun h0 => ?_
  have h1 := sq_add_sq x
  let c (t : ℝ) : Sphere := ⟨!₂[Real.cos t * (x : EuclideanSpace ℝ (Fin 4)) 0,
    Real.cos t * (x : EuclideanSpace ℝ (Fin 4)) 1, Real.cos t * (x : EuclideanSpace ℝ (Fin 4)) 2,
    -Real.sin t], by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp only [Matrix.cons_val]
      rw [← h0] at h1
      linear_combination Real.cos t ^ 2 * h1 + Real.sin_sq_add_cos_sq t⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  have hc0 : c 0 = x := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [c, ← h0])
  have h2 := (hc.tendsto 0).eventually (hc0.symm ▸ isOpen_interior.mem_nhds hx)
  obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have h4 : c t ∈ {x : Sphere | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} := interior_subset ht
  have h5 : 0 ≤ -Real.sin t := h4
  linarith [Real.sin_pos_of_pos_of_lt_pi ht0.1 ht0.2]

/-- The disc is the middle of its thickening. -/
theorem thick_zero (x : page up) : thick (x, ⟨0, by norm_num⟩) = x := by
  refine Eq.trans (Subtype.ext (PiLp.ext fun i => ?_)) (lift_z₁ x.2)
  have h : (ball (x, ⟨0, by norm_num⟩)).val =
      !₂[(z₁ (x : Sphere)).re, (z₁ (x : Sphere)).im, 0] := by
    simp [ball, drumPoint]
  have hn : ‖(ball (x, ⟨0, by norm_num⟩)).val‖ ^ 2 = ‖z₁ (x : Sphere)‖ ^ 2 := by
    rw [h, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Matrix.cons_val]
    ring
  fin_cases i
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  · refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h).trans ?_
    simp [lift, pt, up]
  · refine (congrArg (fun r => Real.sqrt (1 - r)) hn).trans ?_
    simp [lift, pt, up, rad]

theorem eq_of_z₁_eq {x y : page up} (h : z₁ (x : Sphere) = z₁ (y : Sphere)) : x = y :=
  Subtype.ext <| (lift_z₁ x.2).symm.trans <|
    (congrArg (lift up) (Subtype.ext h)).trans (lift_z₁ y.2)

theorem drumCoord_ball (p : page up × Icc (-1 : ℝ) 1) :
    drumCoord (ball p).val = (z₁ (p.1 : Sphere), -(p.2 : ℝ)) :=
  drumCoord_drumPoint (norm_z₁_le _) (by rw [abs_neg]; exact abs_le.2 p.2.2)

theorem thick_injective : Function.Injective thick := fun p q h => by
  have h1 := (drumCoord_ball p).symm.trans
    ((congrArg (fun x : ClosedBall 3 => drumCoord x.val) (upper_injective h)).trans
      (drumCoord_ball q))
  exact Prod.ext (eq_of_z₁_eq (congrArg Prod.fst h1))
    (Subtype.ext (neg_injective (congrArg Prod.snd h1)))

/-- Every point of the upper half belongs to the thickening. -/
theorem exists_thick_eq (x : ClosedBall 3) : ∃ p, thick p = upper x ∧
    z₁ (p.1 : Sphere) = drumBase x.val ∧ (p.2 : ℝ) = -drumHeight x.val := by
  have h1 := norm_drumBase_le x.norm_val_le
  have h2 := abs_le.1 (abs_drumHeight_le x.norm_val_le)
  refine ⟨(⟨lift up ⟨drumBase x.val, mem_closedBall_zero_iff.2 h1⟩, lift_mem_page _ _⟩,
    ⟨-drumHeight x.val, by constructor <;> linarith⟩), congrArg upper (ClosedBall.ext ?_),
    z₁_lift _ _, rfl⟩
  simp only [ball, ClosedBall.val_mk, z₁_lift, neg_neg]
  exact drumPoint_drumCoord x.norm_val_le

theorem range_thick : range thick = {x : Sphere | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} := by
  rw [← range_upper]
  refine subset_antisymm (range_subset_iff.2 fun p => mem_range_self _)
    (range_subset_iff.2 fun x => ?_)
  obtain ⟨p, hp, -⟩ := exists_thick_eq x
  exact ⟨p, hp⟩

/-- On the boundary the two maps of the ball agree. -/
theorem upper_eq_lower {x : ClosedBall 3} (hx : ‖x.val‖ = 1) : upper x = lower x := by
  refine Subtype.ext ((PiLp.ext fun i => ?_).trans (Knot.stereoInv_of_norm_eq_one hx).symm)
  fin_cases i <;> simp [upper, hx]

/-- The two caps are the two ends of the thickening. -/
theorem lower_image_cap {σ : ℝ} (hσ : σ ^ 2 = 1) :
    lower '' cap σ = thick '' {p | (p.2 : ℝ) = -σ} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, -, h2⟩ := exists_thick_eq x
    exact ⟨p, h2.trans (congrArg _ ((drumHeight_eq_iff_mem_cap hσ x).2 hx)),
      hp.trans (upper_eq_lower hx.1)⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h := (drumHeight_eq_iff_mem_cap hσ (ball p)).1
      ((congrArg Prod.snd (drumCoord_ball p)).trans (neg_eq_iff_eq_neg.2 hp))
    exact ⟨_, h, (upper_eq_lower h.1).symm⟩

/-- The band is the side of the thickening. -/
theorem lower_image_annuli : lower '' ballSutured.annuli =
    thick '' {p | (p.1 : Sphere) ∈ Knot.unknot.toSphere.carrier} := by
  rw [← compl_compl Knot.unknot.toSphere.carrier, compl_carrier_unknot_toSphere, compl_compl]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, ⟨c, s⟩, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, h1, -⟩ := exists_thick_eq (band (c, s))
    refine ⟨p, mem_axis_iff_norm_z₁.2 ?_, hp.trans (upper_eq_lower (norm_bandPoint _))⟩
    have h2 : drumCoord (band (c, s)).val = ((c : ℂ), s) := by
      rw [← drumCoord_drumPoint (p := ((c : ℂ), s)) (Circle.norm_coe c).le (abs_le.2 hs)]
      exact congrArg drumCoord drumPoint_of_norm_eq_one.symm
    rw [h1, show drumBase (band (c, s)).val = c from congrArg Prod.fst h2, Circle.norm_coe]
  · rintro _ ⟨p, hp, rfl⟩
    let c : Circle := ⟨z₁ (p.1 : Sphere), mem_sphere_zero_iff_norm.2 (mem_axis_iff_norm_z₁.1 hp)⟩
    have h : band (c, -p.2) = ball p := ClosedBall.ext drumPoint_of_norm_eq_one.symm
    refine ⟨ball p, mem_iUnion.2 ⟨⟨0, one_pos⟩, (c, -p.2), ⟨?_, ?_⟩, h⟩, (upper_eq_lower ?_).symm⟩
    · exact neg_le_neg p.2.2.2
    · exact neg_le.1 p.2.2.1
    · exact h ▸ norm_bandPoint _

/-- By the map `lower` the ball with one suture is the complement of the disc. -/
theorem isSeifertComplement_page : IsSeifertComplement (sphereOrientation 3) Knot.unknot.toSphere
    (page up) ballSutured lower where
  contMDiff := Knot.contMDiff_stereoInv.comp ClosedBall.contMDiff_val
  injective x y h := ClosedBall.ext (Knot.stereoInv_injective h)
  preserves x := (Knot.preserves_stereoInv _).comp (ClosedBall.preserves_val x)
    (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
    (ClosedBall.contMDiff_val.mdifferentiable (by simp) x)
  exists_thickening := by
    have : CompactSpace (page up) := (pageHomeomorph up).symm.compactSpace
    refine ⟨thick, (continuous_thick.isClosedEmbedding thick_injective).isEmbedding, thick_zero,
      ?_, lower_image_annuli, lower_image_cap (one_pow 2),
      (lower_image_cap (σ := -1) (by norm_num)).trans (by rw [neg_neg])⟩
    rw [range_thick, interior_upper, range_lower]
    ext x
    simp
  exists_equiv := ⟨Equiv.refl _, fun i => ⟨id, continuous_id, strictMono_id, fun t => by
    obtain rfl : i = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg Knot.stereoInv ((suture_ballSutured_val _).trans (by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl))⟩⟩
  tori_eq_empty := rfl
  isSeifertSurface := Knot.SeifertSurfaceSanity.isSeifertSurface_of_knot (isSeifertSurface_page up)

end Published5.SeifertBall
