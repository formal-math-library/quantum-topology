/-
Horoballs of the hyperboloid cut out by null vectors.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.LinearRep
import Canon.Lemmas.Hyperbolic.Rigidity.HyperboloidLength

/-!
# Horoballs from null vectors

A future null vector `n` cuts the horoball of the points whose Lorentz product with `n` is less
than one.  The product is the exponential of a Busemann function, so the incidences of balls and
horoballs are read off from inequalities between Lorentz products, which is what a certificate
of a lattice with exact entries checks.

## Main definitions

* `LowDimensionalTopology.IsFutureNull`, `LowDimensionalTopology.level`, `LowDimensionalTopology.horoball`.

## Main results

* `LowDimensionalTopology.level_le_exp_mul`: the product is exponentially Lipschitz.
* `LowDimensionalTopology.lorentzProd_lt_two_of_meet`: horoballs that meet have null vectors with product
  less than two.
* `LowDimensionalTopology.exists_mem_ball_horoball`, `LowDimensionalTopology.inter_ball_nonempty`.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

variable {d : ℕ}

theorem lorentzProd_comm (z w : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : lorentzProd z w =
    lorentzProd w z := by
  rw [lorentzProd_apply, lorentzProd_apply, mul_comm, real_inner_comm]

/-- The representation keeps the Lorentz product. -/
theorem lorentzProd_linearRep (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d)
    (z w : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) :
    lorentzProd (linearRep g z) (linearRep g w) = lorentzProd z w := by
  have h : ∀ x : HalfSpaceModel d, ∀ w : (ℝ × EuclideanSpace ℝ (Fin (d + 1))), lorentzProd
      (linearRep g (hyperboloid x)) (linearRep g w) =
      lorentzProd (hyperboloid x) w := fun x =>
    LinearMap.congr_fun (LinearMap.ext_on (span_range_hyperboloid (n := d))
      (f := (lorentzProd (linearRep g (hyperboloid x))).comp (linearRep g).toLinearMap)
      (g := lorentzProd (hyperboloid x)) fun _ ⟨y, hy⟩ => by
        subst hy
        show lorentzProd (linearRep g (hyperboloid x)) (linearRep g (hyperboloid y)) = _
        rw [linearRep_hyperboloid, linearRep_hyperboloid, lorentzProd_hyperboloid,
          lorentzProd_hyperboloid, g.dist_eq])
  refine LinearMap.congr_fun (LinearMap.ext_on (span_range_hyperboloid (n := d))
    (f := (lorentzProd.flip (linearRep g w)).comp (linearRep g).toLinearMap)
    (g := lorentzProd.flip w) fun _ ⟨x, hx⟩ => ?_) z
  subst hx
  exact h x w

theorem linearRep_inv_apply (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d)
    (z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : linearRep g⁻¹ (linearRep g z) = z := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- A null vector of positive time. -/
def IsFutureNull (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : Prop := lorentzProd n n = 0 ∧ 0 < n.1

theorem IsFutureNull.norm_eq {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n) :
    ‖n.2‖ = n.1 := by
  have h := hn.1
  rw [lorentzProd_apply, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg n.2, hn.2]

/-- The Lorentz product of a point with a vector. -/
def level (x : HalfSpaceModel d) (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : ℝ := lorentzProd
    (hyperboloid x) n

theorem level_apply_linearRep (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) (x : HalfSpaceModel d)
    (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) :
    level (g x) (linearRep g n) = level x n := by
  rw [level, ← linearRep_hyperboloid, lorentzProd_linearRep, level]

theorem level_base (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : level
    (mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos) n = n.1 := by
  rw [level, hyperboloid_base, lorentzProd_apply]
  simp

theorem cosh_dist_base (y : HalfSpaceModel d) : cosh
    (dist (mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos) y) = time (coord y) := by
  rw [← lorentzProd_hyperboloid, hyperboloid_base, lorentzProd_apply]
  simp [hyperboloid, lift]

theorem norm_coord_eq_sinh (y : HalfSpaceModel d) : ‖coord y‖ = sinh
    (dist (mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos) y) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (sinh_nonneg_iff.2 dist_nonneg)).1 ?_
  rw [sinh_sq, cosh_dist_base, time_sq]
  ring

/-- Products of points with future null vectors are positive. -/
theorem IsFutureNull.level_pos {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n)
    (x : HalfSpaceModel d) : 0 < level x n := by
  rw [level, lorentzProd_apply, sub_pos]
  refine (le_abs_self _).trans_lt ((abs_real_inner_le_norm _ _).trans_lt ?_)
  rw [hn.norm_eq]
  refine mul_lt_mul_of_pos_right ?_ hn.2
  refine (Real.lt_sqrt (norm_nonneg _)).2 ?_
  simp [hyperboloid, lift]

theorem IsFutureNull.map {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n)
    (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) :
    IsFutureNull (linearRep g n) := by
  refine ⟨by rw [lorentzProd_linearRep, hn.1], ?_⟩
  rw [← level_base (linearRep g n), ← g.apply_symm_apply
      (mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos), level_apply_linearRep]
  exact hn.level_pos _

/-- The product with a null vector is exponentially Lipschitz. -/
theorem level_le_exp_mul {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n)
    (x y : HalfSpaceModel d) :
    level y n ≤ exp (dist x y) * level x n := by
  obtain ⟨a, ha⟩ := exists_isometry_apply_eq_base x
  rw [← level_apply_linearRep a y, ← level_apply_linearRep a x, ha, level_base, ← a.dist_eq, ha]
  set m := linearRep a n
  have hm : IsFutureNull m := hn.map a
  rw [level, lorentzProd_apply, ← cosh_add_sinh, ← norm_coord_eq_sinh, cosh_dist_base]
  have h1 := (abs_le.1 (abs_real_inner_le_norm (coord (a y)) m.2)).1
  rw [hm.norm_eq] at h1
  simp only [hyperboloid, lift]
  linarith

/-- The horoball of a null vector. -/
def horoball (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : Set (HalfSpaceModel d) :=
    {x | level x n < 1}

theorem mem_horoball {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} {x : HalfSpaceModel d} : x ∈
    horoball n ↔ level x n < 1 := Iff.rfl

theorem isOpen_horoball (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : IsOpen (horoball n) := by
  refine isOpen_lt ?_ continuous_const
  have h : Continuous fun x : (HalfSpaceModel d) => hyperboloid x :=
    (continuous_time.comp isModel_coord.continuous).prodMk isModel_coord.continuous
  simp only [level, lorentzProd_apply]
  exact (h.fst.mul continuous_const).sub (h.snd.inner continuous_const)

theorem convexOn_time : ConvexOn ℝ univ (time : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hv := time_pos v
  have hw := time_pos w
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  have hvw : 1 + ⟪v, w⟫ ≤ time v * time w := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_pos hv hw).le).2
    rw [mul_pow, time_sq, time_sq]
    nlinarith [real_inner_mul_inner_self_le v w, real_inner_self_eq_norm_sq v,
      real_inner_self_eq_norm_sq w, sq_nonneg (‖v‖ - ‖w‖), real_inner_le_norm v w]
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have e : (a * time v + b * time w) ^ 2 =
      a ^ 2 * time v ^ 2 + 2 * (a * b) * (time v * time w) + b ^ 2 * time w ^ 2 := by ring
  rw [e, time_sq, time_sq]
  have h1 : a ^ 2 + 2 * (a * b) + b ^ 2 = 1 := by linear_combination (a + b + 1) * hab
  nlinarith [mul_le_mul_of_nonneg_left hvw (mul_nonneg ha hb)]

theorem isPreconnected_horoball {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n) :
    IsPreconnected (horoball n) := by
  have hc : Convex ℝ {v : EuclideanSpace ℝ (Fin (d + 1)) | time v * n.1 - ⟪v, n.2⟫ < 1} := by
    intro v hv w hw a b ha hb hab
    have := convexOn_time.2 (mem_univ v) (mem_univ w) ha hb hab
    simp only [smul_eq_mul] at this
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at *
    rcases ha.lt_or_eq with ha' | rfl
    · nlinarith [mul_le_mul_of_nonneg_right this hn.2.le, mul_lt_mul_of_pos_left hv ha',
        mul_le_mul_of_nonneg_left hw.le hb]
    · simp only [zero_add] at hab
      subst hab
      simpa using hw
  have e : horoball n = isModel_coord.toHomeomorph ⁻¹' {v | time v * n.1 - ⟪v, n.2⟫ < 1} := by
    ext x
    rfl
  rw [e]
  exact (isModel_coord.toHomeomorph.isPreconnected_preimage).2 hc.isPreconnected

/-- An isometry carries horoballs to horoballs. -/
theorem image_horoball (g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d)
    (n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))) : g '' horoball n = horoball (linearRep g n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [mem_horoball, level_apply_linearRep]
  · intro hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    rwa [mem_horoball, ← level_apply_linearRep g, g.apply_symm_apply]

/-- A point deep in a horoball has a ball about it there. -/
theorem ball_subset_horoball {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n)
    {x : HalfSpaceModel d} {r : ℝ}
    (h : exp r * level x n ≤ 1) : ball x r ⊆ horoball n := fun y hy => by
  refine (level_le_exp_mul hn x y).trans_lt (lt_of_lt_of_le ?_ h)
  exact mul_lt_mul_of_pos_right (exp_lt_exp.2 (mem_ball'.1 hy)) (hn.level_pos x)

/-- A ball that meets a horoball has a centre not far from it. -/
theorem level_lt_exp_of_meet {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n)
    {x : HalfSpaceModel d} {R : ℝ}
    (h : (ball x R ∩ horoball n).Nonempty) : level x n < exp R := by
  obtain ⟨y, hy, hy'⟩ := h
  calc level x n ≤ exp (dist y x) * level y n := level_le_exp_mul hn y x
    _ < exp R * 1 := mul_lt_mul'' (exp_lt_exp.2 hy) hy' (exp_pos _).le (hn.level_pos y).le
    _ = exp R := mul_one _

/-- Horoballs that meet have null vectors of product less than two. -/
theorem lorentzProd_lt_two_of_meet {n m : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : IsFutureNull n) (hm : IsFutureNull m)
    (h : (horoball n ∩ horoball m).Nonempty) : lorentzProd n m < 2 := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨a, ha⟩ := exists_isometry_apply_eq_base x
  rw [mem_horoball, ← level_apply_linearRep a, ha, level_base] at hx hx'
  rw [← lorentzProd_linearRep a, lorentzProd_apply]
  have h1 := (abs_le.1 (abs_real_inner_le_norm (linearRep a n).2 (linearRep a m).2)).1
  rw [(hn.map a).norm_eq, (hm.map a).norm_eq] at h1
  nlinarith [(hn.map a).2, (hm.map a).2]

/-- A ball whose centre is not far from a horoball meets it. -/
theorem exists_mem_ball_horoball {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n)
    {x : HalfSpaceModel d} {R : ℝ} (hR : 0 < R)
    (h : level x n < exp R) : (ball x R ∩ horoball n).Nonempty := by
  obtain ⟨a, ha⟩ := exists_isometry_apply_eq_base x
  rw [← level_apply_linearRep a, ha, level_base] at h
  set m := linearRep a n with hmdef
  have hm : IsFutureNull m := hn.map a
  set t := (R + max 0 (log m.1)) / 2 with ht
  have hlog : log m.1 < R := by
    rwa [← exp_lt_exp, exp_log hm.2]
  have ht0 : 0 ≤ t := by positivity
  have htR : t < R := by rcases max_cases 0 (log m.1) with hc | hc <;> linarith
  have htm : m.1 * exp (-t) < 1 := by
    rw [exp_neg, mul_inv_lt_iff₀ (exp_pos _), one_mul, ← exp_log hm.2, exp_lt_exp]
    rcases max_cases 0 (log m.1) with hc | hc <;> linarith
  obtain ⟨y, hy⟩ := isModel_coord.surjective ((sinh t / m.1) • m.2)
  have hnorm : ‖coord y‖ = sinh t := by
    rw [hy, norm_smul, norm_div, Real.norm_of_nonneg (sinh_nonneg_iff.2 ht0),
      Real.norm_of_nonneg hm.2.le, hm.norm_eq, div_mul_cancel₀ _ hm.2.ne']
  have hdist : dist (mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos) y = t := sinh_injective
      ((norm_coord_eq_sinh y).symm.trans hnorm)
  refine ⟨a.symm y, ?_, ?_⟩
  · rw [mem_ball', ← a.dist_eq, ha, a.apply_symm_apply, hdist]
    exact htR
  · rw [mem_horoball, ← level_apply_linearRep a, a.apply_symm_apply, ← hmdef, level,
      lorentzProd_apply, hyperboloid, lift, ← cosh_dist_base, hdist]
    simp only [hy]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hm.norm_eq]
    calc cosh t * m.1 - sinh t / m.1 * m.1 ^ 2 = m.1 * (cosh t - sinh t) := by field_simp
      _ < 1 := by rwa [cosh_sub_sinh]

/-- Balls of one radius whose centres are nearer than twice it meet. -/
theorem inter_ball_nonempty {x y : HalfSpaceModel d} {R : ℝ} (h : dist x y < 2 * R) :
    (ball x R ∩ ball y R).Nonempty := by
  obtain ⟨γ, hγ, h0, h1⟩ := isModel_coord.exists_isometry_geodesic x y
  refine ⟨γ (dist x y / 2), ?_, ?_⟩ <;> rw [mem_ball]
  · have := hγ.dist_eq (dist x y / 2) 0
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    linarith
  · have := hγ.dist_eq (dist x y / 2) (dist x y)
    rw [h1, Real.dist_eq, abs_of_nonpos (by linarith [dist_nonneg (x := x) (y := y)])] at this
    linarith

end LowDimensionalTopology
