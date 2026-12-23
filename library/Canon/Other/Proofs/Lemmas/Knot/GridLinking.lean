import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.GridPolygon
import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom

/-!
# The linking of a grid square with a dual square

The solid angle of the dual square of an edge turns, around each grid square, once for each time
the square runs along the edge. The basic pair is deformed to two once-linked round circles.
-/

noncomputable section

open Set Real
open scoped Topology

namespace Canon.GridPolygon

open GridChains GaussIntegral HopfPair

variable {γ δ δ' : ℝ → E3}

/-- The solid angle of a loop has a lift along a disjoint loop that changes by the linking
number. -/
theorem exists_lift_solidAngle (h : AreDisjointLoops γ δ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, (θ t : AddCircle (1 : ℝ)) = solidAngle γ (δ t)) ∧
      θ 1 - θ 0 = linkingNumber h := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (solidAngle γ (δ 0))
  have hJ := continuous_inner_integral h.contDiff_left h.contDiff_right h.apply_ne
  refine ⟨fun t => c + (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, density γ δ s u) / (4 * π),
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b => hJ.intervalIntegrable a b) 0).div_const _), fun t => ?_, ?_⟩
  · rw [solidAngle_comp_loop h t, AddCircle.coe_add]
    exact congrArg (· + _) hc
  · simp only [intervalIntegral.integral_same, zero_div, add_zero, add_sub_cancel_left]
    rw [linkingNumber_cast h, gaussLinkingIntegral_eq_density, div_eq_inv_mul]

/-- Linking numbers do not change along a deformation of one loop off the other. -/
theorem linkingNumber_eq_of_deformation (h : AreDisjointLoops γ δ) (h' : AreDisjointLoops γ δ')
    {H : ℝ → ℝ → E3} (hH : Continuous (Function.uncurry H)) (hp : ∀ u, H u 1 = H u 0)
    (h0 : ∀ t, H 0 t = δ t) (h1 : ∀ t, H 1 t = δ' t) (hne : ∀ u t s, γ s ≠ H u t) :
    linkingNumber h = linkingNumber h' := by
  obtain ⟨θ, hθ, hθl, hθd⟩ := exists_lift_solidAngle h
  obtain ⟨η, hη, hηl, hηd⟩ := exists_lift_solidAngle h'
  have hc : Continuous (Function.uncurry fun u t => solidAngle γ (H u t)) :=
    continuous_iff_continuousAt.2 fun p =>
      (continuousAt_solidAngle h.contDiff_left h.periodic_left
        (fun s => hne p.1 p.2 s)).comp_of_eq (f := Function.uncurry H) hH.continuousAt rfl
  have := lift_sub_eq_of_homotopy (G := fun u t => solidAngle γ (H u t)) hc
    (fun u => by rw [hp]) hθ hη (fun t => by rw [h0]; exact hθl t) fun t => by rw [h1]; exact hηl t
  rw [hθd, hηd] at this
  exact_mod_cast this

/-- Linking numbers agree when the straight segments between corresponding points avoid the
other loop. -/
theorem linkingNumber_eq_of_segments (h : AreDisjointLoops γ δ) (h' : AreDisjointLoops γ δ')
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t s, γ s ≠ (1 - u) • δ t + u • δ' t) :
    linkingNumber h = linkingNumber h' := by
  have hd := h.contDiff_right.continuous
  have hd' := h'.contDiff_right.continuous
  refine linkingNumber_eq_of_deformation h h'
    (H := fun u t => (1 - max 0 (min 1 u)) • δ t + max 0 (min 1 u) • δ' t) (by fun_prop)
    (fun u => ?_) (fun t => by simp) (fun t => by simp) fun u t s =>
      hne _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ t s
  rw [show δ 1 = δ 0 by simpa using h.periodic_right 0,
    show δ' 1 = δ' 0 by simpa using h'.periodic_right 0]

/-- A shift of the parameter of one loop. -/
theorem areDisjointLoops_shift (h : AreDisjointLoops γ δ) (c : ℝ) :
    AreDisjointLoops γ fun t => δ (t + c) :=
  ⟨h.contDiff_left, h.contDiff_right.comp (contDiff_id.add contDiff_const), h.periodic_left,
    fun t => by show δ (t + 1 + c) = δ (t + c); rw [add_right_comm]; exact h.periodic_right _,
    fun s t => h.apply_ne s _⟩

theorem linkingNumber_shift (h : AreDisjointLoops γ δ) (c : ℝ) :
    linkingNumber (areDisjointLoops_shift h c) = linkingNumber h :=
  (linkingNumber_eq_of_deformation h (areDisjointLoops_shift h c)
    (H := fun u t => δ (t + u * c)) (h.contDiff_right.continuous.comp (by fun_prop))
    (fun u => by rw [show (1 : ℝ) + u * c = u * c + 1 by ring, h.periodic_right]; simp)
    (fun t => by simp) (fun t => by simp) fun u t s => h.apply_ne s _).symm

/-! ### Quadrilaterals -/

/-- Four corners, repeated. -/
def quadCorner (a b c d : E3) (n : ℤ) : E3 :=
  if n % 4 = 0 then a else if n % 4 = 1 then b else if n % 4 = 2 then c else d

/-- The smoothed quadrilateral with the given corners. -/
def quad (a b c d : E3) : ℝ → E3 := polygon 4 (quadCorner a b c d)

theorem periodic_quadCorner (a b c d : E3) : Function.Periodic (quadCorner a b c d) (4 : ℕ) :=
  fun n => by simp [quadCorner, Int.add_emod_right]

theorem contDiff_quad (a b c d : E3) : ContDiff ℝ 1 (quad a b c d) := contDiff_polygon _ _

theorem periodic_quad (a b c d : E3) : Function.Periodic (quad a b c d) 1 :=
  periodic_polygon (periodic_quadCorner a b c d)

/-- Every point of a quadrilateral is on one of its sides, at the parameters of that side. -/
theorem quad_cases (a b c d : E3) (t : ℝ) : ∃ (n : ℤ) (r : ℝ) (j : Fin 4), r ∈ Icc (0 : ℝ) 1 ∧
    t = n + (((j : ℕ) : ℝ) + r) / 4 ∧
    quad a b c d t ∈ segment ℝ (![a, b, c, d] j) (![b, c, d, a] j) := by
  set m := ⌊(4 : ℝ) * t⌋ with hm
  have h0 := Int.emod_nonneg m (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 4)
  refine ⟨m / 4, Int.fract ((4 : ℝ) * t), ⟨(m % 4).toNat, by omega⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, ?_⟩
  · have e : ((m % 4).toNat : ℝ) = ((m % 4 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have e' : (((4 * (m / 4) + m % 4 : ℤ)) : ℝ) = m := by rw [Int.mul_ediv_add_emod]
    push_cast at e'
    simp only [e, Int.fract, ← hm]
    linarith
  · have hmem : quad a b c d t ∈ segment ℝ (quadCorner a b c d m) (quadCorner a b c d (m + 1)) := by
      simpa [quad, hm] using polygon_mem 4 (quadCorner a b c d) t
    have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases this with e | e | e | e <;>
    · simp only [quadCorner, e, Int.add_emod m 1 4] at hmem
      norm_num at hmem
      simpa [e] using hmem

/-- The coordinates of a point of a segment lie between those of its ends. -/
theorem coord_mem_of_segment {a b x : E3} (h : x ∈ segment ℝ a b) (i : Fin 3) :
    x i ∈ uIcc (a i) (b i) := by
  have := image_segment ℝ (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap a b
  rw [← segment_eq_uIcc]
  exact this.le ⟨x, h, rfl⟩

/-- The upright model square, once linked with the horizontal unit circle. -/
def uprightSquare : ℝ → E3 := quad !₂[0, 0, -1] !₂[0, 0, 1] !₂[2, 0, 1] !₂[2, 0, -1]

/-- The flat model square, run clockwise. -/
def flatSquare : ℝ → E3 := quad !₂[-1, -1, 0] !₂[-1, 1, 0] !₂[1, 1, 0] !₂[1, -1, 0]

theorem cos_pos_of_small {x : ℝ} (hx : |x| ≤ 1 / 8) : 0 < cos (2 * π * x) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [abs_le.1 hx, pi_pos], by nlinarith [abs_le.1 hx, pi_pos]⟩

theorem uprightSquare_coords (t : ℝ) : uprightSquare t 1 = 0 ∧
    (uprightSquare t 2 = 0 → uprightSquare t 0 = 0 ∨ uprightSquare t 0 = 2) := by
  obtain ⟨n, r, j, -, -, hm⟩ := quad_cases !₂[(0 : ℝ), 0, -1] !₂[0, 0, 1] !₂[2, 0, 1] !₂[2, 0, -1] t
  have h := coord_mem_of_segment hm
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases j <;> simp at h0 h1 h2 <;> exact ⟨h1, fun e => by simp_all [uprightSquare]⟩

theorem flatSquare_coords (t : ℝ) : flatSquare t 2 = 0 ∧ |flatSquare t 0| ≤ 1 := by
  obtain ⟨n, r, j, -, -, hm⟩ := quad_cases
    !₂[(-1 : ℝ), -1, 0] !₂[-1, 1, 0] !₂[1, 1, 0] !₂[1, -1, 0] t
  have h := coord_mem_of_segment hm
  have h0 := h 0
  have h2 := h 2
  fin_cases j <;> simp at h0 h2 <;> refine ⟨h2, abs_le.2 ?_⟩ <;>
    simp_all [flatSquare]

theorem areDisjointLoops_squares : AreDisjointLoops uprightSquare flatSquare :=
  ⟨contDiff_quad _ _ _ _, contDiff_quad _ _ _ _, periodic_quad _ _ _ _, periodic_quad _ _ _ _,
    fun s t h => by
    obtain ⟨h2, h0⟩ := flatSquare_coords t
    obtain ⟨h1, hx⟩ := uprightSquare_coords s
    rw [← h] at h2 h0
    rcases hx h2 with e | e
    · obtain ⟨n, r, j, -, -, hm⟩ :=
        quad_cases !₂[(-1 : ℝ), -1, 0] !₂[-1, 1, 0] !₂[1, 1, 0] !₂[1, -1, 0] t
      rw [← flatSquare, ← h] at hm
      have c0 := coord_mem_of_segment hm 0
      have c1 := coord_mem_of_segment hm 1
      rw [e] at c0
      rw [h1] at c1
      fin_cases j <;> simp at c0 c1
    · rw [e] at h0; norm_num at h0⟩

theorem areDisjointLoops_circle_upright : AreDisjointLoops horizontalCircle uprightSquare :=
  ⟨contDiff_horizontalCircle, contDiff_quad _ _ _ _, periodic_horizontalCircle,
    periodic_quad _ _ _ _, fun s t h => by
    obtain ⟨h1, hx⟩ := uprightSquare_coords t
    rw [← h] at h1 hx
    have := sin_sq_add_cos_sq (2 * π * s)
    simp [horizontalCircle] at h1 hx
    rcases hx with e | e <;> norm_num [h1, e] at this⟩

/-- The flat and the upright square are once linked. -/
theorem linkingNumber_squares : linkingNumber areDisjointLoops_squares = -1 := by
  have hVH : AreDisjointLoops horizontalCircle verticalCircle :=
    ⟨contDiff_horizontalCircle, contDiff_verticalCircle, periodic_horizontalCircle,
      periodic_verticalCircle, horizontalCircle_ne_verticalCircle⟩
  have hone : linkingNumber hVH = 1 := linkingNumber_eq_of_eq_intCast hVH (by
    rw [gaussLinkingIntegral_eq_density, HopfPair.integral_density]
    field_simp
    norm_num)
  have hstep1 : linkingNumber areDisjointLoops_circle_upright = 1 := by
    rw [← hone, ← linkingNumber_shift hVH (-1 / 8)]
    refine linkingNumber_eq_of_segments _ _ fun u hu t s hst => ?_
    obtain ⟨n, r, j, hr, ht, hm⟩ :=
      quad_cases !₂[(0 : ℝ), 0, -1] !₂[0, 0, 1] !₂[2, 0, 1] !₂[2, 0, -1] t
    rw [← uprightSquare] at hm
    have e0 := congrArg (fun x : E3 => x 0) hst
    have e1 := congrArg (fun x : E3 => x 1) hst
    have e2 := congrArg (fun x : E3 => x 2) hst
    have hy : uprightSquare t 1 = 0 := (uprightSquare_coords t).1
    simp [horizontalCircle, verticalCircle, hy] at e0 e1 e2
    have hs := sin_sq_add_cos_sq (2 * π * s)
    rw [e1] at hs
    have hc : cos (2 * π * s) ^ 2 = 1 := by linarith
    have hx : |r / 4 - 1 / 8| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hcos := cos_pos_of_small hx
    have hcle := cos_le_one (2 * π * (t + -1 / 8))
    have c0 := coord_mem_of_segment hm 0
    have c2 := coord_mem_of_segment hm 2
    have harg : 2 * π * (t + -1 / 8) =
        2 * π * (r / 4 - 1 / 8) + ((j : ℕ) : ℝ) * (π / 2) + n * (2 * π) := by rw [ht]; ring
    rw [harg, cos_add_int_mul_two_pi] at e0 hcle
    rw [harg, sin_add_int_mul_two_pi] at e2
    generalize 2 * π * (r / 4 - 1 / 8) = α at e0 e2 hcle hcos
    fin_cases j
    · simp at e0 c0 hcle
      rw [c0] at e0
      rcases sq_eq_one_iff.1 hc with e | e <;> rw [e] at e0
      · (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
      · (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
    · simp [sin_add_pi_div_two] at e2 c2
      rw [c2] at e2
      (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
    · simp [show (2 : ℝ) * (π / 2) = π by ring] at e0 c0
      rw [c0] at e0
      rcases sq_eq_one_iff.1 hc with e | e <;> rw [e] at e0 <;>
        (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
    · simp [show (3 : ℝ) * (π / 2) = π / 2 + π by ring, ← add_assoc, sin_add_pi_div_two] at e2 c2
      rw [c2] at e2
      (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
  have hUH := areDisjointLoops_circle_upright.symm
  have hstep2 : linkingNumber hUH = 1 := by
    rw [← hstep1, linkingNumber_comm areDisjointLoops_circle_upright]
  have hneg := linkingNumber_comp_neg_right hUH
  have hrev : AreDisjointLoops uprightSquare fun t => horizontalCircle (-t) := hUH.comp_neg_right
  rw [hstep2] at hneg
  rw [← hneg, ← linkingNumber_shift hrev (-5 / 8)]
  refine linkingNumber_eq_of_segments _ _ fun u hu t s hst => ?_
  obtain ⟨n, r, j, hr, ht, hm⟩ :=
    quad_cases !₂[(-1 : ℝ), -1, 0] !₂[-1, 1, 0] !₂[1, 1, 0] !₂[1, -1, 0] t
  rw [← flatSquare] at hm
  obtain ⟨hy, hx2⟩ := uprightSquare_coords s
  have e0 := congrArg (fun x : E3 => x 0) hst
  have e1 := congrArg (fun x : E3 => x 1) hst
  have e2 := congrArg (fun x : E3 => x 2) hst
  simp [horizontalCircle, hy, (flatSquare_coords t).1] at e0 e1 e2
  have hxs := hx2 e2
  have hcos := cos_pos_of_small (x := 1 / 8 - r / 4)
    (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have harg : 2 * π * (5 / 8 - t) =
      2 * π * (1 / 8 - r / 4) + π - ((j : ℕ) : ℝ) * (π / 2) - n * (2 * π) := by rw [ht]; ring
  have hr' : 2 * π * (-(-5 / 8) + -t) = 2 * π * (5 / 8 - t) := by ring
  simp only [hr', harg, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi] at e0 e1
  have c0 := coord_mem_of_segment hm 0
  have c1 := coord_mem_of_segment hm 1
  have hcl := cos_le_one (2 * π * (1 / 8 - r / 4))
  generalize 2 * π * (1 / 8 - r / 4) = α at e0 e1 hcos hcl
  fin_cases j
  · simp at e0 c0
    rw [c0] at e0
    rcases hxs with e | e <;> rw [e] at e0 <;>
        (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
  · simp [show ∀ x : ℝ, x + π - π / 2 = x + π / 2 from fun x => by ring,
      sin_add_pi_div_two] at e1 c1
    rw [c1] at e1
    (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
  · simp [show ∀ x : ℝ, x + π - 2 * (π / 2) = x from fun x => by ring] at e0 c0
    rw [c0] at e0
    rcases hxs with e | e <;> rw [e] at e0 <;>
        (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])
  · simp [show ∀ x : ℝ, x + π - 3 * (π / 2) = x - π / 2 from fun x => by ring,
      sin_sub_pi_div_two] at e1 c1
    rw [c1] at e1
    (rcases hu.1.eq_or_lt with rfl | hu0 <;> [linarith; nlinarith [hu.2, mul_pos hu0 hcos]])

/-! ### Placing the model -/

/-- Scaling with a cyclic change of the coordinates. -/
def cycleScale (r : ℝ) (k : Fin 3) : E3 →L[ℝ] E3 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun a =>
      r • (EuclideanSpace.proj (𝕜 := ℝ) (a + k)).toLinearMap)).toContinuousLinearMap

theorem cycleScale_apply (r : ℝ) (k : Fin 3) (x : E3) (a : Fin 3) :
    cycleScale r k x a = r * x (a + k) := rfl

/-- Scaling, cyclic changes of coordinates and translations keep the Gauss integral. -/
theorem gaussLinkingIntegral_cycleScale {r : ℝ} (hr : 0 < r) (k : Fin 3) (b : E3)
    (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) :
    gaussLinkingIntegral (fun s => cycleScale r k (γ s) + b) (fun t => cycleScale r k (δ t) + b) =
      gaussLinkingIntegral γ δ := by
  have hd : ∀ {c : ℝ → E3}, Differentiable ℝ c → ∀ t,
      deriv (fun s => cycleScale r k (c s) + b) t = cycleScale r k (deriv c t) := fun hc t =>
    (((cycleScale r k).hasFDerivAt.comp_hasDerivAt t (hc t).hasDerivAt).add_const b).deriv
  have hdet : ∀ p q w : E3, (Matrix.of ![(cycleScale r k p).ofLp, (cycleScale r k q).ofLp,
      (cycleScale r k w).ofLp]).det = r ^ 3 * (Matrix.of ![p.ofLp, q.ofLp, w.ofLp]).det := by
    intro p q w
    fin_cases k <;> simp [Matrix.det_fin_three, cycleScale_apply] <;> ring
  have hnorm : ∀ w : E3, ‖cycleScale r k w‖ = r * ‖w‖ := fun w => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hr.le,
      ← Real.sqrt_mul (sq_nonneg r)]
    congr 1
    fin_cases k <;> simp [Fin.sum_univ_three, cycleScale_apply, sq_abs, Real.sqrt_sq hr.le,
      mul_pow] <;> ring
  unfold gaussLinkingIntegral
  congr 1
  refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun s _ => ?_
  simp only
  rw [hd hγ, hd hδ, add_sub_add_right_eq_sub, ← map_sub, hdet, hnorm, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 3 hr.ne')]

theorem cycleScale_quad (r : ℝ) (k : Fin 3) (o a b c d : E3) (t : ℝ) :
    cycleScale r k (quad a b c d t) + o = quad (cycleScale r k a + o) (cycleScale r k b + o)
      (cycleScale r k c + o) (cycleScale r k d + o) t := by
  rw [quad, quad, show cycleScale r k (polygon 4 (quadCorner a b c d) t) + o =
    (cycleScale r k).toLinearMap (polygon 4 (quadCorner a b c d) t) + o from rfl, map_polygon]
  congr 1
  funext n
  simp only [quadCorner]
  split_ifs <;> rfl

theorem cycleScale_injective {r : ℝ} (hr : r ≠ 0) (k : Fin 3) :
    Function.Injective (cycleScale r k) := fun x y h => by
  ext a
  have := congrArg (fun z : E3 => z (a - k)) h
  simp only [cycleScale_apply, sub_add_cancel] at this
  exact mul_left_cancel₀ hr this

/-- The loop of the dual square of an edge. -/
def dualLoop (h : ℝ) (e : Edge) : ℝ → E3 :=
  quad (dualPoint h (e.1 - step (e.2 + 1) - step (e.2 + 2))) (dualPoint h (e.1 - step (e.2 + 2)))
    (dualPoint h e.1) (dualPoint h (e.1 - step (e.2 + 1)))

/-- The turn of a map to `ℝ / ℤ` along an edge of the grid. -/
def gridTurn (f : E3 → AddCircle (1 : ℝ)) (h : ℝ) (e : Edge) : ℝ :=
  segTurn f (gridPoint h e.1) (gridPoint h (e.1 + step e.2))

variable {h : ℝ}

theorem dualSeg_coord {c : Fin 3 → ℤ} {a : Fin 3} {x : E3}
    (hx : x ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step a))) {b : Fin 3} (hb : b ≠ a) :
    x b = h * (c b + 1 / 2) := by
  have := coord_mem_of_segment hx b
  simpa [step, Pi.single_eq_of_ne hb] using this

theorem dualSeg_coord_self (hh : 0 < h) {c : Fin 3 → ℤ} {a : Fin 3} {x : E3}
    (hx : x ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step a))) :
    x a ∈ Icc (h * (c a + 1 / 2)) (h * (c a + 3 / 2)) := by
  have := coord_mem_of_segment hx a
  simp only [step, dualPoint_apply, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one]
    at this
  rwa [uIcc_of_le (by nlinarith), show (c a : ℝ) + 1 + 1 / 2 = c a + 3 / 2 by ring] at this

theorem gridSeg_coord {v : Fin 3 → ℤ} {i : Fin 3} {x : E3}
    (hx : x ∈ segment ℝ (gridPoint h v) (gridPoint h (v + step i))) {b : Fin 3} (hb : b ≠ i) :
    x b = h * v b := by
  have := coord_mem_of_segment hx b
  simpa [step, Pi.single_eq_of_ne hb] using this

/-- Edges of the grid and of the dual grid do not meet. -/
theorem gridSeg_ne_dualSeg (hh : 0 < h) {v c : Fin 3 → ℤ} {i a : Fin 3} {x : E3}
    (hx : x ∈ segment ℝ (gridPoint h v) (gridPoint h (v + step i))) :
    x ∉ segment ℝ (dualPoint h c) (dualPoint h (c + step a)) := fun hx' => by
  obtain ⟨b, hbi, hba⟩ : ∃ b : Fin 3, b ≠ i ∧ b ≠ a := by
    clear * - ; revert i a; decide
  have e := (gridSeg_coord hx hbi).symm.trans (dualSeg_coord hx' hba)
  have e' : ((2 * v b : ℤ) : ℝ) = ((2 * c b + 1 : ℤ) : ℝ) := by
    push_cast
    have := mul_left_cancel₀ hh.ne' e
    linarith
  have : 2 * v b = 2 * c b + 1 := by exact_mod_cast e'
  omega

/-- The filled square at `v` with normal axis `a`. -/
def squareBox (h : ℝ) (v : Fin 3 → ℤ) (a : Fin 3) : Set E3 :=
  {x | x a = h * v a ∧ ∀ b, b ≠ a → x b ∈ Icc (h * v b) (h * (v b + 1))}

theorem convex_squareBox (h : ℝ) (v : Fin 3 → ℤ) (a : Fin 3) : Convex ℝ (squareBox h v a) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
  refine ⟨?_, fun b hb => ?_⟩
  · show s * x a + t * y a = _
    rw [hx, hy, ← add_mul, hst, one_mul]
  · exact convex_Icc _ _ (hx' b hb) (hy' b hb) hs ht hst

/-- A dual edge meets a filled square only through its centre. -/
theorem eq_of_mem_squareBox (hh : 0 < h) {v c : Fin 3 → ℤ} {a a' : Fin 3} {x : E3}
    (hx : x ∈ squareBox h v a)
    (hx' : x ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step a'))) :
    (c, a') = (v - step a, a) := by
  obtain rfl : a' = a := by
    by_contra hne
    have e := hx.1.symm.trans (dualSeg_coord hx' (Ne.symm hne))
    have e' : ((2 * v a : ℤ) : ℝ) = ((2 * c a + 1 : ℤ) : ℝ) := by
      push_cast
      have := mul_left_cancel₀ hh.ne' e
      linarith
    have : 2 * v a = 2 * c a + 1 := by exact_mod_cast e'
    omega
  refine Prod.ext (funext fun b => ?_) rfl
  show c b = (v - step a') b
  rcases eq_or_ne b a' with rfl | hb
  · obtain ⟨l, u⟩ := dualSeg_coord_self hh hx'
    rw [hx.1] at l u
    have l' := le_of_mul_le_mul_left l hh
    have u' := le_of_mul_le_mul_left u hh
    have h1 : (c b : ℝ) < v b := by linarith
    have h2 : (v b : ℝ) < c b + 2 := by linarith
    have h1' : c b < v b := by exact_mod_cast h1
    have h2' : v b < c b + 2 := by exact_mod_cast h2
    simp [step]; omega
  · obtain ⟨l, u⟩ := hx.2 b hb
    rw [dualSeg_coord hx' hb] at l u
    have l' := le_of_mul_le_mul_left l hh
    have u' := le_of_mul_le_mul_left u hh
    have h1 : (v b : ℝ) < c b + 1 := by linarith
    have h2 : (c b : ℝ) < v b + 1 := by linarith
    have h1' : v b < c b + 1 := by exact_mod_cast h1
    have h2' : c b < v b + 1 := by exact_mod_cast h2
    simp [step, Pi.single_eq_of_ne hb]; omega

theorem gridPoint_mem_squareBox (hh : 0 < h) {v w : Fin 3 → ℤ} {a : Fin 3} (ha : w a = v a)
    (hb : ∀ b, b ≠ a → w b = v b ∨ w b = v b + 1) : gridPoint h w ∈ squareBox h v a := by
  refine ⟨by simp [ha], fun b hne => ?_⟩
  rcases hb b hne with e | e <;>
    simp only [gridPoint_apply, e, Int.cast_add, Int.cast_one] <;>
    constructor <;> nlinarith

/-- The dual segments of the sides of a dual square. -/
def dualSides (e : Edge) : Fin 4 → Edge :=
  ![(e.1 - step (e.2 + 1) - step (e.2 + 2), e.2 + 1), (e.1 - step (e.2 + 2), e.2 + 2),
    (e.1 - step (e.2 + 1), e.2 + 1), (e.1 - step (e.2 + 1) - step (e.2 + 2), e.2 + 2)]

theorem dualLoop_mem (h : ℝ) (e : Edge) (t : ℝ) : ∃ j : Fin 4, dualLoop h e t ∈
    segment ℝ (dualPoint h (dualSides e j).1)
      (dualPoint h ((dualSides e j).1 + step (dualSides e j).2)) := by
  obtain ⟨v, i⟩ := e
  obtain ⟨n, r, j, -, -, hm⟩ := quad_cases (dualPoint h (v - step (i + 1) - step (i + 2)))
    (dualPoint h (v - step (i + 2))) (dualPoint h v) (dualPoint h (v - step (i + 1))) t
  refine ⟨j, ?_⟩
  fin_cases j
  · simpa [dualLoop, dualSides, show v - step (i + 1) - step (i + 2) + step (i + 1) =
      v - step (i + 2) by abel] using hm
  · simpa [dualLoop, dualSides] using hm
  · rw [segment_symm]
    simpa [dualLoop, dualSides] using hm
  · rw [segment_symm]
    simpa [dualLoop, dualSides] using hm

theorem contDiff_dualLoop (h : ℝ) (e : Edge) : ContDiff ℝ 1 (dualLoop h e) := contDiff_quad _ _ _ _

theorem periodic_dualLoop (h : ℝ) (e : Edge) : Function.Periodic (dualLoop h e) 1 :=
  periodic_quad _ _ _ _

theorem dualLoop_ne_gridSeg (hh : 0 < h) (e : Edge) {v : Fin 3 → ℤ} {i : Fin 3} {x : E3}
    (hx : x ∈ segment ℝ (gridPoint h v) (gridPoint h (v + step i))) (s : ℝ) :
    dualLoop h e s ≠ x := fun he => by
  obtain ⟨j, hj⟩ := dualLoop_mem h e s
  exact gridSeg_ne_dualSeg hh hx (he ▸ hj)

theorem continuousOn_solidAngle_dualLoop (h : ℝ) (e : Edge) {S : Set E3}
    (hS : ∀ x ∈ S, ∀ s, dualLoop h e s ≠ x) :
    ContinuousOn (solidAngle (dualLoop h e)) S := fun x hx =>
  (continuousAt_solidAngle (contDiff_dualLoop h e) (periodic_dualLoop h e)
    (hS x hx)).continuousWithinAt

/-- The indicator of an edge, as a real function on edges. -/
def edgeCount (e e' : Edge) : ℝ := ((Finsupp.single e 1 : Edge →₀ ℤ) e' : ℤ)

theorem squareSum_edgeCount_eq (e : Edge) (v : Fin 3 → ℤ) (a : Fin 3) :
    squareSum (edgeCount e) v (a + 1) (a + 2) = ((dualBoundary e (v - step a, a) : ℤ) : ℝ) := by
  have := dualCycle_apply (Finsupp.single e 1) (v - step a) a
  rw [dualCycle, Finsupp.sum_single_index (by simp), one_smul, sub_add_cancel] at this
  rw [this]
  simp [squareSum, edgeCount]

/-- At the basic square the turns give the linking number of the model. -/
theorem squareSum_gridTurn_base (hh : 0 < h) (v : Fin 3 → ℤ) (i : Fin 3) :
    squareSum (gridTurn (solidAngle (dualLoop h (v, i))) h) (v - step (i + 2)) i (i + 2) = -1 := by
  set w := v - step (i + 2) with hw
  set o : E3 := WithLp.toLp 2 fun a =>
    h * (v a + (step i a : ℤ) / 2 - (step (i + 2) a : ℤ) / 2) with ho
  set A := fun x : E3 => cycleScale (h / 2) (1 - i) x + o with hA
  have hidx : (i : Fin 3) + (1 - i) = 1 ∧ i + 1 + (1 - i) = 2 ∧ i + 2 + (1 - i) = 0 := by
    clear * - ; revert i; decide
  have hne : i ≠ i + 2 ∧ i + 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 2 ≠ i := by clear * - ; revert i; decide
  obtain ⟨k0, k1, k2⟩ := hidx
  obtain ⟨n0, n1, n2, n3⟩ := hne
  have hcoord : ∀ (x : E3) a, A x a = h / 2 * x (a + (1 - i)) + o a := fun x a => rfl
  have hext : ∀ x y : E3, x i = y i → x (i + 1) = y (i + 1) → x (i + 2) = y (i + 2) → x = y :=
    fun x y e0 e1 e2 => by
      ext a
      have : a = i ∨ a = i + 1 ∨ a = i + 2 := by clear * - ; revert i a; decide
      rcases this with rfl | rfl | rfl <;> assumption
  have hup : ∀ t, A (uprightSquare t) = dualLoop h (v, i) t := fun t => by
    rw [hA, uprightSquare, dualLoop]
    dsimp only
    rw [cycleScale_quad]
    refine congrFun (congr (congr (congr (congrArg quad ?_) ?_) ?_) ?_) t <;>
      refine hext _ _ ?_ ?_ ?_ <;>
      simp [cycleScale_apply, ho, k0, k1, k2, step, Pi.single_apply, n0, n1, n2, n3, n1.symm,
        n2.symm] <;> ring_nf <;> simp
  have hflat : ∀ t, A (flatSquare t) = quad (gridPoint h w) (gridPoint h (w + step i))
      (gridPoint h (w + step i + step (i + 2))) (gridPoint h (w + step (i + 2))) t := fun t => by
    rw [hA, flatSquare]
    dsimp only
    rw [cycleScale_quad]
    refine congrFun (congr (congr (congr (congrArg quad ?_) ?_) ?_) ?_) t <;>
      refine hext _ _ ?_ ?_ ?_ <;>
      simp [cycleScale_apply, ho, hw, k0, k1, k2, step, Pi.single_apply, n0, n1, n2, n3] <;>
        ring_nf
  set P := quadCorner (gridPoint h w) (gridPoint h (w + step i))
      (gridPoint h (w + step i + step (i + 2))) (gridPoint h (w + step (i + 2))) with hP
  have hinj : Function.Injective A := fun x y e =>
    cycleScale_injective (by positivity) _ (add_right_cancel (show cycleScale _ _ x + o = _ from e))
  have hd : AreDisjointLoops (dualLoop h (v, i)) (polygon 4 P) :=
    ⟨contDiff_dualLoop _ _, contDiff_polygon _ _, periodic_dualLoop _ _,
      periodic_polygon (periodic_quadCorner _ _ _ _), fun s t e => by
        rw [← hup, show polygon 4 P t = A (flatSquare t) from (hflat t).symm] at e
        exact areDisjointLoops_squares.apply_ne s t (hinj e)⟩
  have hlk : linkingNumber hd = -1 := by
    refine linkingNumber_eq_of_eq_intCast hd ?_
    rw [show dualLoop h (v, i) = fun t => A (uprightSquare t) from funext fun t => (hup t).symm,
      show polygon 4 P = fun t => A (flatSquare t) from funext fun t => (hflat t).symm]
    simp only [hA]
    rw [gaussLinkingIntegral_cycleScale (γ := uprightSquare) (δ := flatSquare) (by positivity) _ _
      ((contDiff_quad _ _ _ _).differentiable one_ne_zero)
      ((contDiff_quad _ _ _ _).differentiable one_ne_zero),
      ← linkingNumber_cast areDisjointLoops_squares, linkingNumber_squares]
  obtain ⟨θ, hθ, hl, hdiff⟩ := exists_lift_solidAngle hd
  have hc : Continuous fun t => solidAngle (dualLoop h (v, i)) (polygon 4 P t) := by
    simp only [← hl]; exact (AddCircle.continuous_mk' 1).comp hθ
  have hsum := sum_segTurn_eq (by norm_num) hc hθ hl
  rw [hdiff, hlk] at hsum
  have hsw : ∀ (u : Fin 3 → ℤ) (b : Fin 3),
      segTurn (solidAngle (dualLoop h (v, i))) (gridPoint h (u + step b)) (gridPoint h u) =
        -segTurn (solidAngle (dualLoop h (v, i))) (gridPoint h u) (gridPoint h (u + step b)) :=
    fun u b => segTurn_swap (continuousOn_solidAngle_dualLoop h _ fun x hx =>
      dualLoop_ne_gridSeg hh _ hx)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  simp [hP, quadCorner] at hsum
  rw [show w + step i + step (i + 2) = w + step (i + 2) + step i by abel, hsw,
    show w + step (i + 2) + step i = w + step i + step (i + 2) by abel, hsw] at hsum
  simp only [squareSum, gridTurn]
  rw [show w + step (i + 2) + step i = w + step i + step (i + 2) by abel]
  linarith

/-- **A grid square links a dual square once for each time it runs along its edge.** -/
theorem squareSum_gridTurn (hh : 0 < h) (e : Edge) (v : Fin 3 → ℤ) (i : Fin 3) :
    squareSum (gridTurn (solidAngle (dualLoop h e)) h) v i (i + 1) =
      squareSum (edgeCount e) v i (i + 1) := by
  set T := gridTurn (solidAngle (dualLoop h e)) h with hT
  set D : (Fin 3 → ℤ) → Fin 3 → ℝ := fun v a =>
    squareSum T v (a + 1) (a + 2) - squareSum (edgeCount e) v (a + 1) (a + 2) with hD
  suffices H : ∀ v a, D v a = 0 by
    have := H v (i + 2)
    have hi : i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by clear * - ; revert i; decide
    simp only [hD, hi.1, hi.2, sub_eq_zero] at this
    exact this
  obtain ⟨v₀, i₀⟩ := e
  have hzero : ∀ v a, (∀ j, dualSides (v₀, i₀) j ≠ (v - step a, a)) → D v a = 0 := by
    intro v a hne
    have hb : squareSum (edgeCount (v₀, i₀)) v (a + 1) (a + 2) = 0 := by
      rw [squareSum_edgeCount_eq]
      have e0 : (v₀ - step (i₀ + 1) - step (i₀ + 2), i₀ + 1) ≠ (v - step a, a) := hne 0
      have e1 : (v₀ - step (i₀ + 2), i₀ + 2) ≠ (v - step a, a) := hne 1
      have e2 : (v₀ - step (i₀ + 1), i₀ + 1) ≠ (v - step a, a) := hne 2
      have e3 : (v₀ - step (i₀ + 1) - step (i₀ + 2), i₀ + 2) ≠ (v - step a, a) := hne 3
      simp only [dualBoundary, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
        if_neg e0, if_neg e1, if_neg e2, if_neg e3]
      norm_num
    have hS : ∀ x ∈ squareBox h v a, ∀ s, dualLoop h (v₀, i₀) s ≠ x := fun x hx s he => by
      obtain ⟨j, hj⟩ := dualLoop_mem h (v₀, i₀) s
      exact hne j (eq_of_mem_squareBox hh hx (he ▸ hj))
    have hab : ∀ b : Fin 3, b + 1 ≠ b ∧ b + 2 ≠ b ∧ b + 1 ≠ b + 2 := by decide
    obtain ⟨q1, q2, q3⟩ := hab a
    have hstep : ∀ b c : Fin 3, step b c = 0 ∨ step b c = 1 := fun b c => by
      by_cases hc : c = b
      · subst hc; simp [step]
      · simp [step, Pi.single_eq_of_ne hc]
    have m0 : gridPoint h v ∈ squareBox h v a :=
      gridPoint_mem_squareBox hh rfl fun b _ => Or.inl rfl
    have m1 : ∀ c, c ≠ a → gridPoint h (v + step c) ∈ squareBox h v a := fun c hc =>
      gridPoint_mem_squareBox hh (by simp [step, Pi.single_eq_of_ne hc.symm]) fun b _ => by
        rcases hstep c b with e | e <;> simp [e]
    have m2 : gridPoint h (v + step (a + 1) + step (a + 2)) ∈ squareBox h v a :=
      gridPoint_mem_squareBox hh
        (by simp [step, q1.symm, q2.symm]) fun b _ => by
        rcases eq_or_ne b (a + 1) with rfl | hb1
        · simp [step]
        · rcases hstep (a + 2) b with e | e <;> simp only [Pi.add_apply, e] <;>
            simp [step, Pi.single_eq_of_ne hb1]
    obtain ⟨θ, hθ, -, -⟩ := exists_lift_segTurn (convex_squareBox h v a) ⟨_, m0⟩
      (continuousOn_solidAngle_dualLoop h _ hS)
    simp only [hD]
    rw [hb, sub_zero]
    simp only [hT, squareSum, gridTurn]
    rw [hθ _ m0 _ (m1 _ q1), hθ _ (m1 _ q1) _ m2,
      show v + step (a + 2) + step (a + 1) = v + step (a + 1) + step (a + 2) by abel,
      hθ _ (m1 _ q2) _ m2, hθ _ m0 _ (m1 _ q2)]
    ring
  have hcube : ∀ v, (D (v + step (i₀ + 2)) (i₀ + 2) - D v (i₀ + 2)) +
      (D (v + step i₀) i₀ - D v i₀) +
      (D (v + step (i₀ + 1)) (i₀ + 1) - D v (i₀ + 1)) = 0 := by
    intro v
    have h1 := cube_squareSum T v i₀ (i₀ + 1) (i₀ + 2)
    have h2 := cube_squareSum (edgeCount (v₀, i₀)) v i₀ (i₀ + 1) (i₀ + 2)
    have hi : i₀ + 2 + 1 = i₀ ∧ i₀ + 2 + 2 = i₀ + 1 ∧ i₀ + 1 + 1 = i₀ + 2 ∧ i₀ + 1 + 2 = i₀ := by
      clear * - ; revert i₀; decide
    simp only [hD, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    linear_combination h1 - h2
  have hi : i₀ + 1 + 1 = i₀ + 2 ∧ i₀ + 1 + 2 = i₀ ∧ i₀ + 1 ≠ i₀ ∧ i₀ + 2 ≠ i₀ ∧
      i₀ + 1 ≠ i₀ + 2 := by
    clear * - ; revert i₀; decide
  obtain ⟨r1, r2, r3, r4, r5⟩ := hi
  have haxis : ∀ v a, a ≠ i₀ + 1 → a ≠ i₀ + 2 → D v a = 0 := fun v a h1 h2 =>
    hzero v a fun j => by fin_cases j <;> simp [dualSides, h1.symm, h2.symm]
  have hself : ∀ v, D v i₀ = 0 := fun v => haxis v i₀ r3.symm r4.symm
  have hbase : D (v₀ - step (i₀ + 2)) (i₀ + 1) = 0 := by
    simp only [hD, r1, r2, hT]
    rw [squareSum_swap _ _ i₀, squareSum_swap _ _ i₀, squareSum_gridTurn_base hh v₀ i₀]
    have := squareSum_edgeCount_eq (v₀, i₀) (v₀ - step (i₀ + 2)) (i₀ + 1)
    rw [r1, r2, squareSum_swap _ _ i₀] at this
    rw [this]
    simp [dualBoundary, r5,
      show v₀ - step (i₀ + 2) - step (i₀ + 1) = v₀ - step (i₀ + 1) - step (i₀ + 2) by abel,
      show v₀ - step (i₀ + 1) ≠ v₀ - step (i₀ + 1) - step (i₀ + 2) from fun e => by
        have := congrFun e (i₀ + 2)
        simp [step] at this
        omega]
  -- the squares at the edge: normal `i₀ + 1` at `v₀`, `v₀ - step (i₀ + 2)`; normal `i₀ + 2`
  -- at `v₀`, `v₀ - step (i₀ + 1)`
  have hj : ∀ v, v ≠ v₀ → v ≠ v₀ - step (i₀ + 2) → D v (i₀ + 1) = 0 := fun v n1 n2 =>
    hzero v _ fun j e => by
      fin_cases j <;> simp [dualSides, r5.symm] at e
      · exact n2 (by rw [← sub_left_inj (a := step (i₀ + 1)), ← e]; abel)
      · exact n1 e.symm
  have hl : ∀ v, v ≠ v₀ → v ≠ v₀ - step (i₀ + 1) → D v (i₀ + 2) = 0 := fun v n1 n2 =>
    hzero v _ fun j e => by
      fin_cases j <;> simp [dualSides, r5] at e
      · exact n1 e.symm
      · exact n2 (by rw [← sub_left_inj (a := step (i₀ + 2)), ← e])
  have s1 : step (i₀ + 1) (i₀ + 1) = 1 ∧ step (i₀ + 2) (i₀ + 2) = 1 ∧
      step (i₀ + 1) (i₀ + 2) = 0 ∧ step (i₀ + 2) (i₀ + 1) = 0 := by
    simp [step, r5, r5.symm]
  obtain ⟨a1, a2, a3, a4⟩ := s1
  have ne1 : ∀ {x y : Fin 3 → ℤ} b, x b ≠ y b → x ≠ y := fun b h e => h (congrFun e b)
  have c1 := hcube (v₀ - step (i₀ + 2))
  rw [sub_add_cancel, hbase, hself, hself,
    hl (v₀ - step (i₀ + 2))
      (ne1 (i₀ + 2) (by simp [a2]))
      (ne1 (i₀ + 1) (by simp [a1, a4]; omega)),
    hj (v₀ - step (i₀ + 2) + step (i₀ + 1))
      (ne1 (i₀ + 1) (by simp [a1, a4]))
      (ne1 (i₀ + 1) (by simp [a1]))] at c1
  have c2 := hcube v₀
  rw [hself, hself,
    hl (v₀ + step (i₀ + 2))
      (ne1 (i₀ + 2) (by simp [a2]))
      (ne1 (i₀ + 2) (by simp [a2, a3])),
    hj (v₀ + step (i₀ + 1))
      (ne1 (i₀ + 1) (by simp [a1]))
      (ne1 (i₀ + 1) (by simp [a1, a4]))] at c2
  have c3 := hcube (v₀ - step (i₀ + 1))
  rw [sub_add_cancel, hself, hself,
    hl (v₀ - step (i₀ + 1) + step (i₀ + 2))
      (ne1 (i₀ + 2) (by simp [a2, a3]))
      (ne1 (i₀ + 2) (by simp [a2])),
    hj (v₀ - step (i₀ + 1))
      (ne1 (i₀ + 1) (by simp [a1]))
      (ne1 (i₀ + 1) (by simp [a1, a4]))] at c3
  intro v a
  have ha : a = i₀ ∨ a = i₀ + 1 ∨ a = i₀ + 2 := by clear * - ; revert i₀ a; decide
  rcases ha with rfl | rfl | rfl
  · exact hself v
  · rcases eq_or_ne v v₀ with rfl | n1
    · linarith
    rcases eq_or_ne v (v₀ - step (i₀ + 2)) with rfl | n2
    · exact hbase
    exact hj v n1 n2
  · rcases eq_or_ne v v₀ with rfl | n1
    · linarith
    rcases eq_or_ne v (v₀ - step (i₀ + 1)) with rfl | n2
    · linarith
    exact hl v n1 n2

end Canon.GridPolygon
