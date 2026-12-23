import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Four coordinate discs on the Riemann sphere

The Riemann sphere `OnePoint ℂ`, a manifold by the local instances of
`Canon.Lemmas.RiemannSurface.SphereCharts`, with the four coordinates `w = z - c` centred at
`c = 0, 3, 6, 9`.  The closed unit discs of these coordinates are pairwise disjoint, so they are
coordinatised holes in the sense of `BoundaryCoordinates`; the surface left is the sphere minus
four open discs, and the `i`-th boundary circle is parametrised by `ζ ↦ c + ζ⁻¹`.
-/

open Set OnePoint Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SphereFourDiscs

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The centre of the `i`-th disc: `0`, `3`, `6`, `9`. -/
def centre (i : Fin 4) : ℂ := ((3 * (i : ℕ) : ℝ) : ℂ)

/-- Distinct centres are at distance at least `3`. -/
theorem three_le_norm_centre_sub {i j : Fin 4} (hij : i ≠ j) : 3 ≤ ‖centre i - centre j‖ := by
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    have h : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (Int.natCast_inj.1 h)))
    exact_mod_cast h
  rw [centre, centre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- A translation of the plane belongs to the groupoid of analytic transformations. -/
theorem addRight_mem_contDiffGroupoid (c : ℂ) :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid] using
      ((contDiff_id.add contDiff_const : ContDiff ℂ ω fun z : ℂ => z + c)).contDiffOn
  · simpa [contDiffPregroupoid, Homeomorph.addRight_symm] using
      ((contDiff_id.add contDiff_const : ContDiff ℂ ω fun z : ℂ => z + -c)).contDiffOn

/-- The coordinate `w = z - c` of the sphere, centred at the point `c` of the plane. -/
def shiftChart (c : ℂ) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  chartZero ≫ₕ (Homeomorph.addRight (-c)).toOpenPartialHomeomorph

/-- The coordinate `w = z - c` on a point of the plane. -/
theorem shiftChart_coe (c z : ℂ) : shiftChart c (z : OnePoint ℂ) = z - c := by
  simp [shiftChart, sub_eq_add_neg]

/-- The point of the sphere with coordinate `w` is `w + c`. -/
theorem shiftChart_symm_apply (c w : ℂ) : (shiftChart c).symm w = ((w + c : ℂ) : OnePoint ℂ) := by
  simp [shiftChart, Homeomorph.addRight_symm]

/-- The coordinate `w = z - c` is defined on the plane. -/
theorem shiftChart_source (c : ℂ) : (shiftChart c).source = range ((↑) : ℂ → OnePoint ℂ) := by
  simp [shiftChart, chartZero_source]

/-- The coordinate `w = z - c` takes every value. -/
theorem shiftChart_target (c : ℂ) : (shiftChart c).target = univ := by
  simp [shiftChart, chartZero_target]

/-- The coordinate `w = z - c` is a chart of the analytic maximal atlas of the sphere. -/
theorem shiftChart_mem_maximalAtlas (c : ℂ) :
    shiftChart c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) := by
  have hR := addRight_mem_contDiffGroupoid (-c)
  have hφ : chartZero ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
    IsManifold.subset_maximalAtlas chartZero_mem_atlas
  intro e he
  obtain ⟨h1, h2⟩ := hφ e he
  constructor
  · rw [shiftChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans ((contDiffGroupoid ω 𝓘(ℂ)).symm hR) h1
  · rw [shiftChart, ← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans h2 hR

/-- Four coordinatised holes of the Riemann sphere: the closed unit discs around `0`, `3`, `6` and
`9`, with the coordinates `w = z - c`. -/
def fourDiscs : BoundaryCoordinates (OnePoint ℂ) 4 where
  point i := ((centre i : ℂ) : OnePoint ℂ)
  coord i := shiftChart (centre i)
  coord_mem i := shiftChart_mem_maximalAtlas _
  point_mem i := by
    rw [shiftChart_source]
    exact mem_range_self _
  coord_point i := by rw [shiftChart_coe, sub_self]
  closedBall_subset i := by
    rw [shiftChart_target]
    exact subset_univ _
  pairwise_disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
    rw [shiftChart_symm_apply, shiftChart_symm_apply] at h
    have h' : w' + centre j = w + centre i := OnePoint.coe_injective h
    have h3 := three_le_norm_centre_sub hij
    have h4 : centre i - centre j = w' - w := by linear_combination -h'
    rw [h4] at h3
    have h5 := norm_sub_le w' w
    rw [Metric.mem_closedBall, dist_zero_right] at hw hw'
    linarith

/-- The `i`-th boundary circle of `fourDiscs` is `ζ ↦ c + ζ⁻¹`, the circle of radius `1` around
the centre `c`. -/
theorem fourDiscs_boundaryParam (i : Fin 4) (ζ : Circle) :
    fourDiscs.boundaryParam i ζ = ((centre i + (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [BoundaryCoordinates.boundaryParam]
  show (shiftChart (centre i)).symm _ = _
  rw [shiftChart_symm_apply, add_comm]

/-- The first centre is `0`. -/
theorem centre_zero : centre 0 = 0 := by simp [centre]

/-- The second centre is `3`. -/
theorem centre_one : centre 1 = 3 := by simp [centre]

/-- The third centre is `6`. -/
theorem centre_two : centre 2 = 6 := by
  simp only [centre, Fin.val_two, Nat.cast_ofNat]
  norm_num

/-- The fourth centre is `9`. -/
theorem centre_three : centre 3 = 9 := by
  have h : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [centre, h, Nat.cast_ofNat]
  norm_num

/-- A point of the plane lies on the `i`-th boundary circle at the parameter `ζ` exactly when it
is `c + ζ⁻¹`. -/
theorem coe_eq_fourDiscs_boundaryParam_iff (z : ℂ) (i : Fin 4) (ζ : Circle) :
    (z : OnePoint ℂ) = fourDiscs.boundaryParam i ζ ↔ z = centre i + (ζ : ℂ)⁻¹ := by
  rw [fourDiscs_boundaryParam]
  exact OnePoint.coe_eq_coe

/-- The point at infinity lies on no boundary circle. -/
theorem infty_ne_fourDiscs_boundaryParam (i : Fin 4) (ζ : Circle) :
    (∞ : OnePoint ℂ) ≠ fourDiscs.boundaryParam i ζ := by
  rw [fourDiscs_boundaryParam]
  exact OnePoint.infty_ne_coe _

/-- The closed boundaries of the four-holed sphere: circle `0` incoming, circle `1` outgoing. -/
def closedTwo : Fin 1 ⊕ Fin 1 ↪ Fin 4 :=
  ⟨Sum.elim (fun _ => 0) fun _ => 1, by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd (show (0 : Fin 4) = 1 from h) (by decide)
    · exact absurd (show (1 : Fin 4) = 0 from h) (by decide)
    · exact congrArg Sum.inr (Subsingleton.elim a b)⟩

/-- The circles that are not closed boundaries are the circles `2` and `3`. -/
theorem notMem_range_closedTwo_iff (i : Fin 4) : i ∉ range closedTwo ↔ i = 2 ∨ i = 3 := by
  constructor
  · intro h
    fin_cases i
    · exact absurd ⟨Sum.inl 0, rfl⟩ h
    · exact absurd ⟨Sum.inr 0, rfl⟩ h
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) ⟨c | c, hc⟩
    · exact absurd (show (0 : Fin 4) = 2 from hc) (by decide)
    · exact absurd (show (1 : Fin 4) = 2 from hc) (by decide)
    · exact absurd (show (0 : Fin 4) = 3 from hc) (by decide)
    · exact absurd (show (1 : Fin 4) = 3 from hc) (by decide)

/-- The half circle from `1` to `-1` through `i`, as the arc `t ↦ e^{iπt}`: a point of the circle
lies off it exactly when its argument is negative. -/
theorem forall_exp_pi_mul_ne_iff (ζ : Circle) :
    (∀ t ∈ Icc (0 : ℝ) 1, (1 : Circle) * Circle.exp (1 * Real.pi * t) ≠ ζ) ↔
      Complex.arg ζ < 0 := by
  constructor
  · intro h
    by_contra h0
    rw [not_lt] at h0
    refine h (Complex.arg ζ / Real.pi) ⟨div_nonneg h0 Real.pi_pos.le,
      div_le_one_of_le₀ (Complex.arg_le_pi _) Real.pi_pos.le⟩ ?_
    rw [one_mul, one_mul, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  · intro harg t ht h
    have h1 : Complex.arg (Circle.exp (Real.pi * t) : Circle) = Real.pi * t :=
      Circle.arg_exp (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
    rw [one_mul, one_mul] at h
    rw [h] at h1
    nlinarith [Real.pi_pos, ht.1]

/-- The half circle from `1` to `-1` through `-i`, as the arc `t ↦ e^{-iπt}`: a point of the
circle lies off it exactly when its argument is in `(0, π)`. -/
theorem forall_exp_neg_pi_mul_ne_iff (ζ : Circle) :
    (∀ t ∈ Icc (0 : ℝ) 1, (1 : Circle) * Circle.exp (-1 * Real.pi * t) ≠ ζ) ↔
      0 < Complex.arg ζ ∧ Complex.arg ζ < Real.pi := by
  constructor
  · intro h
    constructor
    · by_contra h0
      rw [not_lt] at h0
      refine h (-Complex.arg ζ / Real.pi) ⟨div_nonneg (by linarith) Real.pi_pos.le,
        div_le_one_of_le₀ (by linarith [Complex.neg_pi_lt_arg (ζ : ℂ)]) Real.pi_pos.le⟩ ?_
      rw [one_mul, neg_one_mul, neg_mul, mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg,
        Circle.exp_arg]
    · by_contra hπ
      rw [not_lt] at hπ
      have harg : Complex.arg ζ = Real.pi := le_antisymm (Complex.arg_le_pi _) hπ
      refine h 1 ⟨zero_le_one, le_rfl⟩ ?_
      rw [one_mul, mul_one, neg_one_mul, ← Circle.exp_add_two_pi,
        show -Real.pi + 2 * Real.pi = Real.pi by ring, ← harg, Circle.exp_arg]
  · rintro ⟨h0, hπ⟩ t ht h
    rw [one_mul] at h
    rcases ht.2.lt_or_eq with ht1 | rfl
    · have h1 : Complex.arg (Circle.exp (-1 * Real.pi * t) : Circle) = -1 * Real.pi * t :=
        Circle.arg_exp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, ht.1])
      rw [h] at h1
      nlinarith [Real.pi_pos, ht.1]
    · have h1 : Complex.arg (Circle.exp Real.pi : Circle) = Real.pi :=
        Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl
      rw [mul_one, neg_one_mul, ← Circle.exp_add_two_pi,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
      rw [h] at h1
      linarith

/-- The half circle `t ↦ e^{iπt}` from `1` passes through `i` at `t = 1 / 2`. -/
theorem coe_exp_pi_mul_half :
    (((1 : Circle) * Circle.exp (1 * Real.pi * (1 / 2)) : Circle) : ℂ) = Complex.I := by
  rw [Circle.coe_mul, Circle.coe_one, one_mul, Circle.coe_exp]
  exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_div_two_mul_I

/-- The half circle `t ↦ e^{iπt}` from `1` ends at `-1`. -/
theorem coe_exp_pi_mul_one :
    (((1 : Circle) * Circle.exp (1 * Real.pi * 1) : Circle) : ℂ) = -1 := by
  rw [Circle.coe_mul, Circle.coe_one, one_mul, Circle.coe_exp]
  exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_mul_I

/-- The half circle `t ↦ e^{-iπt}` from `1` passes through `-i` at `t = 1 / 2`. -/
theorem coe_exp_neg_pi_mul_half :
    (((1 : Circle) * Circle.exp (-1 * Real.pi * (1 / 2)) : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_mul, Circle.coe_one, one_mul, Circle.coe_exp]
  exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_neg_pi_div_two_mul_I

/-- The half circle `t ↦ e^{-iπt}` from `1` ends at `-1`. -/
theorem coe_exp_neg_pi_mul_one :
    (((1 : Circle) * Circle.exp (-1 * Real.pi * 1) : Circle) : ℂ) = -1 := by
  have h : ((-1 * Real.pi * 1 : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
    push_cast
    ring
  rw [Circle.coe_mul, Circle.coe_one, one_mul, Circle.coe_exp, h, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

/-- The point `-1 = e^{iπ}` of the circle is not `1`. -/
theorem one_ne_exp_pi : (1 : Circle) ≠ Circle.exp Real.pi := by
  intro h
  have h1 := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-! ### Two half circles and the rest of the circles around `6` and `9`

The configuration of the open-closed examples: circle `0` and circle `1` are kept whole, circle
`2` carries an arc run with increasing argument of the parameter `ζ` and circle `3` an arc run
with decreasing argument, both from `ζ = 1` by the angle `π`.  In the plane the first arc is the
lower half of the circle around `6` and the second the upper half of the circle around `9`; what
is left of these two circles is the open upper half of the first and the open lower half of the
second. -/

/-- The circle carrying each arc: the first arc lies on circle `2`, the second on circle `3`. -/
def arcHole : Fin 1 ⊕ Fin 1 → Fin 4 := Sum.elim (fun _ => 2) fun _ => 3

/-- The two arcs in the parameter `ζ` of their circles, continued to all times: from `ζ = 1` by
the angle `π` in unit time, the first with increasing and the second with decreasing argument. -/
def arcPoint (o : Fin 1 ⊕ Fin 1) (t : ℝ) : Circle :=
  1 * Circle.exp ((Sum.elim 1 (-1) o : ℝ) * Real.pi * t)

/-- The points of the circles `2` and `3` that lie on neither arc. -/
def freeSet : Set (OnePoint ℂ) :=
  {x | ∃ i ζ, (i ∉ range closedTwo ∧ ∀ o, ∀ t ∈ Icc (0 : ℝ) 1, arcHole o = i →
    arcPoint o t ≠ ζ) ∧ x = fourDiscs.boundaryParam i ζ}

/-- The first arc, continued to all times, is `t ↦ 6 + e^{-iπt}` in the plane. -/
theorem fourDiscs_boundaryParam_arcPoint_inl (t : ℝ) :
    fourDiscs.boundaryParam (arcHole (Sum.inl 0)) (arcPoint (Sum.inl 0) t) =
      ((6 + (Circle.exp (-(Real.pi * t)) : ℂ) : ℂ) : OnePoint ℂ) := by
  show fourDiscs.boundaryParam 2 (1 * Circle.exp (1 * Real.pi * t)) = _
  rw [fourDiscs_boundaryParam, centre_two, one_mul, one_mul, Circle.exp_neg, Circle.coe_inv]

/-- The second arc, continued to all times, is `t ↦ 9 + e^{iπt}` in the plane. -/
theorem fourDiscs_boundaryParam_arcPoint_inr (t : ℝ) :
    fourDiscs.boundaryParam (arcHole (Sum.inr 0)) (arcPoint (Sum.inr 0) t) =
      ((9 + (Circle.exp (Real.pi * t) : ℂ) : ℂ) : OnePoint ℂ) := by
  show fourDiscs.boundaryParam 3 (1 * Circle.exp (-1 * Real.pi * t)) = _
  rw [fourDiscs_boundaryParam, centre_three, one_mul, ← Circle.coe_inv, ← Circle.exp_neg]
  congr 4
  ring

/-- The rest of the two circles is the open upper half of the circle around `6` together with the
open lower half of the circle around `9`. -/
theorem mem_freeSet_iff (x : OnePoint ℂ) :
    x ∈ freeSet ↔ ∃ θ ∈ Ioo 0 Real.pi,
      x = ((6 + (Circle.exp θ : ℂ) : ℂ) : OnePoint ℂ) ∨
        x = ((9 + (Circle.exp (-θ) : ℂ) : ℂ) : OnePoint ℂ) := by
  constructor
  · rintro ⟨i, ζ, ⟨hi, hζ⟩, rfl⟩
    rcases (notMem_range_closedTwo_iff i).1 hi with rfl | rfl
    · have h := (forall_exp_pi_mul_ne_iff ζ).1 fun t ht => hζ (Sum.inl 0) t ht rfl
      refine ⟨-Complex.arg ζ, ⟨by linarith, by linarith [Complex.neg_pi_lt_arg (ζ : ℂ)]⟩,
        Or.inl ?_⟩
      rw [fourDiscs_boundaryParam, centre_two, Circle.exp_neg, Circle.exp_arg, Circle.coe_inv]
    · have h := (forall_exp_neg_pi_mul_ne_iff ζ).1 fun t ht => hζ (Sum.inr 0) t ht rfl
      refine ⟨Complex.arg ζ, ⟨h.1, h.2⟩, Or.inr ?_⟩
      rw [fourDiscs_boundaryParam, centre_three, Circle.exp_neg, Circle.exp_arg, Circle.coe_inv]
  · rintro ⟨θ, hθ, rfl | rfl⟩
    · refine ⟨(2 : Fin 4), Circle.exp (-θ), ⟨(notMem_range_closedTwo_iff 2).2 (Or.inl rfl), ?_⟩,
        ?_⟩
      · rintro (o | o) t ht ho
        · refine (forall_exp_pi_mul_ne_iff _).2 ?_ t ht
          rw [Circle.arg_exp (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos])]
          linarith [hθ.1]
        · exact absurd (show (3 : Fin 4) = 2 from ho) (by decide)
      · rw [fourDiscs_boundaryParam, centre_two, Circle.exp_neg, Circle.coe_inv, inv_inv]
    · refine ⟨(3 : Fin 4), Circle.exp θ, ⟨(notMem_range_closedTwo_iff 3).2 (Or.inr rfl), ?_⟩,
        ?_⟩
      · rintro (o | o) t ht ho
        · exact absurd (show (2 : Fin 4) = 3 from ho) (by decide)
        · refine (forall_exp_neg_pi_mul_ne_iff _).2 ?_ t ht
          rw [Circle.arg_exp (by linarith [hθ.1, Real.pi_pos]) hθ.2.le]
          exact ⟨hθ.1, hθ.2⟩
      · rw [fourDiscs_boundaryParam, centre_three, Circle.exp_neg, Circle.coe_inv]

/-- A point of the plane with imaginary part `≤ 0` or real part off `[5, 7]`, and imaginary part
`≥ 0` or real part off `[8, 10]`, is not in the rest of the two circles. -/
theorem coe_notMem_freeSet {z : ℂ} (h6 : z.im ≤ 0 ∨ 1 < |z.re - 6|)
    (h9 : 0 ≤ z.im ∨ 1 < |z.re - 9|) : (z : OnePoint ℂ) ∉ freeSet := by
  intro h
  obtain ⟨θ, hθ, h | h⟩ := (mem_freeSet_iff _).1 h
  · have hz : z = 6 + (Circle.exp θ : ℂ) := OnePoint.coe_injective h
    have hre : z.re = 6 + Real.cos θ := by
      rw [hz, Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re]
      norm_num
    have him : z.im = Real.sin θ := by
      rw [hz, Circle.coe_exp, Complex.add_im, Complex.exp_ofReal_mul_I_im]
      norm_num
    rcases h6 with h6 | h6
    · linarith [Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]
    · rw [hre, add_sub_cancel_left] at h6
      linarith [Real.abs_cos_le_one θ]
  · have hz : z = 9 + (Circle.exp (-θ) : ℂ) := OnePoint.coe_injective h
    have hre : z.re = 9 + Real.cos θ := by
      rw [hz, Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      norm_num
    have him : z.im = -Real.sin θ := by
      rw [hz, Circle.coe_exp, Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      norm_num
    rcases h9 with h9 | h9
    · linarith [Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]
    · rw [hre, add_sub_cancel_left] at h9
      linarith [Real.abs_cos_le_one θ]

/-- The two arcs themselves, at the times in `[0, 1]`, are not in the rest of their circles. -/
theorem fourDiscs_boundaryParam_arcPoint_notMem_freeSet (o : Fin 1 ⊕ Fin 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    fourDiscs.boundaryParam (arcHole o) (arcPoint o t) ∉ freeSet := by
  have hπ := Real.pi_pos
  have hsin : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith [ht.2])
  rcases o with o | o
  · obtain rfl : o = 0 := Subsingleton.elim _ _
    rw [fourDiscs_boundaryParam_arcPoint_inl]
    refine coe_notMem_freeSet (Or.inl ?_) (Or.inr ?_)
    · rw [Circle.coe_exp, Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      norm_num
      exact hsin
    · rw [Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      norm_num
      rw [lt_abs]
      right
      linarith [Real.cos_le_one (Real.pi * t)]
  · obtain rfl : o = 0 := Subsingleton.elim _ _
    rw [fourDiscs_boundaryParam_arcPoint_inr]
    refine coe_notMem_freeSet (Or.inr ?_) (Or.inl ?_)
    · rw [Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re]
      norm_num
      rw [lt_abs]
      left
      linarith [Real.neg_one_le_cos (Real.pi * t)]
    · rw [Circle.coe_exp, Complex.add_im, Complex.exp_ofReal_mul_I_im]
      norm_num
      exact hsin

/-- The open upper half of the circle around `6` lies in the rest. -/
theorem upper_mem_freeSet {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ((6 + (Circle.exp θ : ℂ) : ℂ) : OnePoint ℂ) ∈ freeSet :=
  (mem_freeSet_iff _).2 ⟨θ, hθ, Or.inl rfl⟩

/-- The open lower half of the circle around `9` lies in the rest. -/
theorem lower_mem_freeSet {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ((9 + (Circle.exp (-θ) : ℂ) : ℂ) : OnePoint ℂ) ∈ freeSet :=
  (mem_freeSet_iff _).2 ⟨θ, hθ, Or.inr rfl⟩

/-- A locally constant function on the rest of the two circles is constant on the open upper half
of the circle around `6`, which is connected. -/
theorem apply_upper_eq_of_isLocallyConstant {Λ : Type*} {label : freeSet → Λ}
    (h : IsLocallyConstant label) {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hθ' : θ' ∈ Ioo 0 Real.pi) :
    label ⟨_, upper_mem_freeSet hθ⟩ = label ⟨_, upper_mem_freeSet hθ'⟩ := by
  have hc : Continuous fun θ : Ioo (0 : ℝ) Real.pi =>
      (⟨_, upper_mem_freeSet θ.2⟩ : freeSet) :=
    (OnePoint.continuous_coe.comp (continuous_const.add
      (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_subtype_val)))).subtype_mk
      _
  have : PreconnectedSpace (Ioo (0 : ℝ) Real.pi) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact (h.comp_continuous hc).apply_eq_of_preconnectedSpace ⟨θ, hθ⟩ ⟨θ', hθ'⟩

/-- A locally constant function on the rest of the two circles is constant on the open lower half
of the circle around `9`, which is connected. -/
theorem apply_lower_eq_of_isLocallyConstant {Λ : Type*} {label : freeSet → Λ}
    (h : IsLocallyConstant label) {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hθ' : θ' ∈ Ioo 0 Real.pi) :
    label ⟨_, lower_mem_freeSet hθ⟩ = label ⟨_, lower_mem_freeSet hθ'⟩ := by
  have hc : Continuous fun θ : Ioo (0 : ℝ) Real.pi =>
      (⟨_, lower_mem_freeSet θ.2⟩ : freeSet) :=
    (OnePoint.continuous_coe.comp (continuous_const.add
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        continuous_subtype_val.neg)))).subtype_mk _
  have : PreconnectedSpace (Ioo (0 : ℝ) Real.pi) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact (h.comp_continuous hc).apply_eq_of_preconnectedSpace ⟨θ, hθ⟩ ⟨θ', hθ'⟩

/-- Just before its start and just after its end, the first arc is on the open upper half of the
circle around `6`: at the angles `-πt` and `2π - πt`. -/
theorem fourDiscs_boundaryParam_arcPoint_inl_of_mem {t : ℝ} (ht : t ∈ Ioo (-1) 0 ∪ Ioo 1 2) :
    ∃ θ ∈ Ioo 0 Real.pi, fourDiscs.boundaryParam (arcHole (Sum.inl 0)) (arcPoint (Sum.inl 0) t) =
      ((6 + (Circle.exp θ : ℂ) : ℂ) : OnePoint ℂ) := by
  have hπ := Real.pi_pos
  rcases ht with ht | ht
  · exact ⟨-(Real.pi * t), ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩,
      fourDiscs_boundaryParam_arcPoint_inl t⟩
  · refine ⟨2 * Real.pi - Real.pi * t, ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, ?_⟩
    rw [fourDiscs_boundaryParam_arcPoint_inl, ← Circle.exp_add_two_pi]
    congr 4
    ring

/-- Just before its start and just after its end, the second arc is on the open lower half of
the circle around `9`: at the angles `πt` and `πt - 2π`. -/
theorem fourDiscs_boundaryParam_arcPoint_inr_of_mem {t : ℝ} (ht : t ∈ Ioo (-1) 0 ∪ Ioo 1 2) :
    ∃ θ ∈ Ioo 0 Real.pi, fourDiscs.boundaryParam (arcHole (Sum.inr 0)) (arcPoint (Sum.inr 0) t) =
      ((9 + (Circle.exp (-θ) : ℂ) : ℂ) : OnePoint ℂ) := by
  have hπ := Real.pi_pos
  rcases ht with ht | ht
  · refine ⟨-(Real.pi * t), ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, ?_⟩
    rw [fourDiscs_boundaryParam_arcPoint_inr, neg_neg]
  · refine ⟨2 * Real.pi - Real.pi * t, ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, ?_⟩
    rw [fourDiscs_boundaryParam_arcPoint_inr, ← Circle.exp_sub_two_pi]
    congr 4
    ring

/-- The times just before `0` and the times just after `1` that the lemmas above treat. -/
theorem Ioo_union_mem_nhdsLT_and_nhdsGT :
    Ioo (-1 : ℝ) 0 ∪ Ioo 1 2 ∈ 𝓝[<] (0 : ℝ) ∧ Ioo (-1 : ℝ) 0 ∪ Ioo 1 2 ∈ 𝓝[>] (1 : ℝ) :=
  ⟨Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num)) subset_union_left,
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num)) subset_union_right⟩

/-- A locally constant function on the rest of the two circles, with the values `a` just before
the start and `b` just after the end of the first arc, and `c`, `d` likewise for the second arc,
has `a = b` and `c = d` and takes no other value than `a` and `c`: each arc starts and ends on one
connected piece of the rest. -/
theorem eq_and_eq_of_isLocallyConstant {Λ : Type*} {a b c d : Λ} {label : freeSet → Λ}
    (h1 : IsLocallyConstant label)
    (h2 : ∀ o, ∀ᶠ t in 𝓝[<] (0 : ℝ),
      ∃ h : fourDiscs.boundaryParam (arcHole o) (arcPoint o t) ∈ freeSet,
        label ⟨_, h⟩ = Sum.elim (fun _ => a) (fun _ => c) o)
    (h3 : ∀ o, ∀ᶠ t in 𝓝[>] (1 : ℝ),
      ∃ h : fourDiscs.boundaryParam (arcHole o) (arcPoint o t) ∈ freeSet,
        label ⟨_, h⟩ = Sum.elim (fun _ => b) (fun _ => d) o) :
    a = b ∧ c = d ∧ ∀ x, label x = a ∨ label x = c := by
  obtain ⟨t, ⟨h, hl⟩, ht⟩ := ((h2 (Sum.inl 0)).and Ioo_union_mem_nhdsLT_and_nhdsGT.1).exists
  obtain ⟨t', ⟨h', hl'⟩, ht'⟩ := ((h3 (Sum.inl 0)).and Ioo_union_mem_nhdsLT_and_nhdsGT.2).exists
  obtain ⟨u, ⟨k, kl⟩, hu⟩ := ((h2 (Sum.inr 0)).and Ioo_union_mem_nhdsLT_and_nhdsGT.1).exists
  obtain ⟨u', ⟨k', kl'⟩, hu'⟩ := ((h3 (Sum.inr 0)).and Ioo_union_mem_nhdsLT_and_nhdsGT.2).exists
  obtain ⟨θ, hθ, e⟩ := fourDiscs_boundaryParam_arcPoint_inl_of_mem ht
  obtain ⟨θ', hθ', e'⟩ := fourDiscs_boundaryParam_arcPoint_inl_of_mem ht'
  obtain ⟨η, hη, f⟩ := fourDiscs_boundaryParam_arcPoint_inr_of_mem hu
  obtain ⟨η', hη', f'⟩ := fourDiscs_boundaryParam_arcPoint_inr_of_mem hu'
  have ha : ∀ {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 Real.pi), label ⟨_, upper_mem_freeSet hθ₁⟩ = a :=
    fun hθ₁ => (apply_upper_eq_of_isLocallyConstant h1 hθ₁ hθ).trans
      ((congrArg label (Subtype.ext e)).symm.trans hl)
  have hc : ∀ {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 Real.pi), label ⟨_, lower_mem_freeSet hθ₁⟩ = c :=
    fun hθ₁ => (apply_lower_eq_of_isLocallyConstant h1 hθ₁ hη).trans
      ((congrArg label (Subtype.ext f)).symm.trans kl)
  refine ⟨(ha hθ').symm.trans ((congrArg label (Subtype.ext e')).symm.trans hl'),
    (hc hη').symm.trans ((congrArg label (Subtype.ext f')).symm.trans kl'), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨θ₁, hθ₁, rfl | rfl⟩ := (mem_freeSet_iff x).1 hx
  · exact Or.inl (ha hθ₁)
  · exact Or.inr (hc hθ₁)

/-- A labelling of the two circles by sides: `false` to the left of the line `Re z = 15 / 2`,
where the circle around `6` lies, and `true` to the right of it, where the circle around `9`
lies. -/
def sideLabel (x : OnePoint ℂ) : Bool := x.elim false fun z => decide ((15 / 2 : ℝ) < z.re)

/-- The points of the circle around `6` lie to the left of the line `Re z = 15 / 2`. -/
theorem re_six_add_lt (θ : ℝ) : ((6 : ℂ) + (Circle.exp θ : ℂ)).re < 15 / 2 := by
  rw [Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re]
  norm_num
  linarith [Real.cos_le_one θ]

/-- The points of the circle around `9` lie to the right of the line `Re z = 15 / 2`. -/
theorem lt_re_nine_add (θ : ℝ) : 15 / 2 < ((9 : ℂ) + (Circle.exp θ : ℂ)).re := by
  rw [Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re]
  norm_num
  linarith [Real.neg_one_le_cos θ]

/-- The circle around `6` is labelled `false`. -/
theorem sideLabel_six_add (θ : ℝ) :
    sideLabel ((6 + (Circle.exp θ : ℂ) : ℂ) : OnePoint ℂ) = false :=
  decide_eq_false (not_lt.2 (re_six_add_lt θ).le)

/-- The circle around `9` is labelled `true`. -/
theorem sideLabel_nine_add (θ : ℝ) :
    sideLabel ((9 + (Circle.exp θ : ℂ) : ℂ) : OnePoint ℂ) = true :=
  decide_eq_true (lt_re_nine_add θ)

/-- The labelling by sides is locally constant on the rest of the two circles. -/
theorem isLocallyConstant_sideLabel : IsLocallyConstant fun x : freeSet => sideLabel x.1 := by
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨x, hx⟩
  obtain ⟨θ, hθ, rfl | rfl⟩ := (mem_freeSet_iff x).1 hx
  · refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | z.re < 15 / 2}),
      (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt Complex.continuous_re continuous_const)).preimage continuous_subtype_val,
      ⟨_, re_six_add_lt θ, rfl⟩, ?_⟩
    rintro ⟨-, hy⟩ ⟨z, hz, rfl⟩
    show sideLabel (z : OnePoint ℂ) = sideLabel _
    rw [sideLabel_six_add]
    exact decide_eq_false (not_lt.2 (le_of_lt hz))
  · refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 15 / 2 < z.re}),
      (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt continuous_const Complex.continuous_re)).preimage continuous_subtype_val,
      ⟨_, lt_re_nine_add (-θ), rfl⟩, ?_⟩
    rintro ⟨-, hy⟩ ⟨z, hz, rfl⟩
    show sideLabel (z : OnePoint ℂ) = sideLabel _
    rw [sideLabel_nine_add]
    exact decide_eq_true hz

/-- Just before its start and just after its end, each arc is in the rest of its circle, where the
labelling by sides is `false` for the first arc and `true` for the second. -/
theorem sideLabel_arcPoint {t : ℝ} (ht : t ∈ Ioo (-1) 0 ∪ Ioo 1 2) (o : Fin 1 ⊕ Fin 1) :
    ∃ _ : fourDiscs.boundaryParam (arcHole o) (arcPoint o t) ∈ freeSet,
      sideLabel (fourDiscs.boundaryParam (arcHole o) (arcPoint o t)) =
        Sum.elim (fun _ => false) (fun _ => true) o := by
  rcases o with o | o
  · obtain rfl : o = 0 := Subsingleton.elim _ _
    obtain ⟨θ, hθ, e⟩ := fourDiscs_boundaryParam_arcPoint_inl_of_mem ht
    rw [e]
    exact ⟨upper_mem_freeSet hθ, sideLabel_six_add θ⟩
  · obtain rfl : o = 0 := Subsingleton.elim _ _
    obtain ⟨θ, hθ, e⟩ := fourDiscs_boundaryParam_arcPoint_inr_of_mem ht
    rw [e]
    exact ⟨lower_mem_freeSet hθ, sideLabel_nine_add (-θ)⟩

/-- The labelling by sides at the points `6 + i` and `9 - i`. -/
theorem sideLabel_six_add_I_and_nine_sub_I :
    sideLabel ((6 + Complex.I : ℂ) : OnePoint ℂ) = false ∧
      sideLabel ((9 - Complex.I : ℂ) : OnePoint ℂ) = true := by
  constructor
  · show decide ((15 / 2 : ℝ) < ((6 : ℂ) + Complex.I).re) = false
    norm_num
  · show decide ((15 / 2 : ℝ) < ((9 : ℂ) - Complex.I).re) = true
    norm_num

/-! ### Two quarter circles on the circle around `6`

A second configuration, with both arcs on circle `2`.  In the parameter `ζ` the first arc runs
from `1` to `i` with increasing argument, the second from `-i` to `-1` with decreasing argument.
What is left of circle `2` is two open quarter circles: the arguments in `(-π / 2, 0)`, between
the starts of the two arcs, and the arguments in `(π / 2, π)`, between their ends.  Circle `3`
carries no arc. -/

/-- The starting points of the two quarter arcs: `1` and `-i`. -/
def quarterStart : Fin 1 ⊕ Fin 1 → Circle :=
  Sum.elim (fun _ => 1) fun _ => Circle.exp (-(Real.pi / 2))

/-- The two quarter arcs in the parameter `ζ` of circle `2`, continued to all times: from their
starting points by the angle `π / 2` in unit time, the first with increasing and the second with
decreasing argument. -/
def quarterPoint (o : Fin 1 ⊕ Fin 1) (t : ℝ) : Circle :=
  quarterStart o * Circle.exp ((Sum.elim 1 (-1) o : ℝ) * (Real.pi / 2) * t)

/-- The points of the circles `2` and `3` that lie on neither quarter arc. -/
def quarterFreeSet : Set (OnePoint ℂ) :=
  {x | ∃ i ζ, (i ∉ range closedTwo ∧ ∀ o, ∀ t ∈ Icc (0 : ℝ) 1, (2 : Fin 4) = i →
    quarterPoint o t ≠ ζ) ∧ x = fourDiscs.boundaryParam i ζ}

/-- The argument of the point of a quarter arc at the time `t`. -/
def quarterAngle (o : Fin 1 ⊕ Fin 1) (t : ℝ) : ℝ :=
  Sum.elim (fun _ => Real.pi / 2 * t) (fun _ => -(Real.pi / 2) - Real.pi / 2 * t) o

/-- The points of the quarter arcs by their arguments. -/
theorem quarterPoint_eq_exp (o : Fin 1 ⊕ Fin 1) (t : ℝ) :
    quarterPoint o t = Circle.exp (quarterAngle o t) := by
  rcases o with o | o
  · show 1 * Circle.exp (1 * (Real.pi / 2) * t) = Circle.exp (Real.pi / 2 * t)
    rw [one_mul, one_mul]
  · show Circle.exp (-(Real.pi / 2)) * Circle.exp (-1 * (Real.pi / 2) * t) =
      Circle.exp (-(Real.pi / 2) - Real.pi / 2 * t)
    rw [← Circle.exp_add]
    congr 1
    ring

/-- The two quarter arcs are disjoint. -/
theorem quarterPoint_inl_ne_quarterPoint_inr {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (o o' : Fin 1) :
    quarterPoint (Sum.inl o) t ≠ quarterPoint (Sum.inr o') t' := by
  have hπ := Real.pi_pos
  rw [quarterPoint_eq_exp, quarterPoint_eq_exp]
  intro h
  have e : Real.pi / 2 * t = -(Real.pi / 2) - Real.pi / 2 * t' :=
    Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith)
      ⟨by show -Real.pi ≤ Real.pi / 2 * t; nlinarith [ht.1],
        by show Real.pi / 2 * t < Real.pi; nlinarith [ht.2]⟩
      ⟨by show -Real.pi ≤ -(Real.pi / 2) - Real.pi / 2 * t'; nlinarith [ht'.2],
        by show -(Real.pi / 2) - Real.pi / 2 * t' < Real.pi; nlinarith [ht'.1]⟩ h
  nlinarith [ht.1, ht'.1]

/-- The points of circle `2` with argument in `(-π / 2, 0)` or in `(π / 2, π)` lie on neither
quarter arc. -/
theorem boundaryParam_exp_mem_quarterFreeSet {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) 0 ∪ Ioo (Real.pi / 2) Real.pi) :
    fourDiscs.boundaryParam 2 (Circle.exp φ) ∈ quarterFreeSet := by
  have hπ := Real.pi_pos
  refine ⟨2, Circle.exp φ, ⟨(notMem_range_closedTwo_iff 2).2 (Or.inl rfl), ?_⟩, rfl⟩
  intro o t ht _ h
  rw [quarterPoint_eq_exp] at h
  have hφ' : φ ∈ Ico (-Real.pi) Real.pi := by
    rcases hφ with hφ | hφ <;> constructor <;> linarith [hφ.1, hφ.2]
  have hθ : quarterAngle o t ∈ Ico (-Real.pi) Real.pi := by
    rcases o with o | o
    · exact ⟨by show -Real.pi ≤ Real.pi / 2 * t; nlinarith [ht.1],
        by show Real.pi / 2 * t < Real.pi; nlinarith [ht.2]⟩
    · exact ⟨by show -Real.pi ≤ -(Real.pi / 2) - Real.pi / 2 * t; nlinarith [ht.2],
        by show -(Real.pi / 2) - Real.pi / 2 * t < Real.pi; nlinarith [ht.1]⟩
  have e := Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith) hθ hφ' h
  rcases o with o | o
  · have e' : Real.pi / 2 * t = φ := e
    rcases hφ with hφ | hφ
    · nlinarith [ht.1, hφ.2]
    · nlinarith [ht.2, hφ.1]
  · have e' : -(Real.pi / 2) - Real.pi / 2 * t = φ := e
    rcases hφ with hφ | hφ
    · nlinarith [ht.1, hφ.1]
    · nlinarith [ht.1, hφ.1]

/-- Just before their starts, the quarter arcs have their arguments in `(-π / 2, 0)`. -/
theorem exists_quarterPoint_eq_exp_of_mem_Ioo_neg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0)
    (o : Fin 1 ⊕ Fin 1) :
    ∃ φ ∈ Ioo (-(Real.pi / 2)) 0, quarterPoint o t = Circle.exp φ := by
  have hπ := Real.pi_pos
  rcases o with o | o
  · exact ⟨Real.pi / 2 * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, quarterPoint_eq_exp _ t⟩
  · exact ⟨-(Real.pi / 2) - Real.pi / 2 * t, ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩,
      quarterPoint_eq_exp _ t⟩

/-- Just after their ends, the quarter arcs have their arguments in `(π / 2, π)`. -/
theorem exists_quarterPoint_eq_exp_of_mem_Ioo_one {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2)
    (o : Fin 1 ⊕ Fin 1) :
    ∃ φ ∈ Ioo (Real.pi / 2) Real.pi, quarterPoint o t = Circle.exp φ := by
  have hπ := Real.pi_pos
  rcases o with o | o
  · exact ⟨Real.pi / 2 * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, quarterPoint_eq_exp _ t⟩
  · refine ⟨-(Real.pi / 2) - Real.pi / 2 * t + 2 * Real.pi,
      ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, ?_⟩
    rw [Circle.exp_add_two_pi]
    exact quarterPoint_eq_exp _ t

/-- A locally constant function on a set that contains the points of a boundary circle with
arguments in an open interval is constant on these points. -/
theorem apply_boundaryParam_exp_eq_of_isLocallyConstant {Λ : Type*} {F : Set (OnePoint ℂ)}
    {label : F → Λ} (hl : IsLocallyConstant label) {i : Fin 4} {a b : ℝ}
    (hF : ∀ φ ∈ Ioo a b, fourDiscs.boundaryParam i (Circle.exp φ) ∈ F) {φ φ' : ℝ}
    (hφ : φ ∈ Ioo a b) (hφ' : φ' ∈ Ioo a b) :
    label ⟨_, hF φ hφ⟩ = label ⟨_, hF φ' hφ'⟩ := by
  have hc : Continuous fun φ : Ioo a b => (⟨_, hF φ.1 φ.2⟩ : F) := by
    refine Continuous.subtype_mk ?_ _
    have e : (fun φ : Ioo a b => fourDiscs.boundaryParam i (Circle.exp φ.1)) =
        fun φ : Ioo a b => ((centre i + ((Circle.exp φ.1 : Circle) : ℂ)⁻¹ : ℂ) : OnePoint ℂ) :=
      funext fun φ => fourDiscs_boundaryParam i _
    rw [e]
    refine OnePoint.continuous_coe.comp (continuous_const.add ?_)
    have e' : (fun φ : Ioo a b => ((Circle.exp φ.1 : Circle) : ℂ)⁻¹) =
        fun φ : Ioo a b => ((Circle.exp (-φ.1) : Circle) : ℂ) :=
      funext fun φ => by rw [Circle.exp_neg, Circle.coe_inv]
    rw [e']
    exact continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_subtype_val.neg)
  have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact (hl.comp_continuous hc).apply_eq_of_preconnectedSpace ⟨φ, hφ⟩ ⟨φ', hφ'⟩

/-- A locally constant function on the rest of the circles `2` and `3`, with the values `a` just
before the start and `b` just after the end of the first quarter arc, and `c`, `d` likewise for
the second, has the value `a` on the whole quarter circle before the start of the first arc and
`b` on the whole quarter circle after its end, and `a = c`, `b = d`: the two arcs start on one
connected piece of the rest and end on the other. -/
theorem apply_quarterPoint_eq_of_isLocallyConstant {Λ : Type*} {a b c d : Λ}
    {label : quarterFreeSet → Λ} (h1 : IsLocallyConstant label)
    (h2 : ∀ o, ∀ᶠ t in 𝓝[<] (0 : ℝ),
      ∃ h : fourDiscs.boundaryParam 2 (quarterPoint o t) ∈ quarterFreeSet,
        label ⟨_, h⟩ = Sum.elim (fun _ => a) (fun _ => c) o)
    (h3 : ∀ o, ∀ᶠ t in 𝓝[>] (1 : ℝ),
      ∃ h : fourDiscs.boundaryParam 2 (quarterPoint o t) ∈ quarterFreeSet,
        label ⟨_, h⟩ = Sum.elim (fun _ => b) (fun _ => d) o) :
    (∀ t ∈ Ioo (-1 : ℝ) 0, ∀ h, label ⟨fourDiscs.boundaryParam 2
      (quarterPoint (Sum.inl 0) t), h⟩ = a) ∧
    (∀ t ∈ Ioo (1 : ℝ) 2, ∀ h, label ⟨fourDiscs.boundaryParam 2
      (quarterPoint (Sum.inl 0) t), h⟩ = b) ∧ a = c ∧ b = d := by
  have hF₄ : ∀ φ ∈ Ioo (-(Real.pi / 2)) 0,
      fourDiscs.boundaryParam 2 (Circle.exp φ) ∈ quarterFreeSet :=
    fun φ hφ => boundaryParam_exp_mem_quarterFreeSet (Or.inl hφ)
  have hF₂ : ∀ φ ∈ Ioo (Real.pi / 2) Real.pi,
      fourDiscs.boundaryParam 2 (Circle.exp φ) ∈ quarterFreeSet :=
    fun φ hφ => boundaryParam_exp_mem_quarterFreeSet (Or.inr hφ)
  -- the value at one time before the start, or after the end, of an arc is the value on the
  -- whole quarter circle there
  have key₄ : ∀ (o : Fin 1 ⊕ Fin 1) (t : ℝ) (_ : t ∈ Ioo (-1 : ℝ) 0)
      (h : fourDiscs.boundaryParam 2 (quarterPoint o t) ∈ quarterFreeSet) (φ : ℝ)
      (hφ : φ ∈ Ioo (-(Real.pi / 2)) 0), label ⟨_, h⟩ = label ⟨_, hF₄ φ hφ⟩ := by
    intro o t ht h φ hφ
    obtain ⟨φ₀, hφ₀, e⟩ := exists_quarterPoint_eq_exp_of_mem_Ioo_neg ht o
    exact (congrArg label (Subtype.ext (congrArg (fourDiscs.boundaryParam 2) e))).trans
      (apply_boundaryParam_exp_eq_of_isLocallyConstant h1 hF₄ hφ₀ hφ)
  have key₂ : ∀ (o : Fin 1 ⊕ Fin 1) (t : ℝ) (_ : t ∈ Ioo (1 : ℝ) 2)
      (h : fourDiscs.boundaryParam 2 (quarterPoint o t) ∈ quarterFreeSet) (φ : ℝ)
      (hφ : φ ∈ Ioo (Real.pi / 2) Real.pi), label ⟨_, h⟩ = label ⟨_, hF₂ φ hφ⟩ := by
    intro o t ht h φ hφ
    obtain ⟨φ₀, hφ₀, e⟩ := exists_quarterPoint_eq_exp_of_mem_Ioo_one ht o
    exact (congrArg label (Subtype.ext (congrArg (fourDiscs.boundaryParam 2) e))).trans
      (apply_boundaryParam_exp_eq_of_isLocallyConstant h1 hF₂ hφ₀ hφ)
  have hπ := Real.pi_pos
  have hm₄ : -(Real.pi / 4) ∈ Ioo (-(Real.pi / 2)) 0 := ⟨by linarith, by linarith⟩
  have hm₂ : 3 * Real.pi / 4 ∈ Ioo (Real.pi / 2) Real.pi := ⟨by linarith, by linarith⟩
  obtain ⟨t, ⟨h, hl⟩, ht⟩ := ((h2 (Sum.inl 0)).and
    (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
  obtain ⟨t', ⟨h', hl'⟩, ht'⟩ := ((h3 (Sum.inl 0)).and
    (Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num))).exists
  obtain ⟨u, ⟨k, kl⟩, hu⟩ := ((h2 (Sum.inr 0)).and
    (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
  obtain ⟨u', ⟨k', kl'⟩, hu'⟩ := ((h3 (Sum.inr 0)).and
    (Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num))).exists
  have ha : label ⟨_, hF₄ _ hm₄⟩ = a := (key₄ _ t ht h _ hm₄).symm.trans hl
  have hb : label ⟨_, hF₂ _ hm₂⟩ = b := (key₂ _ t' ht' h' _ hm₂).symm.trans hl'
  have hc : label ⟨_, hF₄ _ hm₄⟩ = c := (key₄ _ u hu k _ hm₄).symm.trans kl
  have hd : label ⟨_, hF₂ _ hm₂⟩ = d := (key₂ _ u' hu' k' _ hm₂).symm.trans kl'
  exact ⟨fun s hs hmem => (key₄ _ s hs hmem _ hm₄).trans ha,
    fun s hs hmem => (key₂ _ s hs hmem _ hm₂).trans hb, ha.symm.trans hc, hb.symm.trans hd⟩

/-- A labelling of the circles `2` and `3` by the sides of the line `Re z = 6` through the centre
of circle `2`: `true` to the left of it, `false` to the right. -/
def quarterLabel (x : OnePoint ℂ) : Bool := x.elim false fun z => decide (z.re < 6)

/-- The real part of the point of circle `2` at the parameter `e^{iφ}` is `6 + cos φ`. -/
theorem fourDiscs_boundaryParam_two_exp (φ : ℝ) :
    fourDiscs.boundaryParam 2 (Circle.exp φ) = ((6 + (Circle.exp (-φ) : ℂ) : ℂ) : OnePoint ℂ) ∧
      ((6 : ℂ) + (Circle.exp (-φ) : ℂ)).re = 6 + Real.cos φ := by
  constructor
  · rw [fourDiscs_boundaryParam, centre_two, Circle.exp_neg, Circle.coe_inv]
  · rw [Circle.coe_exp, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    norm_num

/-- The quarter circle of arguments in `(-π / 2, 0)` is labelled `false`. -/
theorem quarterLabel_of_mem_Ioo_neg {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) 0) :
    quarterLabel (fourDiscs.boundaryParam 2 (Circle.exp φ)) = false := by
  rw [(fourDiscs_boundaryParam_two_exp φ).1]
  refine decide_eq_false (not_lt.2 ?_)
  rw [(fourDiscs_boundaryParam_two_exp φ).2]
  linarith [Real.cos_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩]

/-- The quarter circle of arguments in `(π / 2, π)` is labelled `true`. -/
theorem quarterLabel_of_mem_Ioo_pi {φ : ℝ} (hφ : φ ∈ Ioo (Real.pi / 2) Real.pi) :
    quarterLabel (fourDiscs.boundaryParam 2 (Circle.exp φ)) = true := by
  rw [(fourDiscs_boundaryParam_two_exp φ).1]
  refine decide_eq_true ?_
  rw [(fourDiscs_boundaryParam_two_exp φ).2]
  linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hφ.1 (by linarith [hφ.2, Real.pi_pos])]

/-- Just before their starts the quarter arcs are in the rest of circle `2`, labelled `false`. -/
theorem quarterLabel_quarterPoint_of_mem_Ioo_neg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0)
    (o : Fin 1 ⊕ Fin 1) :
    ∃ _ : fourDiscs.boundaryParam 2 (quarterPoint o t) ∈ quarterFreeSet,
      quarterLabel (fourDiscs.boundaryParam 2 (quarterPoint o t)) =
        Sum.elim (fun _ => false) (fun _ => false) o := by
  obtain ⟨φ, hφ, e⟩ := exists_quarterPoint_eq_exp_of_mem_Ioo_neg ht o
  rw [e]
  refine ⟨boundaryParam_exp_mem_quarterFreeSet (Or.inl hφ), ?_⟩
  rw [quarterLabel_of_mem_Ioo_neg hφ]
  rcases o with o | o <;> rfl

/-- Just after their ends the quarter arcs are in the rest of circle `2`, labelled `true`. -/
theorem quarterLabel_quarterPoint_of_mem_Ioo_one {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2)
    (o : Fin 1 ⊕ Fin 1) :
    ∃ _ : fourDiscs.boundaryParam 2 (quarterPoint o t) ∈ quarterFreeSet,
      quarterLabel (fourDiscs.boundaryParam 2 (quarterPoint o t)) =
        Sum.elim (fun _ => true) (fun _ => true) o := by
  obtain ⟨φ, hφ, e⟩ := exists_quarterPoint_eq_exp_of_mem_Ioo_one ht o
  rw [e]
  refine ⟨boundaryParam_exp_mem_quarterFreeSet (Or.inr hφ), ?_⟩
  rw [quarterLabel_of_mem_Ioo_pi hφ]
  rcases o with o | o <;> rfl

/-- A point of the unit circle with real part `0` is `i` or `-i`. -/
theorem eq_exp_pi_div_two_or_of_re_eq_zero {ζ : Circle} (h : (ζ : ℂ).re = 0) :
    ζ = Circle.exp (Real.pi / 2) ∨ ζ = Circle.exp (-(Real.pi / 2)) := by
  have h1 : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
    have h2 := Complex.normSq_apply (ζ : ℂ)
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe] at h2
    linarith
  rw [h, mul_zero, zero_add] at h1
  rcases mul_self_eq_one_iff.1 h1 with him | him
  · left
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
    · rw [him, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  · right
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two]
    · rw [him, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]

/-- The labelling by the sides of the line `Re z = 6` is locally constant on the rest of the
circles `2` and `3`: the two points of circle `2` on the line are ends of the quarter arcs. -/
theorem isLocallyConstant_quarterLabel :
    IsLocallyConstant fun x : quarterFreeSet => quarterLabel x.1 := by
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨x, i, ζ, ⟨hi, hζ⟩, rfl⟩
  -- the real part of the point is not `6`
  have hne : ((centre i : ℂ) + (ζ : ℂ)⁻¹).re ≠ 6 := by
    have hre : ((ζ : ℂ)⁻¹).re = (ζ : ℂ).re := by
      rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.conj_re]
    rcases (notMem_range_closedTwo_iff i).1 hi with rfl | rfl
    · rw [centre_two, Complex.add_re, hre]
      intro h
      have h0 : (ζ : ℂ).re = 0 := by
        have h6 : (6 : ℂ).re = 6 := by norm_num
        linarith
      rcases eq_exp_pi_div_two_or_of_re_eq_zero h0 with rfl | rfl
      · refine hζ (Sum.inl 0) 1 ⟨zero_le_one, le_rfl⟩ rfl ?_
        rw [quarterPoint_eq_exp]
        show Circle.exp (Real.pi / 2 * 1) = _
        rw [mul_one]
      · refine hζ (Sum.inr 0) 0 ⟨le_rfl, zero_le_one⟩ rfl ?_
        rw [quarterPoint_eq_exp]
        show Circle.exp (-(Real.pi / 2) - Real.pi / 2 * 0) = _
        rw [mul_zero, sub_zero]
    · rw [centre_three, Complex.add_re, hre]
      have h1 := Complex.abs_re_le_norm (ζ : ℂ)
      rw [Circle.norm_coe] at h1
      have h9 : (9 : ℂ).re = 9 := by norm_num
      intro h
      linarith [neg_abs_le (ζ : ℂ).re]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | z.re < 6}),
      (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt Complex.continuous_re continuous_const)).preimage continuous_subtype_val,
      ⟨_, hlt, (fourDiscs_boundaryParam i ζ).symm⟩, ?_⟩
    rintro ⟨-, hy⟩ ⟨z, hz, rfl⟩
    show quarterLabel (z : OnePoint ℂ) = quarterLabel (fourDiscs.boundaryParam i ζ)
    rw [fourDiscs_boundaryParam]
    exact (decide_eq_true hz).trans (decide_eq_true hlt).symm
  · refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 6 < z.re}),
      (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt continuous_const Complex.continuous_re)).preimage continuous_subtype_val,
      ⟨_, hgt, (fourDiscs_boundaryParam i ζ).symm⟩, ?_⟩
    rintro ⟨-, hy⟩ ⟨z, hz, rfl⟩
    show quarterLabel (z : OnePoint ℂ) = quarterLabel (fourDiscs.boundaryParam i ζ)
    rw [fourDiscs_boundaryParam]
    exact (decide_eq_false (not_lt.2 (le_of_lt hz))).trans
      (decide_eq_false (not_lt.2 (le_of_lt hgt))).symm

end SphereFourDiscs

end
