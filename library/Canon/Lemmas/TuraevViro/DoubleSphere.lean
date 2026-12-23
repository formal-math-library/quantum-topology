/-
The double of a tetrahedron as a triangulation of the 3-sphere, with its local forms.
-/
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Lemmas.TuraevViro.EdgewiseGluing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.IntermediateValue

/-!
# The double of a tetrahedron in the 3-sphere

The two tetrahedra are pushed off their common boundary to the two sides of the hyperplane of the
tetrahedron by the product of the barycentric coordinates, and then projected to the sphere from
the barycentre.

## Main definitions

* `TuraevViro.DoubleSphere.triangulation`: the triangulation of the sphere by the double.

## Main results

* `TuraevViro.DoubleSphere.exists_localForm`: near each barycentre a numbering of the vertices
  gives a map of `ℝ³` which preserves orientation exactly for one orientation of the chart.
-/

noncomputable section

open Filter Topology Metric Module
open scoped Manifold RealInnerProductSpace

namespace TuraevViro.DoubleSphere

/-- The unit sphere of `ℝ⁴`. -/
abbrev Carrier : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The two sides of the hyperplane of the tetrahedron. -/
def sign (t : Bool) : ℝ := if t then -1 else 1

/-- The product of the barycentric coordinates. -/
def height (x : Fin 4 → ℝ) : ℝ := x 0 * x 1 * x 2 * x 3

/-- A point pushed off the hyperplane, seen from the barycentre. -/
def lift (t : Bool) (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => x i - 1 / 4 + sign t * height x

/-- The sign is not zero. -/
theorem sign_ne_zero (t : Bool) : sign t ≠ 0 := by cases t <;> simp [sign]

/-- The pushed point is never the barycentre. -/
theorem lift_ne_zero (t : Bool) {x : Fin 4 → ℝ} (hs : ∑ i, x i = 1) : lift t x ≠ 0 := by
  intro h
  have hc : ∀ i, x i - 1 / 4 + sign t * height x = 0 := fun i =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  rw [Fin.sum_univ_four] at hs
  have := hc 0; have := hc 1; have := hc 2; have := hc 3
  have e : ∀ i, x i = 1 / 4 := fun i => by linarith [hc i]
  cases t <;> simp [sign, height, e] at *

/-- Along a segment from the barycentre the product of the coordinates decreases. -/
theorem height_le {x x' : Fin 4 → ℝ} (hx' : ∀ i, 0 ≤ x' i) (hs : ∑ i, x' i = 1) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : ∀ i, x i = (1 - a) * (1 / 4) + a * x' i) :
    height x' ≤ height x := by
  have g : ∀ i, 0 ≤ x i := fun i => by rw [hx]; nlinarith [hx' i]
  have hP : height x' ≤ (1 / 4) ^ (4 : ℕ) := by
    rw [Fin.sum_univ_four] at hs
    have h := Real.geom_mean_le_arith_mean4_weighted (w₁ := 1/4) (w₂ := 1/4) (w₃ := 1/4)
      (w₄ := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hx' 0) (hx' 1) (hx' 2) (hx' 3) (by norm_num)
    rw [← Real.mul_rpow (hx' 0) (hx' 1), ← Real.mul_rpow (mul_nonneg (hx' 0) (hx' 1)) (hx' 2),
      ← Real.mul_rpow (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3)] at h
    have h4 := pow_le_pow_left₀ (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3)) _) h 4
    rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul
      (mul_nonneg (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3))] at h4
    norm_num at h4
    calc height x' ≤ (1/4 * x' 0 + 1/4 * x' 1 + 1/4 * x' 2 + 1/4 * x' 3) ^ 4 := h4
      _ = _ := by rw [show (1/4 * x' 0 + 1/4 * x' 1 + 1/4 * x' 2 + 1/4 * x' 3 : ℝ) =
          1/4 by linarith]
  have hP0 : 0 ≤ height x' :=
    mul_nonneg (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3)
  have hw : ∀ i, (1 / 4 : ℝ) ^ (1 - a) * x' i ^ a ≤ x i := fun i => by
    rw [hx]
    exact Real.geom_mean_le_arith_mean2_weighted (by linarith) ha0 (by norm_num) (hx' i) (by ring)
  calc height x' = height x' ^ (1 - a) * height x' ^ a := by
        rw [← Real.rpow_add' hP0 (by norm_num)]; norm_num
    _ ≤ ((1 / 4) ^ (4 : ℕ)) ^ (1 - a) * height x' ^ a :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hP0 hP (by linarith))
          (Real.rpow_nonneg hP0 _)
    _ = ((1/4) ^ (1 - a) * x' 0 ^ a) * ((1/4) ^ (1 - a) * x' 1 ^ a) *
          ((1/4) ^ (1 - a) * x' 2 ^ a) * ((1/4) ^ (1 - a) * x' 3 ^ a) := by
        rw [height, Real.mul_rpow (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3),
          Real.mul_rpow (mul_nonneg (hx' 0) (hx' 1)) (hx' 2), Real.mul_rpow (hx' 0) (hx' 1),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm ((4 : ℕ) : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        ring
    _ ≤ height x := by
        have h0 : ∀ i, 0 ≤ (1 / 4 : ℝ) ^ (1 - a) * x' i ^ a := fun i =>
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hx' i) _)
        exact mul_le_mul (mul_le_mul (mul_le_mul (hw 0) (hw 1) (h0 1) (g 0)) (hw 2) (h0 2)
          (mul_nonneg (g 0) (g 1))) (hw 3) (h0 3) (mul_nonneg (mul_nonneg (g 0) (g 1)) (g 2))

/-- Two points on one ray from the barycentre are equal or glued. -/
theorem lift_eq {t t' : Bool} {x x' : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hx' : x' ∈ stdSimplex ℝ (Fin 4)) {c : ℝ} (hc : 1 ≤ c)
    (h : lift t' x' = c • lift t x) : x = x' ∧ (t = t' ∨ ∃ i, x i = 0) := by
  have hi : ∀ i, x' i - 1 / 4 + sign t' * height x' =
      c * (x i - 1 / 4 + sign t * height x) := fun i =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  have hs := hx.2
  have hs' := hx'.2
  rw [Fin.sum_univ_four] at hs hs'
  have hh : sign t' * height x' = c * (sign t * height x) := by
    linear_combination (hi 0 + hi 1 + hi 2 + hi 3) / 4 - hs' / 4 + c * hs / 4
  have hl : ∀ i, x' i - 1 / 4 = c * (x i - 1 / 4) := fun i => by linarith [hi i]
  have hp : 0 ≤ height x := mul_nonneg (mul_nonneg (mul_nonneg (hx.1 0) (hx.1 1)) (hx.1 2)) (hx.1 3)
  have hp' : 0 ≤ height x' :=
    mul_nonneg (mul_nonneg (mul_nonneg (hx'.1 0) (hx'.1 1)) (hx'.1 2)) (hx'.1 3)
  have hmono : height x' ≤ height x := height_le hx'.1 hx'.2 (a := c⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ hc) fun i => by
      have := hl i
      field_simp
      linarith
  rcases hp.eq_or_lt with h0 | h0
  · obtain ⟨i, hi0⟩ : ∃ i, x i = 0 := by
      have h0' := h0.symm
      simp only [height, mul_eq_zero] at h0'
      rcases h0' with ((h | h) | h) | h <;> exact ⟨_, h⟩
    have c1 : c = 1 := le_antisymm (by nlinarith [hl i, hx'.1 i]) hc
    exact ⟨funext fun j => by have := hl j; rw [c1] at this; linarith, Or.inr ⟨i, hi0⟩⟩
  · have key : height x' = c * height x ∧ t = t' := by
      cases t <;> cases t' <;> simp [sign] at hh ⊢ <;> nlinarith
    have c1 : c = 1 := le_antisymm (by nlinarith [key.1]) hc
    exact ⟨funext fun j => by have := hl j; rw [c1] at this; linarith, Or.inl key.2⟩

/-- Every direction is that of a pushed point. -/
theorem exists_lift_eq_smul (v : Carrier) :
    ∃ t, ∃ x ∈ stdSimplex ℝ (Fin 4), ∃ r : ℝ,
      0 < r ∧ lift t x = r • (v : EuclideanSpace ℝ (Fin 4)) := by
  set k : ℝ := (∑ i, (v : EuclideanSpace ℝ (Fin 4)) i) / 4 with hk
  let w : Fin 4 → ℝ := fun i => (v : EuclideanSpace ℝ (Fin 4)) i - k
  have hw : ∑ i, w i = 0 := by simp [w, hk, Fin.sum_univ_four]; ring
  let point : ℝ → Fin 4 → ℝ := fun r i => 1 / 4 + r * w i
  have h1 : ∀ r, ∑ i, point r i = 1 := fun r => by
    simp only [point, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
    norm_num
  suffices ∃ r : ℝ, 0 < r ∧ (∀ i, 0 ≤ point r i) ∧ height (point r) = r * |k| by
    obtain ⟨r, hr, hpos, hh⟩ := this
    refine ⟨decide (k < 0), point r, ⟨hpos, h1 r⟩, r, hr, PiLp.ext fun i => ?_⟩
    have hs : sign (decide (k < 0)) * (r * |k|) = r * k := by
      by_cases hk0 : k < 0
      · simp [sign, hk0, abs_of_neg hk0]
      · simp [sign, hk0, abs_of_nonneg (not_lt.1 hk0)]
    simp only [lift, hh, hs, PiLp.smul_apply, smul_eq_mul]
    simp [point, w]
    ring
  have hh0 : height (point 0) = 1 / 256 := by simp [point, height]; norm_num
  by_cases hzero : ∀ i, w i = 0
  · have hk0 : 0 < |k| := by
      refine abs_pos.2 fun hk0 => ne_zero_of_mem_unit_sphere v (PiLp.ext fun i => ?_)
      have := hzero i
      simp only [w, hk0, sub_zero] at this
      simpa using this
    refine ⟨1 / 256 / |k|, by positivity, fun i => by simp [point, hzero], ?_⟩
    rw [div_mul_cancel₀ _ hk0.ne']
    simp [point, hzero, height]
    norm_num
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hneg : w i₀ < 0 := by
    by_contra hcon
    exact hzero fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
      (not_lt.1 hcon).trans (hmin j hj)).1 hw i (Finset.mem_univ _)
  set R : ℝ := 1 / 4 / -w i₀ with hR
  have hR0 : 0 < R := div_pos (by norm_num) (neg_pos.2 hneg)
  have hRw : R * w i₀ = -(1 / 4) := by
    rw [hR, div_mul_eq_mul_div, div_eq_iff (neg_pos.2 hneg).ne']
    ring
  have hpoint : point R i₀ = 0 := by simp only [point, hRw]; norm_num
  have hend : height (point R) - R * |k| ≤ 0 := by
    have : height (point R) = 0 := by fin_cases i₀ <;> simp_all [height]
    rw [this, zero_sub, neg_nonpos]
    positivity
  have hstart : 0 < height (point 0) - 0 * |k| := by rw [hh0]; norm_num
  have hcont : ContinuousOn (fun r => height (point r) - r * |k|) (Set.Icc 0 R) := by
    simp only [height, point]
    fun_prop
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hR0.le hcont ⟨hend, hstart.le⟩
  have hr0' : 0 < r := hr.1.lt_of_ne fun h0 => by subst h0; linarith
  refine ⟨r, hr0', fun i => ?_, by linarith⟩
  simp only [point]
  nlinarith [hmin i (Finset.mem_univ _), hr.1, hr.2, hRw, mul_nonneg hr.1 (sub_nonneg.2
    (hmin i (Finset.mem_univ _))), mul_nonneg (sub_nonneg.2 hr.2) (neg_pos.2 hneg).le]

/-- The space glued from two tetrahedra along their boundaries. -/
abbrev Glued : Type :=
  GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ _ => False

/-- The direction of a pushed point. -/
def direction (t : Bool) (x : truncatedTetrahedron fun _ : Fin 4 => False) : Carrier :=
  ⟨‖lift t x.1‖⁻¹ • lift t x.1, by simp [norm_smul, lift_ne_zero t x.2.1.2]⟩

/-- The map of the double to the sphere. -/
def toSphere : Glued → Carrier :=
  Quot.lift (fun p => direction p.1 p.2) fun p q h => by
    obtain ⟨f, -, h2, -, h4⟩ := h
    have e : (q.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) := h4
    have h0 : height (p.2 : Fin 4 → ℝ) = 0 := by
      change (p.2 : Fin 4 → ℝ) f = 0 at h2
      fin_cases f <;> simp_all [height]
    have : lift q.1 q.2.1 = lift p.1 p.2.1 := by simp [lift, e, h0]
    exact Subtype.ext (by simp [direction, this])

/-- The map to the sphere is continuous. -/
theorem continuous_toSphere : Continuous toSphere := by
  refine continuous_quot_lift _ (continuous_sigma fun t => Continuous.subtype_mk ?_ _)
  have hc : Continuous fun x : truncatedTetrahedron (fun _ : Fin 4 => False) => lift t x.1 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      have hj : ∀ j, Continuous fun a : truncatedTetrahedron (fun _ : Fin 4 => False) => a.1 j :=
        fun j => (continuous_apply j).comp continuous_subtype_val
      exact ((hj i).sub continuous_const).add
        (continuous_const.mul ((((hj 0).mul (hj 1)).mul (hj 2)).mul (hj 3))))
  exact (hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (lift_ne_zero t x.2.1.2)).smul hc

/-- The map to the sphere is injective. -/
theorem injective_toSphere : Function.Injective toSphere := by
  have key : ∀ (p q : Σ _ : Bool, truncatedTetrahedron fun _ : Fin 4 => False),
      toSphere (Quot.mk _ p) = toSphere (Quot.mk _ q) →
      ‖lift p.1 p.2.1‖ ≤ ‖lift q.1 q.2.1‖ → (Quot.mk _ p : Glued) = Quot.mk _ q := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h hle
    have hv := congrArg Subtype.val h
    have h0 : 0 < ‖lift t x.1‖ := norm_pos_iff.2 (lift_ne_zero t x.2.1.2)
    have h0' : 0 < ‖lift t' x'.1‖ := norm_pos_iff.2 (lift_ne_zero t' x'.2.1.2)
    have e : lift t' x'.1 = (‖lift t' x'.1‖ * ‖lift t x.1‖⁻¹) • lift t x.1 := by
      change ‖lift t x.1‖⁻¹ • lift t x.1 = ‖lift t' x'.1‖⁻¹ • lift t' x'.1 at hv
      rw [mul_smul, hv, smul_inv_smul₀ h0'.ne']
    obtain ⟨exx, ht⟩ := lift_eq x.2.1 x'.2.1
      (by rw [← div_eq_mul_inv, le_div_iff₀ h0, one_mul]; exact hle) e
    obtain rfl := Subtype.ext exx
    rcases ht with rfl | ⟨i, hi⟩
    · rfl
    cases t <;> cases t'
    exacts [rfl, Quot.sound ⟨i, rfl, hi, rfl, rfl⟩, (Quot.sound ⟨i, rfl, hi, rfl, rfl⟩).symm, rfl]
  intro a b h
  obtain ⟨p, rfl⟩ := Quot.exists_rep a
  obtain ⟨q, rfl⟩ := Quot.exists_rep b
  rcases le_total ‖lift p.1 p.2.1‖ ‖lift q.1 q.2.1‖ with hle | hle
  · exact key p q h hle
  · exact (key q p h.symm hle).symm

/-- The map to the sphere is surjective. -/
theorem surjective_toSphere : Function.Surjective toSphere := by
  intro v
  obtain ⟨t, x, hx, r, hr, h⟩ := exists_lift_eq_smul v
  refine ⟨Quot.mk _ ⟨t, ⟨x, hx, fun _ hI => hI.elim⟩⟩, Subtype.ext ?_⟩
  change ‖lift t x‖⁻¹ • lift t x = _
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere v, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- The double of a tetrahedron as a triangulation of the sphere. -/
@[reducible] def triangulation : GluedTetrahedra Carrier where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo :=
    haveI : CompactSpace (truncatedTetrahedron fun _ : Fin 4 => False) :=
      isCompact_iff_compactSpace.1 (by
        simpa [truncatedTetrahedron] using isCompact_stdSimplex ℝ (Fin 4))
    haveI : CompactSpace Glued := inferInstanceAs (CompactSpace (Quot _))
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective toSphere ⟨injective_toSphere, surjective_toSphere⟩)
      continuous_toSphere

/-- The barycentre in the coordinates of three vertices. -/
def centre : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4

/-- The image of a barycentre. -/
def pole (t : Bool) : Carrier :=
  ⟨WithLp.toLp 2 fun _ => sign t / 2, by
    have : ‖(WithLp.toLp 2 fun _ : Fin 4 => sign t / 2 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      cases t <;> simp [sign] <;> norm_num
    simpa [pow_eq_one_iff_of_nonneg] using this⟩

/-- The point with three given barycentric coordinates, in the order of a numbering. -/
def coords (π : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  fun a => (Fin.cons (1 - ∑ i, y i) fun i => y i : Fin 4 → ℝ) (π.symm a)

/-- The coordinates add up to one. -/
theorem sum_coords (π : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) :
    ∑ a, coords π y a = 1 := by
  unfold coords
  rw [Equiv.sum_comp π.symm (Fin.cons (1 - ∑ i, y i) fun i => y i : Fin 4 → ℝ), Fin.sum_cons]
  ring

/-- A point is determined by three of its coordinates. -/
theorem eq_coords (π : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) {x : Fin 4 → ℝ}
    (hs : ∑ a, x a = 1) (h : ∀ i : Fin 3, x (π i.succ) = y i) : x = coords π y := by
  funext a
  obtain ⟨b, rfl⟩ := π.surjective a
  unfold coords
  rw [π.symm_apply_apply]
  refine Fin.cases ?_ (fun i => by rw [Fin.cons_succ, h]) b
  rw [Fin.cons_zero, ← hs, ← Equiv.sum_comp π x, Fin.sum_univ_succ, Finset.sum_congr rfl
    fun i _ => h i]
  ring

/-- The map from three coordinates to the sphere. -/
def chartMap (t : Bool) (π : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) : Carrier :=
  ⟨‖lift t (coords π y)‖⁻¹ • lift t (coords π y), by
    simp [norm_smul, lift_ne_zero t (sum_coords π y)]⟩

/-- The three coordinates of a displacement from the barycentre, as a vector of sum zero. -/
def hyperplaneVector (π : Equiv.Perm (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun z := WithLp.toLp 2 fun a => (Fin.cons (-∑ i, z i) fun i => z i : Fin 4 → ℝ) (π.symm a)
  map_add' z z' := PiLp.ext fun a => by
    obtain ⟨b, rfl⟩ := π.surjective a
    refine Fin.cases ?_ (fun i => by simp) b
    simp [Finset.sum_add_distrib]
    ring
  map_smul' r z := PiLp.ext fun a => by
    obtain ⟨b, rfl⟩ := π.surjective a
    refine Fin.cases ?_ (fun i => by simp) b
    simp [Finset.mul_sum]

/-- The displacement from the barycentre, in the tangent hyperplane at the pole. -/
def hyperplaneMap (t : Bool) (π : Equiv.Perm (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      (ℝ ∙ ((-pole t : Carrier) : EuclideanSpace ℝ (Fin 4)))ᗮ :=
  (hyperplaneVector π).codRestrict _ fun z => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [hyperplaneVector, LinearMap.coe_mk, AddHom.coe_mk, pole, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, coe_neg_sphere, PiLp.neg_apply, ← Finset.sum_mul]
    rw [Equiv.sum_comp π.symm (Fin.cons (-∑ i, z i) fun i => z i : Fin 4 → ℝ), Fin.sum_cons]
    simp

/-- The linear part of a numbering in the chart at the pole. -/
def linearPart (t : Bool) (π : Equiv.Perm (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  LinearMap.linearEquivOfInjective
    (((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
      (ne_zero_of_mem_unit_sphere (-pole t))).repr.toLinearEquiv.toLinearMap) ∘ₗ hyperplaneMap t π)
    (fun z z' h₀ => PiLp.ext fun i => by
      have h : hyperplaneMap t π z = hyperplaneMap t π z' :=
        (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
          (ne_zero_of_mem_unit_sphere (-pole t))).repr.injective h₀
      have h' : hyperplaneVector π z (π i.succ) = hyperplaneVector π z' (π i.succ) :=
        congrArg (fun u : (ℝ ∙ ((-pole t : Carrier) : EuclideanSpace ℝ (Fin 4)))ᗮ =>
          (u : EuclideanSpace ℝ (Fin 4)) (π i.succ)) h
      simpa [hyperplaneVector] using h') rfl

/-- Seen in the chart at the pole, a numbering is a positive multiple of a linear isomorphism. -/
theorem exists_linearForm (t : Bool) (π : Equiv.Perm (Fin 4)) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ, 0 < φ centre ∧ (∀ᶠ y in 𝓝 centre, ContinuousAt φ y) ∧
      chartMap t π centre = pole t ∧
      ∀ y, extChartAt (𝓡 3) (pole t) (chartMap t π y) = φ y • linearPart t π (y - centre) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set v : EuclideanSpace ℝ (Fin 4) := ((-pole t : Carrier) : EuclideanSpace ℝ (Fin 4)) with hv
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere (-pole t))).repr
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun y => lift t (coords π y)
  have hu : Continuous u := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    have hcoord : ∀ a, Continuous fun y => coords π y a := fun a => by
      simp only [coords]
      cases π.symm a using Fin.cases <;> simp <;> fun_prop
    exact ((hcoord a).sub continuous_const).add (continuous_const.mul
      ((((hcoord 0).mul (hcoord 1)).mul (hcoord 2)).mul (hcoord 3)))
  have hcoord : coords π centre = fun _ => 1 / 4 :=
    (eq_coords π centre (by simp) fun i => rfl).symm
  have hu0 : u centre = (1 / 128 : ℝ) • (pole t : EuclideanSpace ℝ (Fin 4)) := by
    ext i
    simp [u, lift, hcoord, height, pole]
    ring
  have hn0 : ‖u centre‖ = 1 / 128 := by
    rw [hu0, norm_smul, norm_eq_of_mem_sphere]; norm_num
  have hden : 0 < ‖u centre‖ + ⟪(pole t : EuclideanSpace ℝ (Fin 4)), u centre⟫ := by
    rw [hn0, hu0, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  have hdc : Continuous fun y => ‖u y‖ + ⟪(pole t : EuclideanSpace ℝ (Fin 4)), u y⟫ :=
    hu.norm.add (continuous_const.inner hu)
  refine ⟨fun y => 2 / (‖u y‖ + ⟪(pole t : EuclideanSpace ℝ (Fin 4)), u y⟫),
    div_pos two_pos hden, ?_, ?_, fun y => ?_⟩
  · filter_upwards [hdc.continuousAt.eventually (lt_mem_nhds hden)] with y hy
    exact continuousAt_const.div hdc.continuousAt hy.ne'
  · refine Subtype.ext ?_
    change ‖u centre‖⁻¹ • u centre = _
    rw [hn0, hu0, smul_smul]
    norm_num
  have hne : ‖u y‖ ≠ 0 := norm_ne_zero_iff.2 (lift_ne_zero t (sum_coords π y))
  have hproj : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (u y) = hyperplaneMap t π (y - centre) := by
    have hsplit : u y = hyperplaneVector π (y - centre) +
        (-(2 * sign t * (sign t * height (coords π y)))) • v := by
      ext a
      obtain ⟨b, rfl⟩ := π.surjective a
      have hsq : sign t * sign t = 1 := by cases t <;> simp [sign]
      refine Fin.cases ?_ (fun i => ?_) b
      · simp [u, lift, hyperplaneVector, coords, v, pole, centre, Finset.sum_sub_distrib]
        linear_combination (-(sign t * height (coords π y))) * hsq
      · simp [u, lift, hyperplaneVector, coords, v, pole, centre]
        linear_combination (-(sign t * height (coords π y))) * hsq
    rw [hsplit, show hyperplaneVector π (y - centre) =
      (hyperplaneMap t π (y - centre) : EuclideanSpace ℝ (Fin 4)) from rfl, map_add, map_smul,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (Submodule.mem_span_singleton_self v), smul_zero, add_zero]
  change U (stereographic (norm_eq_of_mem_sphere (-pole t)) (chartMap t π y)) = _
  rw [stereographic_apply]
  change U ((2 / (1 - ⟪v, ‖u y‖⁻¹ • u y⟫)) •
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (‖u y‖⁻¹ • u y)) = _
  rw [map_smul ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto), hproj, smul_smul, LinearIsometryEquiv.map_smul]
  refine congrArg₂ (· • ·) ?_ rfl
  change 2 / (1 - ⟪-(pole t : EuclideanSpace ℝ (Fin 4)), ‖u y‖⁻¹ • u y⟫) * ‖u y‖⁻¹ = _
  rw [inner_neg_left, real_inner_smul_right]
  field_simp
  ring_nf

/-- The standard basis of three-space. -/
abbrev stdBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- A positive multiple of a linear map near its zero preserves orientation exactly when the
linear map has positive determinant. -/
theorem isOrientationPreservingAt_smul {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ∀ᶠ y in 𝓝 c, ContinuousAt φ y) (h0 : 0 < φ c)
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt (fun y => φ y • L (y - c)) c ↔
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  let K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap L.toLinearMap
  have hd : HasFDerivAt (fun y => φ y • L (y - c)) (φ c • K) c := by
    refine HasFDerivAt.of_isLittleO ?_
    have h1 : (fun y => φ y - φ c) =o[𝓝 c] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hc.self_of_nhds)
    refine (h1.smul_isBigO (K.isBigO_sub (𝓝 c) c)).congr' (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · simp [K, sub_smul, smul_sub, map_sub]
      abel
    · simp
  have hdet : (φ c • K).det = φ c ^ 3 * LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
    change LinearMap.det (φ c • (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)) = _
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
  refine ⟨fun h => ?_, fun h => isOrientationPreservingAt_of_hasFDerivAt hd ?_ ?_⟩
  · by_contra hneg
    refine not_isOrientationPreservingAt_of_hasFDerivAt hd ?_ h
    rw [hdet]
    exact mul_neg_of_pos_of_neg (pow_pos h0 3)
      ((not_lt.1 hneg).lt_of_ne (LinearEquiv.isUnit_det' L).ne_zero)
  · filter_upwards [hc] with y hy
    exact hy.smul (K.continuous.comp (continuous_sub_right c)).continuousAt
  · rw [hdet]
    positivity

/-- Near a barycentre a numbering gives a map of `ℝ³` which, in the chart at the pole, preserves
orientation after an isomorphism `A` exactly when `A` carries the standard orientation to one
fixed orientation; any other such map of `ℝ³` behaves alike. -/
theorem exists_localForm (t : Bool) (π : Equiv.Perm (Fin 4)) :
      (∃ g : EuclideanSpace ℝ (Fin 3) → Carrier,
        ∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron fun _ : Fin 4 => False),
          (∀ i : Fin 3, (x : Fin 4 → ℝ) (π i.succ) = y i) → g y = triangulation.pointOf t x) ∧
      ∀ g : EuclideanSpace ℝ (Fin 3) → Carrier,
        (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron fun _ : Fin 4 => False),
          (∀ i : Fin 3, (x : Fin 4 → ℝ) (π i.succ) = y i) → g y = triangulation.pointOf t x) →
        g centre = pole t ∧ ∀ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
          (IsOrientationPreservingAt
              (fun y => A.symm (extChartAt (𝓡 3) (g centre) (g y))) centre ↔
            (stdBasis.map A).orientation = (stdBasis.map (linearPart t π)).orientation) := by
  obtain ⟨φ, h0, hc, hcentre, hform⟩ := exists_linearForm t π
  set E := linearPart t π
  refine ⟨⟨chartMap t π, fun y x hx => ?_⟩, fun g hg => ?_⟩
  · refine Subtype.ext ?_
    change ‖lift t (coords π y)‖⁻¹ • lift t (coords π y) = ‖lift t x.1‖⁻¹ • lift t x.1
    rw [← eq_coords π y x.2.1.2 hx]
  have heq : g =ᶠ[𝓝 centre] chartMap t π := by
    have hcont : ∀ a, Continuous fun y => coords π y a := fun a => by
      simp only [coords]
      cases π.symm a using Fin.cases <;> simp <;> fun_prop
    have hpos : ∀ᶠ y in 𝓝 centre, ∀ a, 0 < coords π y a := eventually_all.2 fun a =>
      (hcont a).continuousAt.tendsto.eventually (lt_mem_nhds (by
        simp only [coords, centre]
        cases π.symm a using Fin.cases <;> simp
        norm_num))
    filter_upwards [hpos] with y hy
    let x : truncatedTetrahedron fun _ : Fin 4 => False :=
      ⟨coords π y, ⟨fun a => (hy a).le, sum_coords π y⟩, fun _ h => h.elim⟩
    rw [hg y x fun i => by simp [x, coords]]
    rfl
  have hgc : g centre = pole t := heq.eq_of_nhds.trans hcentre
  refine ⟨hgc, fun A => ?_⟩
  rw [hgc]
  have hev : (fun y => A.symm (extChartAt (𝓡 3) (pole t) (g y))) =ᶠ[𝓝 centre]
      fun y => φ y • (E.trans A.symm) (y - centre) := by
    filter_upwards [heq] with y hy
    rw [hy, hform, map_smul]
    rfl
  rw [show stdBasis.map E = (stdBasis.map A).map (A.symm.trans E) from
      Basis.eq_of_apply_eq fun i => by simp, eq_comm,
    (stdBasis.map A).orientation_comp_linearEquiv_eq_iff_det_pos]
  have hdet : LinearMap.det ((A.symm.trans E : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      LinearMap.det ((E.trans A.symm : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    simp only [LinearEquiv.coe_trans, LinearMap.det_comp, mul_comm]
  rw [hdet, ← isOrientationPreservingAt_smul hc h0]
  exact ⟨fun h => h.congr hev, fun h => h.congr hev.symm⟩

/-- Exchanging two vertices turns the orientation over. -/
theorem orientation_linearPart_mul_swap (t : Bool) (π : Equiv.Perm (Fin 4)) :
    (stdBasis.map (linearPart t (π * Equiv.swap 2 3))).orientation =
      -(stdBasis.map (linearPart t π)).orientation := by
  let P : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)).toLinearEquiv
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hP : ∀ z, linearPart t (π * Equiv.swap 2 3) z = linearPart t π (P z) := by
    intro z
    change (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
        (ne_zero_of_mem_unit_sphere (-pole t))).repr (hyperplaneMap t (π * Equiv.swap 2 3) z) =
      (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
        (ne_zero_of_mem_unit_sphere (-pole t))).repr (hyperplaneMap t π (P z))
    refine congrArg _ (Subtype.ext (PiLp.ext fun a => ?_))
    change hyperplaneVector (π * Equiv.swap 2 3) z a = hyperplaneVector π (P z) a
    obtain ⟨b, rfl⟩ := π.surjective a
    have hs : ∑ i, P z i = ∑ i, z i := by
      simp [P, LinearIsometryEquiv.piLpCongrLeft_apply, Fin.sum_univ_three, Equiv.swap_apply_def]
      ring
    simp only [hyperplaneVector, LinearMap.coe_mk, AddHom.coe_mk, hs]
    fin_cases b <;>
      simp [P, Equiv.Perm.mul_def, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.swap_apply_def] <;>
      rfl
  have hdet : LinearMap.det (P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    have hval : ∀ i j : Fin 3, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis P.toLinearMap i j =
          if Equiv.swap (1 : Fin 3) 2 j = i then 1 else 0 := fun i j => by
      simp [P, LinearMap.toMatrix_apply, PiLp.single_apply, eq_comm]
    simp only [hval]
    simp +decide
  rw [show stdBasis.map (linearPart t (π * Equiv.swap 2 3)) = (stdBasis.map (linearPart t π)).map
      ((linearPart t π).symm.trans (P.trans (linearPart t π))) from
        Basis.eq_of_apply_eq fun i => by simp [hP],
    Basis.orientation_comp_linearEquiv_eq_neg_iff_det_neg]
  refine (le_of_eq ?_).trans_lt hdet
  rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans]
  exact LinearMap.det_conj P.toLinearMap (linearPart t π)

end TuraevViro.DoubleSphere
