/-
The arcs in which two surfaces in the exterior of a torus knot meet.
-/
import Canon.Lemmas.Published5.TorusKnotLevels.Heights
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Two surfaces in the exterior of a torus knot, and the arcs in which they meet

The level sphere of `Published5.TorusKnotLevels.sphereHeight` crosses the knot at the four points
with `z⁴ = 1`.  The annulus where `Published5.TorusKnotLevels.annulusHeight` vanishes has the two
boundary circles with `w = 1` and `w = -1`.  The surfaces meet in four arcs.  The arc over the point
`z` of the knot leads along the Clifford torus from the point `(z, 1)` of the boundary torus to the
point `(-z, -1)`.

## Main definitions and results

* `Published5.TorusKnotLevels.sphereRoot`, `Published5.TorusKnotLevels.annulusRoot`: the boundary
  circles of the two surfaces.
* `Published5.TorusKnotLevels.corner`: the common points of the two surfaces on the boundary torus.
* `Published5.TorusKnotLevels.component_corner_inter`: the two ends of an arc.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.TorusKnotLevels

theorem toCircle_four (j : ℤ) : ZMod.toCircle (j : ZMod 4) = Circle.exp (j * (π / 2)) := by
  apply Circle.ext
  rw [ZMod.toCircle_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem toCircle_two (j : ℤ) : ZMod.toCircle (j : ZMod 2) = Circle.exp (j * π) := by
  apply Circle.ext
  rw [ZMod.toCircle_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem exp_pi : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])

theorem toCircle_add_two (k : ZMod 4) : ZMod.toCircle (k + 2) = -ZMod.toCircle k := by
  have h := toCircle_four 2
  rw [Int.cast_ofNat, Int.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_pi] at h
  rw [AddChar.map_add_eq_mul, h, mul_neg, mul_one]

theorem toCircle_add_one (i : ZMod 2) : ZMod.toCircle (i + 1) = -ZMod.toCircle i := by
  have h := toCircle_two 1
  rw [Int.cast_one, Int.cast_one, one_mul, exp_pi] at h
  rw [AddChar.map_add_eq_mul, h, mul_neg, mul_one]

/-- The points of the knot at height `0`. -/
def sphereRoots : Set Circle := {z | sphereHeight (boundaryTorus (z, 1)) = 0}

/-- The boundary circles of the annulus, as places around the knot. -/
def annulusRoots : Set Circle := {w | annulusHeight (exchangedTorus (w, 1)) = 0}

theorem exp_mem_sphereRoots_iff (s : ℝ) : Circle.exp s ∈ sphereRoots ↔ Real.sin (2 * s) = 0 :=
  sphereHeight_torus_iff s 1

theorem exp_mem_annulusRoots_iff (ψ : ℝ) : Circle.exp ψ ∈ annulusRoots ↔ Real.sin ψ = 0 :=
  annulusHeight_torus_iff 1 ψ

/-- The knot is at height `0` at the fourth roots of unity. -/
def sphereRoot : ZMod 4 ≃ sphereRoots :=
  Equiv.ofBijective (fun k => ⟨ZMod.toCircle k, by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
    rw [toCircle_four, exp_mem_sphereRoots_iff, Real.sin_eq_zero_iff]
    exact ⟨j, by ring⟩⟩)
    ⟨fun k l h => ZMod.injective_toCircle (congrArg Subtype.val h), fun z => by
      obtain ⟨z, hz⟩ := z
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 ((exp_mem_sphereRoots_iff s).1 hz)
      refine ⟨(j : ZMod 4), Subtype.ext ?_⟩
      show ZMod.toCircle (j : ZMod 4) = Circle.exp s
      rw [toCircle_four]
      congr 1
      linarith⟩

/-- The boundary circles of the annulus are at the square roots of unity. -/
def annulusRoot : ZMod 2 ≃ annulusRoots :=
  Equiv.ofBijective (fun i => ⟨ZMod.toCircle i, by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
    rw [toCircle_two, exp_mem_annulusRoots_iff, Real.sin_int_mul_pi]⟩)
    ⟨fun k l h => ZMod.injective_toCircle (congrArg Subtype.val h), fun w => by
      obtain ⟨w, hw⟩ := w
      obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 ((exp_mem_annulusRoots_iff ψ).1 hw)
      refine ⟨(j : ZMod 2), Subtype.ext ?_⟩
      show ZMod.toCircle (j : ZMod 2) = Circle.exp ψ
      rw [toCircle_two, hj]⟩

theorem isDiscrete_sphereRoots : IsDiscrete sphereRoots :=
  (Set.finite_coe_iff.1 (Finite.of_equiv _ sphereRoot)).isDiscrete

theorem arc_notMem_openTube (z : Circle) {θ : ℝ} (hθ : θ ∈ Icc 1 (π - 1)) :
    tube (z, (θ : ℂ)) ∉ openTube := by
  rw [tube_mem_openTube_iff (by simpa using Real.pi_pos)]
  rintro ⟨k, hk⟩
  have hk' : |θ - k * π| < 1 := by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hk
  have h := abs_lt.1 hk'
  rcases le_or_gt k 0 with h0 | h0
  · have h1 : (k : ℝ) ≤ 0 := by exact_mod_cast h0
    nlinarith [hθ.1, Real.pi_pos]
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    nlinarith [hθ.2, Real.pi_pos]

theorem one_le_pi_sub_one : (1 : ℝ) ≤ π - 1 := by linarith [Real.pi_gt_three]

/-- The arc over the point `z` of the knot. -/
def arc (z : Circle) (θ : Icc 1 (π - 1)) : Exterior := ⟨tube (z, ((θ : ℝ) : ℂ)), arc_notMem_openTube z θ.2⟩

theorem continuous_arc (z : Circle) : Continuous (arc z) :=
  Continuous.subtype_mk (continuous_tube.comp (by fun_prop)) _

/-- The point of the knot over which the arc through a point lies. -/
def foot (x : Sphere) : Circle :=
  direction (fst x) * Circle.exp (-(((-(fst x ^ 2 * starRingEnd ℂ (snd x))).arg + π) / 2))

theorem neg_fst_sq_mul_snd (z : Circle) (θ : ℝ) :
    -(fst (tube (z, (θ : ℂ))) ^ 2 * starRingEnd ℂ (snd (tube (z, (θ : ℂ))))) =
      ((Real.cos (π / 4) ^ 2 * Real.sin (π / 4) : ℝ) : ℂ) *
        Complex.exp ((2 * θ - π : ℝ) * Complex.I) := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have h1 : starRingEnd ℂ ((z ^ 2 : Circle) : ℂ) = ((z : ℂ) ^ 2)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, Circle.coe_pow]
  have h2 : Complex.exp ((2 * θ - π : ℝ) * Complex.I) = -(Circle.exp θ : ℂ) ^ 2 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, Circle.coe_exp,
      ← Complex.exp_nat_mul, div_neg, div_one]
    congr 2
    push_cast
    ring
  rw [tube, fst_ofTorus, snd_ofTorus, map_mul, Complex.conj_ofReal, h1, h2]
  simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero, Circle.coe_mul]
  push_cast
  field_simp

/-- The foot of a point of an arc is the point of the knot over which the arc lies. -/
theorem foot_tube (z : Circle) {θ : ℝ} (hθ : θ ∈ Icc 1 (π - 1)) : foot (tube (z, (θ : ℂ))) = z := by
  have hc : 0 < Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hs : 0 < Real.sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have h1 : (-(fst (tube (z, (θ : ℂ))) ^ 2 * starRingEnd ℂ (snd (tube (z, (θ : ℂ)))))).arg =
      2 * θ - π := by
    rw [neg_fst_sq_mul_snd, Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I,
      toIocMod_eq_self]
    constructor <;> linarith [hθ.1, hθ.2]
  have h2 : direction (fst (tube (z, (θ : ℂ)))) = z * Circle.exp θ := by
    rw [tube, fst_ofTorus, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    exact direction_mul_circle hc _
  rw [foot, h1, h2, mul_assoc, ← Circle.exp_add]
  have h3 : θ + -((2 * θ - π + π) / 2) = 0 := by ring
  rw [h3, Circle.exp_zero, mul_one]

theorem continuousAt_foot (z : Circle) {θ : ℝ} (hθ : θ ∈ Icc 1 (π - 1)) :
    ContinuousAt foot (tube (z, (θ : ℂ))) := by
  have hc : 0 < Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hs : 0 < Real.sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have h0 : fst (tube (z, (θ : ℂ))) ≠ 0 := by
    rw [tube, fst_ofTorus, Complex.ofReal_im, add_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero _)
  have h1 : ContinuousAt (fun x => direction (fst x)) (tube (z, (θ : ℂ))) :=
    ContinuousAt.comp (f := fst) (g := direction)
      (continuousOn_direction.continuousAt (isOpen_compl_singleton.mem_nhds h0))
      continuous_fst'.continuousAt
  have h2 : ContinuousAt (fun x => (-(fst x ^ 2 * starRingEnd ℂ (snd x))).arg)
      (tube (z, (θ : ℂ))) := by
    refine ContinuousAt.comp (f := fun x => -(fst x ^ 2 * starRingEnd ℂ (snd x)))
      (g := Complex.arg) (Complex.continuousAt_arg ?_)
      ((continuous_fst'.pow 2).mul (Complex.continuous_conj.comp continuous_snd')).neg.continuousAt
    rw [neg_fst_sq_mul_snd, Complex.mem_slitPlane_iff_arg]
    constructor
    · rw [Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I,
        (toIocMod_eq_self _).2 (by constructor <;> linarith [hθ.1, hθ.2])]
      exact (show 2 * θ - π < π by linarith [hθ.2]).ne
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)
  exact h1.mul (Circle.exp.continuous.continuousAt.comp ((h2.add continuousAt_const).div_const 2).neg)

/-- The annulus consists of the arcs over all points of the knot. -/
theorem annulusHeight_eq_zero_iff {x : Exterior} : annulusHeight x = 0 ↔ ∃ z θ, arc z θ = x := by
  constructor
  · intro hQ
    obtain ⟨s, w, hw, hxw⟩ := exists_tube_eq (fst_ne_zero_of_annulusHeight hQ)
      (snd_ne_zero_of_annulusHeight hQ)
    have hQ0 : ‖snd (x : Sphere)‖ ^ 2 - ‖fst (x : Sphere)‖ ^ 2 = 0 := hQ
    have hw0 : w.im = 0 := (annulus_height_iff (p := (Circle.exp s, w)) hw).1 (hxw ▸ hQ0)
    -- move the coordinate along the Clifford torus into the interval from `0` to `π`
    let k := ⌊w.re / π⌋
    have hk1 : (k : ℝ) * π ≤ w.re := by
      rw [← le_div_iff₀ Real.pi_pos]
      exact Int.floor_le _
    have hk2 : w.re < (k + 1 : ℝ) * π := by
      rw [← div_lt_iff₀ Real.pi_pos]
      exact Int.lt_floor_add_one _
    have hxo : ∀ j : ℤ, 1 ≤ |w.re - j * π| := fun j => by
      by_contra hlt
      refine x.2 ?_
      rw [hxw, tube_mem_openTube_iff hw]
      refine ⟨j, ?_⟩
      have hwj : w - ((j * π : ℝ) : ℂ) = ((w.re - j * π : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [hw0])
      rw [hwj, Complex.norm_real, Real.norm_eq_abs]
      exact not_le.1 hlt
    have h1 := hxo k
    have h2 := hxo (k + 1)
    rw [abs_of_nonneg (by linarith)] at h1
    rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith)] at h2
    refine ⟨Circle.exp (s + k * π), ⟨w.re - k * π, by linarith, by linarith⟩, Subtype.ext ?_⟩
    rw [hxw, ← tube_exp_int_mul (Circle.exp s, w) k]
    have hwj : w - ((k * π : ℝ) : ℂ) = ((w.re - k * π : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hw0])
    simp only [arc, hwj, Circle.exp_add]
  · rintro ⟨z, θ, rfl⟩
    exact (annulus_height_iff (p := (z, (((θ : ℝ) : ℂ)))) (by simpa using Real.pi_pos)).2 (by simp)

/-- The level sphere contains the arcs over the points of the knot at height `0`. -/
theorem sphereHeight_arc (z : Circle) (θ : Icc 1 (π - 1)) :
    sphereHeight (arc z θ) = 0 ↔ z ∈ sphereRoots := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  rw [exp_mem_sphereRoots_iff]
  exact sphere_height_iff (by simpa using Real.pi_pos)

/-- Different points of the arcs are different points of the annulus. -/
theorem eq_of_arc_eq {z z' : Circle} {θ θ' : Icc 1 (π - 1)} (h : arc z θ = arc z' θ') :
    z = z' ∧ θ = θ' := by
  have h1 : tube (z, ((θ : ℝ) : ℂ)) = tube (z', ((θ' : ℝ) : ℂ)) := congrArg Subtype.val h
  refine ⟨by rw [← foot_tube z θ.2, h1, foot_tube z' θ'.2], Subtype.ext ?_⟩
  obtain ⟨k, hk⟩ := exists_int_of_tube_eq_tube (by simpa using Real.pi_pos)
    (by simpa using Real.pi_pos) h1
  have hk1 : ((θ' : ℝ) : ℂ) = ((θ : ℝ) : ℂ) - ((k * π : ℝ) : ℂ) := hk
  have hk' : (θ' : ℝ) = θ - k * π := by exact_mod_cast hk1
  have hθ := θ.2
  have hθ' := θ'.2
  have hk0 : k = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · have h2 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [hθ.1, hθ'.2, Real.pi_pos]
    · have h2 : (1 : ℝ) ≤ k := by exact_mod_cast h0
      nlinarith [hθ.2, hθ'.1, Real.pi_pos]
  rw [hk', hk0, Int.cast_zero, zero_mul, sub_zero]

/-- The annulus is a compact connected planar surface. -/
theorem isPlanar_annulusHeight : IsCompact {x | annulusHeight x = 0} ∧
    IsConnected {x | annulusHeight x = 0} ∧ ∃ f : {x | annulusHeight x = 0} → ℂ, IsEmbedding f := by
  have : ConnectedSpace (Icc 1 (π - 1)) := isConnected_iff_connectedSpace.1
    (isConnected_Icc one_le_pi_sub_one)
  have hmem : ∀ p : Circle × Icc 1 (π - 1), annulusHeight (arc p.1 p.2) = 0 := fun p =>
    annulusHeight_eq_zero_iff.2 ⟨_, _, rfl⟩
  let f : Circle × Icc 1 (π - 1) → {x | annulusHeight x = 0} := fun p => ⟨arc p.1 p.2, hmem p⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_tube.comp (by fun_prop)) _) _
  have hbij : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · obtain ⟨h1, h2⟩ := eq_of_arc_eq (congrArg Subtype.val h)
      exact Prod.ext h1 h2
    · obtain ⟨z, θ, h⟩ := annulusHeight_eq_zero_iff.1 x.2
      exact ⟨(z, θ), Subtype.ext h⟩
  let F : Circle × Icc 1 (π - 1) ≃ₜ {x | annulusHeight x = 0} :=
    (show Continuous (Equiv.ofBijective f hbij) from hf).homeoOfEquivCompactToT2
  have := F.compactSpace
  refine ⟨isCompact_iff_compactSpace.2 this,
    isConnected_iff_connectedSpace.2 (F.surjective.connectedSpace F.continuous), ?_⟩
  refine exists_isEmbedding_of_polar (r := fun x => ((F.symm x).2 : ℝ)) (z := fun x => (F.symm x).1)
    (by fun_prop) (by fun_prop) (fun x => zero_lt_one.trans_le (F.symm x).2.2.1) fun x y h1 h2 => ?_
  exact F.symm.injective (Prod.ext h2 (Subtype.ext h1))

/-- The common points of the two surfaces. -/
def commonPoints : Set Exterior := {x | sphereHeight x = 0} ∩ {x | annulusHeight x = 0}

/-- The common points are the points of the arcs over the points of the knot at height `0`. -/
theorem mem_commonPoints_iff {x : Exterior} :
    x ∈ commonPoints ↔ ∃ z ∈ sphereRoots, ∃ θ, arc z θ = x := by
  constructor
  · rintro ⟨hP, hQ⟩
    obtain ⟨z, θ, rfl⟩ := annulusHeight_eq_zero_iff.1 hQ
    exact ⟨z, (sphereHeight_arc z θ).1 hP, θ, rfl⟩
  · rintro ⟨z, hz, θ, rfl⟩
    exact ⟨(sphereHeight_arc z θ).2 hz, annulusHeight_eq_zero_iff.2 ⟨z, θ, rfl⟩⟩

/-- The component of the common points through a point of an arc is the arc. -/
theorem connectedComponentIn_arc {z : Circle} (hz : z ∈ sphereRoots) (θ : Icc 1 (π - 1)) :
    connectedComponentIn commonPoints (arc z θ) = range (arc z) := by
  have hsub : range (arc z) ⊆ commonPoints := by
    rintro _ ⟨t, rfl⟩
    exact mem_commonPoints_iff.2 ⟨z, hz, t, rfl⟩
  apply Subset.antisymm
  · intro y hy
    have hmem : ∀ x ∈ commonPoints, foot (x : Sphere) ∈ sphereRoots ∧
        x ∈ range (arc (foot (x : Sphere))) ∧ ContinuousAt foot (x : Sphere) := by
      intro x hx
      obtain ⟨z', hz', t, rfl⟩ := mem_commonPoints_iff.1 hx
      have hf : foot (arc z' t : Sphere) = z' := foot_tube z' t.2
      rw [hf]
      exact ⟨hz', ⟨t, rfl⟩, continuousAt_foot z' t.2⟩
    have hyin := connectedComponentIn_subset _ _ hy
    have hconst := (isPreconnected_connectedComponentIn (x := arc z θ)
      (F := commonPoints)).constant_of_mapsTo
      (T := sphereRoots) (f := fun x : Exterior => foot (x : Sphere)) isDiscrete_sphereRoots
      (fun x hx => ((hmem x (connectedComponentIn_subset _ _ hx)).2.2.comp
        continuous_subtype_val.continuousAt).continuousWithinAt)
      (fun x hx => (hmem x (connectedComponentIn_subset _ _ hx)).1) hy
      (mem_connectedComponentIn (hsub ⟨θ, rfl⟩))
    have hf : foot (arc z θ : Sphere) = z := foot_tube z θ.2
    have h1 := (hmem y hyin).2.1
    rwa [show foot (y : Sphere) = z from hconst.trans hf] at h1
  · have : PreconnectedSpace (Icc 1 (π - 1)) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    exact (isPreconnected_range (continuous_arc z)).subset_connectedComponentIn ⟨θ, rfl⟩ hsub

/-- The first end of an arc. -/
theorem arc_one (z : Circle) : arc z ⟨1, le_rfl, one_le_pi_sub_one⟩ = torus (z, 1) :=
  Subtype.ext (by simp [arc, IsTube.torus])

/-- The second end of an arc. -/
theorem arc_pi_sub_one (z : Circle) :
    arc z ⟨π - 1, one_le_pi_sub_one, le_rfl⟩ = torus (-z, -1) := by
  refine Subtype.ext ?_
  show tube (z, ((π - 1 : ℝ) : ℂ)) = tube (-z, ((-1 : Circle) : ℂ))
  rw [← tube_exp_int_mul _ 1]
  have h1 : z * Circle.exp ((1 : ℤ) * π) = -z := by
    have h : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
    rw [Int.cast_one, one_mul, h, mul_neg, mul_one]
  have h2 : ((π - 1 : ℝ) : ℂ) - (((1 : ℤ) * π : ℝ) : ℂ) = ((-1 : Circle) : ℂ) := by
    rw [← Complex.ofReal_sub]
    simp
  simp only [h1, h2]

/-- An arc meets the boundary torus in its two ends. -/
theorem range_arc_inter (z : Circle) :
    range (arc z) ∩ boundary 3 Exterior = {torus (z, 1), torus (-z, -1)} := by
  rw [boundary_exterior, ← arc_one, ← arc_pi_sub_one]
  ext x
  constructor
  · rintro ⟨⟨θ, rfl⟩, hx⟩
    rw [isTube_tube.mem_range_torus_iff] at hx
    have hx' : tube (z, ((θ : ℝ) : ℂ)) ∈ closedTube := hx
    rw [tube_mem_closedTube_iff (by simpa using Real.pi_pos)] at hx'
    obtain ⟨k, hk⟩ := hx'
    have hk' : |(θ : ℝ) - k * π| ≤ 1 := by
      rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hk
    have h := abs_le.1 hk'
    have hθ1 := θ.2.1
    have hθ2 := θ.2.2
    rcases le_or_gt k 0 with h0 | h0
    · have h1 : (k : ℝ) ≤ 0 := by exact_mod_cast h0
      left
      congr 1
      refine Subtype.ext (le_antisymm ?_ hθ1)
      show (θ : ℝ) ≤ 1
      nlinarith [Real.pi_pos]
    · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
      right
      rw [mem_singleton_iff]
      congr 1
      refine Subtype.ext (le_antisymm hθ2 ?_)
      show π - 1 ≤ (θ : ℝ)
      nlinarith [Real.pi_pos]
  · rintro (rfl | hx)
    · exact ⟨⟨_, rfl⟩, by rw [arc_one]; exact mem_range_self _⟩
    · rw [mem_singleton_iff.1 hx]
      exact ⟨⟨_, rfl⟩, by rw [arc_pi_sub_one]; exact mem_range_self _⟩

/-- The place where the boundary circles over two points meet. -/
def corner (k : ZMod 4) (i : ZMod 2) : Exterior := torus (ZMod.toCircle k, ZMod.toCircle i)

/-- The component of the common points at a corner is an arc to the opposite corner. -/
theorem exists_arc_corner (k : ZMod 4) (i : ZMod 2) : ∃ z ∈ sphereRoots,
    connectedComponentIn commonPoints (corner k i) = range (arc z) ∧
      ({torus (z, 1), torus (-z, -1)} : Set Exterior) = {corner k i, corner (k + 2) (i + 1)} := by
  have hi : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hr : ∀ k, ZMod.toCircle k ∈ sphereRoots := fun k => (sphereRoot k).2
  have h1 : ZMod.toCircle (1 : ZMod 2) = -1 := by
    have h := toCircle_add_one 0
    rwa [zero_add, AddChar.map_zero_eq_one] at h
  rw [corner, corner, toCircle_add_two, toCircle_add_one]
  rcases hi i with rfl | rfl
  · refine ⟨_, hr k, ?_, by rw [AddChar.map_zero_eq_one]⟩
    rw [AddChar.map_zero_eq_one, ← arc_one, connectedComponentIn_arc (hr k)]
  · refine ⟨_, hr (k + 2), ?_, by rw [toCircle_add_two, h1, neg_neg, neg_neg, pair_comm]⟩
    have h := arc_pi_sub_one (ZMod.toCircle (k + 2))
    rw [toCircle_add_two, neg_neg] at h
    rw [h1, ← h, ← toCircle_add_two, connectedComponentIn_arc (hr (k + 2))]

/-- The arc that starts at a corner ends at the opposite one. -/
theorem component_corner_inter (k : ZMod 4) (i : ZMod 2) :
    connectedComponentIn commonPoints (corner k i) ∩ boundary 3 Exterior =
      {corner k i, corner (k + 2) (i + 1)} := by
  obtain ⟨z, -, h1, h2⟩ := exists_arc_corner k i
  rw [h1, range_arc_inter, h2]

/-- The common points of the two surfaces on the boundary torus are the corners. -/
theorem exists_corner_iff (x : Exterior) :
    (∃ k i, corner k i = x) ↔ x ∈ commonPoints ∩ boundary 3 Exterior := by
  constructor
  · rintro ⟨k, i, rfl⟩
    refine ⟨⟨?_, ?_⟩, boundary_exterior.ge (mem_range_self _)⟩
    · obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
      show sphereHeight (torus _) = 0
      rw [toCircle_four, sphereHeight_torus_iff, Real.sin_eq_zero_iff]
      exact ⟨j, by ring⟩
    · obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      show annulusHeight (torus _) = 0
      rw [toCircle_two, annulusHeight_torus_iff, Real.sin_int_mul_pi]
  · rintro ⟨⟨hP, hQ⟩, hx⟩
    obtain ⟨⟨z, w⟩, rfl⟩ := boundary_exterior.le hx
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨k, hk⟩ := sphereRoot.surjective
      ⟨_, (exp_mem_sphereRoots_iff s).2 ((sphereHeight_torus_iff s _).1 hP)⟩
    obtain ⟨i, hi⟩ := annulusRoot.surjective
      ⟨_, (exp_mem_annulusRoots_iff ψ).2 ((annulusHeight_torus_iff _ ψ).1 hQ)⟩
    exact ⟨k, i, congrArg torus (Prod.ext (congrArg Subtype.val hk) (congrArg Subtype.val hi))⟩

/-- The corners as the endpoints at the vertices of the sphere. -/
theorem range_corner : range (fun d : ZMod 4 × ZMod 2 => corner d.1 d.2) =
    commonPoints ∩ boundary 3 Exterior := by
  ext x
  rw [← exists_corner_iff]
  simp

/-- The corners as the endpoints at the vertices of the annulus. -/
theorem range_corner_swap : range (fun d : ZMod 2 × ZMod 4 => corner d.2 d.1) =
    commonPoints ∩ boundary 3 Exterior := by
  ext x
  rw [← exists_corner_iff]
  simp only [mem_range, Prod.exists]
  exact exists_comm

/-- The two corners at a vertex of the sphere are opposite points of its boundary circle. -/
theorem exists_angle_corner (k : ZMod 4) : ∃ θ : ℤ → ℝ, StrictMono θ ∧
    ∀ j : ℤ, θ (j + (2 : ℕ)) = θ j + 2 * π ∧
      corner k j = boundaryTorus (sphereRoot k, Circle.exp (θ j)) := by
  refine ⟨fun j => j * π, fun a b hab => ?_, fun j => ⟨?_, ?_⟩⟩
  · exact mul_lt_mul_of_pos_right (Int.cast_lt.2 hab) Real.pi_pos
  · push_cast
    ring
  · rw [corner, toCircle_two]
    rfl

/-- The four corners at a vertex of the annulus follow one another by quarter turns. -/
theorem exists_angle_corner_swap (i : ZMod 2) : ∃ θ : ℤ → ℝ, StrictMono θ ∧
    ∀ j : ℤ, θ (j + (4 : ℕ)) = θ j + 2 * π ∧
      corner j i = exchangedTorus (annulusRoot i, Circle.exp (θ j)) := by
  refine ⟨fun j => j * (π / 2), fun a b hab => ?_, fun j => ⟨?_, ?_⟩⟩
  · exact mul_lt_mul_of_pos_right (Int.cast_lt.2 hab) Real.pi_div_two_pos
  · push_cast
    ring
  · rw [corner, toCircle_four]
    rfl

/-- A function whose sign near `0` is that of `c * s` is positive after `0` exactly for `0 < c`. -/
theorem eventually_pos_iff {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ᶠ s in 𝓝 (0 : ℝ), SignType.sign (f s) = SignType.sign (c * s)) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s) ↔ 0 < c := by
  have hf' := (hf.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  constructor
  · intro h
    obtain ⟨s, ⟨hs, hs0⟩, hs1⟩ := (hf'.and h).exists
    rw [sign_pos hs1, eq_comm, sign_eq_one_iff] at hs
    exact pos_of_mul_pos_left hs (le_of_lt hs0)
  · intro hc
    filter_upwards [hf'] with s ⟨hs, hs0⟩
    rwa [sign_pos (mul_pos hc hs0), sign_eq_one_iff] at hs

theorem neg_one_pow_pos_iff {n : ℕ} : (0 : ℝ) < (-1) ^ n ↔ Even n := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => by rw [h.neg_one_pow]; exact one_pos⟩
  rw [(Nat.not_even_iff_odd.1 hn).neg_one_pow] at h
  linarith

/-- The knot goes up through the level sphere at every second of the four points. -/
theorem eventually_pos_sphereHeight_iff (k : ZMod 4) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < sphereHeight (boundaryTorus (sphereRoot k * Circle.exp s, 1))) ↔
      Even k.val := by
  have hz : (sphereRoot k : Circle) = Circle.exp (k.val * (π / 2)) := by
    have h := toCircle_four k.val
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
  have h2 : 2 * ((k.val : ℝ) * (π / 2)) = k.val * π := by ring
  have hc := (sign_sphereHeight (s := k.val * (π / 2)) (by rw [h2, Real.sin_nat_mul_pi])).mono
    fun t ht => ht 1
  rw [h2, Real.cos_nat_mul_pi, ← hz] at hc
  exact (eventually_pos_iff hc).trans neg_one_pow_pos_iff

/-- The height `|b|² - |a|²` increases at one boundary circle of the annulus and decreases at the
other. -/
theorem eventually_pos_annulusHeight_iff (i : ZMod 2) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < annulusHeight (exchangedTorus (annulusRoot i * Circle.exp s, 1))) ↔
      Even i.val := by
  have hz : (annulusRoot i : Circle) = Circle.exp (i.val * π) := by
    have h := toCircle_two i.val
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
  have hc := (sign_annulusHeight (Real.sin_nat_mul_pi i.val)).mono fun t ht => ht 1
  rw [Real.cos_nat_mul_pi, ← hz] at hc
  exact (eventually_pos_iff hc).trans neg_one_pow_pos_iff

end Published5.TorusKnotLevels
