/-
Arcs on the annulus `Circle × [0, 1]` with their end points on the boundary.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.UnitInterval

/-!
# Arcs on the annulus

The annulus `Circle × unitInterval` is a surface with boundary, modelled on the product of the
line and the half-line; its boundary consists of the two circles at heights `0` and `1`.  This
file provides arcs on the annulus that run a quarter of the way around it, with a prescribed
height, and the rotations of the annulus.

* `Surface.AnnulusArcs.boundary_annulus`: the boundary of the annulus.
* `Surface.AnnulusArcs.arc g w`: the arc `t ↦ (w * exp (t * π / 2), g t)`, an embedding of
  `[0, 1]` for continuous `g`.
* `Surface.AnnulusArcs.outerArc w`: the arc of height `1 - t * (1 - t)`, which meets the boundary
  exactly in its end points `(w, 1)` and `(w * quarter, 1)`.
* `Surface.AnnulusArcs.pairSet w`: the union of the outer arcs that start at `w` and at the
  opposite point `w * quarter ^ 2`; `Surface.AnnulusArcs.ends w`: their four end points.
* `Surface.AnnulusArcs.turn`: the rotation of the annulus through a quarter turn, as an isotopy;
  it carries `pairSet w` onto `pairSet (w * quarter)`, which has the same end points.
* `Surface.AnnulusArcs.not_isPreconnected_of_subset_pairSet`: no connected subset of `pairSet w`
  meets both arcs.
* `Surface.AnnulusArcs.shear`: an isotopy of the annulus that fixes the boundary and moves every
  radial arc.
-/

namespace Surface.AnnulusArcs

open Set Topology
open scoped Manifold unitInterval

/-- The boundary of the annulus `Circle × [0, 1]` consists of the points of height `0` or `1`. -/
theorem boundary_annulus :
    ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
  have h := boundary_product (𝓡 1) (M := Circle) (x := 0) (y := 1)
  rw [h]
  ext ⟨z, s⟩
  simp [Set.prod]
  rfl

/-- The quarter turn, as a point of the circle. -/
noncomputable def quarter : Circle := Circle.exp (Real.pi / 2)

theorem quarter_pow_four : quarter ^ 4 = 1 := by
  rw [quarter, ← Circle.exp_nsmul]
  have : (4 : ℕ) • (Real.pi / 2) = 2 * Real.pi := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [this, Circle.exp_two_pi]

/-- The arc on the annulus that runs a quarter of the way around it from the angle `w`, at the
height `g t`. -/
noncomputable def arc (g : unitInterval → unitInterval) (w : Circle) (t : unitInterval) :
    Circle × unitInterval :=
  (w * Circle.exp (t * (Real.pi / 2)), g t)

theorem arc_zero (g : unitInterval → unitInterval) (w : Circle) : arc g w 0 = (w, g 0) := by
  simp [arc]

theorem arc_one (g : unitInterval → unitInterval) (w : Circle) :
    arc g w 1 = (w * quarter, g 1) := by
  simp [arc, quarter]

theorem continuous_arc {g : unitInterval → unitInterval} (hg : Continuous g) (w : Circle) :
    Continuous (arc g w) :=
  (continuous_const.mul (Circle.exp.continuous.comp (by fun_prop))).prodMk hg

theorem angle_mem (t : unitInterval) : (t : ℝ) * (Real.pi / 2) ∈ Icc (0 : ℝ) (Real.pi / 2) := by
  have := Real.pi_pos
  constructor
  · exact mul_nonneg t.2.1 (by positivity)
  · calc (t : ℝ) * (Real.pi / 2) ≤ 1 * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_right t.2.2 (by positivity)
      _ = Real.pi / 2 := one_mul _

theorem arc_injective (g : unitInterval → unitInterval) (w : Circle) :
    Function.Injective (arc g w) := by
  intro t t' h
  have h1 : Circle.exp (t * (Real.pi / 2)) = Circle.exp (t' * (Real.pi / 2)) :=
    mul_left_cancel (congrArg Prod.fst h)
  have h2 := Circle.exp_injOn_Icc (a := 0) (b := Real.pi / 2)
    (by have := Real.pi_pos; linarith) (angle_mem t) (angle_mem t') h1
  have h3 : (t : ℝ) = t' := by
    have := Real.pi_pos
    exact mul_right_cancel₀ (by positivity) h2
  exact Subtype.ext h3

theorem isEmbedding_arc {g : unitInterval → unitInterval} (hg : Continuous g) (w : Circle) :
    IsEmbedding (arc g w) :=
  ((continuous_arc hg w).isClosedEmbedding (arc_injective g w)).isEmbedding

theorem isClosed_range_arc {g : unitInterval → unitInterval} (hg : Continuous g) (w : Circle) :
    IsClosed (range (arc g w)) :=
  ((continuous_arc hg w).isClosedEmbedding (arc_injective g w)).isClosed_range

/-- Two arcs that start at opposite angles are disjoint, whatever their heights. -/
theorem disjoint_range_arc (g g' : unitInterval → unitInterval) (w : Circle) :
    Disjoint (range (arc g w)) (range (arc g' (w * quarter ^ 2))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨t', h⟩
  have h1 : Circle.exp (Real.pi + t' * (Real.pi / 2)) = Circle.exp (t * (Real.pi / 2)) := by
    have h0 := congrArg Prod.fst h
    simp only [arc] at h0
    rw [mul_assoc] at h0
    have h0' := mul_left_cancel h0
    rw [← h0', Circle.exp_add]
    congr 1
    rw [quarter, ← Circle.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have ht := angle_mem t
  have ht' := angle_mem t'
  have hpi := Real.pi_pos
  rcases le_or_gt 0 m with h0 | h0
  · have : (0 : ℝ) ≤ m := by exact_mod_cast h0
    have := mul_nonneg this (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rcases ht with ⟨_, _⟩
    rcases ht' with ⟨_, _⟩
    have hm1 : (1 : ℝ) ≤ m ∨ (m : ℝ) = 0 := by
      rcases h0.eq_or_lt with h | h
      · right; exact_mod_cast h.symm
      · left; exact_mod_cast h
    rcases hm1 with hm1 | hm1
    · nlinarith
    · rw [hm1] at hm
      nlinarith
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt h0)
    rcases ht with ⟨_, _⟩
    rcases ht' with ⟨_, _⟩
    nlinarith

/-- The height `1 - t * (1 - t)`, which is `1` at the two ends only and never `0`. -/
def height (t : unitInterval) : unitInterval :=
  ⟨1 - t * (1 - t), by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> nlinarith⟩

theorem continuous_height : Continuous height :=
  Continuous.subtype_mk (by fun_prop) _

theorem height_eq_one_iff (t : unitInterval) : height t = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have h' : (1 : ℝ) - t * (1 - t) = 1 := congrArg Subtype.val h
    have h'' : (t : ℝ) * (1 - t) = 0 := by linarith
    rcases mul_eq_zero.1 h'' with h0 | h0
    · left; exact Subtype.ext h0
    · right; exact Subtype.ext (show (t : ℝ) = 1 by linarith)
  · rintro (rfl | rfl) <;> exact Subtype.ext (by simp [height])

theorem height_ne_zero (t : unitInterval) : height t ≠ 0 := by
  intro h
  have h' : (1 : ℝ) - t * (1 - t) = 0 := congrArg Subtype.val h
  have h0 := t.2.1
  have h1 := t.2.2
  nlinarith

theorem half_lt_height (t : unitInterval) : (1 / 2 : ℝ) < height t := by
  have h0 := t.2.1
  have h1 := t.2.2
  change (1 / 2 : ℝ) < 1 - t * (1 - t)
  nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]

/-- The outer arc from `(w, 1)` to `(w * quarter, 1)`: it leaves the outer boundary circle and
comes back to it. -/
noncomputable def outerArc (w : Circle) : unitInterval → Circle × unitInterval :=
  arc height w

theorem outerArc_zero (w : Circle) : outerArc w 0 = (w, 1) := by
  rw [outerArc, arc_zero, (height_eq_one_iff 0).2 (Or.inl rfl)]

theorem outerArc_one (w : Circle) : outerArc w 1 = (w * quarter, 1) := by
  rw [outerArc, arc_one, (height_eq_one_iff 1).2 (Or.inr rfl)]

theorem isEmbedding_outerArc (w : Circle) : IsEmbedding (outerArc w) :=
  isEmbedding_arc continuous_height w

/-- The outer arc meets the boundary of the annulus exactly in its two end points. -/
theorem outerArc_mem_boundary_iff (w : Circle) (t : unitInterval) :
    outerArc w t ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval) ↔ t = 0 ∨ t = 1 := by
  rw [boundary_annulus]
  change height t = 0 ∨ height t = 1 ↔ _
  rw [height_eq_one_iff]
  exact ⟨fun h => h.resolve_left (height_ne_zero t), Or.inr⟩

/-- The rim arc from `(w, 1)` to `(w * quarter, 1)`, which stays on the outer boundary circle. -/
noncomputable def rimArc (w : Circle) : unitInterval → Circle × unitInterval :=
  arc (fun _ => 1) w

theorem isEmbedding_rimArc (w : Circle) : IsEmbedding (rimArc w) :=
  isEmbedding_arc continuous_const w

theorem rimArc_mem_boundary (w : Circle) (t : unitInterval) :
    rimArc w t ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval) := by
  rw [boundary_annulus]
  exact Or.inr rfl

/-- The two outer arcs that start at `w` and at the opposite point. -/
noncomputable def pair (w : Circle) : Fin 2 → unitInterval → Circle × unitInterval :=
  ![outerArc w, outerArc (w * quarter ^ 2)]

/-- The union of the two outer arcs that start at `w` and at the opposite point. -/
def pairSet (w : Circle) : Set (Circle × unitInterval) :=
  range (outerArc w) ∪ range (outerArc (w * quarter ^ 2))

/-- The four end points of the two outer arcs that start at `w` and at the opposite point. -/
def ends (w : Circle) : Set (Circle × unitInterval) :=
  {(w, 1), (w * quarter, 1), (w * quarter ^ 2, 1), (w * quarter ^ 3, 1)}

theorem isEmbedding_pair (w : Circle) (j : Fin 2) : IsEmbedding (pair w j) := by
  fin_cases j
  · exact isEmbedding_outerArc w
  · exact isEmbedding_outerArc _

theorem pair_mem_boundary_iff (w : Circle) (j : Fin 2) (t : unitInterval) :
    pair w j t ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval) ↔ t = 0 ∨ t = 1 := by
  fin_cases j
  · exact outerArc_mem_boundary_iff w t
  · exact outerArc_mem_boundary_iff _ t

theorem pairwise_disjoint_pair (w : Circle) :
    Pairwise (Function.onFun Disjoint fun j => range (pair w j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact disjoint_range_arc height height w
  · exact (disjoint_range_arc height height w).symm
  · exact absurd rfl hij

theorem iUnion_range_pair (w : Circle) : ⋃ j, range (pair w j) = pairSet w := by
  ext x
  simp only [mem_iUnion, pairSet, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem setOf_pair_ends (w : Circle) :
    {x | ∃ j, pair w j 0 = x ∨ pair w j 1 = x} = ends w := by
  have e : w * quarter ^ 2 * quarter = w * quarter ^ 3 := by
    rw [mul_assoc, ← pow_succ]
  ext x
  simp only [mem_ofPred_eq, ends, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · rcases hj with h | h
      · exact Or.inl (h.symm.trans (outerArc_zero w))
      · exact Or.inr (Or.inl (h.symm.trans (outerArc_one w)))
    · rcases hj with h | h
      · exact Or.inr (Or.inr (Or.inl (h.symm.trans (outerArc_zero _))))
      · exact Or.inr (Or.inr (Or.inr (h.symm.trans ((outerArc_one _).trans (by rw [e])))))
  · rintro (h | h | h | h)
    · exact ⟨0, Or.inl (h.symm ▸ outerArc_zero w)⟩
    · exact ⟨0, Or.inr (h.symm ▸ outerArc_one w)⟩
    · exact ⟨1, Or.inl (h.symm ▸ outerArc_zero _)⟩
    · exact ⟨1, Or.inr (h.symm ▸ (outerArc_one _).trans (by rw [e]))⟩

/-- A quarter turn permutes the four end points. -/
theorem ends_mul_quarter (w : Circle) : ends (w * quarter) = ends w := by
  have e2 : w * quarter * quarter = w * quarter ^ 2 := by rw [mul_assoc, ← sq]
  have e3 : w * quarter * quarter ^ 2 = w * quarter ^ 3 := by rw [mul_assoc, ← pow_succ']
  have e4 : w * quarter * quarter ^ 3 = w := by
    rw [mul_assoc, ← pow_succ', quarter_pow_four, mul_one]
  rw [ends, ends, e2, e3, e4]
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The rotation of the annulus through the angle `t * π / 2`. -/
noncomputable def turn (t : unitInterval) : Circle × unitInterval ≃ₜ Circle × unitInterval :=
  (Homeomorph.mulLeft (Circle.exp (t * (Real.pi / 2)))).prodCongr (Homeomorph.refl _)

theorem continuous_turn :
    Continuous fun x : unitInterval × (Circle × unitInterval) => turn x.1 x.2 := by
  have h : Continuous fun x : unitInterval × (Circle × unitInterval) =>
      (Circle.exp ((x.1 : ℝ) * (Real.pi / 2)) * x.2.1, x.2.2) :=
    ((Circle.exp.continuous.comp (by fun_prop)).mul (by fun_prop)).prodMk (by fun_prop)
  exact h

theorem turn_zero : turn 0 = Homeomorph.refl _ := by
  ext x <;> simp [turn]

theorem turn_one_apply (x : Circle × unitInterval) : turn 1 x = (quarter * x.1, x.2) := by
  simp [turn, quarter]
  rfl

theorem turn_one_arc (g : unitInterval → unitInterval) (w : Circle) (t : unitInterval) :
    turn 1 (arc g w t) = arc g (w * quarter) t := by
  rw [turn_one_apply]
  simp only [arc]
  rw [← mul_assoc, mul_comm quarter w]

/-- The quarter turn carries the pair of outer arcs at `w` onto the pair at `w * quarter`. -/
theorem turn_one_image_pairSet (w : Circle) : turn 1 '' pairSet w = pairSet (w * quarter) := by
  have e : w * quarter ^ 2 * quarter = w * quarter * quarter ^ 2 := by
    rw [mul_assoc, mul_assoc, mul_comm (quarter ^ 2)]
  rw [pairSet, pairSet, image_union, ← range_comp, ← range_comp]
  congr 1
  · congr 1
    funext t
    exact turn_one_arc height w t
  · congr 1
    funext t
    exact (turn_one_arc height _ t).trans (by rw [e]; rfl)

/-- A connected subset of a pair of opposite outer arcs does not meet both of them. -/
theorem not_isPreconnected_of_subset_pairSet {w : Circle} {S : Set (Circle × unitInterval)}
    (hS : IsPreconnected S) (hSw : S ⊆ pairSet w) {x y : Circle × unitInterval} (hx : x ∈ S)
    (hy : y ∈ S) (hx' : x ∈ range (outerArc w)) (hy' : y ∈ range (outerArc (w * quarter ^ 2))) :
    False := by
  obtain ⟨z, -, hz1, hz2⟩ := (isPreconnected_closed_iff.1 hS) _ _
    (isClosed_range_arc continuous_height w) (isClosed_range_arc continuous_height _) hSw
    ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
  exact Set.disjoint_left.1 (disjoint_range_arc height height w) hz1 hz2

/-- The shear of the annulus that turns the circle at height `s` through the angle
`t * s * (1 - s)`: the two boundary circles stay fixed. -/
noncomputable def shear (t : unitInterval) : Circle × unitInterval ≃ₜ Circle × unitInterval where
  toFun p := (Circle.exp (t * (p.2 * (1 - p.2))) * p.1, p.2)
  invFun p := (Circle.exp (-(t * (p.2 * (1 - p.2)))) * p.1, p.2)
  left_inv p := by
    ext1
    · simp only
      rw [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
    · rfl
  right_inv p := by
    ext1
    · simp only
      rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
    · rfl
  continuous_toFun :=
    ((Circle.exp.continuous.comp (by fun_prop)).mul continuous_fst).prodMk continuous_snd
  continuous_invFun :=
    ((Circle.exp.continuous.comp (by fun_prop)).mul continuous_fst).prodMk continuous_snd

theorem shear_apply (t : unitInterval) (p : Circle × unitInterval) :
    shear t p = (Circle.exp (t * (p.2 * (1 - p.2))) * p.1, p.2) :=
  rfl

theorem continuous_shear :
    Continuous fun x : unitInterval × (Circle × unitInterval) => shear x.1 x.2 := by
  have h : Continuous fun x : unitInterval × (Circle × unitInterval) =>
      (Circle.exp ((x.1 : ℝ) * ((x.2.2 : ℝ) * (1 - x.2.2))) * x.2.1, x.2.2) :=
    ((Circle.exp.continuous.comp (by fun_prop)).mul (by fun_prop)).prodMk (by fun_prop)
  exact h

theorem shear_zero : shear 0 = Homeomorph.refl _ := by
  ext p <;> simp [shear_apply]

/-- The shears fix the boundary of the annulus. -/
theorem shear_apply_of_mem_boundary (t : unitInterval) {p : Circle × unitInterval}
    (hp : p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval)) : shear t p = p := by
  rw [boundary_annulus] at hp
  obtain ⟨z, s⟩ := p
  rcases hp with (rfl : s = 0) | (rfl : s = 1) <;> simp [shear_apply]

/-- The point of height `1 / 2` of the unit interval. -/
noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The core circle of the annulus, at height `1 / 2`, misses the boundary. -/
theorem disjoint_core_boundary :
    Disjoint {p : Circle × unitInterval | p.2 = half}
      (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval)) := by
  rw [boundary_annulus, Set.disjoint_left]
  rintro ⟨z, s⟩ (rfl : s = half) (h | h)
  · have := congrArg Subtype.val h
    norm_num [half] at this
  · have := congrArg Subtype.val h
    norm_num [half] at this

/-- The core circle of the annulus misses every arc of height `1 - t * (1 - t)`. -/
theorem disjoint_core_outerArc (w : Circle) :
    Disjoint {p : Circle × unitInterval | p.2 = half} (range (outerArc w)) := by
  rw [Set.disjoint_left]
  rintro _ h ⟨t, rfl⟩
  have h' : ((height t : unitInterval) : ℝ) = 1 / 2 := congrArg Subtype.val h
  have := half_lt_height t
  linarith

/-- A radial arc of the annulus meets the boundary exactly in its two end points. -/
theorem radial_mem_boundary_iff (z : Circle) (s : unitInterval) :
    (z, s) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval) ↔ s = 0 ∨ s = 1 := by
  rw [boundary_annulus]
  rfl

/-- The shear at time `1` moves every radial arc of the annulus to another set. -/
theorem shear_one_image_radial_ne (z : Circle) :
    shear 1 '' range (Prod.mk z : unitInterval → Circle × unitInterval) ≠ range (Prod.mk z) := by
  intro h
  have hm : shear 1 (z, half) ∈ range (Prod.mk z : unitInterval → Circle × unitInterval) :=
    h ▸ mem_image_of_mem _ (mem_range_self half)
  obtain ⟨s, hs⟩ := hm
  have h1 : z = Circle.exp ((1 : unitInterval) * ((half : ℝ) * (1 - half))) * z :=
    congrArg Prod.fst hs
  have h2 : Circle.exp ((1 : unitInterval) * ((half : ℝ) * (1 - half))) = 1 := by
    have := mul_right_cancel (h1.symm.trans (one_mul z).symm)
    exact this
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
  have hv : ((1 : unitInterval) : ℝ) * ((half : ℝ) * (1 - half)) = 1 / 4 := by
    norm_num [half]
  rw [hv] at hn
  have hpi := Real.two_le_pi
  rcases lt_trichotomy n 0 with h0 | h0 | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith
  · rw [h0] at hn
    norm_num at hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith

end Surface.AnnulusArcs
