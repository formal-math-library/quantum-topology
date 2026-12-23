/-
Equators in the product of the 2-sphere and the circle, as pointed Heegaard diagrams.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.Topology.CircleDegree

/-!
# Equators in the product of the 2-sphere and the circle as pointed Heegaard diagrams

The equator of the 2-sphere cuts the product of the 2-sphere and the circle into the solid tori
over the two hemispheres.  The equator over a point `a` of the circle as lower circle, the
equator over another point `b` as upper circle and a point of the equator over a third point
`c` form a pointed Heegaard diagram of genus one with one basepoint.  Moving `a` in the circle
moves the lower circle.

## Main definitions

* `Manifold3.SphereCircle.lower`, `Manifold3.SphereCircle.upper`: the two solid tori.
* `Manifold3.SphereCircle.equator a`: the equator over the point `a` of the circle.
* `Manifold3.SphereCircle.angle`: the angle of a point of the Heegaard torus along the equator.
-/

noncomputable section

namespace Manifold3

namespace SphereCircle

open Set Metric Topology

/-- The solid torus over the lower hemisphere. -/
def lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  {p | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}

/-- The solid torus over the upper hemisphere. -/
def upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}

/-- The equator over the point `a` of the circle, as a parametrised circle. -/
def equator (a : Circle) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (⟨!₂[(u : ℂ).re, (u : ℂ).im, 0], equatorPoint_mem_sphere u⟩, a)

/-- The coordinates of a point of an equator. -/
theorem coe_equator_fst (a u : Circle) :
    ((equator a u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0] := rfl

/-- The point of the circle under a point of an equator. -/
theorem equator_snd (a u : Circle) : (equator a u).2 = a := rfl

/-- The equators lie on the Heegaard torus. -/
theorem equator_mem (a u : Circle) : equator a u ∈ lower ∩ upper := by
  have h : ((equator a u).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    rw [coe_equator_fst]
    simp
  exact ⟨h.le, h.ge⟩

/-- The point of the equator over `a` at the parameter `u` depends continuously on `a` and
`u`. -/
theorem continuous_equator : Continuous fun p : Circle × Circle => equator p.1 p.2 := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_fst
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  · exact continuous_const

/-- Different parameters give different points of an equator. -/
theorem equator_injective (a : Circle) : Function.Injective (equator a) := by
  intro u v h
  have h1 : ((equator a u).1 : EuclideanSpace ℝ (Fin 3)) =
      ((equator a v).1 : EuclideanSpace ℝ (Fin 3)) := by rw [h]
  rw [coe_equator_fst, coe_equator_fst] at h1
  apply Circle.ext
  apply Complex.ext
  · simpa using congrFun (congrArg (⇑) h1) 0
  · simpa using congrFun (congrArg (⇑) h1) 1

/-- An equator is a simple closed curve. -/
theorem isEmbedding_equator (a : Circle) : IsEmbedding (equator a) :=
  ((continuous_equator.comp (Continuous.prodMk_right a)).isClosedEmbedding
    (equator_injective a)).isEmbedding

/-- Equators over different points of the circle are disjoint. -/
theorem disjoint_range_equator {a b : Circle} (hab : a ≠ b) :
    Disjoint (range (equator a)) (range (equator b)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  exact hab (congrArg Prod.snd hv).symm

/-- The equator over `a` as lower circle, the equator over `b` as upper circle and a point of
the equator over `c` form a pointed Heegaard diagram of genus one with one basepoint, for
three different points `a`, `b`, `c` of the circle. -/
theorem isPointedHeegaardDiagram_equator {a b c : Circle} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (u₀ : Circle) :
    IsPointedHeegaardDiagram 1 1 lower upper (fun _ => equator a) (fun _ => equator b)
      fun _ => equator c u₀ := by
  refine isPointedHeegaardDiagram_one_iff.2
    ⟨isHeegaardDiagram_sphereCircle a b (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl), ?_, equator_mem c u₀, ?_⟩
  · rintro p ⟨hp, hp'⟩
    obtain ⟨-, u, rfl⟩ := mem_circleSet.1 hp
    obtain ⟨-, v, hv⟩ := mem_circleSet.1 hp'
    exact absurd (congrArg Prod.snd hv).symm hab
  · rintro (h | h)
    · obtain ⟨-, u, hu⟩ := mem_circleSet.1 h
      exact hac (congrArg Prod.snd hu)
    · obtain ⟨-, u, hu⟩ := mem_circleSet.1 h
      exact hbc (congrArg Prod.snd hu)

/-- The angle along the equator of a point of the Heegaard torus: the point of the circle with
the first two coordinates of the point of the 2-sphere; off the torus, the value is `1`. -/
def angle (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : Circle :=
  if h : ‖(⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)‖ = 1
  then ⟨⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩,
    mem_sphere_zero_iff_norm.2 h⟩ else 1

/-- On the Heegaard torus the first two coordinates form a point of the circle. -/
theorem norm_eq_one_of_mem {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) :
    ‖(⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)‖ = 1 := by
  have h2 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := le_antisymm hp.1 hp.2
  have h := sphere_fin_three_sq p.1
  rw [h2] at h
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  linarith

/-- The complex number of the angle of a point of the Heegaard torus. -/
theorem coe_angle {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) : (angle p : ℂ) =
      ⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩ := by
  simp [angle, norm_eq_one_of_mem hp]

/-- The angle of a point of an equator is its parameter. -/
theorem angle_equator (a u : Circle) : angle (equator a u) = u := by
  apply Circle.ext
  rw [coe_angle (equator_mem a u)]
  apply Complex.ext <;> simp [coe_equator_fst]

/-- The angle is continuous along a continuous family of points of the Heegaard torus. -/
theorem continuous_angle_comp {X : Type*} [TopologicalSpace X]
    {f : X → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle} (hf : Continuous f)
    (hmem : ∀ x, f x ∈ lower ∩ upper) : Continuous fun x => angle (f x) := by
  refine Circle.isEmbedding_coe.continuous_iff.2 ?_
  have h0 : Continuous fun x => ((f x).1 : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp (continuous_fst.comp hf)
  have hc : ∀ i : Fin 3, Continuous fun x => ((f x).1 : EuclideanSpace ℝ (Fin 3)) i :=
    fun i => (PiLp.continuous_apply 2 _ i).comp h0
  have h1 : Continuous fun x => (((f x).1 : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
      (((f x).1 : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)
  refine h1.congr fun x => ?_
  change _ = (angle (f x) : ℂ)
  rw [coe_angle (hmem x)]
  apply Complex.ext <;> simp

/-- Two points of the circle with parameters less than a full turn apart are different. -/
theorem exp_ne_exp {x y : ℝ} (hxy : x < y) (h : y < x + 2 * Real.pi) :
    Circle.exp x ≠ Circle.exp y := by
  intro he
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    nlinarith
  · rw [hm0] at hm
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    exact hxy.ne hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith

/-- The points of the circle with the parameters `0` and `2` are different. -/
theorem exp_zero_ne_exp_two : Circle.exp 0 ≠ Circle.exp 2 :=
  exp_ne_exp (by norm_num) (by linarith [Real.pi_gt_three])

/-- The points of the circle with the parameters `0` and `4` are different. -/
theorem exp_zero_ne_exp_four : Circle.exp 0 ≠ Circle.exp 4 :=
  exp_ne_exp (by norm_num) (by linarith [Real.pi_gt_three])

/-- The points of the circle with the parameters `2` and `4` are different. -/
theorem exp_two_ne_exp_four : Circle.exp 2 ≠ Circle.exp 4 :=
  exp_ne_exp (by norm_num) (by linarith [Real.pi_gt_three])

/-- The path `t ↦ exp (i t)` in the circle, for `t` from `0` to `1`. -/
def expPath : Path (Circle.exp 0) (Circle.exp 1) where
  toFun t := Circle.exp t
  continuous_toFun := Circle.exp.continuous.comp continuous_subtype_val
  source' := by simp
  target' := by simp

/-- The path `t ↦ exp (i t)`, for `t` from `0` to `1`, does not meet the point of parameter
`4`. -/
theorem expPath_ne (t : unitInterval) : expPath t ≠ Circle.exp 4 :=
  exp_ne_exp (by linarith [t.2.2]) (by linarith [t.2.1, Real.pi_gt_three])

end SphereCircle

end Manifold3
