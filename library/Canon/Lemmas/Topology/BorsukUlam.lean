/-
The Borsuk–Ulam theorem for the two-sphere.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The Borsuk–Ulam theorem for the two-sphere

Every continuous map from the unit sphere of `ℝ³` to the plane identifies two antipodal points.
The proof is the classical one through the fundamental group: a map without such a pair would
give an odd map from the sphere to the circle, whose restriction to the equator has odd winding
number, although the equator is null-homotopic in the simply connected sphere.

## Main results

* `BorsukUlam.exists_eq_neg`: a continuous map `f` from the `2`-sphere to `ℂ` has a point `x`
  with `f x = f (-x)`.
* `BorsukUlam.not_injective_sphere_to_plane`: no continuous map from the `2`-sphere to `ℝ²` is
  injective.
* `BorsukUlam.not_injOn_of_isOpen`: no continuous map to `ℝ²` is injective on a non-empty open
  subset of `ℝ³`; this is the special case of invariance of dimension used to tell surfaces
  from three-dimensional pieces.
-/

open Metric unitInterval Topology

namespace BorsukUlam

/-- The point `(cos θ, sin θ, 0)` on the equator of the unit sphere of `ℝ³`. -/
noncomputable def equatorPoint (θ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]⟩

/-- The parametrisation of the equator by the angle is continuous. -/
theorem continuous_equatorPoint : Continuous equatorPoint := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact continuous_const

/-- Half a turn along the equator leads to the antipodal point. -/
theorem equatorPoint_add_pi (θ : ℝ) : equatorPoint (θ + Real.pi) = -equatorPoint θ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [equatorPoint, Real.cos_add_pi, Real.sin_add_pi]

/-- A full turn along the equator leads back to the starting point. -/
theorem equatorPoint_two_pi : equatorPoint (2 * Real.pi) = equatorPoint 0 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [equatorPoint]

/-- The equator of the unit sphere of `ℝ³`, run once, as a loop based at `(1, 0, 0)`. -/
noncomputable def equator : Path (equatorPoint 0) (equatorPoint 0) where
  toFun t := equatorPoint (2 * Real.pi * t)
  continuous_toFun := continuous_equatorPoint.comp (by fun_prop)
  source' := by simp
  target' := by simp [equatorPoint_two_pi]

/-- The direction of a non-zero complex number, as a point of the unit circle. -/
noncomputable def direction (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), by
    have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp [Submonoid.unitSphere, this]⟩

/-- The direction of `w`, as a complex number, is `w` divided by its modulus. -/
theorem coe_direction (w : ℂ) (hw : w ≠ 0) : (direction w hw : ℂ) = w / (‖w‖ : ℂ) := rfl

/-- **Borsuk–Ulam theorem in dimension two**: every continuous map from the `2`-sphere to the
plane takes the same value at some pair of antipodal points. -/
theorem exists_eq_neg (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) (hf : Continuous f) :
    ∃ x, f x = f (-x) := by
  by_contra hcon
  replace hcon : ∀ x, f x ≠ f (-x) := fun x hx => hcon ⟨x, hx⟩
  have hsub : ∀ x, f x - f (-x) ≠ 0 := fun x => sub_ne_zero.2 (hcon x)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  -- the odd map to the circle
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle) :=
    ⟨fun x => direction (f x - f (-x)) (hsub x), by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.div (hf.sub (hf.comp continuous_neg)) ?_ ?_
      · exact Complex.continuous_ofReal.comp (hf.sub (hf.comp continuous_neg)).norm
      · intro x
        exact_mod_cast norm_ne_zero_iff.2 (hsub x)⟩
  have hg : ∀ x, g (-x) = -g x := by
    intro x
    show direction (f (-x) - f (- -x)) (hsub (-x)) = -direction (f x - f (-x)) (hsub x)
    apply Circle.ext
    rw [Circle.coe_neg, coe_direction, coe_direction, neg_neg, norm_sub_rev, ← neg_div, neg_sub]
  -- the image of the equator and its lift
  set h : Path (g (equatorPoint 0)) (g (equatorPoint 0)) := equator.map g.continuous with hh
  obtain ⟨Γ, hΓ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift h
  -- the image loop is trivial in the fundamental group
  have htriv : Circle.fundamentalGroupEquiv (g (equatorPoint 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk h)) =
        Multiplicative.ofAdd (0 : ℤ) := by
    have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk h) =
        FundamentalGroup.map g (equatorPoint 0)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk equator)) := rfl
    have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk equator) = 1 :=
      Subsingleton.elim _ _
    rw [h1, h2, map_one, map_one]
    rfl
  have h01 : Γ 1 = Γ 0 := by
    have := (Circle.fundamentalGroupEquiv_apply_eq_iff h Γ hΓ 0).1 htriv
    simpa using this
  -- the lift turns by an odd multiple of `π` along each half of the equator
  have hanti : ∀ s : ℝ, equatorPoint (2 * Real.pi * (s / 2 + 1 / 2)) =
      -equatorPoint (2 * Real.pi * (s / 2)) := by
    intro s
    rw [← equatorPoint_add_pi]
    congr 1
    ring
  let a : C(I, I) := ⟨fun u => ⟨(u : ℝ) / 2, by constructor <;> linarith [u.2.1, u.2.2]⟩,
    by fun_prop⟩
  let b : C(I, I) :=
    ⟨fun u => ⟨(u : ℝ) / 2 + 1 / 2, by constructor <;> linarith [u.2.1, u.2.2]⟩,
      by fun_prop⟩
  have hba : ∀ u : I, h (b u) = -h (a u) := by
    intro u
    show g (equatorPoint (2 * Real.pi * ((u : ℝ) / 2 + 1 / 2))) =
      -g (equatorPoint (2 * Real.pi * ((u : ℝ) / 2)))
    rw [hanti, hg]
  have hexp_pi : ∀ θ : ℝ, Circle.exp (θ + Real.pi) = -Circle.exp θ := by
    intro θ
    apply Circle.ext
    simp [Circle.exp_add, Circle.coe_exp]
  have hb0 : b 0 = a 1 := by
    apply Subtype.ext
    simp [a, b]
  have ha0 : a 0 = 0 := by
    apply Subtype.ext
    simp [a]
  have hb1 : b 1 = 1 := by
    apply Subtype.ext
    simp [b]
    norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Γ (b 0) = Γ (a 0) + Real.pi + m * (2 * Real.pi) := by
    apply Circle.exp_eq_exp.1
    rw [hΓ, hba, ← hΓ, hexp_pi]
  have hcov : (fun u : I => Γ (b u)) = fun u : I => Γ (a u) + Real.pi + m * (2 * Real.pi) := by
    refine Circle.isAddQuotientCoveringMap_exp.isCoveringMap.eq_of_comp_eq
      (Γ.continuous.comp b.continuous) (by fun_prop) ?_ 0 hm
    funext u
    simp only [Function.comp_apply]
    rw [hΓ, hba, ← hΓ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hexp_pi]
  have h1 : Γ 1 = Γ (a 1) + Real.pi + m * (2 * Real.pi) := by
    have := congrFun hcov 1
    simpa [hb1] using this
  rw [← hb0, hm, ha0, h01] at h1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : (1 + 2 * (m : ℝ)) * (2 * Real.pi) = 0 := by linarith
  have h3 : (1 + 2 * (m : ℝ)) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h (by positivity)
  have h4 : (1 + 2 * m : ℤ) = 0 := by exact_mod_cast h3
  omega

/-- The plane `ℝ²` as the complex numbers: the map `v ↦ v 0 + v 1 * I`. -/
noncomputable def toComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨v 0, v 1⟩

/-- The identification of the plane with the complex numbers is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  have h : toComplex = fun v : EuclideanSpace ℝ (Fin 2) =>
      ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I := by
    funext v
    apply Complex.ext <;> simp [toComplex]
  rw [h]
  fun_prop

/-- The identification of the plane with the complex numbers is injective. -/
theorem toComplex_injective : Function.Injective toComplex := by
  intro v w h
  have h0 : v 0 = w 0 := congrArg Complex.re h
  have h1 : v 1 = w 1 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- No continuous map from the `2`-sphere to the plane is injective. -/
theorem not_injective_sphere_to_plane
    (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2))
    (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  obtain ⟨x, hx⟩ := exists_eq_neg (fun x => toComplex (f x)) (continuous_toComplex.comp hf)
  have h1 : x = -x := hinj (toComplex_injective hx)
  have h2 : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h3 : (x : EuclideanSpace ℝ (Fin 3)) = -(x : EuclideanSpace ℝ (Fin 3)) := by
      have := congrArg Subtype.val h1
      simpa using this
    have h5 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h3]
      simp
    simpa using h5
  have h4 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere x
  rw [h2, norm_zero] at h4
  exact zero_ne_one h4

/-- No continuous map is injective from a non-empty open subset of `ℝ³` to the plane. -/
theorem not_injOn_of_isOpen {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hne : W.Nonempty) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (hf : ContinuousOn f W) : ¬ Set.InjOn f W := by
  intro hinj
  obtain ⟨q, hq⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW q hq
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      q + (r / 2) • (x : EuclideanSpace ℝ (Fin 3)) ∈ W := by
    intro x
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere x,
      mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hj : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      q + (r / 2) • (x : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  refine not_injective_sphere_to_plane
    (fun x => f (q + (r / 2) • (x : EuclideanSpace ℝ (Fin 3))))
    (hf.comp_continuous hj hmem) ?_
  intro x y hxy
  have h1 := hinj (hmem x) (hmem y) hxy
  have h2 : (r / 2) • (x : EuclideanSpace ℝ (Fin 3)) =
      (r / 2) • (y : EuclideanSpace ℝ (Fin 3)) := add_left_cancel h1
  have h3 : (x : EuclideanSpace ℝ (Fin 3)) = y := smul_right_injective _ (by positivity) h2
  exact Subtype.ext h3

end BorsukUlam
