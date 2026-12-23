/-
The winding of the longitude of the solid torus around meridians of positive tubes.
-/
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Sutured.SolidTorus.Sutures
import Mathlib.Topology.Homotopy.Lifting

/-!
# The winding around meridians

For every tube about the great circle that preserves orientation and has the solid torus as its
exterior, the longitude of the solid torus turns once, positively, along the meridian of the tube
over the point `0` of the core.

## Main results

* `Sutured.SolidTorus.exists_meridian_lift`: the meridian, lifted to the solid torus, with a
  continuous angle of its longitude that grows by one turn.
-/

namespace Sutured.SolidTorus

open scoped Manifold ContDiff
open Set Metric unitInterval

noncomputable section

/-- The longitude turns once along a meridian of a positive tube with the same exterior. -/
theorem exists_meridian_lift (T : Knot.Tube Knot.SphereTube.greatCircle)
    (hr : range val = T.exterior) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (c : ℝ → SolidTorus) (φ : ℝ → ℝ), Continuous φ ∧
      (∀ s, val (c s) = T 0 (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I))) ∧
      (∀ s, direction 1 (c s) = Circle.exp (2 * Real.pi * φ s)) ∧ φ 1 = φ 0 + 1 := by
  have hmem : ∀ s : ℝ, T 0 (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) ∈ range val := by
    intro s
    rw [hr]
    intro h
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl := T.disc_eq_of_apply_eq e
    rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I] at hw
    exact lt_irrefl _ hw
  choose c hc using hmem
  have hcc : Continuous c := by
    rw [isEmbedding_val.continuous_iff, show val ∘ c = _ from funext hc]
    exact (T.contMDiff 0).continuous.comp (by fun_prop)
  obtain ⟨a, ha⟩ := Circle.exp_surjective (direction 1 (c 0))
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => direction 1 (c s), (continuous_direction 1).comp hcc⟩ 0 a ha
  refine ⟨c, fun s => ψ s / (2 * Real.pi), ψ.continuous.div_const _, hc, fun s => ?_, ?_⟩
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact (congrFun hψ s).symm
  have hne : ∀ s : ℝ, T 0 (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) ∈
      Knot.SphereTube.greatCircle.complement := fun s =>
    T.mem_complement 0 0 (Complex.exp_ne_zero _)
  have hper : T 0 (0, Complex.exp ((2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I)) =
      T 0 (0, Complex.exp ((2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I)) := by
    simp [Complex.exp_two_pi_mul_I]
  let x : Knot.SphereTube.greatCircle.complement := ⟨_, hne 0⟩
  let γ : Path x x :=
    { toFun := fun s => ⟨_, hne s⟩
      continuous_toFun := Continuous.subtype_mk
        ((T.contMDiff 0).continuous.comp (by fun_prop)) _
      source' := Subtype.ext (by simp [x])
      target' := Subtype.ext (by simp [x]) }
  have key := Knot.SphereTube.groupEquiv_meridian_of_preservesOrientation T hT γ fun s => by
    show T 0 (0, Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I)) = _
    push_cast
    rfl
  have hpolar : ∀ (s : ℝ), (c s).ambient 2 =
        Real.sqrt ((c s).ambient 2 ^ 2 + (c s).ambient 3 ^ 2) * Real.cos (ψ s) ∧
      (c s).ambient 3 =
        Real.sqrt ((c s).ambient 2 ^ 2 + (c s).ambient 3 ^ 2) * Real.sin (ψ s) := by
    intro s
    have e : (direction 1 (c s) : ℂ) = Circle.exp (ψ s) := congrArg Subtype.val (congrFun hψ s).symm
    have h0 := (Real.sqrt_pos.2 (sq_two_add_sq_three_pos (c s))).ne'
    have e2 : (c s).ambient 2 / _ = _ := congrArg Complex.re e
    have e3 : -(side 1 * (c s).ambient 3) / _ = _ := congrArg Complex.im e
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_eq_iff h0] at e2
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, div_eq_iff h0,
      show -(side 1 * (c s).ambient 3) = (c s).ambient 3 by simp [side]] at e3
    exact ⟨e2.trans (mul_comm _ _), e3.trans (mul_comm _ _)⟩
  have h := (Sphere3.groupEquivOfEq_eq_iff _ γ ⟨fun s => ψ s, by fun_prop⟩
    (fun s => Real.sqrt ((c s).ambient 2 ^ 2 + (c s).ambient 3 ^ 2))
    (fun s => Real.sqrt_pos.2 (sq_two_add_sq_three_pos (c s)))
    (fun s => by
      show (T 0 (0, _) : EuclideanSpace ℝ (Fin 4)) 2 = _
      rw [← hc]
      exact (hpolar s).1)
    (fun s => by
      show (T 0 (0, _) : EuclideanSpace ℝ (Fin 4)) 3 = _
      rw [← hc]
      exact (hpolar s).2) 1).1 key
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Int.cast_one, one_mul] at h
  show ψ 1 / (2 * Real.pi) = ψ 0 / (2 * Real.pi) + 1
  rw [h]
  field_simp

end

end Sutured.SolidTorus
