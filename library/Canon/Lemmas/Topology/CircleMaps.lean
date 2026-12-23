/-
Continuous injective maps out of the circle and out of the solid torus.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Continuous maps of the circle

Elementary facts about continuous maps defined on the unit circle `Circle` of the complex plane,
proved with the intermediate value theorem:

* a continuous real function on the circle takes the same value at two antipodal points, so it is
  not injective;
* a continuous injective map of the circle into itself is onto;
* neither the closed disc `D²` nor the solid torus `Circle × D²` admits a continuous injective map
  into the circle.
-/

open Set

/-- A continuous real function on the circle takes the same value at some pair of antipodal
points. -/
theorem Circle.exists_eq_neg_of_continuous {f : Circle → ℝ} (hf : Continuous f) :
    ∃ z : Circle, f z = f (-z) := by
  have hcont : Continuous fun z : Circle => f z - f (-z) := hf.sub (hf.comp continuous_neg)
  have hconn : IsPreconnected (Set.univ : Set Circle) := isPreconnected_univ
  by_cases h : f 1 - f (-1) ≤ 0
  · have h2 : 0 ≤ f (-1) - f (- -1) := by simp; linarith
    obtain ⟨z, -, hz⟩ := hconn.intermediate_value₂ (mem_univ (1 : Circle)) (mem_univ (-1 : Circle))
      hcont.continuousOn continuousOn_const h h2
    exact ⟨z, by linarith⟩
  · have h2 : f (-1) - f (- -1) ≤ 0 := by simp; linarith
    obtain ⟨z, -, hz⟩ := hconn.intermediate_value₂ (mem_univ (-1 : Circle)) (mem_univ (1 : Circle))
      hcont.continuousOn continuousOn_const h2 (by linarith)
    exact ⟨z, by linarith⟩

/-- No continuous real function on the circle is injective. -/
theorem Circle.not_injective_of_continuous {f : Circle → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  obtain ⟨z, hz⟩ := Circle.exists_eq_neg_of_continuous hf
  exact Circle.neg_ne_self z (hinj hz).symm

/-- A continuous injective map of the circle into itself is onto. -/
theorem Circle.surjective_of_continuous_of_injective {g : Circle → Circle} (hg : Continuous g)
    (hinj : Function.Injective g) : Function.Surjective g := by
  by_contra hsurj
  obtain ⟨p, hp⟩ := not_forall.1 hsurj
  have hp' : ∀ z, g z ≠ p := fun z hz => hp ⟨z, hz⟩
  -- rotate the missed point `p` to `-1` and take the argument
  let h : Circle → ℝ := fun z => Complex.arg ((g z * (-p)⁻¹ : Circle) : ℂ)
  have hmem : ∀ z, ((g z * (-p)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro z
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Circle.coe_ne_zero _⟩
    intro harg
    have h1 : (g z * (-p)⁻¹ : Circle) = -1 := by
      apply Circle.injective_arg
      simp only
      rw [harg]
      simp [Complex.arg_neg_one]
    have h2 : g z = p := by
      have : g z = -1 * -p := by
        rw [← h1]; simp [mul_assoc]
      simpa using this
    exact hp' z h2
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h1 : ContinuousAt (fun z : Circle => ((g z * (-p)⁻¹ : Circle) : ℂ)) z :=
      (continuous_subtype_val.comp (hg.mul continuous_const)).continuousAt
    exact ContinuousAt.comp (f := fun z : Circle => ((g z * (-p)⁻¹ : Circle) : ℂ))
      (Complex.continuousAt_arg (hmem z)) h1
  have hinj' : Function.Injective h := by
    intro z w hzw
    have h1 : (g z * (-p)⁻¹ : Circle) = g w * (-p)⁻¹ := Circle.injective_arg hzw
    exact hinj (mul_right_cancel h1)
  exact Circle.not_injective_of_continuous hcont hinj'

/-- The closed disc does not embed in the circle: no continuous map from the closed unit disc of
the complex plane to the circle is injective. -/
theorem Circle.not_injective_of_continuous_closedBall
    {f : Metric.closedBall (0 : ℂ) 1 → Circle} (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  let j : Circle → Metric.closedBall (0 : ℂ) 1 := fun z => ⟨z, by simp [z.norm_coe]⟩
  have hj : Continuous j := Continuous.subtype_mk continuous_subtype_val _
  have hjinj : Function.Injective j := fun z w h =>
    Circle.ext (congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) h)
  obtain ⟨z, hz⟩ := Circle.surjective_of_continuous_of_injective (hf.comp hj) (hinj.comp hjinj)
    (f ⟨0, by simp⟩)
  have h2 : (z : ℂ) = 0 := congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) (hinj hz)
  exact z.coe_ne_zero h2

/-- The solid torus does not embed in the circle: no continuous map from the product of the
circle with the closed unit disc to the circle is injective. -/
theorem Circle.not_injective_of_continuous_solidTorus
    {ν : Circle × Metric.closedBall (0 : ℂ) 1 → Circle} (hν : Continuous ν) :
    ¬ Function.Injective ν := fun hinj =>
  Circle.not_injective_of_continuous_closedBall (f := fun w => ν (1, w))
    (hν.comp (continuous_const.prodMk continuous_id))
    fun _ _ h => (Prod.mk.inj (hinj h)).2
