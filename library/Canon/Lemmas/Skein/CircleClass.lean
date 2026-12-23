/-
The class of the circle in the skein algebra of the circle.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Torus.SlopeParam
import Canon.Skein.CurveClass
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The thickened circle

The circle is a manifold of dimension one, and its thickening `Circle × ℝ` has dimension two,
so it carries no skein relation: its skein module is free on the isotopy classes of framed
links.  The cylinder over the whole circle is a framed link of `Circle × ℝ`, and its class is
not a multiple of the class of the empty link.  This gives a degenerate "surface" with a simple
diagram whose class is not a scalar, for tests.

## Main results

* `Skein.exists_isBandFamily_circle_prod_Icc`: the cylinder over the circle is a framed link of
  the thickened circle `Circle × ℝ`.
* `Skein.curveClass_circle_notMem_span_one`: its class is not a scalar.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

/-- The cylinder over the whole circle is swept out by a band of the thickened circle
`Circle × ℝ`: it is a framed link of this two-dimensional manifold. -/
theorem exists_isBandFamily_circle_prod_Icc {a b : ℝ} (hab : a < b) :
    ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → Circle × ℝ), IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℝ)) β ∧
      (univ : Set Circle) ×ˢ Icc a b = bandSet β := by
  have hc : ∀ t : ℝ, 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := fun t => by ring
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc (I := 𝓡 1)
    (γ := fun (_ : Fin 1) (t : ℝ) => Circle.exp (2 * Real.pi * t))
    (a := fun _ => a) (b := fun _ => b) (fun _ => hab)
    (fun _ => contMDiff_circleExp.comp
      ((contDiff_const.mul contDiff_id).contMDiff (f := fun t : ℝ => 2 * Real.pi * t)))
    (fun _ t => by
      show Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t)
      rw [hc, Circle.exp_add, Circle.exp_two_pi, mul_one])
    (fun _ t h0 => by
      have h1 := Torus.mfderiv_circleExp_comp_mul (2 * Real.pi) t
      rw [h0] at h1
      exact smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Manifold.circleExpVelocity_ne_zero _) h1.symm)
    (fun _ t t' e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      refine ⟨-m, ?_⟩
      have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have : 2 * Real.pi * t' = 2 * Real.pi * (t + ((-m : ℤ) : ℝ)) := by
        push_cast
        linarith
      exact mul_left_cancel₀ hpi this)
    (fun i j hij _ => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  refine ⟨k, β, hβ, ?_⟩
  rw [← hset]
  have hr : range (fun t : ℝ => Circle.exp (2 * Real.pi * t)) = univ := by
    rw [eq_univ_iff_forall]
    intro z
    refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
    show Circle.exp (2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi))) = z
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg]
  rw [hr]
  exact (iUnion_const _).symm

/-- In the skein algebra of the circle, a degenerate surface of dimension one whose thickening
carries no skein relation, the class of the whole circle is not a scalar, when the ring of
coefficients is not trivial. -/
theorem curveClass_circle_notMem_span_one (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    (o : Manifold.Orientation (𝓡 1) Circle) :
    curveClass o R A (univ : Set Circle) ∉ Submodule.span R {(1 : SkeinAlgebra o R A)} := by
  have hband := exists_isBandFamily_circle_prod_Icc (a := -1) (b := 1) (by norm_num)
  have hne : ((FramedLink.ofSet ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) : Set (Circle × ℝ)).Nonempty := by
    rw [FramedLink.coe_ofSet hband]
    exact ⟨(1, 0), mem_univ _, by norm_num⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) ≠ 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    norm_num
  rw [curveClass_of_boundaryless o R A]
  exact SkeinModule.mk_notMem_span_mk_empty (thickenedOrientation o) R A hE hne

end Skein
