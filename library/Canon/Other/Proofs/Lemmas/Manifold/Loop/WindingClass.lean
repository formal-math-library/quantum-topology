import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# The homology class of a loop of winding one

A loop in the circle with winding number one has the class of one turn.
-/

noncomputable section

open Real

namespace Canon

/-- A loop of winding one in the circle has the class of one turn. -/
lemma class_of_hasLogShift {Y : Type} [TopologicalSpace Y] (A : C(Y, Circle)) {γ : C(Circle, Y)}
    {f : ℝ → ℂ} (h : HasLogShift f 1)
    (hf : ∀ t : ℝ, (A (γ (Circle.exp (2 * π * t))) : ℂ) = f t / ‖f t‖) :
    singularHomologyMap 1 A (loopHomologyClass γ) =
      loopHomologyClass (ContinuousMap.id Circle) := by
  rw [singularHomologyMap_loopHomologyClass, loopHomologyClass_eq_map (A.comp γ)]
  obtain ⟨θ, hθc, hθ, hθ1⟩ := h
  let u : Path (X := ℝ) (θ 0).im (θ 0).im :=
    { toFun := fun t => (θ t).im - 2 * π * t
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        have := hθ1 0
        rw [zero_add] at this
        simp [this] }
  have key : ∀ w, A.comp γ w = w * Circle.exp (u.circleCurve w) := fun w => by
    obtain ⟨t, rfl⟩ : ∃ t : unitInterval, Circle.exp (2 * π * t) = w := by
      refine ⟨⟨Int.fract (Complex.arg (w : ℂ) / (2 * π)), Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, ?_⟩
      show Circle.exp (2 * π * Int.fract _) = w
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity), Circle.exp_sub, Circle.exp_arg,
        show 2 * π * (⌊Complex.arg (w : ℂ) / (2 * π)⌋ : ℝ) =
          (⌊Complex.arg (w : ℂ) / (2 * π)⌋ : ℤ) * (2 * π) by ring, Circle.exp_int_mul_two_pi,
        div_one]
    rw [u.circleCurve_exp]
    refine Subtype.ext ?_
    show (A (γ _) : ℂ) = _
    rw [hf, ← hθ, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, Circle.coe_mul,
      Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp [u]
  let H : ContinuousMap.Homotopy (A.comp γ) (ContinuousMap.id Circle) :=
    { toFun := fun p => p.2 * Circle.exp ((1 - (p.1 : ℝ)) * u.circleCurve p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => by simp [key w]
      map_one_left := fun w => by simp }
  rw [Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩, ← loopHomologyClass_eq_map]

end Canon

end
