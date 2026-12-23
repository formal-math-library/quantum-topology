import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting loops of the circle through the exponential covering

Mathlib proves that `Circle.exp : ℝ → Circle` is a covering map whose deck group is `2πℤ`, and
attaches to every loop class `γ` at `z` its monodromy, a self-map of the fibre over `z`: a point
`e` of the fibre goes to the end point of the lift of `γ` that starts at `e`.  The lemmas below
record how far `e` moves.  They are the facts needed to turn the displacement into a
homomorphism from the fundamental group of the circle to the integers.
-/

open Real

namespace Circle

/-- The end point of the lift through `Circle.exp` of a loop class `γ` at `z`, started at a point
`e` of the fibre over `z`, differs from `e` by an integer multiple of `2π`. -/
theorem exists_monodromy_exp_eq {z : Circle} (γ : FundamentalGroup Circle z)
    (e : Circle.exp ⁻¹' {z}) :
    ∃ n : ℤ, (Circle.isCoveringMap_exp.monodromy γ e : ℝ) = e + n * (2 * π) := by
  have h1 := (Circle.isCoveringMap_exp.monodromy γ e).2
  have h2 := e.2
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (h1.trans h2.symm)
  exact ⟨n, hn⟩

/-- The displacement of the lifted end point is the deck translation that Mathlib attaches to the
loop class. -/
theorem monodromy_exp_eq_unop {z : Circle} (γ : FundamentalGroup Circle z)
    (e : Circle.exp ⁻¹' {z}) :
    (Circle.isCoveringMap_exp.monodromy γ e : ℝ) =
      ((Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e γ).unop.toAdd : ℝ)
        + e := by
  rw [← Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
    (e := e) (γ := γ)]
  rfl

/-- Lifting a product of two loop classes displaces the starting point by the sum of the two
displacements. -/
theorem monodromy_exp_mul {z : Circle} (γ γ' : FundamentalGroup Circle z)
    (e : Circle.exp ⁻¹' {z}) :
    (Circle.isCoveringMap_exp.monodromy (γ * γ') e : ℝ) - e =
      ((Circle.isCoveringMap_exp.monodromy γ e : ℝ) - e) +
        ((Circle.isCoveringMap_exp.monodromy γ' e : ℝ) - e) := by
  simp only [monodromy_exp_eq_unop, map_mul, MulOpposite.unop_mul, toAdd_mul,
    AddSubgroup.coe_add]
  ring

/-- Lifting the constant loop class does not move the starting point. -/
theorem monodromy_exp_one {z : Circle} (e : Circle.exp ⁻¹' {z}) :
    (Circle.isCoveringMap_exp.monodromy (1 : FundamentalGroup Circle z) e : ℝ) = e := by
  rw [monodromy_exp_eq_unop, map_one]
  simp

/-- The end point of the lift started at `arg z` of the class of a loop `γ` at `z`, in terms of
an arbitrary lift `Γ` of `γ` through `Circle.exp`: it is `Γ 1`, shifted by the same amount that
moves `Γ 0` to `arg z`. -/
theorem monodromy_exp_mk_eq {z : Circle} (γ : Path z z) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) :
    (Circle.isCoveringMap_exp.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (⟨Complex.arg z, Circle.exp_arg z⟩ : Circle.exp ⁻¹' {z}) : ℝ) =
      Γ 1 + (Complex.arg z - Γ 0) := by
  have h0 : Circle.exp (Γ 0) = Circle.exp (Complex.arg z) := by
    rw [hΓ 0, γ.source, Circle.exp_arg]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h0
  let Γ' : C(unitInterval, ℝ) := ⟨fun t => Γ t + (Complex.arg z - Γ 0), by fun_prop⟩
  have hΓ' : Γ' = Circle.isCoveringMap_exp.liftPath (γ : C(unitInterval, Circle))
      (Complex.arg z) (γ.source.trans (Circle.exp_arg z).symm) := by
    rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
    refine ⟨funext fun t => ?_, ?_⟩
    · show Circle.exp (Γ t + (Complex.arg z - Γ 0)) = γ t
      rw [Circle.exp_add, hΓ t, hm]
      have h2 : Complex.arg (z : ℂ) - (Complex.arg (z : ℂ) + ↑m * (2 * π)) =
          ((-m : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [h2, Circle.exp_int_mul_two_pi, mul_one]
    · show Γ 0 + (Complex.arg z - Γ 0) = _
      ring
  show (Circle.isCoveringMap_exp.liftPath (γ : C(unitInterval, Circle)) (Complex.arg z) _) 1 = _
  rw [← hΓ']
  rfl

/-- Every path in the circle lifts through `Circle.exp` to a continuous path in the real
line. -/
theorem exists_lift_exp {z w : Circle} (γ : Path z w) :
    ∃ Γ : C(unitInterval, ℝ), ∀ t, Circle.exp (Γ t) = γ t := by
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts (γ : C(unitInterval, Circle))
    (Complex.arg (γ 0)) (Circle.exp_arg _).symm
  exact ⟨Γ, fun t => congrFun hΓ t⟩

/-- Dividing an integer multiple of `2π` by `2π` and rounding gives the integer back. -/
theorem round_int_mul_two_pi_div (n : ℤ) : round ((n : ℝ) * (2 * π) / (2 * π)) = n := by
  rw [mul_div_assoc, div_self (by positivity), mul_one, round_intCast]

end Circle
