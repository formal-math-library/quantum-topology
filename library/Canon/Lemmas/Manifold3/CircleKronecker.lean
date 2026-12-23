/-
The Kronecker pairing of integral classes, and its value on the circle.
-/
import Canon.Lemmas.Topology.CircleClass
import Canon.Manifold3.RealClass
import Canon.Topology.FibersOverCircle

/-!
# The pairing of integral classes

* `Manifold3.exists_int_kroneckerPairing`: an integral cohomology class pairs to an integer with
  a class of the integral lattice.
* `Manifold3.exists_loop_kroneckerPairing_eq_one`: on the circle the class of the identity pairs
  to one with the class of some loop.
-/

open scoped TensorProduct

namespace Manifold3

/-- An integral cohomology class pairs to an integer with a class of the integral lattice. -/
theorem exists_int_kroneckerPairing {X : Type*} [TopologicalSpace X] {x₀ : X}
    (φ : FundamentalGroup X x₀ →* Multiplicative ℤ) {β : RealFirstHomology X x₀}
    (hβ : β ∈ integralLattice X x₀) : ∃ c : ℤ, kroneckerPairing (realClass φ) β = c := by
  obtain ⟨c, rfl⟩ := hβ
  obtain ⟨γ, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
    QuotientGroup.mk_surjective c.toMul
  exact ⟨(φ γ).toAdd, by simp [kroneckerPairing, abelianEval, realClass]⟩

/-- On the circle the class of the identity pairs to one with the class of some loop. -/
theorem exists_loop_kroneckerPairing_eq_one :
    ∃ β ∈ integralLattice Circle 1,
      kroneckerPairing (realClass (Circle.windingNumber 1)) β = 1 := by
  obtain ⟨γ, hγ⟩ : ∃ γ : FundamentalGroup Circle 1,
      Circle.windingNumber 1 γ = Multiplicative.ofAdd 1 := by
    rw [show ⇑(Circle.windingNumber 1) = ⇑(Circle.fundamentalGroupEquiv 1) from
      funext (Circle.ofAdd_round_monodromy_exp 1)]
    exact (Circle.fundamentalGroupEquiv 1).surjective _
  exact ⟨_, ⟨Additive.ofMul (Abelianization.of γ), rfl⟩,
    by simp [kroneckerPairing, abelianEval, realClass, hγ]⟩

end Manifold3
