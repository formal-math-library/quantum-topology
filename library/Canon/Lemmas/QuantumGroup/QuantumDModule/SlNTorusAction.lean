/-
The action of the braid group of the torus for `U_t(sl_N)` and any standard ribbon structure.
-/
import Canon.FurtherTheory.QuantumDModule.JordanAction
import Canon.Lemmas.QuantumGroup.QuantumDModule.RestrictedOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNHecke
import Canon.Lemmas.QuantumGroup.QuantumDModule.TorusAction

/-!
# The DAHA on invariants of quantum D-modules of `U_t(sl_N)`

For a standard ribbon structure the braiding of the defining representation satisfies the Hecke
relation, so Jordan's action of the elliptic braid group on invariants factors through the double
affine Hecke algebra (`QuantumGroup.SlN.exists_daha_lift`).
-/

universe u w

open TensorProduct Hopf Hopf.RibbonCompletion FurtherTheory

namespace QuantumGroup.SlN

/-- For a standard ribbon structure Jordan's action of the elliptic braid group on the invariants
for the defining representation satisfies the Hecke relation and factors through the DAHA. -/
theorem exists_daha_lift {k : Type u} [Field k] {q : kˣ} {m : ℕ}
    {𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))} [𝓡.LOperators] (h : IsStandard m q 𝓡)
    (hq : (q ^ (m + 1)) ^ 2 ≠ 1) {n : ℕ} {M : Type w} [AddCommGroup M] [Module k M]
    {α : 𝓡.DiffOp →ₐ[k] Module.End k M} {ρ}
    (hρ : IsJordanAction 𝓡 (category_definingRep h hq) α (n := n) ρ) :
    (∀ i : Fin (n + 1 - 1),
      ((ρ (EllipticBraid.TorusBraidGroup.T i)).toLinearMap - ((q ^ m : kˣ) : k) • 1) *
        ((ρ (EllipticBraid.TorusBraidGroup.T i)).toLinearMap +
          (((q ^ (m + 2))⁻¹ : kˣ) : k) • 1) = 0) ∧
      ∃ φ : EllipticBraid.DAHA k (n + 1) q (q ^ (m + 1)) →ₐ[k] Module.End k _,
        ∀ g, φ (EllipticBraid.DAHA.ofGroup k (n + 1) q (q ^ (m + 1)) g) = (ρ g).toLinearMap := by
  have hquad := fun i : Fin (n + 1 - 1) =>
    quadratic_of_braidOperator (T := (ρ (EllipticBraid.TorusBraidGroup.T i)).toLinearMap)
      (definingRep m q hq) (category_definingRep h hq) (braiding_hecke h hq)
      (n := n + 1) (i := n - 1 - i) (by omega) (hρ.T_apply i)
  refine ⟨hquad, EllipticBraid.DAHA.exists_lift q (q ^ (m + 1)) ρ fun i => ?_⟩
  have e1 : (q⁻¹ * q ^ (m + 1) : kˣ) = q ^ m := by rw [pow_succ', inv_mul_cancel_left]
  have e2 : (q⁻¹ * (q ^ (m + 1))⁻¹ : kˣ) = (q ^ (m + 2))⁻¹ := by
    rw [pow_succ q (m + 1), mul_inv_rev]
  exact (congrArg₂ (fun a b : kˣ =>
    ((ρ (EllipticBraid.TorusBraidGroup.T i)).toLinearMap - (a : k) • 1) *
      ((ρ (EllipticBraid.TorusBraidGroup.T i)).toLinearMap + (b : k) • 1)) e1 e2).trans (hquad i)

end QuantumGroup.SlN
