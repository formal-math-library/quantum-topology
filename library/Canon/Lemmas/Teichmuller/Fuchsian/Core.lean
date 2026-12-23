/-
Discrete groups of Möbius transformations of the upper half-plane: free actions, elements with
a fixed point, and the congruence group of level two.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Elements of discrete groups which fix a point

* `Teichmuller.exists_pow_eq_one_of_fix`: in a discrete group of Möbius transformations an element
  that fixes a point of the hyperbolic plane has finite order.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

/-- In a discrete group of Möbius transformations an element that fixes a point of the
hyperbolic plane has finite order. -/
theorem exists_pow_eq_one_of_fix (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (g : SL(2, ℝ))
    (hg : g ∈ Γ) (z : ℍ) (hz : g • z = z) : ∃ n : ℕ, n ≠ 0 ∧ g ^ n = 1 := by
  have hfin : Set.Finite {γ : Γ | ((γ • ·) '' {z} ∩ {z}).Nonempty} :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton isCompact_singleton
  have hpow : ∀ n : ℕ, (g ^ n) • z = z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hz, ih]
  have hmem : ∀ n : ℕ, (⟨g, hg⟩ : Γ) ^ n ∈ {γ : Γ | ((γ • ·) '' {z} ∩ {z}).Nonempty} := by
    intro n
    refine ⟨z, ⟨z, rfl, ?_⟩, rfl⟩
    change ((⟨g, hg⟩ : Γ) ^ n) • z = z
    rw [Subgroup.smul_def]
    exact hpow n
  obtain ⟨a, b, hab, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨b - a, (Nat.sub_pos_of_lt hab).ne', ?_⟩
  have h1 : g ^ a = g ^ b := by
    have := congrArg (fun γ : Γ => (γ : SL(2, ℝ))) heq
    simpa using this
  have h2 : g ^ b = g ^ a * g ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2] at h1
  exact left_eq_mul.mp h1

end Teichmuller
