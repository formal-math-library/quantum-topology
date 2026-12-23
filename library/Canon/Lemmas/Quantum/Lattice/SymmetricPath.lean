/-
Properties of symmetric paths of interactions on the chain and of their time-one flows.
-/
import Canon.Lemmas.Quantum.Lattice.ChainFlow

/-!
# Symmetric paths of interactions on the chain

The flow of a symmetric path commutes with the symmetry, so symmetric equivalence keeps invariant
states invariant; the solutions in the finite intervals are unitary; and a continuous path of
symmetric self-adjoint terms of finite range and bounded norms is a symmetric path.

* `Quantum.Lattice.IsQuasiLocalAlgebra.IsTimeOneFlow.map_symmetry`: commutation.
* `Quantum.Lattice.IsQuasiLocalAlgebra.solution_mem_unitary`: unitarity of the solutions.
* `Quantum.Lattice.IsQuasiLocalAlgebra.AreSymmetricallyEquivalent.map_invariant`: invariance.
* `Quantum.Lattice.isSymmetricChainPath_of_finiteRange`: paths of finite range.
-/

open Set Filter Finset LatticeDynamics
open scoped Topology CStarAlgebra

namespace Quantum.Lattice

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {G : Type*} {β : G → A ≃⋆ₐ[ℂ] A} {Φ : ℝ → ∀ X : Finset ℤ, VolumeOp (fun _ => n) X}

namespace IsQuasiLocalAlgebra

variable {hι : IsQuasiLocalAlgebra (fun _ => n) ι}

/-- **The time-one flow of a symmetric path commutes with the symmetry.** -/
theorem IsTimeOneFlow.map_symmetry {α : A ≃⋆ₐ[ℂ] A} (hα : hι.IsTimeOneFlow Φ α)
    (hΦ : IsSymmetricChainPath hι β Φ) (g : G) (a : A) : α (β g a) = β g (α a) := by
  obtain ⟨b, U, α₀, hΨ, -, hU, hlim, -, huniq⟩ := hι.exists_flow_data hΦ
  obtain rfl := huniq α hα
  exact hΨ.flow_map hU hlim (β g) (hι.map_intervalTerm hΦ g) a

/-- The solutions in the intervals are unitary on `[0, 1]`. -/
theorem solution_mem_unitary (hΦ : IsSymmetricChainPath hι β Φ) (l r : ℤ)
    {V : ℝ → VolumeOp (fun _ => n) (Finset.Icc l r)} (hV0 : V 0 = 1)
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V
      (Complex.I • (volumeHamiltonian (Φ s) _ * V s)) (Set.Icc 0 1) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    V t ∈ unitary (VolumeOp (fun _ => n) (Finset.Icc l r)) := by
  obtain ⟨b, hΨ, -⟩ := exists_isDominatedPath hι hΦ
  obtain ⟨U, hU⟩ := hΨ.exists_isVolumePropagator (Finset.Icc l r)
  have h := hι.eqOn_map_solution hΨ l r hU hV0 hV ht
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 (hU.mem_unitary 0 t)
  simp only at h
  refine Unitary.mem_iff.2 ⟨hι.injective _ ?_, hι.injective _ ?_⟩
  · rw [map_mul, map_star, map_one, h, h1]
  · rw [map_mul, map_star, map_one, h, h2]

/-- Symmetric equivalence takes invariant functionals to invariant functionals. -/
theorem AreSymmetricallyEquivalent.map_invariant {ω₀ ω₁ : A →ₗ[ℂ] ℂ}
    (h : hι.AreSymmetricallyEquivalent β ω₀ ω₁) (g : G) (h₀ : ∀ a, ω₀ (β g a) = ω₀ a) (a : A) :
    ω₁ (β g a) = ω₁ a := by
  obtain ⟨Φ, α, hΦ, hα, he⟩ := h
  rw [he, he, hα.map_symmetry hΦ, h₀]

end IsQuasiLocalAlgebra

/-- **Paths of finite range.** Self-adjoint symmetric terms, continuous in the parameter, with
norms at most `B` and vanishing on sets with two sites further apart than `R`, form a symmetric
chain path. -/
theorem isSymmetricChainPath_of_finiteRange (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hsa : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hcont : ∀ X, ContinuousOn (fun s => Φ s X) (Set.Icc 0 1))
    (hinv : ∀ g : G, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, β g (ι X (Φ s X)) = ι X (Φ s X))
    {R : ℕ} {B : ℝ} (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ B)
    (hR : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, ∀ x ∈ X, ∀ y ∈ X, R < (x - y).natAbs → Φ s X = 0) :
    IsSymmetricChainPath hι β Φ := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Set.left_mem_Icc.2 zero_le_one) ∅)
  refine ⟨hsa, hcont, hinv, 1, one_pos, 1 / 2, by norm_num,
    Real.exp ((R : ℝ) ^ (1 / 2 : ℝ)) * (2 ^ (2 * R + 1) * B), fun s hs x y S hS => ?_⟩
  by_cases hxy : (x - y).natAbs ≤ R
  · have hd : |((x - y : ℤ) : ℝ)| ≤ R := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hxy
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (sum_nonneg fun _ _ => norm_nonneg _)
      (Real.exp_pos _).le
    · rw [one_mul]
      exact Real.rpow_le_rpow (abs_nonneg _) hd (by norm_num)
    set W := Finset.Icc (x - R) (x + R) with hW
    rw [← Finset.sum_filter_of_ne (p := fun X => X ⊆ W) fun X hX hne z hz => ?_]
    · refine (sum_le_card_nsmul _ _ B fun X _ => hB s hs X).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hB0
      have hc : W.powerset.card = 2 ^ (2 * R + 1) := by
        rw [Finset.card_powerset, hW, Int.card_Icc]
        congr 1
        omega
      exact_mod_cast (Finset.card_le_card fun X hX =>
        Finset.mem_powerset.2 (Finset.mem_filter.1 hX).2).trans hc.le
    · by_contra hzW
      refine hne (norm_eq_zero.2 (hR s hs X z hz x (hS X hX).1 ?_))
      simp only [W, Finset.mem_Icc] at hzW
      omega
  · rw [Finset.sum_eq_zero fun X hX => norm_eq_zero.2
      (hR s hs X x (hS X hX).1 y (hS X hX).2 (not_le.1 hxy)), mul_zero]
    positivity

end Quantum.Lattice
