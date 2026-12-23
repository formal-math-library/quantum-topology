/-
The surgery formula of quantum `sl₂` at level `1` on the unknots with framings `4` and `-4`.
-/
import Canon.Lemmas.Braid.ClosureStaircase
import Canon.Lemmas.QuantumInvariant.LevelRankOne
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The unknots with framings `4` and `-4` at level `1` of `sl₂`

At level `1` the unknots with framings `4` and `-4` have the value `2`, and the unknots with
framings `1` and `-1`, which give the denominator of the surgery formula, have `1 + i` and
`1 - i`.  So the surgery formula gives `1 - i` and `1 + i`.
-/

namespace WRT.Lie

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum

/-- At level `1` of `sl₂` the surgery formula gives `1 - i` on the word `σ₀ σ₁ σ₂ σ₃`, whose
closure is the unknot with framing `4`, and `1 + i` on the word of the inverses of its letters,
whose closure is the unknot with framing `-4`. -/
theorem formula_staircase_typeA_one_level_one {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}
    (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀) (b : Bool) :
    IsLevelValue.formula (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool)) =
      if b then 1 - Complex.I else 1 + Complex.I := by
  have hs : IsLevelValue.param (typeA 1) 1 = Complex.exp (2 * Real.pi * Complex.I / 12) := by
    rw [IsLevelValue.param, show (typeA 1).rootLengthRatio = 1 from typeA1_rootLengthRatio,
      show (typeA 1).dualCoxeterNumber = 2 from typeA1_dualCoxeterNumber, index_typeA_one]
    norm_num
  have h12 : IsLevelValue.param (typeA 1) 1 ^ 12 = 1 := by
    rw [hs, ← Complex.exp_nat_mul, show ((12 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 12) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have h2 : IsLevelValue.param (typeA 1) 1 ^ (-2 : ℤ) + IsLevelValue.param (typeA 1) 1 ^ (2 : ℤ)
      = 1 := by
    rw [hs, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      show ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = -((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      add_comm, ← Complex.two_cos, ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  have : Subsingleton (ReshetikhinTuraev.Component
      ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool))) :=
    ⟨fun c d => by
      obtain ⟨a, rfl⟩ := Quot.exists_rep c
      obtain ⟨a', rfl⟩ := Quot.exists_rep d
      exact Braid.component_staircase_eq b a a'⟩
  have hlink : IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
      ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool)) = 2 := by
    rw [linkValue_unknot_typeA_one h (Braid.isFramedClosure_staircase b)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [zpow_neg, zpow_ofNat] at h2
    rw [h2, h12]
    norm_num
  obtain ⟨hp, hm⟩ := linkValue_kink_typeA_one_level_one h
  rw [IsLevelValue.formula,
    Matrix.posInertia_of_subsingleton _ (ReshetikhinTuraev.Component.mk _ 0),
    Matrix.negInertia_of_subsingleton _ (ReshetikhinTuraev.Component.mk _ 0), Matrix.map_apply,
    Braid.linkingMatrix_staircase, hlink, hp, hm]
  cases b
  · norm_num
    rw [div_eq_iff (fun h0 => by simpa using congrArg Complex.re h0)]
    linear_combination Complex.I_sq
  · norm_num
    rw [div_eq_iff (fun h0 => by simpa using congrArg Complex.re h0)]
    linear_combination Complex.I_sq

end WRT.Lie
