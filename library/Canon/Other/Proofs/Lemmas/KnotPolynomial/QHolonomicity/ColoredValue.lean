import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleBraiding

/-!
# The coloured value as a function of small q-growth

The coloured value of a diagram at all integral dimensions: the signs of the components, the state
sum on irreducible modules and a quantum integer in `-A²` for each free circle, which is the trace
of a circle on an irreducible module.
-/

noncomputable section

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] (A : Kˣ)

/-- A closed strand on the `n`-dimensional module is the quantum integer `[n]` in `-A²`. -/
theorem circleTrace_irreducible (n : ℕ) :
    WeightModule.circleTrace A (WeightModule.irreducible A n) = qInt (-A ^ 2) n := by
  rw [qInt_natCast, qNat, WeightModule.circleTrace]
  exact Fin.sum_univ_eq_sum_range
    (fun j => (((-A ^ 2) ^ ((n : ℤ) - 1 - 2 * j) : Kˣ) : K)) n

/-- The coloured value at integral dimensions. -/
def coloredValue (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (n : D.Component → ℤ) : K :=
  (∏ i, ((((-1 : Kˣ) ^ (D.selfWrithe i + 1)) ^ (n i - 1) : Kˣ) : K)) *
    irreducibleStateSum A D s n * ∏ k, qInt (-A ^ 2) (n (Sum.inr k))

variable {A} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)
include hA

theorem neg_sq_sub_inv_ne_zero :
    ((-A ^ 2 : Kˣ) : K) - ((-A ^ 2 : Kˣ)⁻¹ : Kˣ) ≠ 0 := by
  rw [inv_neg, Units.val_neg, Units.val_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact neg_sub (quantumUnit A : K) _ ▸ neg_ne_zero.2 (quantumUnit_sub_inv_ne_zero hA)

/-- The quantum integers in `-A²` have small growth. -/
theorem isQBounded_qInt : IsQBounded A fun x : Fin 1 → ℤ => qInt (-A ^ 2) (x 0) := by
  set q : Kˣ := -A ^ 2
  have h := ((isQBounded_zpow (t := A) q).add ((isQBounded_zpow q⁻¹).smul (-1))).smul
    ((q : K) - (q⁻¹ : Kˣ))⁻¹
  refine (congrArg (IsQBounded A) (funext fun x => ?_)).mp h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, inv_zpow, ← zpow_neg,
    ← sub_eq_add_neg]
  refine mul_left_cancel₀ (neg_sq_sub_inv_ne_zero hA) ?_
  rw [← mul_assoc, mul_inv_cancel₀ (neg_sq_sub_inv_ne_zero hA), one_mul]
  rcases Int.eq_nat_or_neg (x 0) with ⟨m, hm | hm⟩
  · rw [hm, qInt_natCast, sub_inv_mul_qNat]
  · rw [hm, neg_neg, qInt]
    split_ifs with h'
    · obtain rfl : m = 0 := by omega
      simp [qNat]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, mul_neg, sub_inv_mul_qNat, neg_sub]

/-- The coloured value has small growth. -/
theorem isQBounded_coloredValue (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) :
    IsQBounded A (coloredValue A D s) := by
  let ev : D.Component → (D.Component → ℤ) →+ ℤ := Pi.evalAddMonoidHom fun _ => ℤ
  have h₁ := IsQBounded.prod hA Finset.univ (f := fun i (n : D.Component → ℤ) =>
    ((((-1 : Kˣ) ^ (D.selfWrithe i + 1)) ^ (n i - 1) : Kˣ) : K)) fun i _ => by
      simpa [ev, sub_eq_add_neg] using
        isQBounded_zpow_affine hA ((-1 : Kˣ) ^ (D.selfWrithe i + 1)) (ev i) (-1)
  have h₂ := IsQBounded.prod hA Finset.univ (f := fun k (n : D.Component → ℤ) =>
    qInt (-A ^ 2) (n (Sum.inr k))) fun k _ => by
      simpa [ev] using IsQBounded.comp_linearForm hA (isQBounded_qInt hA) (ev (Sum.inr k)) 0
  convert (h₁.mul hA (isQBounded_irreducibleStateSum hA D s)).mul hA h₂ using 1
  funext n
  simp only [Pi.mul_apply, Finset.prod_apply]
  rfl

end Canon.QHolonomicity

end
