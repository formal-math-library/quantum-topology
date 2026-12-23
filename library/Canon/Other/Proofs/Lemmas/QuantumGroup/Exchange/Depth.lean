import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Path

/-!
# Weights deep enough for path coordinates

Every weight above some bound is deep enough to fuse a given number of factors.

## Main results

* `Canon.WeightRepresentation.exists_isDeep`, `exists_isDeep_shift`
-/

noncomputable section

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

/-- The coordinates of the weights of a weight representation are bounded below. -/
theorem exists_weight_bound [Fintype I] (U : WeightRepresentation D.weightLattice q) :
    ∃ b : ℕ, ∀ μ, U.weightSpace μ ≠ ⊥ → ∀ i, -(b : ℤ) ≤ μ i := by
  classical
  obtain ⟨s, hs⟩ := U.exists_weights
  refine ⟨s.sup fun μ => ∑ i, (μ i).natAbs, fun μ hμ i => ?_⟩
  have h₁ : (μ i).natAbs ≤ ∑ j, (μ j).natAbs :=
    Finset.single_le_sum (f := fun j => (μ j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h₂ := Finset.le_sup (f := fun μ : I → ℤ => ∑ j, (μ j).natAbs)
    (by_contra fun h => hμ (hs μ h) : μ ∈ s)
  omega

/-- Every weight above some bound is deep enough for `n` factors. -/
theorem exists_isDeep (hD : D.IsFiniteType) (Z : WeightRepresentation D.weightLattice q) (n : ℕ) :
    ∃ N : ℤ, ∀ l : I → ℤ, (∀ i, N ≤ l i) → Z.IsDeep n l := by
  classical
  have := hD.1
  cases nonempty_fintype I
  choose N₁ _ h₁ using fun m => exists_isFusible hD (Z.tensorPower m) Z
  choose N₂ _ h₂ using fun m => exists_isFusible hD (Z.tensorPower m) (Z.tensor Z)
  obtain ⟨N₃, hN₃, h₃⟩ := exists_isFusible hD Z Z
  choose b hb using fun m => exists_weight_bound (Z.tensorPower m)
  let M : ℕ → ℕ := fun m => (N₁ m).natAbs + (N₂ m).natAbs + N₃.natAbs + b m + 1
  let T : ℕ := (Finset.range (n + 1)).sup M
  refine ⟨(T : ℤ), fun l hl => ?_⟩
  have hle : ∀ m, m ≤ n → ∀ i, (M m : ℤ) ≤ l i := fun m hm i =>
    le_trans (Int.ofNat_le.2 (Finset.le_sup (f := M) (Finset.mem_range.2 (by omega)))) (hl i)
  refine ⟨fun m hm => h₁ m l fun i => ?_, fun m hm => h₂ m l fun i => ?_,
    fun m hm μ hμ => h₃ _ fun i => ?_, fun m hm μ hμ i => ?_⟩ <;>
  · have h := hle m (by omega) i
    simp only [M, Nat.cast_add, Nat.cast_one] at h
    first | omega | (have := hb m μ hμ i; simp only [Pi.add_apply]; omega)

/-- Above some bound a weight stays deep enough after adding a weight of at most `n` factors. -/
theorem exists_isDeep_shift (hD : D.IsFiniteType) (Z : WeightRepresentation D.weightLattice q)
    (n : ℕ) : ∃ N : ℤ, ∀ l : I → ℤ, (∀ i, N ≤ l i) → Z.IsDeep n l ∧
      ∀ m ≤ n, ∀ ν, (Z.tensorPower m).weightSpace ν ≠ ⊥ → Z.IsDeep n (l + ν) := by
  classical
  have := hD.1
  cases nonempty_fintype I
  obtain ⟨N, hN⟩ := exists_isDeep hD Z n
  choose b hb using fun m => exists_weight_bound (Z.tensorPower m)
  refine ⟨N + (((Finset.range (n + 1)).sup b : ℕ) : ℤ),
    fun l hl => ⟨hN l fun i => by have := hl i; omega, fun m hm ν hν => hN _ fun i => ?_⟩⟩
  have h₁ := hl i
  have h₂ := hb m ν hν i
  have h₃ : b m ≤ (Finset.range (n + 1)).sup b := Finset.le_sup (Finset.mem_range.2 (by omega))
  simp only [Pi.add_apply]
  omega

end WeightRepresentation

end Canon
