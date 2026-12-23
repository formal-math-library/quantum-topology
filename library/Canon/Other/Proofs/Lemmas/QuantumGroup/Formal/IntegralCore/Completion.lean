import Canon.Other.Proofs.Lemmas.Algebra.Adic.FilteredCompletion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.QuantumGroup.FormalParameter
import Canon.Other.Proofs.QuantumInvariant.HabiroRing

/-!
# Completions along the q-Pochhammer symbols

In series in `t = √ℏ` the symbols `(q; q)ₙ` for `q = exp (t ^ 2)` are divisible by `t ^ (2 n)`, so
they tend to zero. A lattice of a completed tensor power of `U_√ℏ` stable under them, such as a
power of the integral core, is completed along them.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.1.

## Main definitions

* `Canon.FormalQuantumGroup.rootPochhammer`: the symbols `(q; q)ₙ` as series in `t`.
* `Canon.FormalQuantumGroup.integralCompletion`: the completion of a lattice along them.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The symbol `(q; q)ₙ` for `q = exp (t ^ 2)`, as a series in `t`. -/
def rootPochhammer (n : ℕ) : PowerSeries k :=
  HAdic.squareParameter (k := k)
    (qPochhammer (QuantumGroup.formalExp (1 : k) : PowerSeries k) n)

theorem rootPochhammer_zero : rootPochhammer k 0 = 1 := by
  simp [rootPochhammer, qPochhammer]

/-- `(q; q)ₙ` is divisible by `t ^ (2 n)`. -/
theorem X_pow_dvd_rootPochhammer (n : ℕ) : (X : PowerSeries k) ^ (2 * n) ∣ rootPochhammer k n := by
  rw [rootPochhammer, ← HAdic.squareParameter_X_pow (k := k) (A := k)]
  refine map_dvd _ ?_
  rw [qPochhammer, ← Finset.card_range n, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ X_dvd_iff.2 ?_
  have h : constantCoeff (QuantumGroup.formalExp (1 : k) : PowerSeries k) = 1 := by
    simp [QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply]
  simp [h]

theorem isAdicNull_rootPochhammer :
    IsAdicNull (X : PowerSeries k) (rootPochhammer k) := fun N ↦
  (Set.finite_Iio N).subset fun n hn ↦ lt_of_not_ge fun (h : N ≤ n) ↦ hn <| by
    obtain ⟨y, hy⟩ := (pow_dvd_pow X (show N ≤ 2 * n by omega)).trans
      (X_pow_dvd_rootPochhammer k n)
    exact ⟨y, hy⟩

variable {k} {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

/-- The completion along `(q; q)ₖ` of a lattice of a completed tensor power of `U_√ℏ`. -/
def integralCompletion (L : AddSubgroup (RootPower a d n)) : AddSubgroup (RootPower a d n) :=
  filteredCompletion (X : PowerSeries k) (rootPochhammer k) L

end Canon.FormalQuantumGroup

end
