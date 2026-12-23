import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Completion
import Canon.Published3.Hadic.PochhammerCompletion

/-!
# Completions of lattices along the products `(q; q)_n`

The proofs complete a lattice in a completed tensor power of the formal quantum group over series in
`t`, a square root of `ℏ`, along the products `(q; q)_n` for `q = exp (t²)`.  This is the official
completion for this series `q`.

## Main results

* `Published3.Links.PochhammerCompletion.integralCompletion_eq`: the two completions agree.
-/

open PowerSeries

namespace Published3.Links.PochhammerCompletion

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The products `(q; q)_n` of the proofs are the official ones for `q = exp (t²)`. -/
theorem rootPochhammer_eq (n : ℕ) : Canon.FormalQuantumGroup.rootPochhammer k n =
    qPochhammerSelf (Canon.HAdic.squareParameter (k := k) (PowerSeries.exp k)) n := by
  have h : (Canon.QuantumGroup.formalExp (1 : k) : k⟦X⟧) = PowerSeries.exp k :=
    congrFun (congrArg DFunLike.coe rescale_one) _
  rw [Canon.FormalQuantumGroup.rootPochhammer, h, Canon.map_qPochhammer, Canon.qPochhammer,
    qPochhammerSelf, Finset.range_eq_Ico, Finset.prod_Ico_add' (fun i => 1 - _ ^ i) 0 n 1]
  rfl

/-- **The completion of a lattice** in the proofs is the official one for `q = exp (t²)`. -/
theorem integralCompletion_eq {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}
    (L : AddSubgroup (Canon.FormalQuantumGroup.RootPower a d n)) :
    Canon.FormalQuantumGroup.integralCompletion L =
      pochhammerCompletion k (Canon.HAdic.squareParameter (k := k) (PowerSeries.exp k)) L := by
  ext x
  change (∃ u : ℕ → _, (∀ i, u i ∈ L) ∧ Canon.HasAdicSum (X : k⟦X⟧) _ x) ↔
    ∃ u : ℕ → _, (∀ i, u i ∈ L) ∧ Canon.HasAdicSum (X : k⟦X⟧) _ x
  simp only [rootPochhammer_eq]

end Published3.Links.PochhammerCompletion
