import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DescSymbol
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum

/-!
# The weights of the crossings at a root of unity

The proofs on the Kashaev invariants of small knots write the `q`-Pochhammer symbols at the root
`q = exp (2π i / N)` with integer indices, the falling products `(1 - qˢ)(1 - qˢ⁻¹) ⋯` as
`descSymbol`, and the entries of Kashaev's R-matrix and of its inverse as `kashaevWeight`, in terms
of the jumps of the labels at the crossing.

## Main results

* `Published3.Links.rootPoch_eq_qPochhammerSelf`, `Published3.Links.rootPochBar_eq_qPochhammerSelf`:
  the symbols at the root and at its inverse.
* `Published3.Links.descSymbol_eq_qPochhammer`, `Published3.Links.descSymbol_eq_qPochhammer_of_le`:
  the falling products.
* `Published3.Links.rMatrix_apply_eq_kashaevWeight`,
  `Published3.Links.kashaevWeight_eq_rMatrix_apply`: the R-matrix.
-/

open VolumeConjecture.Expansion

namespace Published3.Links

/-- The symbol at the root `q = exp (2π i / N)` is the official `(q; q)_n`, an index below zero
counting as zero. -/
theorem rootPoch_eq_qPochhammerSelf (N : ℕ) (n : ℤ) :
    rootPoch N n = qPochhammerSelf (Complex.exp (2 * Real.pi * Complex.I / N)) n.toNat :=
  qPochhammer_eq_qPochhammerSelf _ _

/-- The symbol at the inverse of the root `q = exp (2π i / N)` is the official `(q⁻¹; q⁻¹)_n`, an
index below zero counting as zero. -/
theorem rootPochBar_eq_qPochhammerSelf (N : ℕ) (n : ℤ) :
    rootPochBar N n = qPochhammerSelf (Complex.exp (2 * Real.pi * Complex.I / N))⁻¹ n.toNat :=
  qPochhammer_eq_qPochhammerSelf _ _

variable {K : Type*} [Field K] {q : K} {s k : ℕ}

/-- For `q ≠ 0` the falling product is the symbol `(qˢ; q⁻¹)_k`. -/
theorem descSymbol_eq_qPochhammer (hq : q ≠ 0) :
    descSymbol q s k = Ring.qPochhammer (q ^ s) q⁻¹ k :=
  descSymbol_eq_prod hq s k

/-- For `k ≤ s` the falling product is the symbol with the base `q` that begins at its last factor,
also for `q = 0`. -/
theorem descSymbol_eq_qPochhammer_of_le (h : k ≤ s) :
    descSymbol q s k = Ring.qPochhammer (q ^ (s - k + 1)) q k := by
  rw [descSymbol, Ring.qPochhammer, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← pow_add, ← zpow_natCast]
  congr 2
  omega

variable {N : ℕ} [NeZero N] (pos : Bool)

/-- **The entries of Kashaev's R-matrix and of its inverse** are the weights at the jumps of the
labels. -/
theorem rMatrix_apply_eq_kashaevWeight (a b c d : Fin N) :
    (bif pos then Kashaev.rMatrix N else (Kashaev.rMatrix N)⁻¹) (c, d) (a, b) =
      kashaevWeight N pos (c - d : Fin N) (a - c : Fin N) (d - b : Fin N) := by
  rw [← cond_rMatrix_apply_eq_weight, add_sub_cancel, sub_sub_cancel]

/-- **The weights of the crossings** are entries of Kashaev's R-matrix and of its inverse. -/
theorem kashaevWeight_eq_rMatrix_apply (C B D : Fin N) : kashaevWeight N pos C B D =
    (bif pos then Kashaev.rMatrix N else (Kashaev.rMatrix N)⁻¹) (C, 0) (C + B, -D) := by
  simp [rMatrix_apply_eq_kashaevWeight]

end Published3.Links
