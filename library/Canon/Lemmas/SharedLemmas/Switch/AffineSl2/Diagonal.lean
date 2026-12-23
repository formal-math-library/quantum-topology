import Canon.AffineSl2.ModularInvariant

/-!
# The diagonal modular invariant, without candidates on shifted labels

The identity matrix is a modular invariant at every positive level. The first proof in the library
reads the identity as a function on shifted labels, in a file that also holds a second copy of the
matrices of types `D` and `E`. Here the conditions are checked on the matrix itself, so that only
the official definitions of modular invariants are used.
-/

namespace AffineSl2

/-- **Type A.** The identity matrix is a modular invariant at every positive level: its entries are
`0` and `1`, and it commutes with every matrix. -/
theorem isModularInvariant_one_switched (k : ℕ) (_hk : 1 ≤ k) :
    IsModularInvariant k (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) where
  exists_natCast a b := ⟨if a = b then 1 else 0, by simp [Matrix.one_apply]⟩
  vacuum := Matrix.one_apply_eq 0
  mul_sMatrix := by rw [one_mul, mul_one]
  mul_tMatrix := by rw [one_mul, mul_one]

end AffineSl2
