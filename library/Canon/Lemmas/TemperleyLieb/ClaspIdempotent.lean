/-
Internal clasps as idempotents of the Temperley–Lieb algebra.
-/
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# Internal clasps are idempotents

An internal clasp is introduced by its coefficient `1` at the identity diagram.  Over a field these
elements are the nonzero idempotents that annihilate the other basis diagrams.

## Main results

* `TemperleyLiebB.isInternalClasp_iff_isIdempotentElem`
-/

namespace TemperleyLiebB

variable {k : Type*} [Field k] {δ : k} {n : ℕ}

/-- **Internal clasps are idempotents.**  Over a field an element of the Temperley–Lieb algebra is
an internal clasp exactly when it is a nonzero idempotent whose product with every basis diagram
other than the identity is zero. -/
theorem isInternalClasp_iff_isIdempotentElem {P : TL k δ n} :
    IsInternalClasp P ↔ P ≠ 0 ∧ IsIdempotentElem P ∧
      ∀ D : Diagram n n, TL.basis k δ n D ≠ 1 → P * TL.basis k δ n D = 0 := by
  refine ⟨fun h => ⟨fun h0 => ?_, ?_, h.2⟩, fun ⟨h0, h1, h2⟩ => ⟨?_, h2⟩⟩
  · exact zero_ne_one ((map_zero _).symm.trans ((congrArg _ h0.symm).trans h.1))
  · exact TL.clasp_idempotent h.1 fun _ hD => TL.mul_basis_eq_zero_of_ne_one h.2 hD
  · have h3 := TL.clasp_mul (fun _ hD => TL.mul_basis_eq_zero_of_ne_one h2 hD) P
    exact smul_left_injective k h0 (h3.symm.trans (h1.trans (one_smul k P).symm))

end TemperleyLiebB
