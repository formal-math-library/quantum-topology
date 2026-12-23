/-
The stabilizer of the auxiliary direction is the group one dimension below.
-/
import Canon.Lemmas.SymmetryType.LowerConjugation
import Canon.Lemmas.SymmetryType.ReflectionLiftExistence

/-!
# The stabilizer of the auxiliary direction is the group one dimension below

For a stabilization `H_n → H_{n+1} → ⋯` of a symmetry type, the preimage of `O(n + j)` in
`H_{n+j+1}` is the group `H_{n+j}` of the stabilization, over `O(n + j)`.

## Main result

* `SymmetryType.Stabilization.exists_continuousMulEquiv_lowerGroup`: the isomorphism.
-/

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}

/-- **The stabilizer of the auxiliary direction is the group one dimension below**: for
`n = m + 1` the group `lowerGroup (j + 1)`, the preimage of `O(n + j)`, is isomorphic as a
topological group to the group `H_{n+j}` of the stabilization, and `lowerRep` is its homomorphism to
`O(n + j)`. -/
theorem exists_continuousMulEquiv_lowerGroup (T : S.Stabilization) (j : ℕ) :
    ∃ e : T.group j ≃ₜ* T.lowerGroup (j + 1), ∀ g, (T.lowerRep (j + 1) (e g)).1 =
      (T.ρ j g).1.submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) := by
  obtain ⟨h, hh, -⟩ := T.reflectionLift.exists_movesToFront j
  obtain ⟨ψ, hψ, hψ'⟩ := hh.exists_inverse
  exact ⟨{ toFun := hh.lowerConjugate
           invFun := ψ
           left_inv := hψ
           right_inv := hψ'
           map_mul' := map_mul _
           continuous_toFun := hh.lowerConjugate.continuous_toFun
           continuous_invFun := ψ.continuous_toFun }, hh.lowerRep_lowerConjugate⟩

end SymmetryType.Stabilization
