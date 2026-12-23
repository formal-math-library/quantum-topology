import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.Lemmas.SymmetryType.ExtendedKernel

/-!
# The stabilizer of the auxiliary direction

The group `lowerGroup T k` inside the extended symmetry group `Ĥ_{n+k}` is the group
`H_{n+k-1} = ρ⁻¹(O(n + k - 1))` of Freed and Hopkins.

## Main results

* `SymmetryType.Stabilization.exists_lowerGroup_eq_stabilizer`: the comparison.
-/

open Matrix

/-- An orthogonal matrix fixes the last basis vector if and only if its last row and its last column
are those of the identity matrix. -/
theorem Matrix.mulVec_single_eq_single_iff_supportedBelow {N r : ℕ} (hN : N = r + 1)
    (A : orthogonalGroup (Fin N) ℝ) :
    A.1 *ᵥ Pi.single ⟨r, by omega⟩ 1 = Pi.single ⟨r, by omega⟩ 1 ↔ SupportedBelow r A.1 := by
  subst hN
  change A.1 *ᵥ Pi.single (Fin.last r) 1 = Pi.single (Fin.last r) 1 ↔ _
  refine ⟨fun h => ?_, fun h => funext fun i => ?_⟩
  · have h' : A.1ᵀ *ᵥ Pi.single (Fin.last r) 1 = Pi.single (Fin.last r) 1 := by
      conv_lhs => rw [← h]
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ ℝ).1 A.2, one_mulVec]
    rintro i j (hi | hj)
    · obtain rfl := Fin.last_le_iff.1 (hi : Fin.last r ≤ i)
      simpa [Pi.single_apply, eq_comm] using congrFun h' j
    · obtain rfl := Fin.last_le_iff.1 (hj : Fin.last r ≤ j)
      simpa [Pi.single_apply] using congrFun h i
  · simpa [Pi.single_apply] using h i (Fin.last r) (.inr le_rfl)

namespace SymmetryType.Stabilization

universe u

variable {m : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}

/-- **The group `lowerGroup` is the source's `H_{n+k-1}`**, for `n = m + 1`: in the copy of
`H_{n+k}` inside its extension `Ĥ_{n+k}` it is the preimage under `ρ_{n+k}` of the stabilizer
`O(n + k - 1)` of the last basis vector. -/
theorem exists_lowerGroup_eq_stabilizer (T : S.Stabilization) (k : ℕ) :
    ∃ j : T.group k →* T.extendedGroup k, Function.Injective j ∧ Continuous j ∧
      (∀ g, T.extendedHom k (j g) = (1, T.ρ k g)) ∧ ∀ x, x ∈ T.lowerGroup k ↔
        ∃ g, j g = x ∧ (T.ρ k g).1 *ᵥ Pi.single ⟨m + k, by omega⟩ 1 =
          Pi.single ⟨m + k, by omega⟩ 1 := by
  obtain ⟨j, hj, hjc, hjρ, hjs⟩ := T.exists_extendedGroup_hom k
  refine ⟨j, hj, hjc, hjρ, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := hjs x hx.1
    refine ⟨g, rfl, (mulVec_single_eq_single_iff_supportedBelow (by omega) _).2 ?_⟩
    have := hx.2
    rwa [hjρ] at this
  · rintro ⟨g, rfl, hg⟩
    refine ⟨by rw [hjρ], ?_⟩
    rw [hjρ]
    exact (mulVec_single_eq_single_iff_supportedBelow (by omega) _).1 hg

end SymmetryType.Stabilization
