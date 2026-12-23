/-
The coefficient of a Schur function in the symmetric function of a nilpotent pair.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CutPoly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.NormalForm
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Value
import Canon.Lemmas.SymmetricFunction.SchurBasis

/-!
# The value on nilpotent pairs

A nilpotent pair is a good pair or has a string killed by the covector.  Its symmetric function
is a signed Schur function in the first case and zero in the second, so the coefficient at `μ`
is the sign of `μ` when the pair has a good basis of shape `μ`, and zero otherwise.

## Main results

* `SkeinStructure.PlaneCurve.repr_omega_of_isNilpotent`.
-/

open Set Module
open SymmetricFunction (schur schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- The coefficient of `s_μ` is the sign of `μ` on the pairs good of shape `μ`, else zero. -/
theorem repr_omega_of_isNilpotent (μ : YoungDiagram)
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) (ha : IsNilpotent a) :
    (schurBasis ℤ).repr (omega a η) μ =
      if ∃ b, IsGoodBasis μ a η b then schurSign μ else 0 := by
  split_ifs with hex
  · obtain ⟨b, hb⟩ := hex
    rw [omega_of_isGoodBasis hb, ← SymmetricFunction.schurBasis_apply, map_smul, Basis.repr_self]
    simp
  have htop : ∀ r : ZMod 1, gradePiece (fun _ : ι => (0 : ZMod 1)) r = ⊤ := fun r => by
    simp [gradePiece, Subsingleton.elim r 0]
  obtain ⟨ν, p, k, d, b, hl, hr⟩ := exists_normalForm (fun _ : ι => (0 : ZMod 1)) 0 a η ha
    (fun r => by rw [htop]; simp [htop]) fun r hr => absurd (Subsingleton.elim r 0) hr
  by_cases hp : ∃ i, 0 < k i
  · rw [omega_eq_zero_of_decomposable hp b (fun c => ⟨(hl c).1, (hl c).2.1⟩)
      fun q => ⟨(hr q).1, (hr q).2.1⟩, map_zero, Finsupp.zero_apply]
  have : IsEmpty (Σ i : Fin p, Fin (k i)) :=
    ⟨fun q => hp ⟨q.1, Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.isLt⟩⟩
  let b' := b.reindex (Equiv.sumEmpty ν.cells (Σ i : Fin p, Fin (k i)))
  have hb' : IsGoodBasis ν a η b' := by
    refine ⟨fun c => ?_, fun c => ?_⟩
    · rw [goodNext]
      simpa [b', goodNext] using (hl c).1
    · simpa [b'] using (hl c).2.1
  rw [omega_of_isGoodBasis hb', ← SymmetricFunction.schurBasis_apply, map_smul, Basis.repr_self]
  have hne : ν ≠ μ := by
    rintro rfl
    exact hex ⟨b', hb'⟩
  simp [hne]

end SkeinStructure.PlaneCurve

end
