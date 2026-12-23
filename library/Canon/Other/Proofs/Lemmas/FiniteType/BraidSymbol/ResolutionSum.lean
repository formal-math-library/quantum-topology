import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Lemmas.FiniteType.BraidSymbol.ChordValue

/-!
# Resolution sums of singular knots as chord values

When all resolutions of a singular knot are closures of one singular braid word with its double
points switched, the alternating sum of an invariant over the resolutions is the chord value of
the closed-up chords of the word.

## Main statements

* `Canon.FiniteType.IsClosureFunction.resolutionSum_eq_chordValue`.
-/

noncomputable section

namespace Canon

open BraidGroup FiniteType
open MonoidAlgebra (single)

variable {A : Type*} [AddCommGroup A] {m : ℕ}

namespace SingularWord

/-- The switching sum after a linear map of combinations of braids is the map of the resolution,
with the braid before it. -/
theorem switchingSum_eq_map (φ : MonoidAlgebra ℤ (BraidGroup m) →ₗ[ℤ] A) :
    ∀ (u : SingularWord m) (b : BraidGroup m),
      switchingSum (fun g => φ (single g 1)) u b = φ (single b 1 * u.resolution ℤ)
  | [], b => by simp [switchingSum, resolution]
  | (i, some true) :: u, b => by
    rw [switchingSum, switchingSum_eq_map φ u, resolution_cons, ← mul_assoc]
    simp [letterResolution, MonoidAlgebra.single_mul_single]
  | (i, some false) :: u, b => by
    rw [switchingSum, switchingSum_eq_map φ u, resolution_cons, ← mul_assoc]
    simp [letterResolution, MonoidAlgebra.single_mul_single]
  | (i, none) :: u, b => by
    rw [switchingSum, switchingSum_eq_map φ u, switchingSum_eq_map φ u, resolution_cons,
      ← mul_assoc]
    simp [letterResolution, mul_sub, sub_mul, MonoidAlgebra.single_mul_single]

end SingularWord

namespace FiniteType

open SingularWord

variable {n : ℕ} {f : ∀ m, BraidGroup m → A}

/-- The alternating sum over resolutions that are closures of the switchings of one word is the
chord value of its chords. -/
theorem IsClosureFunction.resolutionSum_eq_chordValue (hf : IsClosureFunction n f)
    (S : SingularKnot) (K : (S.doublePoints → ℤˣ) → KnotType) (v : KnotType → A)
    (u : SingularWord m) (l : Fin n → Fin m × Fin m) (e : Fin n ≃ S.doublePoints)
    (hu : u.chordList = List.ofFn l) (hπ : ∀ i j, u.permutation.SameCycle i j)
    (hval : ∀ ε, v (K ε) = f m (BraidGroup.ofWord
      (u.switched fun j => if h : j < n then decide (ε (e ⟨j, h⟩) = 1) else true))) :
    S.resolutionSum K v = chordValue f n m u.permutation (List.ofFn l) := by
  have hd : u.doublePoints = n := by rw [← length_chordList, hu, List.length_ofFn]
  rw [hf.chordValue_eq hπ u rfl hd (by rw [chordDiagram_eq_prod, hu]),
    ← one_mul (u.resolution ℤ), MonoidAlgebra.one_def, ← switchingSum_eq_map,
    switchingSum_eq_sum _ u n hd, SingularKnot.resolutionSum]
  refine Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl _)).trans
    (Equiv.piCongrRight fun _ => ?_)) _ _ fun ε => ?_
  · exact ⟨fun a => decide (a = 1), fun b => if b then 1 else -1, fun a => by
      rcases Int.units_eq_one_or a with rfl | rfl <;> simp, fun b => by cases b <;> simp⟩
  · rw [braidExtend_single, one_smul, one_mul, hval ε]
    congr 1
    rw [Units.coe_prod, ← e.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases Int.units_eq_one_or (ε (e j)) with h | h <;> simp [h]

end FiniteType

end Canon

end
