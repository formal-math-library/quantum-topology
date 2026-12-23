/-
Closed functionals that a homotopy of the fields makes exact.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotAlgebra
import Canon.Lemmas.FieldTheory.LocalConstancy.Homogeneous

/-!
# Contraction of the places of a functional

Let `H` be a homotopy of the fields with remainder `1 - Q H - H Q`.  Put in the places of a closed
functional one after the other, it joins the functional to its composite with the remainder in
every place.  If that composite vanishes, the functional is the derivation of another one, and
averaging over the permutations keeps symmetry.

## Main results

* `BVTheory.exists_eq_opDerivationSmooth_add_apply_foldr`: a closed functional and its composite
  with the remainder.
* `BVTheory.exists_opDerivationSmooth_eq`: a closed functional whose composite vanishes is exact.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {Q H : FieldOp E}
  {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {F : Functional E k}

/-- The remainder of a proper homotopy is proper. -/
theorem IsProperFieldMap.homotopyRemainder (hQ : IsProperFieldMap Q) (hH : IsProperFieldMap H) :
    IsProperFieldMap (homotopyRemainder Q H) := by
  have e : BVTheory.homotopyRemainder Q H = (E.projectField : FieldOp E) +
      ((-1 : ℝ) • (Q ∘ H : FieldOp E) + (-1 : ℝ) • (H ∘ Q : FieldOp E)) := by
    funext u x a
    simp only [BVTheory.homotopyRemainder, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      comp_apply]
    ring
  rw [e]
  exact isProperFieldMap_projectField.add
    (((hQ.comp hH).const_smul _).add ((hH.comp hQ).const_smul _))

/-- **A closed functional and its composite with the remainder of a homotopy** in the places of a
list differ by a derivation. -/
theorem exists_eq_opDerivationSmooth_add_apply_foldr (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hH : IsProperFieldMap H) (hH' : IsHomogeneousFieldMap (-1) H) (hU : IsOpen U)
    (hHU : KeepsCompactsIn H U) (L : List (Fin k))
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) (d + 1)) (hdF : opDerivationSmooth Q F = 0) :
    ∃ G ∈ slotTerms E (fun _ : Fin k => U) d, ∀ w, IsSmoothKernel w →
      F w = opDerivationSmooth Q G w + F (L.foldr (applyAt 0 (homotopyRemainder Q H)) w) := by
  have hR := hQ.isProperFieldMap.homotopyRemainder hH
  induction L generalizing F with
  | nil => exact ⟨0, zero_mem _, fun w _ => by simp⟩
  | cons i L ih =>
    have hHF : slotDerivation H i F ∈ slotTerms E (fun _ : Fin k => U) d :=
      slotDerivation_mem' hH hH' hU hHU i hF (by omega)
    have hQH := hQ.opDerivationSmooth_mem_slotTerms hHF rfl
    have e : F + opDerivationSmooth Q (slotDerivation H i F) =
        slotMap 0 (homotopyRemainder Q H) i F := by
      rw [← add_slotDerivation_homotopy hQ hH hH' i hF.1 hF.2.1, hdF]
      have h0 : slotDerivation H i (0 : Functional E k) = 0 := funext fun w => by
        simp [slotDerivation]
      rw [h0, add_zero]
    obtain ⟨G, hG, hGe⟩ := ih (F := slotMap 0 (homotopyRemainder Q H) i F)
      (e ▸ add_mem hF hQH) (by
        rw [← e, map_add, hdF, opDerivationSmooth_opDerivationSmooth hQ hQ2 hHF.1 hHF.2.1,
          add_zero])
    refine ⟨G - slotDerivation H i F, sub_mem hG hHF, fun w hw => ?_⟩
    have hL : ∀ L' : List (Fin k),
        IsSmoothKernel (L'.foldr (applyAt 0 (homotopyRemainder Q H)) w) := fun L' => by
      induction L' with
      | nil => exact hw
      | cons j L' h => exact hR.isSmoothKernel_applyAt 0 j h
    rw [List.foldr_cons, ← slotMap_apply 0 _ i F (hL L), map_sub, Pi.sub_apply, sub_add_eq_add_sub,
      ← hGe w hw, ← e, Pi.add_apply, add_sub_cancel_right]

/-- **A closed symmetric functional is exact** if it vanishes on the arrays to which the remainder
of a homotopy has been applied in every place. -/
theorem exists_opDerivationSmooth_eq (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hH : IsProperFieldMap H) (hH' : IsHomogeneousFieldMap (-1) H) (hU : IsOpen U)
    (hHU : KeepsCompactsIn H U) (hF : F ∈ observableTerms E k U (d + 1))
    (hdF : opDerivationSmooth Q F = 0)
    (h0 : ∀ w, IsSmoothKernel w →
      F ((List.finRange k).foldr (applyAt 0 (homotopyRemainder Q H)) w) = 0) :
    ∃ G ∈ observableTerms E k U d, opDerivationSmooth Q G = F := by
  have hF' := observableTerms_le_slotTerms hF
  obtain ⟨G, hG, hGe⟩ := exists_eq_opDerivationSmooth_add_apply_foldr hQ hQ2 hH hH' hU hHU
    (List.finRange k) hF' hdF
  refine ⟨symmetrise G, mem_observableTerms_of_slotTerms (symmetrise_mem hG)
    (isSymmetric_symmetrise G), ?_⟩
  have e : opDerivationSmooth Q G = F := funext fun w => by
    by_cases hw : IsSmoothKernel w
    · rw [hGe w hw, h0 w hw, add_zero]
    · rw [hF.1.apply_of_not_isAdmissible w fun ha => hw ha.1]
      exact if_neg hw
  rw [opDerivationSmooth_symmetrise hQ, e, symmetrise_eq_self hF' hF.2.2.1]

end BVTheory
