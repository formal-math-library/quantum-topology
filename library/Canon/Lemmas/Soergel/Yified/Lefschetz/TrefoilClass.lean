import Canon.Lemmas.Soergel.Yified.Lefschetz.Assembly
import Canon.Lemmas.Soergel.Yified.Lefschetz.Descent
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values

/-!
# The second tautological operator on the reduced homology of the trefoil

By the Lefschetz property `F 2` carries the class of the right-handed trefoil in degree
`(2, -2, 0)` to a nonzero one in degree `(2, 2, 2)`, and is a bijection between these two parts.

## Main results

* `Soergel.bijOn_basepointClass_trefoil`.
* `Soergel.exists_basepointClass_trefoil_ne_zero`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [Field k] [CharZero k]

/-- The permutation of the trefoil word is one cycle. -/
theorem sameCycle_trefoil (i : Fin 2) : (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
    (FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true)))))⁻¹.SameCycle 0 i := by
  rw [Equiv.Perm.sameCycle_inv]
  fin_cases i
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by rw [zpow_one]; rfl⟩

/-- The second tautological operator maps the part `(2, -2, 0)` of the reduced homology of the
right-handed trefoil bijectively onto the part `(2, 2, 2)`. -/
theorem bijOn_basepointClass_trefoil
    (hσ : ∀ i, (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true)))))⁻¹.SameCycle 0 i) :
    Set.BijOn
      ((rouquierAction k 2 (List.replicate 3 (0, true))).basepointClass 0
        (Finset.Subset.refl _) hσ 2 le_rfl)
      (reducedPiece k 2 (List.replicate 3 (0, true)) 0 2 (-2) 0)
      (reducedPiece k 2 (List.replicate 3 (0, true)) 0 2 2 2) := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true))))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; rfl
  rw [reducedPiece_eq_basepointPiece 0 he (a' := -3) (j := 0) (b := 3) (by norm_num)
      (by norm_num) (by norm_num),
    reducedPiece_eq_basepointPiece 0 he (a' := 1) (j := 0) (b := 1) (by norm_num) (by norm_num)
      (by norm_num)]
  have h := isLefschetz_basepointClass (List.replicate 3 (0, true)) 0 hσ
    (isLefschetz_rouquierAction k 2 _) (-3) 0 3 1 (by norm_num)
  rw [pow_one] at h
  norm_num at h
  exact h

/-- The second tautological operator takes a class of the right-handed trefoil in degree
`(2, -2, 0)` to a nonzero class in degree `(2, 2, 2)`. -/
theorem exists_basepointClass_trefoil_ne_zero
    (hσ : ∀ i, (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true)))))⁻¹.SameCycle 0 i) :
    ∃ z ∈ reducedPiece k 2 (List.replicate 3 (0, true)) 0 2 (-2) 0,
      (rouquierAction k 2 (List.replicate 3 (0, true))).basepointClass 0
          (Finset.Subset.refl _) hσ 2 le_rfl z ∈
          reducedPiece k 2 (List.replicate 3 (0, true)) 0 2 2 2 ∧
        (rouquierAction k 2 (List.replicate 3 (0, true))).basepointClass 0
          (Finset.Subset.refl _) hσ 2 le_rfl z ≠ 0 := by
  have h := bijOn_basepointClass_trefoil (k := k) hσ
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ reducedPiece k 2 (List.replicate 3 (0, true)) 0 2 (-2) 0, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => by
      have h1 := finrank_reducedPiece_trefoil (k := k) 2 (-2) 0
      rw [hbot, finrank_bot] at h1
      norm_num at h1
  refine ⟨z, hz, h.mapsTo hz, fun h0 => hz0 (h.injOn hz (zero_mem _) ?_)⟩
  rw [h0, map_zero]

end Soergel
