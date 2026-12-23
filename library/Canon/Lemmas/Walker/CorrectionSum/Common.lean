/-
The common characters of a handlebody and one with given slopes.
-/
import Canon.Lemmas.Walker.Assembly.WithSlopes
import Canon.Lemmas.Walker.CorrectionSum.Order
import Canon.Lemmas.Walker.Passage.Characters

/-!
# The common characters of two handlebodies

The characters of the surface group that come from a handlebody and from a second one, in which a
curve of given slope bounds a disc on every handle, are those of the first handlebody that are `1`
on these curves.

## Main result

* `ComparisonTheorems.Walker.WordPair.setOf_abelianRep_mem_eq`
-/

open Casson Casson.IsCassonOrientation Function Set

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- A character of the free group of the punctured surface comes from the handlebody with the slopes
`s` if it is `1` on the curves of these slopes. -/
theorem exists_comp_lift_slopeWord {s : Fin g → ℤ × ℤ} (hs : ∀ i, IsCoprime (s i).1 (s i).2)
    {χ : FreeGroup (Fin (2 * g)) →* Circle} (hχ : ∀ i, slopeValue i (s i) χ = 1) :
    ∃ ψ : FreeGroup (Fin g) →* Circle, ψ.comp (FreeGroup.lift (slopeWord s)) = χ := by
  choose m n hmn using hs
  let ψ : FreeGroup (Fin g) →* Circle := FreeGroup.lift fun i =>
    χ (evenTerms FreeGroup.of i) ^ m i * χ (oddTerms FreeGroup.of i) ^ (-n i)
  refine ⟨ψ, FreeGroup.ext_hom _ _ fun k => ?_⟩
  obtain ⟨⟨i, r⟩, rfl⟩ := (pairPlace g).surjective k
  have h1 := hχ i
  rw [slopeValue_apply, evenTerms_eq, oddTerms_eq] at h1
  set A := χ (FreeGroup.of (pairPlace g (i, 0)))
  set B := χ (FreeGroup.of (pairPlace g (i, 1)))
  have h2 : ψ (FreeGroup.of i) = A ^ m i * B ^ (-n i) := by
    simp only [ψ, FreeGroup.lift_apply_of, evenTerms_eq, oddTerms_eq, A, B]
  have h3 : B ^ (s i).1 = A ^ (-(s i).2) := by rw [zpow_neg, eq_inv_iff_mul_eq_one, mul_comm, h1]
  have h4 : A ^ (s i).2 = B ^ (-(s i).1) := by rw [zpow_neg, eq_inv_iff_mul_eq_one, h1]
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  fin_cases r
  · have h5 : slopeWord s (pairPlace g (i, 0)) = FreeGroup.of i ^ (s i).1 := by simp [slopeWord]
    change ψ (slopeWord s (pairPlace g (i, 0))) = A
    rw [h5, map_zpow, h2, mul_zpow, zpow_comm B, h3, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show m i * (s i).1 + -(s i).2 * -n i = 1 by linear_combination hmn i, zpow_one]
  · have h5 : slopeWord s (pairPlace g (i, 1)) = FreeGroup.of i ^ (-(s i).2) := by simp [slopeWord]
    change ψ (slopeWord s (pairPlace g (i, 1))) = B
    rw [h5, map_zpow, h2, zpow_neg, mul_zpow, zpow_comm A, h4, ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← zpow_neg, show -(-(s i).1 * m i + -n i * (s i).2) = 1 by linear_combination hmn i, zpow_one]

/-- **The common characters** of the handlebody with the words `U.u` and the one with the slopes
`s`. -/
theorem WordPair.setOf_abelianRep_mem_eq (U : WordPair g) {s : Fin g → ℤ × ℤ}
    (hs : ∀ i, IsCoprime (s i).1 (s i).2) :
    {χ : FreeGroup (Fin (2 * g)) →* Circle |
      abelianRep χ ∈ movedRestrictions (PresentedGroup.mk {boundaryWord g}) (wordHom U.u U.hu) id ∩
        movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom (U.withSlopes s hs).v (U.withSlopes s hs).hv) id} = slopeCharacters U.u s := by
  have hp : Surjective (PresentedGroup.mk {boundaryWord g}) := PresentedGroup.mk_surjective _
  have h1 {w : Fin (2 * g) → FreeGroup (Fin g)} (hw : FreeGroup.lift w (boundaryWord g) = 1)
      (hw' : Surjective (FreeGroup.lift w)) (χ : FreeGroup (Fin (2 * g)) →* Circle) :
      abelianRep χ ∈ movedRestrictions (PresentedGroup.mk {boundaryWord g}) (wordHom w hw) id ↔
        ∃ ψ : FreeGroup (Fin g) →* Circle, ψ.comp (FreeGroup.lift w) = χ := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨ψ, h2⟩ := exists_comp_eq_of_abelianRep_mem hp
        (fun y => (hw' y).imp' (PresentedGroup.mk _) fun _ h => h) h
      exact ⟨ψ, h2.symm⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨abelianRep ψ, rfl⟩
  ext χ
  rw [mem_ofPred_eq, mem_inter_iff, h1 U.hu U.su, h1 _ (U.withSlopes s hs).sv]
  refine and_congr_right fun _ => ⟨?_, exists_comp_lift_slopeWord hs⟩
  rintro ⟨ψ, rfl⟩ i
  have h2 : FreeGroup.lift (slopeWord s) (evenTerms FreeGroup.of i) = FreeGroup.of i ^ (s i).1 :=
    (FreeGroup.lift_apply_of).trans (evenTerms_slopeWord s i)
  have h3 : FreeGroup.lift (slopeWord s) (oddTerms FreeGroup.of i) = FreeGroup.of i ^ (-(s i).2) :=
    (FreeGroup.lift_apply_of).trans (oddTerms_slopeWord s i)
  rw [slopeValue_apply]
  change ψ (FreeGroup.lift (slopeWord s) _) ^ _ * ψ (FreeGroup.lift (slopeWord s) _) ^ _ = 1
  rw [h2, h3, map_zpow, map_zpow, ← zpow_mul, ← zpow_mul, ← zpow_add,
    show (s i).1 * (s i).2 + -(s i).2 * (s i).1 = 0 by ring, zpow_zero]

end ComparisonTheorems.Walker
