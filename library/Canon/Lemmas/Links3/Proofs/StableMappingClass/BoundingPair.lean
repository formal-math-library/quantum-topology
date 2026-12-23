import Canon.Lemmas.Links3.Proofs.Surface.SymplecticAction
import Canon.Lemmas.StableMappingClass.Torelli.TwistTables
import Canon.Published3.Surface.BoundingPairMap

/-!
# Bounding pair maps

Some proofs write the bounding pair map of the handles `p, …, h - 1` as an automorphism of the free
group on `a i`, `b i` by its images of the generators. After the generators are renamed it is the
official bounding pair map of the standard pair of curves.

## Main results

* `Published3.Links.BoundingPair.stabilizerEquiv_bpMap`: the bounding pair maps.
* `Published3.Links.BoundingPair.stabilizerEquiv_seedPair`: the one of genus one in genus three.
-/

open StableMappingClass StableMappingClass.Torelli
open Published3.Links.SymplecticAction
open scoped commutatorElement

namespace Published3.Links.BoundingPair

variable {g : ℕ}

/-- The first generator of a handle. -/
theorem relabel_handleA (i : Fin g) : relabel g (handleA g i) = FreeGroup.of (i, 0) := by
  rw [handleA_coe]
  rfl

/-- The second generator of a handle. -/
theorem relabel_handleB (i : Fin g) : relabel g (handleB g i) = FreeGroup.of (i, 1) := by
  rw [handleB_coe]
  rfl

/-- The words of consecutive handles agree. -/
theorem relabel_seg {p q : ℕ} (hq : q ≤ g) : relabel g (seg g p q) = handleWord g p q := by
  rcases le_total q p with h | h
  · rw [seg_of_le h, handleWord_of_le h, map_one]
  · induction q, h using Nat.le_induction with
    | base => rw [seg_of_le le_rfl, handleWord_of_le le_rfl, map_one]
    | succ q h ih =>
      have hA := relabel_handleA (⟨q, hq⟩ : Fin g)
      have hB := relabel_handleB (⟨q, hq⟩ : Fin g)
      rw [seg_succ h, map_mul, ih (by omega), map_commutatorElement, ← handleWord_mul h q.le_succ,
        hA, hB]
      exact congrArg (_ * ·) (handleWord_succ (⟨q, hq⟩ : Fin g)).symm

/-- The words by which the handles between the two curves are conjugated agree. -/
theorem relabel_pivotWord (p h : Fin g) :
    relabel g (pivotWord g p h) = BoundaryAut.pairLoop p h := by
  rw [pivotWord, BoundaryAut.pairLoop]
  simp [relabel_seg h.2.le, relabel_handleA, relabel_handleB, mul_assoc]

/-- The values of the bounding pair map of the proofs on the generators. -/
theorem stabilizerEquiv_bpMap_of (p h : Fin g) (x : Fin g × Fin 2) :
    (stabilizerEquiv g (bpMap p h h.2)).1 (FreeGroup.of x) =
      if p ≤ x.1 ∧ x.1 < h then
        BoundaryAut.pairLoop p h * FreeGroup.of x * (BoundaryAut.pairLoop p h)⁻¹
      else if x = (h, 0) then handleWord g p h * FreeGroup.of x else FreeGroup.of x := by
  have hA (i : Fin g) : (stabilizerEquiv g (bpMap p h h.2)).1 (FreeGroup.of (i, 0)) =
      relabel g ((bpMap p h h.2).1 (handleA g i)) := by
    rw [← relabel_handleA, stabilizerEquiv_apply]
  have hB (i : Fin g) : (stabilizerEquiv g (bpMap p h h.2)).1 (FreeGroup.of (i, 1)) =
      relabel g ((bpMap p h h.2).1 (handleB g i)) := by
    rw [← relabel_handleB, stabilizerEquiv_apply]
  obtain ⟨i, s⟩ := x
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  by_cases h₁ : p ≤ i ∧ i < h
  · have key := (bpMap_mem (hh := h.2) (Fin.le_def.1 h₁.1) (Fin.lt_def.1 h₁.2)).1
    rw [if_pos h₁]
    rcases hs with rfl | rfl
    · rw [hA, key.1, map_mul, map_mul, map_inv, relabel_pivotWord, relabel_handleA]
    · rw [hB, key.2, map_mul, map_mul, map_inv, relabel_pivotWord, relabel_handleB]
  · rw [if_neg h₁]
    by_cases h₂ : i = h ∧ p ≤ h
    · obtain ⟨rfl, h₂⟩ := h₂
      have key := (bpMap_pivot (hh := i.2) (Fin.le_def.1 h₂)).1
      rcases hs with rfl | rfl
      · rw [hA, key.1, map_mul, relabel_seg i.2.le, relabel_handleA, if_pos rfl]
      · rw [hB, key.2, relabel_handleB, if_neg (by simp)]
    · have key := (bpMap_out (p := p) (hh := h.2) i.2 (by
        simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff] at h₁ h₂
        omega)).1
      have h₃ : (if (i, s) = (h, 0) then handleWord g p h * FreeGroup.of (i, s) else
          FreeGroup.of (i, s)) = FreeGroup.of (i, s) := by
        split_ifs with h₃
        · obtain rfl : i = h := congrArg Prod.fst h₃
          rw [handleWord_of_le (Fin.le_def.1 (le_of_not_ge fun h₄ => h₂ ⟨rfl, h₄⟩)), one_mul]
        · rfl
      rw [h₃]
      rcases hs with rfl | rfl
      · rw [hA, key.1, relabel_handleA]
      · rw [hB, key.2, relabel_handleB]

/-- The values of the twist about the standard curve on the generators. -/
theorem curveTwist_of (p h : Fin g) (x : Fin g × Fin 2) :
    (BoundaryAut.curveTwist p h).1 (FreeGroup.of x) =
      if p ≤ x.1 ∧ x.1 < h then
        BoundaryAut.pairLoop p h * FreeGroup.of x * (BoundaryAut.pairLoop p h)⁻¹
      else if x = (h, 0) then BoundaryAut.pairLoop p h * FreeGroup.of x else FreeGroup.of x :=
  BoundaryAut.ofImages_of ..

/-- **Bounding pair maps.** The bounding pair map of the proofs with the handles `p, …, h - 1`
between its curves is the official one of the standard pair of curves. -/
theorem stabilizerEquiv_bpMap (p h : Fin g) :
    stabilizerEquiv g (bpMap p h h.2) = BoundaryAut.boundingPairMap 1 p h := by
  rw [BoundaryAut.boundingPairMap, one_mul, inv_one, mul_one, eq_mul_inv_iff_mul_eq]
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_))
  show (stabilizerEquiv g (bpMap p h h.2)).1 ((BoundaryAut.curveTwist h h).1 (FreeGroup.of x)) =
    (BoundaryAut.curveTwist p h).1 (FreeGroup.of x)
  rw [curveTwist_of, curveTwist_of, if_neg fun h₁ => h₁.1.not_gt h₁.2]
  by_cases h₁ : x = (h, 0)
  · subst h₁
    have h₂ : BoundaryAut.pairLoop h h * FreeGroup.of (h, 0) =
        FreeGroup.of (h, 0) * FreeGroup.of (h, 1) := by
      rw [BoundaryAut.pairLoop, handleWord_of_le le_rfl]
      group
    rw [if_pos rfl, h₂, map_mul, stabilizerEquiv_bpMap_of, stabilizerEquiv_bpMap_of]
    simp [BoundaryAut.pairLoop, mul_assoc]
  · rw [if_neg h₁, if_neg h₁, stabilizerEquiv_bpMap_of, if_neg h₁]

/-- The bounding pair map of genus one in genus three that some proofs give by its table of images
is the official one. -/
theorem stabilizerEquiv_seedPair :
    stabilizerEquiv 3 ⟨WordTable.seedPair.aut, WordTable.seedPair_mem⟩ =
      BoundaryAut.boundingPairMap 1 0 1 := by
  rw [← stabilizerEquiv_bpMap]
  exact congrArg _ (Subtype.ext WordTable.seedPair_aut)

end Published3.Links.BoundingPair
