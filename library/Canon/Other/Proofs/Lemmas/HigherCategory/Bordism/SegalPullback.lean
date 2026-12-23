import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluingFieldsAlongDirection
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Segal squares of bordisms with fields are strict pullbacks

In each direction, the level `m + l` of the bordisms with fields is the fibre product of the
levels `m` and `l` over the level `0`.

## Main results

* `Canon.Bordism.isPullback_segalSquare`
-/

open CategoryTheory Simplicial Opposite Limits

namespace Canon.Bordism

variable {n : ℕ}

/-- The maps of interval indices of a Segal square in direction `i` are a concatenation. -/
theorem isConcatenation_direction {i : Fin n} (F : Fin n → SimplexCategory ⥤ SimplexCategory)
    (hi : F i = 𝟭 _) (hF : ∀ j, j ≠ i → ∃ c, F j = (Functor.const _).obj c) (m l : ℕ) :
    IsConcatenation (k := fun j ↦ ((F j).obj ⦋m + l⦌).len)
      (k₀ := fun j ↦ ((F j).obj ⦋0⦌).len) i
      (fun j ↦ ((F j).map (SimplicialSpace.frontIncl m l)).toOrderHom)
      (fun j ↦ ((F j).map (SimplicialSpace.backIncl m l)).toOrderHom)
      (fun j ↦ ((F j).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).toOrderHom)
      (fun j ↦ ((F j).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0)).toOrderHom) where
  injective_left j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [hi]; exact fun x y h ↦ Fin.ext (congrArg Fin.val h :)
    · obtain ⟨c, hc⟩ := hF j hj; rw [hc]; exact fun _ _ h ↦ h
  injective_right j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [hi]; exact Fin.natAdd_injective _ _
    · obtain ⟨c, hc⟩ := hF j hj; rw [hc]; exact fun _ _ h ↦ h
  surjective_left j hj := by obtain ⟨c, hc⟩ := hF j hj; rw [hc]; exact fun x ↦ ⟨x, rfl⟩
  surjective_right j hj := by obtain ⟨c, hc⟩ := hF j hj; rw [hc]; exact fun x ↦ ⟨x, rfl⟩
  middle_left := by rw [hi]; exact fun _ ↦ rfl
  middle_right := by rw [hi]; exact fun _ ↦ rfl
  left_zero := by rw [hi]; rfl
  right_last := by rw [hi]; exact Fin.ext rfl
  cover := by
    rw [hi]
    intro (t : Fin (m + l + 1))
    rcases le_or_gt t.val m with h | h
    · exact Or.inl ⟨(⟨t, Nat.lt_succ_of_le h⟩ : Fin (m + 1)), Fin.ext rfl⟩
    · refine Or.inr ⟨(⟨t - m, by omega⟩ : Fin (l + 1)), Fin.ext ?_⟩
      change m + (t.val - m) = t.val
      omega
  comm j := by
    refine congrArg SimplexCategory.Hom.toOrderHom (?_ :
      (F j).map _ ≫ (F j).map _ = (F j).map _ ≫ (F j).map _)
    simp only [← Functor.map_comp, SimplicialSpace.frontIncl_comp_last]
  pullback j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [hi]
      intro x y h
      have h' : (x : ℕ) = m + y := congrArg Fin.val h
      have hx : (x : ℕ) < m + 1 := x.isLt
      refine ⟨0, Fin.ext ?_, Fin.ext ?_⟩
      · change (Fin.last m : ℕ) = x
        simp only [Fin.val_last]; omega
      · change (0 : ℕ) = y
        omega
    · obtain ⟨c, hc⟩ := hF j hj; rw [hc]
      exact fun x y h ↦ ⟨x, rfl, h⟩

/-- The Segal squares of bordisms with fields are pullback squares. -/
theorem isPullback_segalSquare (D : FieldType n) (M : ℕ) (i : Fin n) (K : MultiSimplex n)
    (m l : ℕ) :
    let X := ((StructuredFamily.gammaSpace (fieldStructure D)).level M).direction i K
    IsPullback (X.map (SimplicialSpace.frontIncl m l).op) (X.map (SimplicialSpace.backIncl m l).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op) := by
  intro X
  let F : Fin n → SimplexCategory ⥤ SimplexCategory := fun j ↦ if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (K j)
  have hcat := isConcatenation_direction F (if_pos rfl) (fun j hj ↦ ⟨K j, if_neg hj⟩) m l
  refine IsPullback.of_forall_isPullback_app fun L ↦ ?_
  refine (Types.isPullback_iff _ _ _ _).2
    ⟨by simpa using NatTrans.congr_app (X.map_frontIncl_last m l) L, fun x y hxy ↦ ?_,
      fun x₁ x₂ h ↦ ?_⟩
  · exact StructuredFamily.eq_of_reindex_eq hcat hxy.1 hxy.2
  · exact (StructuredFamily.existsUnique_concat hcat x₁ x₂ h).exists

end Canon.Bordism
