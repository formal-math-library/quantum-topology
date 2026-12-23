import Canon.Other.Proofs.Category.SplitGrothendieckGroup
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Classes of finite direct sums

In an idempotent complete preadditive category an object with a finite family of inclusions and
projections that add up to the identity has the sum of the classes of the pieces as its class.
-/

noncomputable section

namespace Canon.SplitK0

open CategoryTheory Limits

variable {C : Type*} [Category C] [Preadditive C] [IsIdempotentComplete C]

/-- An object decomposed by maps `u r : X ⟶ Y r` and `v r : Y r ⟶ X` has class `∑ [Y r]`. -/
theorem of_eq_sum {ι : Type*} [DecidableEq ι] {Y : ι → C} :
    ∀ (s : Finset ι) {X : C} (u : ∀ r, X ⟶ Y r) (v : ∀ r, Y r ⟶ X),
      ∑ r ∈ s, u r ≫ v r = 𝟙 X → (∀ r ∈ s, v r ≫ u r = 𝟙 (Y r)) →
      (∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → v r ≫ u r' = 0) → of X = ∑ r ∈ s, of (Y r) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro X u v hsum _ _
    have h0 : 𝟙 X = 0 := by simpa using hsum.symm
    let b : BinaryBicone X X := ⟨X, 0, 0, 0, 0, by simp [h0], by simp, by simp, by simp [h0]⟩
    have hb := of_bicone b (isBinaryBilimitOfTotal b (by simp [b, h0]))
    simpa [b] using hb
  | insert a s ha ih =>
    intro X u v hsum hself hne
    rw [Finset.sum_insert ha] at hsum
    have haa := hself a (Finset.mem_insert_self a s)
    obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - u a ≫ v a) (by
      simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% haa])
    have hiu : i ≫ u a = 0 := by
      have h : i ≫ (p ≫ i) ≫ u a = 0 := by
        rw [hpi, Preadditive.sub_comp, Category.id_comp, Category.assoc, haa, Category.comp_id,
          sub_self, comp_zero]
      rwa [Category.assoc, reassoc_of% hip] at h
    have hvp : v a ≫ p = 0 := by
      have h : v a ≫ (p ≫ i) ≫ p = 0 := by
        rw [hpi, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
          reassoc_of% haa, sub_self]
      rwa [Category.assoc, hip, Category.comp_id] at h
    let b : BinaryBicone (Y a) Z :=
      { pt := X
        fst := u a
        snd := p
        inl := v a
        inr := i
        inl_fst := haa
        inl_snd := hvp
        inr_fst := hiu
        inr_snd := hip }
    have hX : of X = of (Y a) + of Z :=
      of_bicone b (isBinaryBilimitOfTotal b (by simp only [b, hpi, add_sub_cancel]))
    rw [Finset.sum_insert ha, hX, ih (fun r => i ≫ u r) (fun r => v r ≫ p) ?_ ?_ ?_]
    · calc ∑ r ∈ s, (i ≫ u r) ≫ v r ≫ p = i ≫ (∑ r ∈ s, u r ≫ v r) ≫ p := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        _ = i ≫ (p ≫ i) ≫ p := by rw [hpi, eq_sub_of_add_eq' hsum]
        _ = 𝟙 Z := by simp [hip]
    · intro r hr
      have hra : r ≠ a := fun h => ha (h ▸ hr)
      rw [Category.assoc, ← Category.assoc p, hpi, Preadditive.sub_comp, Category.id_comp,
        Preadditive.comp_sub, Category.assoc,
        reassoc_of% (hne r (Finset.mem_insert_of_mem hr) a (Finset.mem_insert_self a s) hra),
        zero_comp, sub_zero, hself r (Finset.mem_insert_of_mem hr)]
    · intro r hr r' hr' hrr'
      have hra : r ≠ a := fun h => ha (h ▸ hr)
      rw [Category.assoc, ← Category.assoc p, hpi, Preadditive.sub_comp, Category.id_comp,
        Preadditive.comp_sub, Category.assoc,
        reassoc_of% (hne r (Finset.mem_insert_of_mem hr) a (Finset.mem_insert_self a s) hra),
        zero_comp, sub_zero,
        hne r (Finset.mem_insert_of_mem hr) r' (Finset.mem_insert_of_mem hr') hrr']

end Canon.SplitK0

end
