import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Functions of symmetric matrices that are additive in each row

A function of the off-diagonal part of a symmetric integer matrix that is additive in each row,
the column moving with the row, takes all its values in any subgroup that contains its values at
the perfect matchings: a row is expanded into unit vectors, and a unit row leaves only the pair
that it names.

## Main results

* `Canon.mem_of_additive_row_of_matching`: the values lie in the subgroup of the matchings.
-/

namespace Canon

variable {ι G : Type*} [DecidableEq ι]

/-- Row and column `i` of a square matrix replaced by the vector `r`. -/
def updateRowAndCol (C : Matrix ι ι ℤ) (i : ι) (r : ι → ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun j k => if j = i then r k else if k = i then r j else C j k

@[simp] theorem updateRowAndCol_self (C : Matrix ι ι ℤ) (i : ι) (r : ι → ℤ) (k : ι) :
    updateRowAndCol C i r i k = r k := if_pos rfl

theorem updateRowAndCol_of_ne (C : Matrix ι ι ℤ) (i : ι) (r : ι → ℤ) {j k : ι} (hj : j ≠ i)
    (hk : k ≠ i) : updateRowAndCol C i r j k = C j k :=
  (if_neg hj).trans (if_neg hk)

theorem updateRowAndCol_apply_right (C : Matrix ι ι ℤ) (i : ι) (r : ι → ℤ) (j : ι) :
    updateRowAndCol C i r j i = r j := by
  by_cases hj : j = i <;> simp [updateRowAndCol, hj]

theorem isSymm_updateRowAndCol {C : Matrix ι ι ℤ} (hC : C.IsSymm) (i : ι) (r : ι → ℤ) :
    (updateRowAndCol C i r).IsSymm := by
  refine Matrix.IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [updateRowAndCol, hj, hk, hC.apply]

variable [Fintype ι] [AddCommGroup G] {g : Matrix ι ι ℤ → G} {H : AddSubgroup G}

/-- A function of the off-diagonal entries that is additive in each row of symmetric matrices has
its values in every subgroup containing its values at the perfect matchings. -/
theorem mem_of_additive_row_of_matching
    (hoff : ∀ C C' : Matrix ι ι ℤ, C.IsSymm → C'.IsSymm →
      (∀ j k, j ≠ k → C j k = C' j k) → g C = g C')
    (hadd : ∀ C : Matrix ι ι ℤ, C.IsSymm → ∀ (i : ι) (r r' : ι → ℤ),
      g (updateRowAndCol C i (r + r')) = g (updateRowAndCol C i r) + g (updateRowAndCol C i r'))
    (hmatch : ∀ σ : Equiv.Perm ι, Function.Involutive σ → (∀ i, σ i ≠ i) →
      g (Matrix.of fun j k => if σ j = k then 1 else 0) ∈ H)
    {C : Matrix ι ι ℤ} (hC : C.IsSymm) : g C ∈ H := by
  -- a matrix with a row that vanishes off the diagonal has the value zero
  have hzero : ∀ D : Matrix ι ι ℤ, D.IsSymm → ∀ i, (∀ k, k ≠ i → D i k = 0) → g D = 0 := by
    intro D hD i hi
    have h := hadd D hD i 0 0
    rw [add_zero] at h
    rw [hoff D (updateRowAndCol D i 0) hD (isSymm_updateRowAndCol hD i 0) fun j k hjk => ?_]
    · simpa using h
    · rcases eq_or_ne j i with rfl | hj
      · simp [hi k hjk.symm]
      rcases eq_or_ne k i with rfl | hk
      · simp [updateRowAndCol_apply_right, ← hD.apply j k, hi j hj]
      · rw [updateRowAndCol_of_ne D i 0 hj hk]
  suffices key : ∀ (s : Finset ι) (D : Matrix ι ι ℤ), D.IsSymm →
      (∀ i ∉ s, ∃ j ∉ s, j ≠ i ∧ ∀ k, k ≠ i → D i k = if j = k then 1 else 0) → g D ∈ H from
    key Finset.univ C hC fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro D hD hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · choose τ _ hτ hD' using fun i => hs i (Finset.notMem_empty i)
      have hinv : Function.Involutive τ := fun i => by
        by_contra h
        have := (hD.apply i (τ i)).trans (hD' i _ (hτ i))
        simp [hD' (τ i) i (hτ i).symm, h] at this
      rw [hoff D (Matrix.of fun j k => if τ j = k then 1 else 0) hD ?_
        fun j k hjk => by rw [hD' j k hjk.symm]; rfl]
      · exact hmatch hinv.toPerm hinv hτ
      · exact Matrix.IsSymm.ext fun j k => if_congr
          ⟨fun h => h ▸ hinv k, fun h => h ▸ hinv j⟩ rfl rfl
    -- row `i` vanishes on the paired indices
    have houter : ∀ k ∉ s, D i k = 0 := by
      intro k hk
      obtain ⟨j, hj, -, h⟩ := hs k hk
      rw [hD.apply k i, h i (fun h => hk (h ▸ hi)), if_neg (fun h : j = i => hj (h ▸ hi))]
    let φ : (ι → ℤ) →+ G :=
      AddMonoidHom.mk' (fun r => g (updateRowAndCol D i r)) (hadd D hD i)
    have hrow : g D = φ (∑ j, if j = i then 0 else D i j • Pi.single j 1) := by
      refine hoff _ _ hD (isSymm_updateRowAndCol hD i _) fun j k hjk => ?_
      have hsum : ∀ l, l ≠ i →
          (∑ j, if j = i then (0 : ι → ℤ) else D i j • Pi.single j 1) l = D i l := fun l hl => by
        rw [Finset.sum_apply, Finset.sum_eq_single l (fun j _ hj => ?_) (by simp)]
        · simp [hl]
        · split_ifs <;> simp [hj.symm]
      rcases eq_or_ne j i with rfl | hj
      · rw [updateRowAndCol_self, hsum k hjk.symm]
      rcases eq_or_ne k i with rfl | hk
      · rw [updateRowAndCol_apply_right, hsum j hj, hD.apply]
      · rw [updateRowAndCol_of_ne D i _ hj hk]
    rw [hrow, map_sum]
    refine sum_mem fun j _ => ?_
    rcases eq_or_ne j i with rfl | hji
    · simp
    rw [if_neg hji, map_zsmul]
    by_cases hjs : j ∈ s
    swap
    · simp [houter j hjs]
    refine H.zsmul_mem ?_ _
    -- row `i` is the unit vector at `j`; split off the entry `i` of row `j`
    set D' := updateRowAndCol D i (Pi.single j 1)
    have hD' : D'.IsSymm := isSymm_updateRowAndCol hD i _
    have hsplit : g D' = g (updateRowAndCol D' j (Pi.single i 1)) +
        g (updateRowAndCol D' j (D' j - Pi.single i 1)) := by
      rw [← hadd D' hD' j, add_sub_cancel]
      refine hoff _ _ hD' (isSymm_updateRowAndCol hD' j _) fun a b hab => ?_
      rcases eq_or_ne a j with rfl | ha
      · rw [updateRowAndCol_self]
      rcases eq_or_ne b j with rfl | hb
      · rw [updateRowAndCol_apply_right, hD'.apply]
      · rw [updateRowAndCol_of_ne D' j _ ha hb]
    show g D' ∈ H
    rw [hsplit, hzero (updateRowAndCol D' j (D' j - Pi.single i 1))
      (isSymm_updateRowAndCol hD' j _) i ?_, add_zero]
    swap
    · intro k hk
      rcases eq_or_ne k j with rfl | hkj
      · simp [updateRowAndCol_apply_right, D']
      · simp [updateRowAndCol_of_ne D' j _ hji.symm hkj, D', hkj]
    refine ih ((s.erase i).erase j) ((Finset.erase_subset _ _).trans_ssubset
      (Finset.erase_ssubset hi)) _ (isSymm_updateRowAndCol hD' j _) fun a ha => ?_
    rcases eq_or_ne a i with rfl | hai
    · refine ⟨j, by simp, hji, fun k hk => ?_⟩
      rcases eq_or_ne k j with rfl | hkj
      · simp [updateRowAndCol_apply_right]
      · simp [updateRowAndCol_of_ne D' j _ hji.symm hkj, D', hkj, hkj.symm]
    rcases eq_or_ne a j with rfl | haj
    · exact ⟨i, by simp, hji.symm, fun k _ => by simp [Pi.single_apply, eq_comm]⟩
    obtain ⟨b, hb, hba, hrowa⟩ := hs a fun h =>
      ha (Finset.mem_erase.2 ⟨haj, Finset.mem_erase.2 ⟨hai, h⟩⟩)
    refine ⟨b, fun h => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)), hba,
      fun k hk => ?_⟩
    have hbi : b ≠ i := fun h => hb (h ▸ hi)
    have hbj : b ≠ j := fun h => hb (h ▸ hjs)
    rcases eq_or_ne k j with rfl | hkj
    · simp [updateRowAndCol_apply_right, hai, hbj]
    rw [updateRowAndCol_of_ne D' j _ haj hkj]
    rcases eq_or_ne k i with rfl | hki
    · simp [D', updateRowAndCol_apply_right, haj, hbi]
    · show updateRowAndCol D i _ a k = _
      rw [updateRowAndCol_of_ne D i _ hai hki, hrowa k hk]

end Canon
