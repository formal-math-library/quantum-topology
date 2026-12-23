import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.InternalHom
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.SymExact

/-!
# Exterior powers of a cofibre

In a closed symmetric monoidal triangulated category over the rational numbers let `C'` be the
cofibre of a map from the unit to `C`, and let the coordinate given by this map have a section on
`Y`.  Then the exterior power of order `n + 1` of `C` has no internal homomorphisms to `Y` iff those
of orders `n` and `n + 1` of `C'` have none, as if `C` were the sum of `C'` and the unit.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_ihom_altPow_cofibre`: from `C` to `C'`.
* `SatakeTheory.CoarseFunctor.isZero_ihom_altPow_succ`: from `C'` to `C`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Invariants

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [SymmetricCategory D]
  [Linear ℚ D] {χ : ℤˣ →* ℤˣ}

/-- Permutations act naturally on maps from tensor powers. -/
theorem letterRep_tensorPowMap {C C' Y : D} (q : C ⟶ C') {n : ℕ} (σ : Perm (Fin n))
    (g : tensorPow C' n ⟶ Y) : letterRep C Y χ n σ (tensorPowMap q n ≫ g) =
      tensorPowMap q n ≫ letterRep C' Y χ n σ g := by
  rw [letterRep_apply, letterRep_apply, Preadditive.comp_zsmul, ← Category.assoc,
    permPow_naturality, Category.assoc]

/-- There are no internal homomorphisms from a power of `C` to `Y` iff the invariant maps from the
tensor power to all internal homomorphisms to `Y` vanish. -/
theorem isZero_ihom_charPow_iff_invariants [IsIdempotentComplete D] [MonoidalClosed D] {C Y : D}
    {n : ℕ} : IsZero ((ihom (charPow χ C n)).obj Y) ↔
      ∀ Z, ∀ f ∈ (letterRep C ((ihom Z).obj Y) χ n).invariants, f = 0 := by
  refine isZero_ihom_iff_ihom.trans (forall_congr' fun Z => ⟨fun h f hf => ?_, fun h f => ?_⟩)
  · have h₁ : average χ C n ≫ f = f :=
      map_average_comp χ (𝟭 D) (mem_invariants_letterRep_iff.1 hf)
    rw [← h₁, ← charPow.π_ι, Category.assoc, h (charPow.ι χ C n ≫ f), comp_zero]
  · rw [← Category.id_comp f, ← charPow.ι_π, Category.assoc, h (charPow.π χ C n ≫ f), comp_zero]
    refine mem_invariants_letterRep_iff.2 fun σ => ?_
    rw [← Category.assoc, permPow_comp_π, Preadditive.zsmul_comp]

/-- Removing two letters from an alternating map gives zero. -/
theorem removeLetter_removeLetter {C Y : D} {φ : 𝟙_ D ⟶ C} {n : ℕ} {f : tensorPow C (n + 2) ⟶ Y}
    (hf : f ∈ (letterRep C Y (MonoidHom.id _) (n + 2)).invariants) :
    removeLetter φ n (removeLetter φ (n + 1) f) = 0 := by
  have : IsAddTorsionFree (tensorPow C n ⟶ Y) := .of_module_rat _
  have h : insertPow φ n ≫ insertPow φ (n + 1) ≫ (permPow C (n + 2) (swap 0 1)).hom =
      insertPow φ n ≫ insertPow φ (n + 1) := by
    rw [permPow_swap]
    change insertFirst φ _ ≫ insertFirst φ (C ⊗ _) ≫ (braidFirst C _).hom =
      insertFirst φ _ ≫ insertFirst φ (C ⊗ _)
    rw [← whiskerLeft_insertFirst_eq, insertFirst_naturality]
  have h' := mem_invariants_letterRep_iff.1 hf (swap 0 1)
  rw [Perm.sign_swap (by simp)] at h'
  refine self_eq_neg.1 ?_
  change insertPow φ n ≫ insertPow φ (n + 1) ≫ f = -(insertPow φ n ≫ insertPow φ (n + 1) ≫ f)
  conv_lhs => rw [← Category.assoc, ← h, Category.assoc, Category.assoc, h']
  rw [MonoidHom.id_apply, Units.val_neg, Units.val_one, neg_one_smul, Preadditive.comp_neg,
    Preadditive.comp_neg]

end Invariants

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [Linear ℚ D] [MonoidalPreadditive D] [MonoidalClosed D]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]
  {C C' Y : D} {φ : 𝟙_ D ⟶ C} {q : C ⟶ C'} {δ : C' ⟶ (𝟙_ D)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk φ q δ ∈ distTriang D) (hY : HasSection φ Y) {n : ℕ}

include hT hY

/-- An invariant map from a power of `C` that comes from the cofibre comes from an invariant map. -/
theorem HasSection.eq_zero_of_invariants {χ : ℤˣ →* ℤˣ}
    (h : ∀ g ∈ (letterRep C' Y χ n).invariants, g = 0) {f : tensorPow C n ⟶ Y}
    (hf : f ∈ (letterRep C Y χ n).invariants) {g : tensorPow C' n ⟶ Y}
    (hg : tensorPowMap q n ≫ g = f) : f = 0 := by
  rw [← hg, h g fun σ => ?_, comp_zero]
  refine eq_of_sub_eq_zero (hY.eq_zero_of_tensorPowMap_comp hT ?_)
  rw [Preadditive.comp_sub, ← letterRep_tensorPowMap, hg, hf, sub_self]

/-- An invariant map from a power of `C` without first letter comes from the cofibre. -/
theorem HasSection.eq_zero_of_removeLetter {χ : ℤˣ →* ℤˣ}
    (h : ∀ g ∈ (letterRep C' Y χ (n + 1)).invariants, g = 0) {f : tensorPow C (n + 1) ⟶ Y}
    (hf : f ∈ (letterRep C Y χ (n + 1)).invariants) (hf' : removeLetter φ n f = 0) : f = 0 := by
  obtain ⟨g, hg⟩ := hY.exists_tensorPowMap_comp_eq hT (f := f) fun σ => by
    rw [mem_invariants_letterRep_iff.1 hf, Preadditive.comp_zsmul]
    exact (congrArg _ hf').trans (smul_zero _)
  exact hY.eq_zero_of_invariants hT h hf hg

variable [IsIdempotentComplete D]

/-- **Exterior powers of the cofibre**: a bound for `C` lowers by one. -/
theorem isZero_ihom_altPow_cofibre (h : IsZero ((ihom (altPow C (n + 1))).obj Y)) :
    IsZero ((ihom (altPow C' n)).obj Y) := by
  refine isZero_ihom_charPow_iff_invariants.2 fun Z f hf => ?_
  replace hY := hY.ihom_obj Z
  obtain ⟨s, hs⟩ := hY.exists_section
  refine hY.eq_zero_of_tensorPowMap_comp hT ?_
  have hi := insertLetter_letterRep (MonoidHom.id _) s
  have hci (n : ℕ) := removeLetter_insertLetter (n := n) hs
  have hg : tensorPowMap q n ≫ f ∈ (letterRep C _ (MonoidHom.id _) n).invariants := fun σ => by
    rw [letterRep_tensorPowMap, hf]
  have h₀ := isZero_ihom_charPow_iff_invariants.1 h Z _ (insertions_mem_invariants hi hg)
  cases n with
  | zero =>
    have h₁ := contract_insertions_zero (V := fun n => tensorPow C n ⟶ (ihom Z).obj Y)
      (ρ := letterRep C _ (MonoidHom.id _)) hci (tensorPowMap q 0 ≫ f)
    exact h₁.symm.trans ((congrArg _ h₀).trans (map_zero _))
  | succ n =>
    have h₁ := contract_insertions (V := fun n => tensorPow C n ⟶ (ihom Z).obj Y) hi
      (removeLetter_letterRep _ φ) hci (removeLetter_swap_insertLetter _) hg
    have h₂ : removeLetter φ n (tensorPowMap q (n + 1) ≫ f) = 0 := by
      have h₀ : φ ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
      change insertPow φ n ≫ tensorPowMap q (n + 1) ≫ f = 0
      rw [← Category.assoc, insertPow_comp_tensorPowMap h₀, zero_comp]
    rw [h₂, map_zero, smul_zero, add_zero, h₀, map_zero] at h₁
    exact h₁.symm

/-- **Exterior powers of an extension by the unit.** -/
theorem isZero_ihom_altPow_succ (h : IsZero ((ihom (altPow C' n)).obj Y))
    (h' : IsZero ((ihom (altPow C' (n + 1))).obj Y)) :
    IsZero ((ihom (altPow C (n + 1))).obj Y) := by
  refine isZero_ihom_charPow_iff_invariants.2 fun Z f hf => ?_
  replace h := isZero_ihom_charPow_iff_invariants.1 h Z
  replace h' := isZero_ihom_charPow_iff_invariants.1 h' Z
  replace hY := hY.ihom_obj Z
  have hf' := contract_mem_invariants (V := fun n => tensorPow C n ⟶ (ihom Z).obj Y)
    (removeLetter_letterRep _ φ) hf
  refine hY.eq_zero_of_removeLetter hT h' hf ?_
  cases n with
  | zero => exact hY.eq_zero_of_invariants hT h hf' (Category.id_comp _)
  | succ n => exact hY.eq_zero_of_removeLetter hT h hf' (removeLetter_removeLetter hf)

end SatakeTheory.CoarseFunctor

end
