/-
Independent elements of order two given by s-simple categories.
-/
import Canon.Lemmas.TensorCat.SymplecticLevel.WittClasses
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicSuperization
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicUnique
import Canon.Lemmas.TensorCat.WittGroup.SSimpleFactor
import Canon.TensorCat.SSimple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-!
# Independent torsion classes of completely anisotropic s-simple categories

* `TensorCat.exists_independent_seq`: an infinite abelian group of exponent two contains an
  independent sequence of non-trivial elements.
* `TensorCat.SymplecticLevel.exists_anisotropic_selfReverse_family`: slightly degenerate
  completely anisotropic categories equivalent to their reverses, separated by the signature
  characters.
* `TensorCat.SymplecticLevel.exists_independent_of_involutions`: the classes of order at most two of
  completely anisotropic s-simple categories generate a group with an independent sequence.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat

universe u

/-- An infinite abelian group of exponent two contains an independent sequence. -/
theorem exists_independent_seq {A : Type u} [CommGroup A] [Infinite A] (h2 : ∀ a : A, a ^ 2 = 1) :
    ∃ x : ℕ → A, (∀ i, x i ≠ 1) ∧ ∀ (n : ℕ) (m : Fin n → ℤ),
      (List.ofFn fun i : Fin n => x i ^ m i).prod = 1 → ∀ i : Fin n, x i ^ m i = 1 := by
  classical
  have hfin : ∀ s : Finset A, ((Subgroup.closure (s : Set A) : Subgroup A) : Set A).Finite := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert y s _ ih =>
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union,
        ← Subgroup.zpowers_eq_closure, Subgroup.mul_normal]
      exact Set.Finite.mul (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h2 y⟩).finite_zpowers ih
  have hex : ∀ s : Finset A, ∃ y, y ∉ Subgroup.closure (s : Set A) := fun s =>
    (hfin s).exists_notMem
  choose pick hpick using hex
  let S : ℕ → Finset A := fun n => Nat.rec ∅ (fun _ s => insert (pick s) s) n
  have hmem : ∀ {i j : ℕ}, i < j → pick (S i) ∈ S j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      change pick (S i) ∈ insert (pick (S j)) (S j)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
      · exact Finset.mem_insert_of_mem (ih h)
      · exact Finset.mem_insert_self _ _
  refine ⟨fun i => pick (S i), fun i h => ?_, fun n m hprod => ?_⟩
  · refine hpick (S i) ?_
    rw [show pick (S i) = 1 from h]
    exact Subgroup.one_mem _
  rw [List.prod_ofFn] at hprod
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  let bad : Finset (Fin n) := Finset.univ.filter fun i => pick (S i) ^ m i ≠ 1
  have hbad : bad.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  let i := bad.max' hbad
  have hi : pick (S i) ^ m i ≠ 1 := (Finset.mem_filter.1 (bad.max'_mem hbad)).2
  have hodd : pick (S i) ^ m i = pick (S i) := by
    rcases Int.even_or_odd' (m i) with ⟨q, hq | hq⟩
    · exact absurd (by rw [hq, zpow_mul, zpow_two, ← sq, h2, one_zpow]) hi
    · rw [hq, zpow_add, zpow_mul, zpow_two, ← sq, h2, one_zpow, one_mul, zpow_one]
  have hrest : ∏ j ∈ Finset.univ.erase i, pick (S j) ^ m j ∈
      Subgroup.closure (SetLike.coe (S i)) := by
    refine Subgroup.prod_mem _ fun j hj => ?_
    by_cases hjb : j ∈ bad
    · have hlt : j < i := lt_of_le_of_ne (bad.le_max' j hjb) (Finset.mem_erase.1 hj).1
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (hmem hlt)) _
    · rw [show pick (S j) ^ m j = 1 by simpa [bad] using hjb]
      exact Subgroup.one_mem _
  apply hpick (S i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hodd] at hprod
  rw [eq_inv_of_mul_eq_one_left hprod]
  exact Subgroup.inv_mem _ hrest

namespace SymplecticLevel

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful

/-- Completely anisotropic slightly degenerate categories equivalent to their reverses, with
signature characters separating any finitely many of them. -/
theorem exists_anisotropic_selfReverse_family :
    ∃ D : ℕ → SuperBraidedFusionCat.{0, 0} ℂ,
      (∀ i, IsCompletelyAnisotropic ℂ (D i).Obj ∧
        IsBraidedEquivalent ℂ (D i).Obj (RevBraided (D i).Obj)) ∧
      ∀ (S : Finset ℕ), ∀ j ∈ S, ∃ τ : ℂ ≃+* ℂ,
        sqrtSign (τ.trans τ) (FPdimCat ℂ (D j).Obj) = -1 ∧
          ∀ i ∈ S, i ≠ j → sqrtSign (τ.trans τ) (FPdimCat ℂ (D i).Obj) = 1 := by
  obtain ⟨C, hrev, hsep⟩ := exists_selfReverse_family
  have key : ∀ i, ∃ D₀ : SuperBraidedFusionCat.{0, 0} ℂ,
      (IsCompletelyAnisotropic ℂ D₀.Obj ∧
        IsBraidedEquivalent ℂ D₀.Obj (RevBraided D₀.Obj)) ∧
      ∀ τ : ℂ ≃+* ℂ, sqrtSign (τ.trans τ) (FPdimCat ℂ D₀.Obj) =
        sqrtSign (τ.trans τ) (FPdimCat ℂ (C i).Obj) := by
    intro i
    obtain ⟨A, hW, hA⟩ := exists_isWittEquivalent_isCompletelyAnisotropic (k := ℂ)
      (inferInstance : IsFusion ℂ (C i).Obj)
      (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj (C i))
    have hAC : NondegenerateBraidedFusionCat.wittClass (C i) =
        NondegenerateBraidedFusionCat.wittClass A :=
      NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.2 hW
    have hC : NondegenerateBraidedFusionCat.wittClass (C i) =
        NondegenerateBraidedFusionCat.wittClass (C i).reverse :=
      NondegenerateBraidedFusionCat.wittClass_eq_of_isBraidedEquivalent (hrev i)
    have hAA : NondegenerateBraidedFusionCat.wittClass A =
        NondegenerateBraidedFusionCat.wittClass A.reverse := by
      rw [NondegenerateBraidedFusionCat.wittClass_reverse, ← hAC,
        ← NondegenerateBraidedFusionCat.wittClass_reverse]
      exact hC
    have hM := NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj A
    have hA' : ∀ (E : A.Obj) [MonObj E], IsCondensable ℂ E → Nonempty (E ≅ 𝟙_ A.Obj) :=
      fun E _ hE => ⟨(hA E hE).choose⟩
    have hArev : IsBraidedEquivalent ℂ A.Obj (RevBraided A.Obj) :=
      isBraidedEquivalent_of_isWittEquivalent_of_anisotropic inferInstance inferInstance hM
        (RevBraided.hasTrivialMugerCenter_iff.2 hM) hA'
        (fun E _ hE => forall_isCondensable_iso_unit_revBraided hA' E hE)
        (NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.1 hAA)
    obtain ⟨D₀, -, h2, h3, h4⟩ := hA.exists_superBraided_selfReverse hM hArev
    refine ⟨D₀, ⟨h2, h3⟩, fun τ => ?_⟩
    rw [sqrtSign_FPdimCat_eq_of_isWittEquivalent hW]
    have h2pos : (0 : ℚ) < 2 := two_pos
    rcases h4 with h | h
    · rw [h, show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num,
        sqrtSign_mul' _ (by norm_num) (isTotallyPositiveB_FPdimCat ℂ A.Obj),
        sqrtSign_ratCast τ h2pos, one_mul]
    · rw [h, show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num,
        sqrtSign_mul' _ (by norm_num) (isTotallyPositiveB_FPdimCat ℂ D₀.Obj),
        sqrtSign_ratCast τ h2pos, one_mul]
  choose D hD hDs using key
  refine ⟨D, hD, fun S j hj => ?_⟩
  obtain ⟨τ, h1, h2⟩ := hsep S j hj
  exact ⟨τ, by rw [hDs]; exact h1, fun i hi hne => by rw [hDs]; exact h2 i hi hne⟩

/-- The super Witt group is commutative. -/
theorem superWittGroup_mul_comm (a b : SuperWittGroup.{0, 0} ℂ) : a * b = b * a := by
  obtain ⟨C, rfl⟩ := SuperBraidedFusionCat.of_surjective a
  obtain ⟨D, rfl⟩ := SuperBraidedFusionCat.of_surjective b
  obtain ⟨P, hP⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct C D
  rw [← SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct hP,
    ← SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct
      (SuperBraidedFusionCat.isSuperTensorProduct_comm hP)]

/-- **An independent sequence.** If a set of involutions of the super Witt group contains, for
every character that is trivial on pointed categories and `-1` on a completely anisotropic
category equivalent to its reverse, an element where the character is `-1`, the group it
generates contains an independent sequence. -/
theorem exists_independent_of_involutions (Y : Set (SuperWittGroup.{0, 0} ℂ))
    (hY2 : ∀ y ∈ Y, y ^ 2 = 1)
    (hY : ∀ χ : SuperWittGroup.{0, 0} ℂ →* ℤˣ,
      (∀ P : SuperBraidedFusionCat.{0, 0} ℂ, IsPointed P.Obj → χ (PresentedGroup.of P) = 1) →
      ∀ D : SuperBraidedFusionCat.{0, 0} ℂ, IsCompletelyAnisotropic ℂ D.Obj →
        IsBraidedEquivalent ℂ D.Obj (RevBraided D.Obj) → χ (PresentedGroup.of D) = -1 →
          ∃ y ∈ Y, χ y = -1) :
    ∃ x : ℕ → SuperWittGroup.{0, 0} ℂ, (∀ i, x i ∈ Subgroup.closure Y) ∧ (∀ i, x i ≠ 1) ∧
      ∀ (n : ℕ) (m : Fin n → ℤ), (List.ofFn fun i : Fin n => x i ^ m i).prod = 1 →
        ∀ i : Fin n, x i ^ m i = 1 := by
  classical
  let H := Subgroup.closure Y
  let _ : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b => Subtype.ext (superWittGroup_mul_comm a.1 b.1) }
  have hH2 : ∀ a : H, a ^ 2 = 1 := by
    rintro ⟨a, ha⟩
    apply Subtype.ext
    change a ^ 2 = 1
    induction ha using Subgroup.closure_induction with
    | mem y hy => exact hY2 y hy
    | one => exact one_pow 2
    | mul a b _ _ ha hb =>
      rw [Commute.mul_pow (superWittGroup_mul_comm a b), ha, hb, one_mul]
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  have : Infinite H := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨D, hD, hsep⟩ := exists_anisotropic_selfReverse_family
    let N := Nat.card (H → ℤˣ)
    choose τ hτ hτ' using fun j : Fin (N + 1) => hsep (Finset.range (N + 1)) j
      (Finset.mem_range.2 j.isLt)
    choose χ hχ hχp using fun j : Fin (N + 1) => exists_hom_superWittGroup_sqrtSign (τ j)
    have hneg : ∀ j, χ j (PresentedGroup.of (D j)) = -1 := fun j => by
      rw [hχ, hτ]
      rfl
    have hpos : ∀ j l : Fin (N + 1), j ≠ l → χ l (PresentedGroup.of (D j)) = 1 := fun j l h => by
      rw [hχ, hτ' l j (Finset.mem_range.2 j.isLt) fun e => h (Fin.ext e)]
      rfl
    have hinj : Function.Injective fun j : Fin (N + 1) => fun a : H => χ j a := by
      intro j l hjl
      by_contra hne
      obtain ⟨y, hy, hy'⟩ := hY (χ j * χ l)
        (fun P hP => by rw [MonoidHom.mul_apply, hχp j P hP, hχp l P hP, one_mul])
        (D j) (hD j).1 (hD j).2
        (by rw [MonoidHom.mul_apply, hneg j, hpos j l hne, mul_one])
      have e : χ j y = χ l y := congrFun hjl ⟨y, Subgroup.subset_closure hy⟩
      rw [MonoidHom.mul_apply, e, Int.units_mul_self] at hy'
      exact absurd hy' (by decide)
    have h := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_fin] at h
    omega
  obtain ⟨x, hx1, hx⟩ := exists_independent_seq (A := H) hH2
  refine ⟨fun i => x i, fun i => (x i).2, fun i h => hx1 i (Subtype.ext h), fun n m hm i => ?_⟩
  have h : (List.ofFn fun i : Fin n => x i ^ m i).prod = 1 := by
    apply Subtype.ext
    rw [Subgroup.val_list_prod, List.map_ofFn]
    exact hm
  exact congrArg Subtype.val (hx n m h i)

end SymplecticLevel

end TensorCat
