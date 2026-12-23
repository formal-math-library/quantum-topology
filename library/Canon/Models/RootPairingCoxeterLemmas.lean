import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Tactic.FinCases

open Submodule

noncomputable section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

theorem Base.pbwSide_isPos_reflectionPerm [CharZero R] [P.IsReduced] (b : P.Base) {i j : ι}
    (hi : b.IsPos i) (hj : j ∈ b.support) (hij : i ≠ j) :
    b.IsPos (P.reflectionPerm j i) := by
  classical
  obtain ⟨f, -, hf1, hf2⟩ := b.exists_root_eq_sum_int i
  have hfnn : 0 ≤ f := by
    rcases hf1 with h | h
    · exact h.le
    · exfalso
      have hh : b.height i = ∑ l ∈ b.support, f l := Base.height_eq_sum hf2
      have hle : ∑ l ∈ b.support, f l ≤ 0 := Finset.sum_nonpos (fun l _ => h.le l)
      have hpos : 0 < b.height i := hi
      omega
  have hex : ∃ l ∈ b.support, l ≠ j ∧ 0 < f l := by
    by_contra hne
    push Not at hne
    have hzero : ∀ l ∈ b.support, l ≠ j → f l = 0 := fun l hl hlj =>
      le_antisymm (hne l hl hlj) (hfnn l)
    have hsum : P.root i = f j • P.root j := by
      rw [hf2, Finset.sum_eq_single_of_mem j hj
        (fun l hl hlj => by rw [hzero l hl hlj, zero_smul])]
    have hdep : ¬ LinearIndependent R ![P.root i, P.root j] := by
      rw [LinearIndependent.pair_iff]
      intro H
      have H1 := H 1 (-(f j : R)) (by
        rw [hsum, one_smul, neg_smul, Int.cast_smul_eq_zsmul R, add_neg_cancel])
      exact one_ne_zero H1.1
    rcases IsReduced.eq_or_eq_neg (P := P) i j hdep with h | h
    · exact hij (P.root.injective h)
    · have h' : P.root i = ∑ l ∈ b.support, (-(Pi.single j 1 : ι → ℤ)) l • P.root l := by
        rw [Finset.sum_eq_single_of_mem j hj
          (fun l _ hlj => by
            simp only [Pi.neg_apply, ne_eq, hlj, not_false_eq_true, Pi.single_eq_of_ne,
              neg_zero, zero_smul])]
        simp only [h, Pi.neg_apply, Pi.single_eq_same, Int.reduceNeg, neg_smul, one_smul]
      have hh := Base.height_eq_sum h'
      rw [Finset.sum_eq_single_of_mem j hj
        (fun l _ hlj => by
          simp only [Pi.neg_apply, ne_eq, hlj, not_false_eq_true, Pi.single_eq_of_ne,
            neg_zero])] at hh
      have hpos : 0 < b.height i := hi
      rw [hh] at hpos
      simp only [Pi.neg_apply, Pi.single_eq_same, Int.reduceNeg, Int.neg_pos,
        Int.reduceLT] at hpos
  obtain ⟨l, hl, hlj, hfl⟩ := hex
  obtain ⟨g, -, hg1, hg2⟩ := b.exists_root_eq_sum_int (P.reflectionPerm j i)
  have hroot : P.root (P.reflectionPerm j i) = P.root i - P.pairing i j • P.root j := by
    rw [root_reflectionPerm, reflection_apply_root]
  have hcoef : ((g l : ℤ) : R) = (f l : R) := by
    have H := (linearIndepOn_finset_iff.mp b.linearIndepOn_root)
      (fun m => (g m : R) - (f m : R) + if m = j then P.pairing i j else 0) ?_ l hl
    · simp only [if_neg hlj, add_zero] at H
      exact sub_eq_zero.mp H
    · simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
        zero_smul, Finset.sum_ite_eq', if_pos hj, Int.cast_smul_eq_zsmul]
      rw [← hg2, ← hf2, hroot]
      abel
  have hgl : g l = f l := Int.cast_injective hcoef
  rw [Base.isPos_iff', Base.height_eq_sum hg2]
  rcases hg1 with h | h
  · exact Finset.sum_nonneg (fun m _ => h.le m)
  · exfalso
    have h1 : g l ≤ 0 := h.le l
    omega

theorem pbwSide_perm_ofIdx_mul (c : ι) (g : P.weylGroup) (x : ι) :
    P.weylGroupToPerm (weylGroup.ofIdx P c * g) x =
      P.reflectionPerm c (P.weylGroupToPerm g x) := by
  rw [map_mul, Equiv.Perm.mul_apply]
  rfl

theorem pbwSide_perm_mul_ofIdx (c : ι) (g : P.weylGroup) (x : ι) :
    P.weylGroupToPerm (g * weylGroup.ofIdx P c) x =
      P.weylGroupToPerm g (P.reflectionPerm c x) := by
  rw [map_mul, Equiv.Perm.mul_apply]
  rfl

theorem pbwSide_ofIdx_mul_self (c : ι) :
    weylGroup.ofIdx P c * weylGroup.ofIdx P c = 1 := by
  have h : (weylGroup.ofIdx P c)⁻¹ = weylGroup.ofIdx P c :=
    Subtype.ext (Equiv.reflection_inv P c)
  exact mul_eq_one_iff_eq_inv.mpr h.symm

theorem pbwSide_ofIdx_reflectionPerm (i j : ι) :
    weylGroup.ofIdx P (P.reflectionPerm j i) =
      weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
  apply Subtype.ext
  apply Equiv.weightHom_injective P
  show RootPairing.Equiv.weightHom P (RootPairing.Equiv.reflection P (P.reflectionPerm j i)) =
    RootPairing.Equiv.weightHom P ((RootPairing.Equiv.reflection P j *
      RootPairing.Equiv.reflection P i * RootPairing.Equiv.reflection P j : P.Aut))
  rw [map_mul, map_mul]
  simp only [Equiv.weightHom_apply, Equiv.reflection_weightEquiv]
  exact reflection_reflectionPerm (P := P) (i := i) (j := j)

theorem pbwSide_conj (u : List ι) (j : ι) :
    weylGroup.ofIdx P (P.weylGroupToPerm (u.map (weylGroup.ofIdx P)).prod j) *
        (u.map (weylGroup.ofIdx P)).prod =
      (u.map (weylGroup.ofIdx P)).prod * weylGroup.ofIdx P j := by
  induction u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, MonoidHom.domRestrict_apply, OneMemClass.coe_one,
      Equiv.indexHom_apply, Equiv.toHom_one, Hom.indexEquiv_one, Equiv.refl_apply, mul_one,
      one_mul]
  | cons c u ih =>
    rw [List.map_cons, List.prod_cons, pbwSide_perm_ofIdx_mul, pbwSide_ofIdx_reflectionPerm]
    simp only [mul_assoc]
    rw [← mul_assoc (weylGroup.ofIdx P c) (weylGroup.ofIdx P c), pbwSide_ofIdx_mul_self,
      one_mul, ih]

theorem Base.pbwSide_not_isPos_of_root_eq_neg [CharZero R] (b : P.Base) {k l : ι}
    (h : P.root k = -P.root l) (hl : b.IsPos l) : ¬ b.IsPos k := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int l
  have hk : P.root k = ∑ m ∈ b.support, (-f) m • P.root m := by
    rw [h, hf]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  have h1 := Base.height_eq_sum hk
  have h2 := Base.height_eq_sum hf
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h1
  intro hk'
  have a1 : 0 < b.height k := hk'
  have a2 : 0 < b.height l := hl
  omega

theorem Base.pbwSide_exchange [CharZero R] [P.IsReduced] (b : P.Base) (u : List ι)
    (hu : ∀ i ∈ u, i ∈ b.support) {j : ι} (hj : j ∈ b.support)
    (hneg : ¬ b.IsPos (P.weylGroupToPerm (u.map (weylGroup.ofIdx P)).prod j)) :
    ∃ u' : List ι, (∀ i ∈ u', i ∈ b.support) ∧
      (u'.map (weylGroup.ofIdx P)).prod = (u.map (weylGroup.ofIdx P)).prod * weylGroup.ofIdx P j ∧
      u'.length + 1 = u.length := by
  induction u with
  | nil =>
    exfalso
    apply hneg
    simpa only [List.map_nil, List.prod_nil, MonoidHom.domRestrict_apply, OneMemClass.coe_one,
      Equiv.indexHom_apply, Equiv.toHom_one, Hom.indexEquiv_one, Equiv.refl_apply] using
      Base.isPos_of_mem_support hj
  | cons c u ih =>
    have hc : c ∈ b.support := hu c (by simp only [List.mem_cons, true_or])
    have hu' : ∀ i ∈ u, i ∈ b.support := fun i hi => hu i (by
      simp only [List.mem_cons, hi, or_true])
    rw [List.map_cons, List.prod_cons, pbwSide_perm_ofIdx_mul] at hneg
    by_cases hpos : b.IsPos (P.weylGroupToPerm (u.map (weylGroup.ofIdx P)).prod j)
    · have hjc : P.weylGroupToPerm (u.map (weylGroup.ofIdx P)).prod j = c := by
        by_contra hne
        exact hneg (b.pbwSide_isPos_reflectionPerm hpos hc hne)
      refine ⟨u, hu', ?_, by simp only [List.length_cons]⟩
      have hconj := pbwSide_conj (P := P) u j
      rw [hjc] at hconj
      rw [List.map_cons, List.prod_cons, hconj, mul_assoc, pbwSide_ofIdx_mul_self, mul_one]
    · obtain ⟨u₀, hu₀, hprod, hlen⟩ := ih hu' hpos
      refine ⟨c :: u₀, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hc
        · exact hu₀ i hi
      · rw [List.map_cons, List.prod_cons, hprod, List.map_cons, List.prod_cons, mul_assoc]
      · simp only [List.length_cons, hlen]

theorem Base.pbwSide_ncard_mul_le [CharZero R] [P.IsReduced] [Finite ι] (b : P.Base) {j : ι}
    (hj : j ∈ b.support) (g : P.weylGroup) :
    {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P j * g) i)}.ncard ≤
      {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)}.ncard + 1 := by
  have hsub : {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P j * g) i)} ⊆
      insert ((P.weylGroupToPerm g).symm j)
        {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)} := by
    rintro i ⟨hi, hni⟩
    rw [pbwSide_perm_ofIdx_mul] at hni
    by_cases hgi : b.IsPos (P.weylGroupToPerm g i)
    · by_cases hgj : P.weylGroupToPerm g i = j
      · refine Set.mem_insert_iff.mpr (Or.inl ?_)
        rw [← hgj, Equiv.symm_apply_apply]
      · exact absurd (b.pbwSide_isPos_reflectionPerm hgi hj hgj) hni
    · exact Set.mem_insert_of_mem _ ⟨hi, hgi⟩
  calc _ ≤ (insert ((P.weylGroupToPerm g).symm j)
          {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ _ := Set.ncard_insert_le _ _

theorem Base.pbwSide_ncard_mul_ofIdx_le [CharZero R] [P.IsReduced] [Finite ι] (b : P.Base)
    {j : ι} (hj : j ∈ b.support) (g : P.weylGroup) :
    {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm (g * weylGroup.ofIdx P j) i)}.ncard ≤
      {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)}.ncard + 1 := by
  have hsub : {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm (g * weylGroup.ofIdx P j) i)} ⊆
      insert j (P.reflectionPerm j '' {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)}) := by
    rintro i ⟨hi, hni⟩
    rw [pbwSide_perm_mul_ofIdx] at hni
    by_cases hij : i = j
    · exact Set.mem_insert_iff.mpr (Or.inl hij)
    · refine Set.mem_insert_of_mem _ ⟨P.reflectionPerm j i, ⟨?_, hni⟩, ?_⟩
      · exact b.pbwSide_isPos_reflectionPerm hi hj hij
      · exact reflectionPerm_self P j i
  calc _ ≤ (insert j (P.reflectionPerm j ''
          {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)})).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (P.reflectionPerm j '' {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)}).ncard + 1 :=
        Set.ncard_insert_le _ _
    _ = _ := by rw [Set.ncard_image_of_injective _ (P.reflectionPerm j).injective]

theorem pbwSide_root_reflectionPerm_self (g : P.weylGroup) (j : ι) :
    P.root (P.weylGroupToPerm g (P.reflectionPerm j j)) = -P.root (P.weylGroupToPerm g j) := by
  rw [← weylGroup_apply_root, ← weylGroup_apply_root, root_reflectionPerm,
    reflection_apply_self, smul_neg]

theorem Base.pbwSide_ncard_lt_mul_ofIdx [CharZero R] [P.IsReduced] [Finite ι] (b : P.Base)
    {j : ι} (hj : j ∈ b.support) (g : P.weylGroup) (hg : b.IsPos (P.weylGroupToPerm g j)) :
    {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)}.ncard + 1 ≤
      {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm (g * weylGroup.ofIdx P j) i)}.ncard := by
  have hjpos : b.IsPos j := Base.isPos_of_mem_support hj
  have hjj : ¬ b.IsPos (P.reflectionPerm j j) := by
    apply b.pbwSide_not_isPos_of_root_eq_neg _ hjpos
    rw [root_reflectionPerm, reflection_apply_self]
  have hsub : insert j (P.reflectionPerm j '' {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)})
      ⊆ {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm (g * weylGroup.ofIdx P j) i)} := by
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | ⟨k, ⟨hk, hnk⟩, rfl⟩
    · refine ⟨hjpos, ?_⟩
      rw [pbwSide_perm_mul_ofIdx]
      exact b.pbwSide_not_isPos_of_root_eq_neg (pbwSide_root_reflectionPerm_self g i) hg
    · have hkj : k ≠ j := by
        rintro rfl
        exact hnk hg
      refine ⟨b.pbwSide_isPos_reflectionPerm hk hj hkj, ?_⟩
      rw [pbwSide_perm_mul_ofIdx, reflectionPerm_self]
      exact hnk
  have hnot : j ∉ P.reflectionPerm j '' {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)} := by
    rintro ⟨k, ⟨hk, -⟩, hkj⟩
    have : k = P.reflectionPerm j j :=
      (reflectionPerm_self P j k).symm.trans (congrArg (P.reflectionPerm j) hkj)
    rw [this] at hk
    exact hjj hk
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_image_of_injective _ (P.reflectionPerm j).injective] at hcard
  exact hcard

theorem Base.pbwSide_ncard_le_card [CharZero R] [Finite ι] (b : P.Base) (g : P.weylGroup) :
    {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm g i)}.ncard ≤ Nat.card {i // b.IsPos i} := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_mono (Set.toFinite _) (fun i hi => hi.1)

theorem Base.pbwSide_ncard_prod_le [CharZero R] [P.IsReduced] [Finite ι] (b : P.Base)
    (v : List ι) (hv : ∀ i ∈ v, i ∈ b.support) :
    {i | b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm (v.map (weylGroup.ofIdx P)).prod i)}.ncard ≤
      v.length := by
  induction v with
  | nil =>
    simp only [List.map_nil, List.prod_nil, MonoidHom.domRestrict_apply, OneMemClass.coe_one,
      Equiv.indexHom_apply, Equiv.toHom_one, Hom.indexEquiv_one, Equiv.refl_apply, and_not_self,
      Set.ofPred_false, Set.ncard_empty, List.length_nil, Std.le_refl]
  | cons j v ih =>
    have hj : j ∈ b.support := hv j (by simp only [List.mem_cons, true_or])
    have hv' : ∀ i ∈ v, i ∈ b.support := fun i hi => hv i (by
      simp only [List.mem_cons, hi, or_true])
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact (b.pbwSide_ncard_mul_le hj _).trans (Nat.add_le_add_right (ih hv') 1)

theorem Base.pbwSide_exists_short [CharZero R] [P.IsReduced] [Finite ι] (b : P.Base)
    (v : List ι) (hv : ∀ i ∈ v, i ∈ b.support) :
    ∃ u : List ι, (∀ i ∈ u, i ∈ b.support) ∧
      (u.map (weylGroup.ofIdx P)).prod = (v.map (weylGroup.ofIdx P)).prod ∧
      u.length ≤ {i | b.IsPos i ∧
        ¬ b.IsPos (P.weylGroupToPerm (v.map (weylGroup.ofIdx P)).prod i)}.ncard := by
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨[], by simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true], rfl, ?_⟩
    simp only [List.length_nil, List.map_nil, List.prod_nil, MonoidHom.domRestrict_apply,
      OneMemClass.coe_one, Equiv.indexHom_apply, Equiv.toHom_one, Hom.indexEquiv_one,
      Equiv.refl_apply, and_not_self, Set.ofPred_false, Set.ncard_empty, Std.le_refl]
  | append_singleton v j ih =>
    have hj : j ∈ b.support := hv j (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true])
    have hv' : ∀ i ∈ v, i ∈ b.support := fun i hi => hv i (by
      simp only [List.mem_append, hi, List.mem_cons, List.not_mem_nil, or_false, true_or])
    obtain ⟨u, hu, hprod, hlen⟩ := ih hv'
    have hsplit : ((v ++ [j]).map (weylGroup.ofIdx P)).prod =
        (v.map (weylGroup.ofIdx P)).prod * weylGroup.ofIdx P j := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one]
    rw [hsplit]
    by_cases hpos : b.IsPos (P.weylGroupToPerm (v.map (weylGroup.ofIdx P)).prod j)
    · refine ⟨u ++ [j], ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hu i hi
        · rw [List.mem_singleton.mp hi]
          exact hj
      · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, hprod,
          List.prod_cons, List.prod_nil, mul_one]
      · have := b.pbwSide_ncard_lt_mul_ofIdx hj _ hpos
        simp only [List.length_append, List.length_singleton]
        omega
    · rw [← hprod] at hpos
      obtain ⟨u', hu', hprod', hlen'⟩ := b.pbwSide_exchange u hu hj hpos
      refine ⟨u', hu', by rw [hprod', hprod], ?_⟩
      have h2 := b.pbwSide_ncard_mul_ofIdx_le hj
        ((v.map (weylGroup.ofIdx P)).prod * weylGroup.ofIdx P j)
      rw [mul_assoc, pbwSide_ofIdx_mul_self, mul_one] at h2
      omega

end RootPairing

end
