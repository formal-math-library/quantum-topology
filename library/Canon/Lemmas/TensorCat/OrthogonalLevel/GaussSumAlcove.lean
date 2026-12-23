/-
The Gauss sum over the Weyl alcove of type `B`.
-/
import Canon.Lemmas.RootSystem.TypeB.SinProduct
import Canon.Lemmas.TensorCat.OrthogonalLevel.GaussSumSines

/-!
# The Gauss sum over the Weyl alcove of type `B`

For a weight `x` of `so(2n + 1)` let `L` be twice the vector of the orthogonal coordinates of
`x + ρ`.  The weights of the Weyl alcove at `2κ` are given by the vectors `L` with decreasing
positive entries of the same parity and `L 0 + L 1 < 2κ`.  The reflection of `L 0` in `κ` permutes
them.  It changes the summand `exp (πi |L|² / 4κ) S(L)²` of the Gauss sum by the sign
`(-1) ^ (L 0 + κ)`.  So the sum is twice that over the vectors with entries of the parity of `κ`
between `0` and `κ`.

## Main results

* `TensorCat.OrthogonalLevel.bijOn_weightCoord`: the alcove in coordinates.
* `TensorCat.OrthogonalLevel.finsum_isLevelPoint_eq`: the sum over the alcove is folded.
* `TensorCat.OrthogonalLevel.exists_pos_finsum_alcove_eq`: the phase of the Gauss sum.
-/

open Finset
open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.CartanDatum.FiniteTypes
open FarTopology.ConformalBlocks.Skein (shiftedTerm)
open Metaplectic (typeBSineProduct)

namespace TensorCat.OrthogonalLevel

variable {n κ : ℕ}

/-- The Weyl alcove of type `B` at `2κ` in coordinates. -/
theorem mem_alcove_typeB_iff (x : Fin (n + 2) → ℤ) :
    x ∈ (typeB (n + 2)).alcove ((typeB (n + 2)).lacingNumber * κ) ↔
      (∀ i, 0 ≤ x i) ∧ weightCoord (x + (typeB (n + 2)).rho) 0 +
        weightCoord (x + (typeB (n + 2)).rho) 1 < 2 * κ := by
  rw [alcove, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by rw [lacingNumber_typeB]; norm_num : 0 < _)]
  simp only [alcoveOf, Set.mem_ofPred_eq, isFiniteType_typeB, isIndecomposable_typeB, true_and,
    IsDominant, ← corootPairing_highestRoot_typeB, mul_lt_mul_iff_right₀ (zero_lt_two' ℤ)]

/-- The vectors `L` of the weights of the Weyl alcove at `2κ`. -/
structure IsLevelPoint (κ : ℕ) (L : Fin (n + 2) → ℤ) : Prop where
  strictAnti : StrictAnti L
  pos : ∀ a, 0 < L a
  add_lt : L 0 + L 1 < 2 * κ
  dvd : ∀ a, 2 ∣ L 0 - L a

/-- The weights of the Weyl alcove correspond to the vectors `L`. -/
theorem bijOn_weightCoord (n κ : ℕ) :
    Set.BijOn (fun x : Fin (n + 2) → ℤ => weightCoord (x + (typeB (n + 2)).rho))
      ((typeB (n + 2)).alcove ((typeB (n + 2)).lacingNumber * κ)) {L | IsLevelPoint κ L} := by
  refine ⟨fun x hx => ?_, fun x _ y _ h => add_left_injective _ (weightCoord_injective h),
    fun L hL => ?_⟩
  · obtain ⟨hpos, hlt⟩ := (mem_alcove_typeB_iff x).1 hx
    change IsLevelPoint κ (weightCoord (x + (typeB (n + 2)).rho))
    set L := weightCoord (x + (typeB (n + 2)).rho)
    have hsucc : ∀ i : Fin (n + 1), L i.castSucc = 2 * (x i.castSucc + 1) + L i.succ := fun i =>
      weightCoord_eq_add _ i.castSucc i.succ (by simp)
    have hlast : L (Fin.last (n + 1)) = x (Fin.last (n + 1)) + 1 :=
      weightCoord_last _ _ (by simp)
    have hanti : StrictAnti L := Fin.strictAnti_iff_succ_lt.2 fun i => by
      have := hsucc i
      have := hpos i.castSucc
      omega
    refine ⟨hanti, fun a => ?_, hlt, fun a => ?_⟩
    · have := hanti.antitone (Fin.le_last a)
      have := hpos (Fin.last (n + 1))
      omega
    · induction a using Fin.induction with
      | zero => simp
      | succ i ih =>
        have := hsucc i
        omega
  · let x : Fin (n + 2) → ℤ := Fin.lastCases (L (Fin.last (n + 1)) - 1)
      fun i => (L i.castSucc - L i.succ) / 2 - 1
    have hsucc : ∀ i : Fin (n + 1), x i.castSucc = (L i.castSucc - L i.succ) / 2 - 1 := fun i => by
      simp [x]
    have hlast : x (Fin.last (n + 1)) = L (Fin.last (n + 1)) - 1 := by simp [x]
    have hx : weightCoord (x + (typeB (n + 2)).rho) = L := by
      funext a
      induction a using Fin.reverseInduction with
      | last =>
        rw [weightCoord_last _ _ (by simp), Pi.add_apply, hlast]
        simp [rho]
      | cast i ih =>
        have := hL.dvd i.castSucc
        have := hL.dvd i.succ
        rw [weightCoord_eq_add _ i.castSucc i.succ (by simp), ih, Pi.add_apply, hsucc]
        simp only [rho]
        omega
    refine ⟨x, (mem_alcove_typeB_iff x).2 ⟨fun i => ?_, hx ▸ hL.add_lt⟩, hx⟩
    induction i using Fin.lastCases with
    | last =>
      have := hL.pos (Fin.last (n + 1))
      omega
    | cast i =>
      have := hL.dvd i.castSucc
      have := hL.dvd i.succ
      have := hL.strictAnti (Fin.castSucc_lt_succ (i := i))
      rw [hsucc]
      omega

/-- There are finitely many vectors `L`. -/
theorem finite_isLevelPoint (n κ : ℕ) : {L : Fin (n + 2) → ℤ | IsLevelPoint κ L}.Finite := by
  refine (Fintype.piFinset fun _ => Ioo 0 (2 * (κ : ℤ))).finite_toSet.subset fun L hL => ?_
  refine mem_coe.2 (Fintype.mem_piFinset.2 fun a => mem_Ioo.2 ⟨hL.pos a, ?_⟩)
  have := hL.strictAnti.antitone (Fin.zero_le a)
  have := hL.pos 1
  have := hL.add_lt
  omega

/-- The reflection of the first entry in `κ` preserves the vectors `L`. -/
theorem IsLevelPoint.update {L : Fin (n + 2) → ℤ} (hL : IsLevelPoint κ L) :
    IsLevelPoint κ (Function.update L 0 (2 * κ - L 0)) := by
  have h01 : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_lt_one.ne'
  have h1 := hL.strictAnti (Fin.zero_lt_one (n := n))
  have h2 := hL.add_lt
  have h3 := hL.pos 1
  refine ⟨fun a b hab => ?_, fun a => ?_, ?_, fun a => ?_⟩
  · have hb : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
    rw [Function.update_of_ne hb]
    rcases eq_or_ne a 0 with rfl | ha
    · have := hL.strictAnti.antitone (Fin.one_le_of_ne_zero hb)
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne ha]
      exact hL.strictAnti hab
  · rcases eq_or_ne a 0 with rfl | ha
    · rw [Function.update_self]
      omega
    · rw [Function.update_of_ne ha]
      exact hL.pos a
  · rw [Function.update_self, Function.update_of_ne h01]
    omega
  · have := hL.dvd a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Function.update_self, Function.update_of_ne ha]
      omega

/-- **Folding the alcove.**  For a function that changes by the sign `(-1) ^ (L 0 + κ)` under the
reflection of the first entry in `κ`, only the vectors with entries of the parity of `κ` contribute,
and those with entries up to `κ` count twice, or once if `κ` is an entry. -/
theorem finsum_isLevelPoint_eq {F : (Fin (n + 2) → ℤ) → ℂ}
    (hF : ∀ L, IsLevelPoint κ L → F (Function.update L 0 (2 * κ - L 0)) =
      (if 2 ∣ L 0 - κ then 1 else -1) * F L) :
    ∑ᶠ L ∈ {L : Fin (n + 2) → ℤ | IsLevelPoint κ L}, F L =
      2 * ∑ t : Fin (n + 2) ↪o Fin ((κ + 1) / 2),
        (if (t 0 : ℕ) = 0 then 1 / 2 else 1) * F fun i => κ - 2 * (t i : ℕ) := by
  classical
  set S := (finite_isLevelPoint n κ).toFinset
  have hmem : ∀ {L}, L ∈ S ↔ IsLevelPoint κ L := fun {L} => Set.Finite.mem_toFinset _
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_isLevelPoint n κ)]
  let v : ℤ → ℂ := fun m => if 2 ∣ m - κ then (if m < κ then 2 else if m = κ then 1 else 0) else 0
  have hodd : ∑ L ∈ S, (1 - v (L 0)) * F L = 0 := by
    have h : ∑ L ∈ S, (1 - v (L 0)) * F L = ∑ L ∈ S, -((1 - v (L 0)) * F L) := by
      refine sum_nbij' (fun L => Function.update L 0 (2 * κ - L 0))
        (fun L => Function.update L 0 (2 * κ - L 0)) (fun L hL => hmem.2 (hmem.1 hL).update)
        (fun L hL => hmem.2 (hmem.1 hL).update) (fun L _ => by simp) (fun L _ => by simp)
        fun L hL => ?_
      rw [hF L (hmem.1 hL), Function.update_self]
      simp only [v]
      split_ifs <;> first | omega | ring
    rw [sum_neg_distrib] at h
    exact self_eq_neg.1 h
  have hsum : ∑ L ∈ S, F L = ∑ L ∈ S, v (L 0) * F L := by
    rw [← sub_eq_zero, ← sum_sub_distrib, ← hodd]
    exact sum_congr rfl fun L _ => by ring
  have hsub : ∑ L ∈ S with 2 ∣ L 0 - (κ : ℤ) ∧ L 0 ≤ (κ : ℤ), v (L 0) * F L =
      ∑ L ∈ S, v (L 0) * F L := by
    refine sum_subset (filter_subset _ _) fun L h1 h2 => ?_
    have h3 : ¬(2 ∣ L 0 - κ ∧ L 0 ≤ κ) := fun h => h2 (mem_filter.2 ⟨h1, h⟩)
    have h4 : v (L 0) = 0 := by
      simp only [v]
      split_ifs <;> first | rfl | omega
    rw [h4, zero_mul]
  rw [hsum, ← hsub, mul_sum]
  symm
  refine sum_nbij (fun t i => (κ : ℤ) - 2 * (t i : ℕ)) (fun t _ => ?_) (fun t _ t' _ h => ?_)
    (fun L hL => ?_) fun t _ => ?_
  · have hlt : ∀ i, 2 * ((t i : ℕ) : ℤ) < κ := fun i => by
      have := (t i).isLt
      omega
    have h01 := t.strictMono (Fin.zero_lt_one (n := n))
    rw [Fin.lt_def] at h01
    refine mem_filter.2 ⟨hmem.2 ⟨fun a b hab => ?_, fun a => ?_, ?_, fun a => ?_⟩, ?_, ?_⟩
    · have := t.strictMono hab
      rw [Fin.lt_def] at this
      omega
    · have := hlt a
      omega
    · omega
    · omega
    · exact ⟨-(t 0 : ℕ), by ring⟩
    · exact sub_le_self _ (by positivity)
  · refine DFunLike.ext _ _ fun i => Fin.ext ?_
    have := congrFun h i
    simp only at this
    omega
  · obtain ⟨hS, hd, hle⟩ := mem_filter.1 hL
    have hL' := hmem.1 hS
    have ht : ∀ i, ∃ k : Fin ((κ + 1) / 2), L i = κ - 2 * ((k : ℕ) : ℤ) := fun i => by
      have := hL'.dvd i
      have := hL'.strictAnti.antitone (Fin.zero_le i)
      have := hL'.pos i
      exact ⟨⟨((κ - L i) / 2).toNat, by omega⟩, by simp only; omega⟩
    choose t ht using ht
    refine ⟨OrderEmbedding.ofStrictMono t fun a b hab => ?_, mem_coe.2 (mem_univ _), ?_⟩
    · have := hL'.strictAnti hab
      rw [ht, ht] at this
      rw [Fin.lt_def]
      omega
    · funext i
      exact (ht i).symm
  · simp only [v]
    split_ifs <;> first | omega | ring

open Complex in
/-- The summand `exp (πi |L|² / 4κ) S(L)²` of the Gauss sum. -/
noncomputable def levelTerm (κ : ℕ) (L : Fin n → ℤ) : ℂ :=
  cexp (Real.pi * I * (∑ a, (L a : ℂ) ^ 2) / (4 * κ)) * (typeBSineProduct κ L : ℂ) ^ 2

open Complex in
/-- The reflection of the first entry in `κ` changes the summand by a sign. -/
theorem levelTerm_update (hκ : 0 < κ) (L : Fin (n + 1) → ℤ) :
    levelTerm κ (Function.update L 0 (2 * κ - L 0)) =
      (if 2 ∣ L 0 - κ then 1 else -1) * levelTerm κ L := by
  have hκ' : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have hS : typeBSineProduct κ (Function.update L 0 (2 * κ - L 0)) = typeBSineProduct κ L :=
    Metaplectic.typeBSineProduct_update_zero hκ.ne' (Function.update_self _ _ _)
      fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
  have hsq : ∑ a, ((Function.update L 0 (2 * κ - L 0) a : ℤ) : ℂ) ^ 2 =
      ∑ a, (L a : ℂ) ^ 2 + 4 * κ * (κ - L 0) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Function.update_self]
    simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
    push_cast
    ring
  have hexp : cexp (Real.pi * I * (4 * κ * (κ - L 0)) / (4 * κ)) =
      if 2 ∣ L 0 - κ then 1 else -1 := by
    rw [show Real.pi * I * (4 * κ * (κ - L 0)) / (4 * κ) = ((κ - L 0 : ℤ) : ℂ) * (Real.pi * I) by
      push_cast; field_simp, exp_int_mul, exp_pi_mul_I]
    split_ifs with h
    · exact Even.neg_one_zpow (by rw [← Int.neg_sub, even_neg, even_iff_two_dvd]; exact h)
    · exact Odd.neg_one_zpow (by
        rw [← Int.neg_sub, odd_neg, ← Int.not_even_iff_odd, even_iff_two_dvd]; exact h)
  rw [levelTerm, levelTerm, hS, hsq, mul_add, add_div, exp_add, hexp]
  ring

open Complex in
/-- **The phase of the Gauss sum over the Weyl alcove of type `B`.**  With `N = n + 2` it is
`exp (πi (N (2N + 1) / 4 - N (4N² - 1) / 6κ))`. -/
theorem exists_pos_finsum_alcove_eq (hκ : 2 * n + 3 ≤ κ) : ∃ R : ℝ, 0 < R ∧
    ∑ᶠ x ∈ (typeB (n + 2)).alcove ((typeB (n + 2)).lacingNumber * κ),
      levelTerm κ (weightCoord (x + (typeB (n + 2)).rho)) =
    R * cexp (Real.pi * I * ((n + 2 : ℕ) * (2 * ((n + 2 : ℕ) : ℂ) + 1) / 4 -
      (n + 2 : ℕ) * (4 * ((n + 2 : ℕ) : ℂ) ^ 2 - 1) / (6 * κ))) := by
  have hκ0 : 0 < κ := by omega
  obtain ⟨R, hR, h⟩ := exists_pos_sum_orderEmbedding_eq (n := n + 2) hκ0 (by omega)
  refine ⟨2 * R, by positivity, ?_⟩
  rw [finsum_mem_eq_of_bijOn _ (bijOn_weightCoord n κ) (g := levelTerm κ) fun _ _ => rfl,
    finsum_isLevelPoint_eq fun L _ => levelTerm_update hκ0 L]
  push_cast at h ⊢
  rw [mul_assoc, ← h]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [levelTerm, ← mul_assoc]
  congr 1
  have h1 : ∀ i : Fin (n + 1), (if (t i.succ : ℕ) = 0 then (1 / 2 : ℂ) else 1) = 1 := fun i =>
    if_neg (Nat.ne_zero_of_lt (Fin.lt_def.1 (t.strictMono i.succ_pos)))
  rw [prod_mul_distrib, Fin.prod_univ_succ, prod_congr rfl fun i _ => h1 i, prod_const_one, mul_one]
  simp only [shiftedTerm]
  rw [← exp_sum, ← sum_div, ← mul_sum]
  congr 4
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

end TensorCat.OrthogonalLevel
