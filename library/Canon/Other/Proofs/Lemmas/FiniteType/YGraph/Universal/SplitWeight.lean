import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitCentraliser

/-!
# Iterated commutators as insertions on more strands

A braid in the term `r` of the lower central series of the pure braids, minus one, lifts with
weight `r`, and products add the weights. So insertions of weight `w` give insertion brackets of
`w` places.

## Main results

* `Canon.BraidGroup.of_sub_one_mem_liftable`: the lift.
* `Canon.BraidGroup.classMap_mem_span_insertionBrackets`: insertions of weight `w` give insertion
  brackets of `w` places.
* `Canon.BraidGroup.respectsWeight`: so they lie in the step `w` of the Y-graph filtration.
-/

noncomputable section

namespace Canon.BraidGroup

open MonoidAlgebra
open scoped commutatorElement

variable {n N r : ℕ}

/-- Conjugation by a pure braid changes an insertion product by one weight more. -/
theorem conj_sub_mem_liftable {A : BraidGroup n} (hA : toPerm A = 1) :
    ∀ {r : ℕ} {y : MonoidAlgebra ℚ (BraidGroup n)}, y ∈ pureInsertionSpan n r →
      of ℚ _ A * y * of ℚ _ A⁻¹ - y ∈ liftable n (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, g, hp, rfl⟩ := hy
      rw [insertionProduct, List.ofFn_zero, List.prod_nil, mul_one, ← map_mul, ← map_mul,
        show of ℚ _ (A * p * A⁻¹) - of ℚ _ p = (of ℚ _ ⁅A, p⁆ - 1) * of ℚ _ p by
          rw [sub_mul, one_mul, ← map_mul]; simp [commutatorElement_def, mul_assoc]]
      have := mul_mem_pureInsertionSpan
        (of_sub_one_mem_pureInsertionSpan (Subgroup.commutator_mem_commutator hA hp))
        (of_mem_pureInsertionSpan hp)
      exact pureInsertionSpan_le_liftable this
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ a hx
  | succ r ih =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, g, hp, rfl⟩ := hy
      set k := g (Fin.last r) * borromeanBraid n * (g (Fin.last r))⁻¹
      have hk : toPerm k = 1 := by simp [k, toPerm_borromeanBraid]
      set v := insertionProduct p (fun i => g i.castSucc)
      have hv : v ∈ pureInsertionSpan n r := Submodule.subset_span ⟨p, _, hp, rfl⟩
      have hy' : insertionProduct p g = v * (of ℚ _ k - 1) := by
        simp only [v, insertionProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append,
          List.prod_singleton, mul_assoc, k]
      have hi : of ℚ _ A⁻¹ * of ℚ _ A = (1 : MonoidAlgebra ℚ (BraidGroup n)) := by
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [hy', show of ℚ _ A * (v * (of ℚ _ k - 1)) * of ℚ _ A⁻¹ - v * (of ℚ _ k - 1) =
          (of ℚ _ A * v * of ℚ _ A⁻¹) * ((of ℚ _ ⁅A, k⁆ - 1) * of ℚ _ k) +
            (of ℚ _ A * v * of ℚ _ A⁻¹ - v) * (of ℚ _ k - 1) by
        have e : (of ℚ _ ⁅A, k⁆ - 1) * of ℚ _ k =
            of ℚ _ A * (of ℚ _ k - 1) * of ℚ _ A⁻¹ - (of ℚ _ k - 1) := by
          simp only [sub_mul, mul_sub, mul_one, one_mul, ← map_mul, commutatorElement_def,
            inv_mul_cancel_right, mul_inv_cancel, map_one]
          abel
        rw [e]
        simp only [mul_sub, sub_mul, mul_assoc]
        simp only [← mul_assoc (of ℚ _ A⁻¹) (of ℚ _ A), hi, one_mul, mul_one]
        abel]
      have h₁ := mul_mem_liftable (conj_mem_pureInsertionSpan A hv) (mul_of_mem_liftable hk
        (of_commutator_borromeanBraid_mem_liftable hA (g (Fin.last r))))
      have h₂ := mul_mem_liftable_right (ih hv)
        (of_conj_borromeanBraid_sub_one_mem (g (Fin.last r)))
      exact add_mem h₁ h₂
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ a hx

/-- The term `r` of the lower central series, minus one, lifts with weight `r`. -/
theorem of_sub_one_mem_liftable : ∀ (r : ℕ) {n : ℕ} {c : BraidGroup n}, c ∈ pureSeries n r →
    of ℚ _ c - 1 ∈ liftable n r := by
  intro r
  induction r with
  | zero =>
    intro n c hc
    refine pureInsertionSpan_le_liftable (sub_mem (of_mem_pureInsertionSpan hc) ?_)
    exact one_mem_pureInsertionSpan n
  | succ r ih =>
    intro n c hc
    let S : Subgroup (BraidGroup n) :=
      { carrier := {c | toPerm c = 1 ∧ of ℚ _ c - 1 ∈ liftable n (r + 1)}
        one_mem' := ⟨map_one _, by rw [map_one, sub_self]; exact zero_mem _⟩
        mul_mem' := fun {x y} hx hy =>
          ⟨by rw [map_mul, hx.1, hy.1, mul_one], of_mul_sub_one_mem hy.1 hx.2 hy.2⟩
        inv_mem' := fun {x} hx => ⟨by rw [map_inv, hx.1, inv_one], of_inv_sub_one_mem hx.1 hx.2⟩ }
    suffices h : pureSeries n (r + 1) ≤ S from (h hc).2
    rw [pureSeries, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx A hA
    have hxp : toPerm x = 1 := pureSeries_le_pure n r hx
    have hAp : toPerm A = 1 := hA
    refine ⟨by simp [map_commutatorElement, hxp, hAp], ?_⟩
    have hd : of ℚ _ (A * x⁻¹ * A⁻¹) - of ℚ _ x⁻¹ ∈ liftable n (r + 1) := by
      refine mem_liftable.2 fun φ => ?_
      have e : ∀ β : BraidGroup n,
          classMap n φ (of ℚ _ β * (of ℚ _ (A * x⁻¹ * A⁻¹) - of ℚ _ x⁻¹)) =
            classMap n φ ((of ℚ _ (A⁻¹ * β * A) - of ℚ _ β) * (of ℚ _ x⁻¹ - 1)) := fun β => by
        simp only [mul_sub, sub_mul, mul_one, ← map_mul, map_sub, classMap_of]
        rw [← closureClass_conj_of_pure (β * (A * x⁻¹ * A⁻¹)) hAp φ,
          ← closureClass_conj_of_pure β hAp φ]
        simp [mul_assoc]
      simp only [e]
      refine linear_mem_liftSpace (ih (inv_mem hx)) φ _ fun N hN ψ y hy => ?_
      have hAN : toPerm (inclusion hN A) = 1 := toPerm_inclusion hN A hAp
      convert comp_inclusion_mem_liftSpace hN
        (mem_liftable.1 (conj_sub_mem_liftable hAN hy) ψ) using 1
      funext β
      rw [← classMap_conj ψ (inclusion hN A)
        (of ℚ _ (inclusion hN β) * (of ℚ _ (inclusion hN A) * y * of ℚ _ (inclusion hN A)⁻¹ - y))]
      rw [hAN, Equiv.Perm.coe_one, Function.comp_id]
      have hi : of ℚ _ (inclusion hN A)⁻¹ * of ℚ _ (inclusion hN A) =
          (1 : MonoidAlgebra ℚ (BraidGroup N)) := by rw [← map_mul, inv_mul_cancel, map_one]
      simp only [map_sub, mapDomainAlgHom_of, map_mul, map_inv, sub_mul, mul_sub, mul_assoc, hi,
        mul_one]
      conv_lhs => arg 2; rw [← classMap_conj ψ (inclusion hN A) (of ℚ _ (inclusion hN β) * y)]
      rw [hAN, Equiv.Perm.coe_one, Function.comp_id, mul_assoc, mul_assoc]
    have := of_mul_mem_liftable hxp hd
    rw [mul_sub, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at this
    convert this using 3
    simp [commutatorElement_def, mul_assoc]

/-- Straight strands keep the terms of the lower central series. -/
theorem inclusion_mem_pureSeries {x : BraidGroup n} (h : n ≤ N) (hx : x ∈ pureSeries n r) :
    inclusion h x ∈ pureSeries N r := by
  have hle : (pureBraidGroup n).map (inclusion h) ≤ pureBraidGroup N := by
    rintro _ ⟨y, hy, rfl⟩
    exact inclusion_mem_pure h hy
  exact Subgroup.lowerCentralSeries_mono r hle
    ((Subgroup.map_lowerCentralSeries _ (inclusion h) r).le (Subgroup.mem_map_of_mem _ hx))

/-- A product of augmentation elements lifts with its weight. -/
theorem augmentationProd_mem_liftable : ∀ (l : List ℕ) {n : ℕ} (x : List (BraidGroup n)),
    List.Forall₂ (fun r c => c ∈ pureSeries n r) l x →
      augmentationProd ℚ x ∈ liftable n l.sum ∧ augmentationProd ℚ x ∈ pureInsertionSpan n 0 := by
  intro l
  induction l with
  | nil =>
    intro n x hx
    obtain rfl := List.forall₂_nil_left_iff.1 hx
    have h1 := one_mem_pureInsertionSpan n
    exact ⟨by simpa [augmentationProd] using pureInsertionSpan_le_liftable h1,
      by simpa [augmentationProd] using h1⟩
  | cons r l ih =>
    intro n x hx
    obtain ⟨c, x, hc, hx', rfl⟩ := List.forall₂_cons_left_iff.1 hx
    rw [augmentationProd_cons, List.sum_cons]
    refine ⟨mul_mem_liftable_of_forall (of_sub_one_mem_liftable r hc) (ih x hx').2
      fun N h => ?_, ?_⟩
    · have := (ih (x.map (inclusion h)) (List.forall₂_map_right_iff.2
        (List.Forall₂.imp (fun _ _ hy => inclusion_mem_pureSeries h hy) hx'))).1
      convert this using 1
      rw [augmentationProd, augmentationProd, map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, map_sub, map_one, mapDomainAlgHom_of]
    · have := mul_mem_pureInsertionSpan (sub_mem
        (of_mem_pureInsertionSpan (pureSeries_le_pure n r hc)) (one_mem_pureInsertionSpan n))
          (ih x hx').2
      exact this

/-- Insertions of weight `w` give combinations of insertion brackets with `w` places. -/
theorem classMap_mem_span_insertionBrackets {w : ℕ} (φ : Fin n → ℤ) (β : BraidGroup n)
    {a : MonoidAlgebra ℚ (BraidGroup n)} (ha : a ∈ weightSubmodule ℚ (pureSeries n) w) :
    classMap n φ (of ℚ _ β * a) ∈ Submodule.span ℚ (insertionBrackets w) := by
  have key : ∀ {j}, w ≤ j → ∀ F ∈ liftSpace n j,
      F β ∈ Submodule.span ℚ (insertionBrackets w) := fun {j} hj F hF => by
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨N, h, ψ, y, hy, rfl⟩ := hF
      show classMap N ψ (of ℚ _ (inclusion h β) * y) ∈ _
      replace hy := pureInsertionSpan_antitone N hj hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, g, -, rfl⟩ := hy
        refine Submodule.subset_span ⟨N, ψ, inclusion h β * p, g, ?_⟩
        simp only [insertionProduct, map_mul, mul_assoc]
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, map_add]; exact add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | zero => exact zero_mem _
    | add F G _ _ hF hG => exact add_mem hF hG
    | smul r F _ hF => exact Submodule.smul_mem _ r hF
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, hw, rfl⟩ := ha
    exact key hw _ (mem_liftable.1 (augmentationProd_mem_liftable (l.map Prod.fst)
      (l.map Prod.snd) (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun p hp => hl p hp)))).1 φ)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx

/-- Insertions of weight `w` lie in the step `w` of the Y-graph filtration as soon as the insertion
brackets of `w` places do. -/
theorem respectsWeight (hgeo : ∀ d, insertionBrackets d ⊆ yGraphFiltration ℚ d) :
    RespectsWeight := fun _ φ β w _ ha =>
  Submodule.span_le.2 (hgeo w) (classMap_mem_span_insertionBrackets φ β ha)

end Canon.BraidGroup
