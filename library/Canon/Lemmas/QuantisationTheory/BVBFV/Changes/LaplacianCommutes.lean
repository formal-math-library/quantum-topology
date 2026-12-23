/-
Simple operators commute with the Laplacian of the residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.CoefficientSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.Lemmas.QuantisationTheory.BVBFV.NormalisedMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage

/-!
# Simple operators commute with the Laplacian

The residual variables are spectators of a change of data: putting a pair of conjugate residual
variables in front commutes with a simple operator, the sign of moving the pair past the multiplied
fields being that of moving it past the new one, and so the Laplacian does.  The Laplacian is an
endomorphism of the states of bounded order.

## Main definitions

* `QuantisationTheory.BVBFV.stateLaplacian`: the Laplacian of states of bounded order.

## Main results

* `QuantisationTheory.BVBFV.seriesOperator_pairInsert`: residual variables are spectators.
* `QuantisationTheory.BVBFV.seriesOperator_laplacian`: simple operators commute with the Laplacian.
* `QuantisationTheory.BVBFV.laplacian_mem_boundedOrderStates`: Laplacians of states are states.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The functional with two residual variables put in front. -/
def pairInsert (r₀ r₁ : (Bool × ι × ρ) × ℝ)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ :=
  fun l => F (residualVariable r₀ :: residualVariable r₁ :: l)

variable {r₀ r₁ : (Bool × ι × ρ) × ℝ}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- The pair keeps formal functionals. -/
theorem pairInsert_mem_formalFunctionals
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) :
    pairInsert r₀ r₁ F ∈
      formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) :=
  ⟨fun pre post i v v' => hF.1 (_ :: _ :: pre) post i v v',
    fun pre post i c v => hF.2.1 (_ :: _ :: pre) post i c v,
    fun pre post x y => hF.2.2 (_ :: _ :: pre) post x y⟩

/-- The pair lowers the bound of the order by two. -/
theorem VanishesBelow.pairInsert {c : ℤ} (hc : VanishesBelow F c) :
    VanishesBelow (pairInsert r₀ r₁ F) (c - 2) := fun l e he =>
  hc _ e (by
    simp only [listWeight, List.map_cons, List.sum_cons, residualVariable, Sum.elim_inl] at he ⊢
    omega)

/-- The pair keeps bounded symmetric functionals. -/
theorem pairInsert_mem_boundedSymmetric
    (hF : F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg) :
    pairInsert r₀ r₁ F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg := by
  obtain ⟨⟨hform, c, hc⟩, hlet⟩ := hF
  exact ⟨⟨pairInsert_mem_formalFunctionals hform, c - 2, VanishesBelow.pairInsert hc⟩,
    fun pre post inA u v a b q α => hlet (_ :: _ :: pre) post inA u v a b q α⟩

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- The pair keeps states of bounded order. -/
theorem pairInsert_mem_boundedOrderStates
    (hF : F ∈ boundedOrderStates ι ρ aPart deg oN) :
    pairInsert r₀ r₁ F ∈ boundedOrderStates ι ρ aPart deg oN := by
  obtain ⟨⟨hff, hls, hreg⟩, c, hc⟩ := hF
  exact ⟨⟨pairInsert_mem_formalFunctionals hff, fun pre post inA u v a b q α =>
    hls (_ :: _ :: pre) post inA u v a b q α, fun r k w => hreg (r₀ :: r₁ :: r) k w⟩, c - 2,
    VanishesBelow.pairInsert hc⟩

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 n) ∞ N] in
/-- Sorting past two new least keys. -/
theorem sortingParity_insert_least (da db : ℤ) (u v : List (ℤ × ℕ)) :
    sortingParity (u.map (fun x => (x.1, x.2 + 2)) ++ (da, 0) :: (db, 1) ::
        v.map (fun x => (x.1, x.2 + 2))) =
      sortingParity (u ++ v) + (u.map Prod.fst).sum * (da + db) := by
  have hsh : ∀ (w : List (ℤ × ℕ)) (k : ℕ),
      ((w.map (fun x => (x.1, x.2 + 2))).filter fun x => x.2 < k + 2).map Prod.fst =
        (w.filter fun x => x.2 < k).map Prod.fst := fun w k => by
    simp [List.filter_map, List.map_map, Function.comp_def]
  induction u with
  | nil =>
    have h0 : ∀ w : List (ℤ × ℕ),
        sortingParity (w.map (fun x => (x.1, x.2 + 2))) = sortingParity w := by
      intro w
      induction w with
      | nil => rfl
      | cons x w ih => simp only [List.map_cons, sortingParity, ih, hsh]
    simp [sortingParity, h0, List.filter_map, Function.comp_def]
  | cons x u ih =>
    simp only [List.map_cons, List.cons_append, sortingParity, List.filter_append,
      List.filter_cons, List.map_append, List.sum_append, ih, hsh, List.sum_cons]
    rw [if_pos (by simp), if_pos (by simp)]
    simp only [List.map_cons, List.sum_cons, hsh]
    ring

/-- The embedding that makes room for two variables in front. -/
def shiftTwo (m : ℕ) : Fin m ↪ Fin (m + 1 + 1) :=
  ⟨fun a => a.succ.succ, fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)⟩

/-- **Residual variables are spectators**: the operator of a generator commutes with an odd pair
of residual variables put in front. -/
theorem seriesOperator_pairInsert {L : OperatorCoefficients n N ι} (hL : IsSimpleGenerator aPart L)
    (hdeg : (compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₀.1) +
      (compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₁.1) = -1)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN L (pairInsert r₀ r₁ F) l e =
      seriesOperator oN L F (residualVariable r₀ :: residualVariable r₁ :: l) e := by
  simp only [seriesOperator_eq_sum_terms]
  refine Finset.sum_congr rfl fun inA _ => ?_
  have hpow : (Finset.univ : Finset (Fin (l.length + 1 + 1))).powerset.filter (fun A =>
        ∀ a ∈ A, ∃ I, CompositeIndex.block?
          ((residualVariable r₀ :: residualVariable r₁ :: l).get a).1 = some (inA, I)) =
      ((Finset.univ : Finset (Fin l.length)).powerset.filter fun A =>
        ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)).map
          ⟨fun A => A.map (shiftTwo l.length), Finset.map_injective _⟩ := by
    ext A'
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hA'
      have h0 : ∀ a ∈ A', ∃ b, shiftTwo l.length b = a := fun a ha => by
        obtain ⟨I, hI⟩ := hA' a ha
        revert hI
        refine Fin.cases ?_ (fun a => ?_) a
        · simp [residualVariable, CompositeIndex.block?]
        refine Fin.cases ?_ (fun b => ?_) a
        · simp [residualVariable, CompositeIndex.block?]
        exact fun _ => ⟨b, rfl⟩
      refine ⟨A'.preimage (shiftTwo l.length) (shiftTwo l.length).injective.injOn,
        fun a ha => hA' _ (Finset.mem_preimage.1 ha), ?_⟩
      ext a
      simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨b, hb, hba⟩ => hba ▸ hb, fun ha => ?_⟩
      obtain ⟨b, rfl⟩ := h0 a ha
      exact ⟨b, ha, rfl⟩
    · rintro ⟨A, hA, rfl⟩ a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      exact hA b hb
  refine Eq.trans ?_ ((Finset.sum_congr hpow fun A _ => rfl).trans (Finset.sum_map _ _ _)).symm
  refine Finset.sum_congr rfl fun A hA => finsum_congr fun Je => ?_
  have hA' := (Finset.mem_filter.1 hA).2
  set A' : Finset (Fin (residualVariable r₀ :: residualVariable r₁ :: l :
      List (compositeSpace n N ι ρ aPart deg).Point).length) := A.map (shiftTwo l.length) with hA'd
  have hmem : ∀ a : Fin l.length, (shiftTwo l.length a ∈ A') ↔ a ∈ A := fun a =>
    Finset.mem_map' (shiftTwo l.length)
  have hfr : List.finRange (l.length + 1 + 1) =
      0 :: (0 : Fin (l.length + 1)).succ :: (List.finRange l.length).map (shiftTwo l.length) := by
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map]
    rfl
  have h0 : (0 : Fin (l.length + 1 + 1)) ∉ A' ∧ (0 : Fin (l.length + 1)).succ ∉ A' := by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
    · exact Fin.succ_ne_zero b.succ hb
    · exact Fin.succ_ne_zero b (Fin.succ_injective _ hb)
  set inside := (List.finRange l.length).filter fun a => a ∈ A with hinside
  set outside := (List.finRange l.length).filter fun a => a ∉ A with houtside
  have hin : ((List.finRange (l.length + 1 + 1)).filter fun a => a ∈ A') =
      inside.map (shiftTwo l.length) := by
    rw [hfr, List.filter_cons_of_neg (p := fun a => decide (a ∈ A'))
        (fun h => h0.1 (of_decide_eq_true h)), List.filter_cons_of_neg
        (p := fun a => decide (a ∈ A')) (fun h => h0.2 (of_decide_eq_true h)), List.filter_map,
      hinside]
    congr 1
    exact List.filter_congr fun a _ => by simp [hmem]
  have hout : ((List.finRange (l.length + 1 + 1)).filter fun a => a ∉ A') =
      0 :: (0 : Fin (l.length + 1)).succ :: outside.map (shiftTwo l.length) := by
    rw [hfr, List.filter_cons_of_pos (p := fun a => decide (a ∉ A')) (decide_eq_true h0.1),
      List.filter_cons_of_pos (p := fun a => decide (a ∉ A')) (decide_eq_true h0.2),
      List.filter_map, houtside]
    congr 3
    exact List.filter_congr fun a _ => by simp [hmem]
  have hwords : wordsAt inA (residualVariable r₀ :: residualVariable r₁ :: l :
      List (compositeSpace n N ι ρ aPart deg).Point) A' = wordsAt inA l A := by
    show ((List.finRange (l.length + 1 + 1)).filter fun a => a ∈ A').map _ = _
    rw [hin, List.map_map]
    rfl
  have hothers : othersThan (residualVariable r₀ :: residualVariable r₁ :: l :
      List (compositeSpace n N ι ρ aPart deg).Point) A' =
      residualVariable r₀ :: residualVariable r₁ :: othersThan l A := by
    show ((List.finRange (l.length + 1 + 1)).filter fun a => a ∉ A').map _ = _
    rw [hout, List.map_cons, List.map_cons, List.map_map]
    rfl
  set D : ℤ := (inside.map fun a =>
    (compositeSpace n N ι ρ aPart deg).degree (l.get a).1).sum with hD
  have hsign : operatorSign (residualVariable r₀ :: residualVariable r₁ :: l :
      List (compositeSpace n N ι ρ aPart deg).Point) inA A' Je.1 =
      D.negOnePow * operatorSign l inA A Je.1 := by
    unfold operatorSign
    simp only [hwords]
    show sortingSign ((((List.finRange (l.length + 1 + 1)).filter fun a => a ∈ A') ++
        (List.finRange (l.length + 1 + 1)).filter fun a => a ∉ A').map _) *
      (formParity (_ :: ((((List.finRange (l.length + 1 + 1)).filter fun a => a ∈ A').map _).zip
        ((((List.finRange (l.length + 1 + 1)).filter fun a => a ∈ A').map _).map _)))).negOnePow = _
    rw [hin, hout, List.map_map, List.map_map, ← mul_assoc]
    congr 1
    rw [sortingSign, sortingSign, List.map_append, List.map_cons, List.map_cons, List.map_map,
      List.map_map, List.map_append]
    have := sortingParity_insert_least
      ((compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₀.1))
      ((compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₁.1))
      (inside.map fun a => ((compositeSpace n N ι ρ aPart deg).degree (l.get a).1, a.1))
      (outside.map fun a => ((compositeSpace n N ι ρ aPart deg).degree (l.get a).1, a.1))
    rw [List.map_map, List.map_map] at this
    refine (congrArg Int.negOnePow (Eq.trans ?_ this)).trans ?_
    · rfl
    · rw [List.map_map, Int.negOnePow_add, hdeg, mul_neg_one, Int.negOnePow_neg, mul_comm]
      rfl
    · simp only [List.map_map]
      rfl
  have hterm : ∀ b, operatorTerm oN L (pairInsert r₀ r₁ F) l e inA A Je b =
      ((D.negOnePow : ℤ) : ℂ) * operatorTerm oN L F
        (residualVariable r₀ :: residualVariable r₁ :: l) e inA A' Je b := by
    intro b
    by_cases hz : L inA Je.1 (wordsAt inA l A) Je.2 b = 0
    · rw [operatorTerm_eq_zero_of_coefficient oN (pairInsert_mem_formalFunctionals hF) _ _ _ _ _ _
          hz,
        operatorTerm_eq_zero_of_coefficient oN hF _ _ _ _ _ _ (by rw [hwords]; exact hz),
        mul_zero]
    have hk := (((hL inA _).2 Je.1 Je.2 b).2 hz).1
    set k := coefficientDegree n ι inA Je.1 (wordsAt inA l A) with hkd
    set qs : ℕ := (inside.map fun a => (l.get a).1.elim (fun _ => 0) fun c => c.2.2).sum with hqs
    have hDeq : compositeDegree n inA Je.1.length - ((k + qs : ℕ) : ℤ) = D :=
      degree_newField inA l A hA' Je.1 hk
    have hterm' : operatorTerm oN L F (residualVariable r₀ :: residualVariable r₁ :: l) e inA A'
        Je b = (substitutedValue oN inA Je.1 (L inA Je.1 (wordsAt inA l A) Je.2 b)
          (inside.map l.get) (k + qs) F
          (residualVariable r₀ :: residualVariable r₁ :: othersThan l A)).coeff (e - Je.2) := by
      rw [operatorTerm, hwords, hothers]
      show (substitutedValue oN inA Je.1 _
        (((List.finRange (l.length + 1 + 1)).filter fun a => a ∈ A').map _)
        (k + ((((List.finRange (l.length + 1 + 1)).filter fun a => a ∈ A').map _)).sum) F _).coeff
          _ = _
      rw [hin, List.map_map, List.map_map]
      rfl
    rw [hterm', operatorTerm]
    show (substitutedValue oN inA Je.1 _ (inside.map l.get) (k + qs) (pairInsert r₀ r₁ F) _).coeff
      _ = _
    simp only [substitutedValue, pairInsert]
    split_ifs with hJ hσ
    · set y : (compositeSpace n N ι ρ aPart deg).Point :=
        ⟨Sum.inr (inA, ⟨Je.1, hJ⟩, k + qs), ⟨_, hσ⟩⟩
      have s1 := hF.2.2 [] (residualVariable r₁ :: othersThan l A) y (residualVariable r₀)
      have s2 := hF.2.2 [residualVariable r₀] (othersThan l A) y (residualVariable r₁)
      simp only [List.nil_append, List.singleton_append] at s1 s2
      rw [s1, s2, ← mul_assoc, koszulSign, koszulSign, ← Int.cast_mul, ← Units.val_mul,
        ← Int.negOnePow_add, ← mul_add]
      have hy : (compositeSpace n N ι ρ aPart deg).degree y.1 = D := hDeq
      rw [hy]
      simp only [residualVariable] at hdeg ⊢
      rw [hdeg, mul_neg_one, Int.negOnePow_neg]
      rw [← map_intCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ), HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    · simp
    · by_cases hq : k + qs = n
      · have hD0 : D = 0 := by
          rw [← hDeq, not_not.1 hJ, hq]
          simp [compositeDegree]
        simp [hD0]
      · simp [Manifold.integral, hq]
  rw [hterm true, hterm false]
  show _ = ((operatorSign (residualVariable r₀ :: residualVariable r₁ :: l :
    List (compositeSpace n N ι ρ aPart deg).Point) inA A' Je.1 : ℤ) : ℂ) * _
  rw [hsign, Units.val_mul, Int.cast_mul]
  simp only [Function.Embedding.coeFn_mk, ← hA'd]
  ring

omit [T2Space N] [CompactSpace N]

section Laplacian

variable [Fintype ι] {P : PolarisedManifold n} (W : ResidualSpace P)
  {F : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}

/-- The Laplacian is additive. -/
theorem laplacian_add (F G : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) :
    NormalisedMaster.laplacian W (F + G) =
      NormalisedMaster.laplacian W F + NormalisedMaster.laplacian W G := funext fun l => by
  simp only [NormalisedMaster.laplacian, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The Laplacian commutes with Laurent series in `ħ`. -/
theorem laplacian_smul (κ : LaurentSeries ℂ)
    (F : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) :
    NormalisedMaster.laplacian W (κ • F) = κ • NormalisedMaster.laplacian W F := funext fun l => by
  simp only [NormalisedMaster.laplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_left_comm κ]

/-- The Laplacian as a combination of pairs. -/
theorem laplacian_eq_sum
    (F : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) :
    NormalisedMaster.laplacian W F = ∑ ir : ι × W.Res,
      koszulSign (LaurentSeries ℂ) 1 (1 + (n : ℤ) * (1 - (W.deg ir.2 : ℤ))) •
        pairInsert ((false, ir.1, ir.2), 1) ((true, ir.1, ir.2), 1) F := by
  funext l
  simp only [NormalisedMaster.laplacian, Finset.sum_apply, Fintype.sum_prod_type, Pi.smul_apply,
    smul_eq_mul]
  rfl

omit [Fintype ι] in
/-- The two variables of a pair of the Laplacian have degrees adding up to minus one. -/
theorem degree_pair (ir : ι × W.Res) :
    (W.gaugeData.variables ι).degree (Sum.inl (false, ir.1, ir.2)) +
      (W.gaugeData.variables ι).degree (Sum.inl (true, ir.1, ir.2)) = -1 := by
  show ((W.deg ir.2 : ℤ) - 2) + (1 - (W.deg ir.2 : ℤ)) = -1
  ring

/-- The Laplacian of a state of bounded order is one. -/
theorem laplacian_mem_boundedOrderStates
    (hF : F ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation) :
    NormalisedMaster.laplacian W F ∈
      boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation := by
  rw [laplacian_eq_sum]
  exact Submodule.sum_mem _ fun ir _ => Submodule.smul_mem _ _
    (pairInsert_mem_boundedOrderStates _ hF)

/-- The Laplacian keeps the bounded symmetric functionals. -/
theorem laplacian_mem_boundedSymmetric
    (hF : F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg) :
    NormalisedMaster.laplacian W F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg := by
  rw [laplacian_eq_sum]
  exact Submodule.sum_mem _ fun ir _ => Submodule.smul_mem _ _ (pairInsert_mem_boundedSymmetric hF)

/-- The Laplacian lowers the bound of the order by two. -/
theorem hasOrderAtLeast_laplacian {c : ℤ} (hc : HasOrderAtLeast listWeight c F) :
    HasOrderAtLeast listWeight (c - 2) (NormalisedMaster.laplacian W F) := fun l e he => by
  simp only [NormalisedMaster.laplacian, HahnSeries.coeff_sum, coeff_koszulSign_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
  rw [hc _ e, mul_zero]
  simp only [listWeight, List.map_cons, List.sum_cons, residualPoint, Sum.elim_inl] at he ⊢
  omega

/-- **Simple operators commute with the Laplacian.** -/
theorem seriesOperator_laplacian {oN : Manifold.Orientation (𝓡 n) P.N}
    {L : ℕ → OperatorCoefficients n P.N ι} (hL : IsPolynomialGenerator P.aPart L)
    (hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg,
      functionalOfValues (seriesOperator oN (L i) F) ∈
        boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg)
    (hF : F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg) (i : ℕ) :
    functionalOfValues (seriesOperator oN (L i) (NormalisedMaster.laplacian W F)) =
      NormalisedMaster.laplacian W (functionalOfValues (seriesOperator oN (L i) F)) := by
  have hτ := isOrderFamily_seriesOperator (oN := oN) hL hkeep
  have hpair := fun ir : ι × W.Res => pairInsert_mem_boundedSymmetric
    (r₀ := ((false, ir.1, ir.2), 1)) (r₁ := ((true, ir.1, ir.2), 1)) hF
  obtain ⟨⟨hform, c, hc⟩, -⟩ := hF
  rw [laplacian_eq_sum, laplacian_eq_sum,
    hτ.map_sum i _ fun ir _ => Submodule.smul_mem _ _ (hpair ir)]
  refine Finset.sum_congr rfl fun ir _ => ?_
  rw [hτ.map_smul i _ _ (hpair ir)]
  refine congrArg _ (funext fun l => HahnSeries.ext (funext fun e => ?_))
  obtain ⟨⟨hform', c', hc'⟩, -⟩ := hpair ir
  rw [coeff_functionalOfValues_seriesOperator (hL.simple i) hform' hc', pairInsert,
    coeff_functionalOfValues_seriesOperator (hL.simple i) hform hc]
  exact seriesOperator_pairInsert oN (hL.simple i) (degree_pair W ir) hform l e

variable (ι) in
/-- **The Laplacian** of the residual fields on the states of bounded order. -/
def stateLaplacian : Module.End (LaurentSeries ℂ)
    (boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation) where
  toFun F := ⟨_, laplacian_mem_boundedOrderStates W F.2⟩
  map_add' F G := Subtype.ext (laplacian_add W F.1 G.1)
  map_smul' κ F := Subtype.ext (laplacian_smul W κ F.1)

end Laplacian

end QuantisationTheory.BVBFV
