/-
The operator of a family of coefficients is a series of simple operators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.FieldLeibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Linearity
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.TimeKernel

/-!
# Series of simple operators

The operator of a family of coefficients is the sum of the simple operators of the coefficients,
less the terms of their multiplications on the diagonals.  In these terms a field of the state takes
some letters of the multiplied ones, so they are simple operators themselves.

## Main results

* `QuantisationTheory.BVBFV.valueAtField_foldl`: the value on a product of fields.
* `QuantisationTheory.BVBFV.isSimpleSeries_of_coeff`: **the operator of a family is a series.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Sums

variable {α β M : Type*} [AddCommMonoid M]

/-- A sum over a disjoint union. -/
theorem finsum_sumType {f : α ⊕ β → M} (hl : (support fun a => f (Sum.inl a)).Finite)
    (hr : (support fun b => f (Sum.inr b)).Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (Sum.inl a) + ∑ᶠ b, f (Sum.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr, finsum_mem_union'
    Set.isCompl_range_inl_range_inr.disjoint, finsum_mem_range Sum.inl_injective,
    finsum_mem_range Sum.inr_injective]
  · exact (hl.image Sum.inl).subset fun x ⟨⟨a, ha⟩, hx⟩ => ⟨a, by subst ha; exact hx, ha⟩
  · exact (hr.image Sum.inr).subset fun x ⟨⟨a, ha⟩, hx⟩ => ⟨a, by subst ha; exact hx, ha⟩

/-- The sum over the places of a list. -/
theorem finsum_getD (D : List β) (d₀ : β) {f : β → M} (h₀ : f d₀ = 0) :
    (support fun p => f (D.getD p d₀)).Finite ∧ ∑ᶠ p, f (D.getD p d₀) = (D.map f).sum := by
  have h : (support fun p => f (D.getD p d₀)) ⊆ Finset.range D.length := fun p hp =>
    Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle => hp
      ((congrArg f (List.getD_eq_default D d₀ hle)).trans h₀)))
  refine ⟨(Finset.finite_toSet _).subset h, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h, Finset.sum_range, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.2]

/-- A sum of sums over divisions is the sum over divisions of the sums. -/
theorem finsum_splitSum {W : GradedSpace.{0}} {R : Type*} [CommRing R]
    {g : α → List W.Point → List W.Point → R} (h : ∀ S T, (support fun a => g a S T).Finite)
    (l : List W.Point) : (support fun a => splitSum (g a) l).Finite ∧
      ∑ᶠ a, splitSum (g a) l = splitSum (fun S T => ∑ᶠ a, g a S T) l := by
  induction l generalizing g with
  | nil => simpa using h [] []
  | cons x l ih =>
    have h₁ := ih (g := fun a S T => g a (x :: S) T) fun S T => h _ _
    have h₂ := ih (g := fun a S T => koszulSign R (W.degree x.1) (W.listDegree S) * g a S (x :: T))
      fun S T => (h S (x :: T)).subset fun a ha h0 => ha (mul_eq_zero_of_right _ h0)
    simp only [splitSum_cons]
    refine ⟨(h₁.1.union h₂.1).subset (support_add _ _), ?_⟩
    rw [finsum_add_distrib h₁.1 h₂.1, h₁.2, h₂.2]
    refine congrArg (_ + ·) (splitSum_congr fun S T _ => ?_)
    exact (mul_finsum' _ _ (h S (x :: T))).symm

end Sums

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- A form on a part of the boundary, as a form. -/
def sideGraded {s : Set N} (σ : SideForm n N s) : GradedForm n N :=
  ⟨σ.1, σ.2.1⟩

/-- **The product with fields**, their parameters moved to the left. -/
theorem foldl_timesField {R : Type} [CommRing R] {inA : Bool} {s : Set N} :
    ∀ (S : List (compositeSpace n N ι ρ aPart deg).Point), OnPart inA S → ∀ σ : R × SideForm n N s,
      (S.foldl timesField σ).1 = σ.1 * ((fieldSign σ.2.1 S : ℤ) : R) ∧
        sideGraded (S.foldl timesField σ).2 = productForm (sideGraded σ.2) S := by
  intro S
  induction S with
  | nil =>
    intro _ σ
    rw [productForm_nil]
    simp [fieldSign, formParity]
  | cons x S ih =>
    intro hS σ
    rcases x with ⟨r | ⟨inA', I, q⟩, α⟩
    · obtain ⟨I, hI⟩ := hS _ List.mem_cons_self
      simp [CompositeIndex.block?] at hI
    obtain ⟨h₁, h₂⟩ := ih (fun z hz => hS z (List.mem_cons_of_mem _ hz)) (timesField σ
      (⟨Sum.inr (inA', I, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point))
    rw [List.foldl_cons, h₁, h₂, productForm_cons]
    refine ⟨?_, rfl⟩
    set p : ℤ := compositeDegree n inA' I.1.length - q with hp
    show σ.1 * (((σ.2.1 * p).negOnePow : ℤ) : R) * _ = _
    rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, fieldSign, fieldSign, ← Int.negOnePow_add]
    refine congrArg (fun a : ℤ => σ.1 * ((a.negOnePow : ℤ) : R)) ?_
    show σ.2.1 * p + (((σ.2.1 + q : ℕ) : ℤ) * _ + _) = σ.2.1 * (p + List.sum _) + ((q : ℕ) * _ + _)
    push_cast
    ring

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N} {inA : Bool}
  {L : OperatorCoefficients n N ι}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

variable (oN inA) in
/-- The signed value of one coefficient on collapsed fields and other variables. -/
def collapsedSeries (J : List ι) (γ : GradedForm n N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) : LaurentSeries ℂ :=
  ((fieldSign γ.1 S : ℤ) : LaurentSeries ℂ) * collapsedValue oN inA J (productForm γ S).2 F T

theorem coeff_collapsedSeries (J : List ι) (γ : GradedForm n N)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    (collapsedSeries oN inA J γ F S T).coeff m = collapsedTerm oN inA J γ F S T m := by
  rw [collapsedSeries, collapsedTerm, ← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
  rfl

/-- **The value on a product of fields.** -/
theorem valueAtField_foldl (hn : n ≠ 0) {S : List (compositeSpace n N ι ρ aPart deg).Point}
    (hS : OnPart inA S) (J : List ι)
    (σ : LaurentSeries ℂ × SideForm n N (bif inA then aPart else aPartᶜ))
    (T : List (compositeSpace n N ι ρ aPart deg).Point) :
    valueAtField oN inA J (S.foldl timesField σ) F T =
      σ.1 * collapsedSeries oN inA J (sideGraded σ.2) F S T := by
  have hval : ∀ τ : LaurentSeries ℂ × SideForm n N (bif inA then aPart else aPartᶜ),
      valueAtField oN inA J τ F T =
        τ.1 * collapsedValue oN inA J (sideGraded τ.2).2 F T := fun τ => by
    unfold valueAtField collapsedValue
    by_cases hJ : J = []
    · simp only [hJ, dif_pos, ne_eq, not_true_eq_false, dif_neg hn, dif_neg, not_false_eq_true]
      rfl
    · simp only [hJ, ne_eq, not_false_eq_true, dif_pos, dif_neg]
      have h : (sideGraded τ.2).2 ∈ sideForms n N (bif inA then aPart else aPartᶜ)
          (sideGraded τ.2).1 := τ.2.2.2
      rw [dif_pos h]
      rfl
  obtain ⟨h₁, h₂⟩ := foldl_timesField S hS σ
  rw [hval, h₁, h₂, mul_assoc]
  rfl

/-- A vanishing coefficient contributes nothing. -/
theorem collapsedSeries_zero
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) (J : List ι)
    (k : ℕ) (S T : List (compositeSpace n N ι ρ aPart deg).Point) :
    collapsedSeries oN inA J ⟨k, 0⟩ F S T = 0 :=
  HahnSeries.ext (funext fun m =>
    (coeff_collapsedSeries J _ S T m).trans (collapsedTerm_zero oN hF _ _ _ _ _ _))

/-- Finitely many powers of `ħ` contribute to the value of a coefficient put at a word. -/
theorem finite_support_collapsedSeries (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) (J K : List ι) (Is : List (List ι)) (b : Bool)
    (z : LaurentSeries ℂ) (S T : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    (support fun e' => (z * collapsedSeries oN inA K (coefficientForm L inA J Is e' b) F S T).coeff
      (e - e')).Finite := by
  refine (Set.finite_Icc ((J.length - ((Is.map List.length).sum : ℕ) : ℤ) / 2)
    ((2 * e - 2 * z.order - c + K.length + listWeight T) / 2)).subset fun e' he' => ?_
  rw [mem_support, HahnSeries.coeff_mul] at he'
  obtain ⟨⟨i, j⟩, hij, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
  obtain ⟨hi, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  have hz : z.order ≤ i := not_lt.1 fun hlt => hi (HahnSeries.coeff_eq_zero_of_lt_order hlt)
  have hj := right_ne_zero_of_mul h
  have h0 : L inA J Is e' b ≠ 0 := fun h0 => hj (by
    rw [coefficientForm, h0]
    exact congrArg (fun x : LaurentSeries ℂ => x.coeff j) (collapsedSeries_zero hF K _ S T))
  have hpos := (((hL inA Is).2 J e' b).2 h0).2.1
  rw [coeff_collapsedSeries] at hj
  have hlow := not_lt.1 fun hlt => hj (collapsedTerm_eq_zero_of_lt oN hc inA K _ S T j hlt)
  simp only at hsum
  exact Set.mem_Icc.2 ⟨by omega, by omega⟩

variable (oN inA) in
/-- The contribution of a division to a simple operator. -/
def divisionTerm (J : List ι) (M : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) : LaurentSeries ℂ :=
  if OnPart inA S then multipliedValue oN inA J M F S T else 0

omit [T2Space N] [CompactSpace N] in
/-- Fields are on a part if their representation is that of the part. -/
theorem onPart_iff {S : List (compositeSpace n N ι ρ aPart deg).Point} :
    OnPart inA S ↔ ∀ x ∈ S, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA := by
  refine forall₂_congr fun x _ => ?_
  obtain ⟨z | ⟨b, I, q⟩, α⟩ := x
  · simp [CompositeIndex.block?]
  · exact ⟨fun ⟨_, h⟩ => ⟨_, rfl, congrArg Prod.fst (Option.some.inj h)⟩,
      fun ⟨_, h, h'⟩ => ⟨_, congrArg some (Prod.ext (by rw [← h', ← Sum.inr.inj h]) rfl)⟩⟩

/-- A simple operator as a sum over divisions. -/
theorem simpleOperator_eq_splitSum (J : List ι)
    (M : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA J M F l = splitSum (divisionTerm oN inA J M F) l :=
  congrArg List.sum (List.map_congr_left fun s _ => congrArg (s.2.2 * ·)
    (if_congr onPart_iff.symm rfl rfl))

/-- The contribution of fields on the part. -/
theorem divisionTerm_of_onPart (hn : n ≠ 0) {S : List (compositeSpace n N ι ρ aPart deg).Point}
    (hS : OnPart inA S) (J : List ι)
    (M : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (T : List (compositeSpace n N ι ρ aPart deg).Point) :
    divisionTerm oN inA J M F S T =
      collapsedSeries oN inA J (sideGraded (M (S.map fieldWord))) F S T +
        if J = [] then ((lettersOut (LaurentSeries ℂ) n inA (S.map fieldWord)).map fun d =>
          d.2.2 * collapsedSeries oN inA d.2.1 (sideGraded (M d.1)) F S T).sum
        else 0 := by
  rw [divisionTerm, if_pos hS, multipliedValue, valueAtField_foldl hn hS, one_mul]
  simp only [valueAtField_foldl hn hS]

/-- The coefficient of a word, as a form on its part. -/
def coefficientSide (hL : IsSimpleGenerator aPart L) (inA : Bool) (J : List ι) (Is : List (List ι))
    (e : ℤ) (b : Bool) : SideForm n N (bif inA then aPart else aPartᶜ) :=
  ⟨coefficientDegree n ι inA J Is, L inA J Is e b, ((hL inA Is).2 J e b).1⟩

/-- The indices of the simple operators of a family, for a part of the boundary and the real or the
imaginary part of the coefficients: a word and a power of `ħ`, or a power of `ħ`, the words of
multiplied fields and a place in the list of the letters taken out of them. -/
abbrev SeriesIndex (ι : Type) : Type :=
  (List ι × ℤ) ⊕ (ℤ × List (List ι) × ℕ)

/-- The letters taken out at a place of their list. -/
def takenOut (n : ℕ) (inA : Bool) (Is : List (List ι)) (p : ℕ) :
    List (List ι) × List ι × LaurentSeries ℂ :=
  (lettersOut (LaurentSeries ℂ) n inA Is).getD p ([], [], 0)

/-- Past the end of the list there is nothing. -/
theorem takenOut_of_le {n : ℕ} {inA : Bool} {Is : List (List ι)} {p : ℕ}
    (h : (lettersOut (LaurentSeries ℂ) n inA Is).length ≤ p) : (takenOut n inA Is p).2.2 = 0 := by
  rw [takenOut, List.getD_eq_default _ _ h]

/-- The scalar of a simple operator of the family. -/
def seriesScalar (n : ℕ) (inA b : Bool) : SeriesIndex ι → LaurentSeries ℂ
  | Sum.inl (_, e) => HahnSeries.single e (bif b then 1 else Complex.I)
  | Sum.inr (e, Is, p) =>
      -(HahnSeries.single e (bif b then 1 else Complex.I) * (takenOut n inA Is p).2.2)

/-- The word of the derivative. -/
def seriesWord (n : ℕ) (inA : Bool) : SeriesIndex ι → List ι
  | Sum.inl (J, _) => J
  | Sum.inr (_, Is, p) => (takenOut n inA Is p).2.1

/-- The forms of a simple operator of the family. -/
def seriesForm (hL : IsSimpleGenerator aPart L) (inA b : Bool) :
    SeriesIndex ι → List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ)
  | Sum.inl (J, e), Is => coefficientSide hL inA J Is e b
  | Sum.inr (e, Is', p), Is =>
      if Is = Is' then coefficientSide hL inA [] (takenOut n inA Is p).1 e b else ⟨0, 0⟩

/-- The words of letters taken out are not empty. -/
theorem ne_nil_of_mem_lettersOut {R : Type} [Ring R] :
    ∀ {Is : List (List ι)} {d}, d ∈ lettersOut R n inA Is → d.2.1 ≠ [] := by
  intro Is
  induction Is with
  | nil => exact fun h => absurd h List.not_mem_nil
  | cons I Is ih =>
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hd
      exact (of_decide_eq_true (List.mem_filter.1 hs).2).2
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hd
      exact ih (d := s) hs

/-- **A division of the list**: the simple operators of the family add up to its coefficients. -/
theorem finsum_divisionTerm (hn : n ≠ 0) (hL : IsSimpleGenerator aPart L)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {c : ℤ} (hc : VanishesBelow F c) {S : List (compositeSpace n N ι ρ aPart deg).Point}
    (hS : OnPart inA S) (b : Bool) (T : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    (support fun a => (seriesScalar n inA b a *
      divisionTerm oN inA (seriesWord n inA a) (seriesForm hL inA b a) F S T).coeff e).Finite ∧
    ∑ᶠ a, (seriesScalar n inA b a *
      divisionTerm oN inA (seriesWord n inA a) (seriesForm hL inA b a) F S T).coeff e =
    ∑ᶠ Je : List ι × ℤ, (bif b then 1 else Complex.I) * collapsedTerm oN inA Je.1
      (coefficientForm L inA Je.1 (S.map fieldWord) Je.2 b) F S T (e - Je.2) := by
  set w : ℂ := bif b then 1 else Complex.I with hw
  set Is := S.map fieldWord with hIs
  set D := lettersOut (LaurentSeries ℂ) n inA Is with hD
  -- the value of the terms on the diagonals
  let v : List (List ι) × List ι × LaurentSeries ℂ → ℤ → ℂ := fun d e' =>
    w * (d.2.2 * collapsedSeries oN inA d.2.1 (coefficientForm L inA [] d.1 e' b) F S T).coeff
      (e - e')
  have hv : ∀ d, (support (v d)).Finite := fun d =>
    (finite_support_collapsedSeries hL hF hc [] d.2.1 d.1 b d.2.2 S T e).subset
      fun e' he' h0 => he' (mul_eq_zero_of_right _ h0)
  have hsingle : ∀ (e' : ℤ) (x : LaurentSeries ℂ),
      (HahnSeries.single e' w * x).coeff e = w * x.coeff (e - e') := fun e' x => by
    rw [← HahnSeries.coeff_single_mul_add (a := e - e'), sub_add_cancel]
  have hl : ∀ Je : List ι × ℤ, (seriesScalar n inA b (Sum.inl Je) * divisionTerm oN inA
      (seriesWord n inA (Sum.inl Je)) (seriesForm hL inA b (Sum.inl Je)) F S T).coeff e =
      w * collapsedTerm oN inA Je.1 (coefficientForm L inA Je.1 Is Je.2 b) F S T (e - Je.2) +
        if Je.1 = [] then (D.map fun d => v d Je.2).sum else 0 := fun ⟨J, e'⟩ => by
    refine (hsingle e' _).trans ?_
    rw [divisionTerm_of_onPart hn hS, HahnSeries.coeff_add, mul_add, coeff_collapsedSeries]
    refine congrArg₂ (· + ·) rfl ?_
    show w * (ite (J = []) _ _ : LaurentSeries ℂ).coeff (e - e') = ite (J = []) _ _
    split_ifs with hJ
    · subst hJ
      show w * HahnSeries.coeff.addMonoidHom (R := ℂ) (e - e') _ = _
      rw [map_list_sum, ← List.sum_map_mul_left, List.map_map]
      rfl
    · exact mul_zero w
  have hr : ∀ e' Is' p, (seriesScalar n inA b (Sum.inr (e', Is', p)) * divisionTerm oN inA
      (seriesWord n inA (Sum.inr (e', Is', p))) (seriesForm hL inA b (Sum.inr (e', Is', p))) F S
        T).coeff e = if Is' = Is then -v (takenOut n inA Is p) e' else 0 := fun e' Is' p => by
    show (-(HahnSeries.single e' w * (takenOut n inA Is' p).2.2) * _).coeff e = _
    rw [neg_mul, HahnSeries.coeff_neg, mul_assoc, hsingle]
    by_cases hp : p < (lettersOut (LaurentSeries ℂ) n inA Is').length
    · have hne : seriesWord n inA (Sum.inr (e', Is', p)) ≠ [] := by
        show (takenOut n inA Is' p).2.1 ≠ []
        rw [takenOut, List.getD_eq_getElem _ _ hp]
        exact ne_nil_of_mem_lettersOut (List.getElem_mem hp)
      rw [divisionTerm_of_onPart hn hS, if_neg hne, add_zero]
      split_ifs with hI
      · subst hI
        have hσ : seriesForm hL inA b (Sum.inr (e', Is, p)) Is =
          coefficientSide hL inA [] (takenOut n inA Is p).1 e' b := if_pos rfl
        rw [hσ]
        rfl
      · have hσ : seriesForm hL inA b (Sum.inr (e', Is', p)) Is = ⟨0, 0⟩ :=
          if_neg fun h => hI h.symm
        have h0 : collapsedSeries oN inA (seriesWord n inA (Sum.inr (e', Is', p)))
            (sideGraded (⟨0, 0⟩ : SideForm n N (bif inA then aPart else aPartᶜ))) F S T = 0 :=
          collapsedSeries_zero hF _ 0 S T
        rw [hσ, h0, mul_zero, HahnSeries.coeff_zero, mul_zero, neg_zero]
    · have h0 := takenOut_of_le (not_lt.1 hp)
      split_ifs with hI
      · subst hI
        simp only [v, h0, zero_mul]
      · simp [h0]
  -- the terms on the diagonals cancel
  let B : ℤ → ℂ := fun e' => (D.map fun d => v d e').sum
  have hB : (support B).Finite :=
    (D.finite_toSet.biUnion fun d _ => hv d).subset fun e' he' => by
      obtain ⟨x, hx, hx0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero he'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact Set.mem_biUnion hd hx0
  have hA : (support fun Je : List ι × ℤ => w * collapsedTerm oN inA Je.1
      (coefficientForm L inA Je.1 Is Je.2 b) F S T (e - Je.2)).Finite := by
    obtain ⟨s, hs⟩ := exists_finset_collapsedTerm oN hL hF hc inA Is e (listWeight T)
    exact s.finite_toSet.subset fun Je hJe => by_contra fun h =>
      hJe (mul_eq_zero_of_right _ (hs S T le_rfl Je h b))
  have hB' : (support fun Je : List ι × ℤ => if Je.1 = [] then B Je.2 else 0).Finite :=
    (hB.image fun e' => (([] : List ι), e')).subset fun Je hJe => by
      have h := ite_ne_right_iff.1 hJe
      exact ⟨Je.2, h.2, Prod.ext h.1.symm rfl⟩
  have hC : (support fun x : ℤ × List (List ι) × ℕ =>
      if x.2.1 = Is then -v (takenOut n inA Is x.2.2) x.1 else 0).Finite := by
    refine ((Finset.range D.length).finite_toSet.biUnion fun p _ =>
      (hv (takenOut n inA Is p)).image fun e' => (e', Is, p)).subset fun x hx => ?_
    have h := ite_ne_right_iff.1 hx
    refine Set.mem_biUnion (x := x.2.2) (Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle =>
      h.2 ?_))) ⟨x.1, neg_ne_zero.1 h.2, Prod.ext rfl (Prod.ext h.1.symm rfl)⟩
    simp only [v, takenOut_of_le hle, zero_mul, HahnSeries.coeff_zero, mul_zero, neg_zero]
  have hl' : (support fun Je : List ι × ℤ => w * collapsedTerm oN inA Je.1
      (coefficientForm L inA Je.1 Is Je.2 b) F S T (e - Je.2) +
        if Je.1 = [] then B Je.2 else 0).Finite :=
    (hA.union hB').subset (support_add _ _)
  have hsum : ∑ᶠ Je : List ι × ℤ, (if Je.1 = [] then B Je.2 else 0) = ∑ᶠ e', B e' := by
    rw [finsum_curry _ hB', finsum_eq_single _ [] fun J hJ => by simp [hJ]]
    simp
  have hdiag : ∑ᶠ x : ℤ × List (List ι) × ℕ,
      (if x.2.1 = Is then -v (takenOut n inA Is x.2.2) x.1 else 0) = -∑ᶠ e', B e' := by
    rw [finsum_curry₃ _ hC, ← finsum_neg_distrib]
    refine finsum_congr fun e' => ?_
    rw [finsum_eq_single _ Is fun I hI => by simp [hI]]
    simp only [if_true, finsum_neg_distrib]
    exact congrArg Neg.neg (finsum_getD D ([], [], 0) (f := fun d => v d e') (by simp [v])).2
  refine ⟨?_, ?_⟩
  · refine ((hl'.image Sum.inl).union (hC.image Sum.inr)).subset ?_
    rintro (Je | ⟨e', Is', p⟩) hx
    · exact Or.inl ⟨Je, fun h0 => hx ((hl Je).trans h0), rfl⟩
    · exact Or.inr ⟨(e', Is', p), fun h0 => hx ((hr e' Is' p).trans h0), rfl⟩
  · rw [finsum_sumType]
    · rw [finsum_congr hl, finsum_congr fun x : ℤ × List (List ι) × ℕ => hr x.1 x.2.1 x.2.2]
      refine (congrArg₂ (· + ·) (finsum_add_distrib hA hB') hdiag).trans ?_
      rw [hsum, add_neg_cancel_right]
    · exact hl'.subset fun Je hx h0 => hx ((hl Je).trans h0)
    · exact hC.subset fun x hx h0 => hx ((hr x.1 x.2.1 x.2.2).trans h0)

/-- **The operator of a family of coefficients is a series of simple operators.** -/
theorem isSimpleSeries_of_coeff {P : PolarisedManifold n} (hn : n ≠ 0)
    {L : OperatorCoefficients n P.N ι} (hL : IsSimpleGenerator P.aPart L)
    {T : StateOperator P ι deg}
    (hT : ∀ F l e, ((T F).1 l).coeff e = seriesOperator P.boundaryOrientation L F.1 l e) :
    IsSimpleSeries T := by
  refine ⟨Bool × Bool × SeriesIndex ι, fun a => seriesScalar n a.1 a.2.1 a.2.2, fun a => a.1,
    fun a => seriesWord n a.1 a.2.2, fun a => seriesForm hL a.1 a.2.1 a.2.2, fun F l e => ?_⟩
  obtain ⟨⟨hF, -, -⟩, c, hc⟩ := F.2
  set g : Bool × Bool × SeriesIndex ι → List (compositeSpace n P.N ι ρ P.aPart deg).Point →
      List (compositeSpace n P.N ι ρ P.aPart deg).Point → ℂ := fun a S T =>
    (seriesScalar n a.1 a.2.1 a.2.2 * divisionTerm P.boundaryOrientation a.1
      (seriesWord n a.1 a.2.2) (seriesForm hL a.1 a.2.1 a.2.2) F.1 S T).coeff e with hg
  have hop : ∀ a : Bool × Bool × SeriesIndex ι, (seriesScalar n a.1 a.2.1 a.2.2 *
      simpleOperator P.boundaryOrientation a.1 (seriesWord n a.1 a.2.2)
        (seriesForm hL a.1 a.2.1 a.2.2) F.1 l).coeff e = splitSum (g a) l := fun a => by
    rw [simpleOperator_eq_splitSum, ← splitSum_const_mul]
    exact map_splitSum (R := LaurentSeries ℂ) (R' := ℂ) (HahnSeries.coeff.addMonoidHom e) _ l
  have hpart : ∀ inA b S T, (support fun x => g (inA, b, x) S T).Finite ∧
      ∑ᶠ x, g (inA, b, x) S T = if OnPart inA S then ∑ᶠ Je : List ι × ℤ,
        (bif b then 1 else Complex.I) * collapsedTerm P.boundaryOrientation inA Je.1
          (coefficientForm L inA Je.1 (S.map fieldWord) Je.2 b) F.1 S T (e - Je.2) else 0 := by
    intro inA b S T
    split_ifs with hS
    · exact finsum_divisionTerm hn hL hF hc hS b T e
    · have h0 : ∀ x, g (inA, b, x) S T = 0 := fun x => by simp [hg, divisionTerm, hS]
      simp [h0]
  have hfin : ∀ S T, (support fun a => g a S T).Finite := fun S T => by
    refine (Set.finite_univ (α := Bool × Bool)).biUnion (t := fun p =>
      (fun x => (p.1, p.2, x)) '' support fun x => g (p.1, p.2, x) S T)
        (fun p _ => ((hpart p.1 p.2 S T).1.image _)) |>.subset fun a ha => ?_
    exact Set.mem_biUnion (x := (a.1, a.2.1)) (Set.mem_univ _) ⟨a.2.2, ha, rfl⟩
  obtain ⟨h₁, h₂⟩ := finsum_splitSum hfin l
  simp only [hop]
  refine ⟨h₁, ?_⟩
  rw [h₂, hT, seriesOperator_eq_splitSum]
  refine splitSum_congr fun S T _ => ?_
  rw [finsum_curry₃ _ (hfin S T), finsum_eq_sum_of_fintype (α := Bool)]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [finsum_eq_sum_of_fintype (α := Bool), Fintype.sum_bool, (hpart inA true S T).2,
    (hpart inA false S T).2]
  by_cases hS : OnPart inA S
  · rw [if_pos hS, if_pos hS]
    obtain ⟨s, hs⟩ := exists_finset_collapsedTerm P.boundaryOrientation hL hF hc inA
      (S.map fieldWord) e (listWeight T)
    have hfin' : ∀ b, (support fun Je : List ι × ℤ => (bif b then 1 else Complex.I) *
        collapsedTerm P.boundaryOrientation inA Je.1 (coefficientForm L inA Je.1 (S.map fieldWord)
          Je.2 b) F.1 S T (e - Je.2)).Finite := fun b => s.finite_toSet.subset fun Je hJe =>
      by_contra fun h => hJe (mul_eq_zero_of_right _ (hs S T le_rfl Je h b))
    rw [← finsum_add_distrib (hfin' true) (hfin' false)]
    refine finsum_congr fun Je => ?_
    rw [simpleTerm, if_pos hS]
    simp
  · simp [hS, simpleTerm]

end QuantisationTheory.BVBFV
