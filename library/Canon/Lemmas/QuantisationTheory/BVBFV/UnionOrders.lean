/-
The boundary operator on Laurent series, one number of collapsing vertices at a time.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionCollapse
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation

/-!
# The orders of the boundary operator

The part of the boundary operator with a given number of collapsing vertices acts on functionals
with Laurent series as values, linearly over them, and is additive over unions of components.  An
image under the operator is the sum of the images under these parts, coefficient by coefficient.

## Main definitions

* `QuantisationTheory.BVBFV.Union.orderOperator`: the part with `K` vertices.

## Main results

* `QuantisationTheory.BVBFV.Union.orderOperator_mul`
* `QuantisationTheory.BVBFV.Union.coeff_formalImage`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- The `ħ`-orders of `Φ` add up, in the coefficient of the `j`th power of the vertex variable, to
`X` for `j = 0` and to zero otherwise. -/
def IsOrderSum (j : ℕ) (Φ : ℤ → StateRing) (X : LaurentSeries ℂ) : Prop :=
  ∀ e : ℤ, {e' : ℤ | (PowerSeries.coeff j (Φ e')).coeff e ≠ 0}.Finite ∧
    (if j = 0 then X.coeff e else 0) = ∑ᶠ e' : ℤ, (PowerSeries.coeff j (Φ e')).coeff e

/-- Nothing adds up to zero. -/
theorem IsOrderSum.zero (j : ℕ) : IsOrderSum j (fun _ => 0) 0 := fun e => by simp

/-- Sums of orders add. -/
theorem IsOrderSum.add {j : ℕ} {Φ Ψ : ℤ → StateRing} {X Y : LaurentSeries ℂ}
    (h : IsOrderSum j Φ X) (h' : IsOrderSum j Ψ Y) :
    IsOrderSum j (fun e' => Φ e' + Ψ e') (X + Y) := fun e => by
  obtain ⟨f₁, e₁⟩ := h e
  obtain ⟨f₂, e₂⟩ := h' e
  refine ⟨(f₁.union f₂).subset fun e' he => ?_, ?_⟩
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact he (by simp [hc.1, hc.2])
  · simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [finsum_add_distrib f₁ f₂, ← e₁, ← e₂]
    split_ifs <;> simp

/-- Integer multiples of orders. -/
theorem IsOrderSum.int_mul {j : ℕ} {Φ : ℤ → StateRing} {X : LaurentSeries ℂ}
    (h : IsOrderSum j Φ X) (u : ℤ) :
    IsOrderSum j (fun e' => (u : StateRing) * Φ e') ((u : LaurentSeries ℂ) * X) := fun e => by
  obtain ⟨f₁, e₁⟩ := h e
  have hs : ∀ e', (PowerSeries.coeff j ((u : StateRing) * Φ e')).coeff e =
      (u : ℂ) * (PowerSeries.coeff j (Φ e')).coeff e := fun e' => by
    rw [← zsmul_eq_mul, map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, zsmul_eq_mul]
  simp only [hs]
  refine ⟨f₁.subset fun e' he hc => he (by rw [hc, mul_zero]), ?_⟩
  rw [← mul_finsum' _ _ f₁, ← e₁]
  split_ifs
  · rw [← zsmul_eq_mul, ← zsmul_eq_mul, HahnSeries.coeff_smul]
  · rw [mul_zero]

/-- Sums of orders over a list. -/
theorem IsOrderSum.list_sum {α : Type*} {j : ℕ} (L : List α) {Φ : α → ℤ → StateRing}
    {X : α → LaurentSeries ℂ} (h : ∀ a ∈ L, IsOrderSum j (Φ a) (X a)) :
    IsOrderSum j (fun e' => (L.map fun a => Φ a e').sum) (L.map X).sum := by
  induction L with
  | nil => exact IsOrderSum.zero j
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Sums of orders over a finite set. -/
theorem IsOrderSum.finset_sum {α : Type*} {j : ℕ} (L : Finset α) {Φ : α → ℤ → StateRing}
    {X : α → LaurentSeries ℂ} (h : ∀ a ∈ L, IsOrderSum j (Φ a) (X a)) :
    IsOrderSum j (fun e' => ∑ a ∈ L, Φ a e') (∑ a ∈ L, X a) := by
  classical
  induction L using Finset.induction_on with
  | empty => simpa using IsOrderSum.zero j
  | insert a L ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a L)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A constant times the orders of a series adds up to the product. -/
theorem IsOrderSum.monomial (j : ℕ) (a : ℂ) (x : ℤ) (F : LaurentSeries ℂ) :
    IsOrderSum j (fun e' => constantCoefficient a x * constantCoefficient (F.coeff e') e')
      (HahnSeries.single x a * F) := fun e => by
  have hc : ∀ e', (PowerSeries.coeff j
      (constantCoefficient a x * constantCoefficient (F.coeff e') e')).coeff e =
      if j = 0 ∧ e' = e - x then a * F.coeff e' else 0 := fun e' => by
    rw [constantCoefficient, constantCoefficient, ← map_mul, PowerSeries.coeff_C]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, true_and, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
    · simp [hj]
  simp only [hc]
  refine ⟨(Set.finite_singleton (e - x)).subset fun e' he => ?_, ?_⟩
  · by_contra h
    exact he (if_neg fun h' => h h'.2)
  · rw [finsum_eq_single _ (e - x) fun e' he => if_neg fun h => he h.2]
    by_cases hj : j = 0
    · rw [if_pos hj, if_pos ⟨hj, rfl⟩, HahnSeries.coeff_single_mul]
    · rw [if_neg hj, if_neg fun h => hj h.1]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
  (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
  (oN : Manifold.Orientation (𝓡 n) N)

/-- **The part of the boundary operator with `K` vertices**, on Laurent series: for `K = 0` the de
Rham part, else the collapses. -/
def orderOperator : ℕ → (List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ) →
    List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ
  | 0, F, l => HahnSeries.single (1 : ℤ) ((-1) ^ (n + 1) * Complex.I) * fieldDerivation F l
  | K + 1, F, l => collapseField (orderKernel V G η oN K) F l

variable (F : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The orders of the de Rham part. -/
theorem isOrderSum_boundaryDeRhamAux (j : ℕ) :
    ∀ pre l, IsOrderSum j
      (fun e' => constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        boundaryDeRhamAux (G.boundaryData η) (orderPart F e') pre l)
      (HahnSeries.single (1 : ℤ) ((-1) ^ (n + 1) * Complex.I) * fieldDerivationAux F pre l) := by
  intro pre l
  induction l generalizing pre with
  | nil => simpa [boundaryDeRhamAux, fieldDerivationAux] using IsOrderSum.zero j
  | cons x l ih =>
    simp only [boundaryDeRhamAux, fieldDerivationAux, mul_add]
    refine IsOrderSum.add ?_ (ih _)
    simp only [mul_left_comm (constantCoefficient _ _) (koszulSign StateRing _ _),
      mul_left_comm (HahnSeries.single (1 : ℤ) _) (koszulSign (LaurentSeries ℂ) _ _),
      ← List.sum_map_mul_left]
    simp only [koszulSign, orderPart]
    have hd : fieldDifferential x = boundaryDifferential (G.boundaryData η) x := by
      rcases x with ⟨_ | ⟨inA, I, q⟩, v⟩ <;> rfl
    erw [hd]
    exact IsOrderSum.list_sum (j := j) (boundaryDifferential (G.boundaryData η) x)
      (Φ := fun y e' => (((((-1 : ℤ) * ((G.boundaryData η).variables ι).listDegree pre).negOnePow :
        ℤˣ) : ℤ) : StateRing) * (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          constantCoefficient ((F (pre ++ y :: l)).coeff e') e'))
      fun y _ => IsOrderSum.int_mul
        (IsOrderSum.monomial j _ _ (F (pre ++ y :: l))) _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- The orders of the collapses of `k' + 1` vertices. -/
theorem isOrderSum_collapseTerm (hn : n ≠ 0) (j k' : ℕ)
    (l : List (boundarySpace n N ι G.aPart).Point) :
    IsOrderSum j (fun e' => collapseTerm V (G.boundaryData η) oN k' (orderPart F e') l)
      (collapseField (orderKernel V G η oN k') F l) := by
  refine (congrArg (IsOrderSum j · _) (funext fun e' =>
    collapseTerm_eq_splitSum V (G.boundaryData η) hn oN k' (orderPart F e') l)).mpr ?_
  simp only [collapseField, listKernelValue_orderKernel, splitSum]
  have hsplits : ∀ l : List ((G.boundaryData η).variables ι).Point, ∃ L : List
      (List ((G.boundaryData η).variables ι).Point × List ((G.boundaryData η).variables ι).Point ×
        ℤ),
      splits StateRing l = L.map (fun p => (p.1, p.2.1, (p.2.2 : StateRing))) ∧
      splits (LaurentSeries ℂ) l = L.map (fun p => (p.1, p.2.1, (p.2.2 : LaurentSeries ℂ))) := by
    intro l
    induction l with
    | nil => exact ⟨[([], [], 1)], by simp [splits], by simp [splits]⟩
    | cons x l ih =>
      obtain ⟨L, h1, h2⟩ := ih
      refine ⟨L.flatMap fun p => [(x :: p.1, p.2.1, p.2.2), (p.1, x :: p.2.1,
        ((((G.boundaryData η).variables ι).degree x.1 *
          ((G.boundaryData η).variables ι).listDegree p.1).negOnePow : ℤ) * p.2.2)], ?_, ?_⟩ <;>
      · simp only [splits, h1, h2, List.flatMap_map, List.map_flatMap, List.map_cons, List.map_nil]
        refine List.flatMap_congr fun p _ => ?_
        simp [koszulSign]
  obtain ⟨L, hL₁, hL₂⟩ := hsplits l
  erw [hL₁, hL₂]
  refine (congrArg (IsOrderSum j · _) (funext fun e' => congrArg List.sum List.map_map)).mpr ?_
  refine (congrArg (IsOrderSum j _) (congrArg List.sum List.map_map)).mpr ?_
  refine IsOrderSum.list_sum (j := j) L
    (Φ := fun p e' => (p.2.2 : StateRing) * ∑ inA : Bool,
      if IsOnPart (G.boundaryData η) inA p.1 then ∑ τ : Fin (k' + 1) → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V (G.boundaryData η) τ p.1 inA),
          collapseScalar V (G.boundaryData η) inA τ p.1 P *
            listKernelValue (collapsedEntry (G.boundaryData η) oN inA
              (externalWord V (G.boundaryData η) τ p.1 P)
              (boundaryFaceDegree V (G.boundaryData η) p.1 τ P)
              (boundaryFaceForm V (G.boundaryData η) p.1 τ P oN inA))
              fun m => orderPart F e' (m ++ p.2.1)
      else 0) fun p _ => IsOrderSum.int_mul ?_ _
  refine IsOrderSum.finset_sum (j := j) _ fun inA _ => ?_
  by_cases hS : IsOnPart (G.boundaryData η) inA p.1
  swap
  · simp only [if_neg hS]
    exact IsOrderSum.zero j
  simp only [if_pos hS]
  refine IsOrderSum.finset_sum (j := j) _ fun τ _ =>
    IsOrderSum.finset_sum (j := j) _ fun P _ => ?_
  obtain ⟨a, x, hax⟩ : ∃ a x, collapseScalar V (G.boundaryData η) inA τ p.1 P =
      constantCoefficient a x := ⟨_, _, rfl⟩
  have hw : orderScalar V (G.boundaryData η) inA τ p.1 P = HahnSeries.single x a := by
    rw [orderScalar, hax, constantCoefficient, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C, laurentOfPolynomial_hbarMonomial]
  rw [hax, hw]
  unfold collapsedEntry seriesEntry
  by_cases hJ : externalWord V (G.boundaryData η) τ p.1 P = []
  · rw [dif_neg (not_not.2 hJ), dif_neg (not_not.2 hJ)]
    split_ifs with hq
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      simp only [← mul_assoc, constantCoefficient, ← map_mul, hbarMonomial,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single, add_zero,
        HahnSeries.C_apply, HahnSeries.single_mul_single]
      simp only [LaurentPolynomial.single_eq_C_mul_T]
      exact IsOrderSum.monomial j _ _ _
    · simpa [listKernelValue] using IsOrderSum.zero j
  · rw [dif_pos hJ, dif_pos hJ]
    split_ifs with hσ hσ' hσ'
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_mul]
      exact IsOrderSum.monomial j _ _ _
    · exact absurd hσ hσ'
    · exact absurd hσ' hσ
    · simpa [listKernelValue] using IsOrderSum.zero j

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The derivation of the fields is that of a linear vector field. -/
theorem fieldDerivation_eq_derivation (hA : IsClopen G.aPart) :
    fieldDerivation F = derivation (boundaryMap (ι := ι) (G.boundaryData η) hA) F := by
  suffices h : ∀ pre l, fieldDerivationAux F pre l =
      derivationAux (boundaryMap (ι := ι) (G.boundaryData η) hA) F pre l from funext fun l => h [] l
  intro pre l
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    have hd : (boundaryMap (ι := ι) (G.boundaryData η) hA).apply x = fieldDifferential x := by
      rcases x with ⟨_ | ⟨inA, I, q⟩, v⟩ <;> rfl
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg (fun ys => _ * (List.map _ ys).sum) hd.symm)
      (ih _))
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The derivation of a functional seen on an open set is seen there. -/
theorem isSeenOn_fieldDerivation {u : Set N} (hu : IsOpen u) (hF : IsSeenOn F u) :
    IsSeenOn (fieldDerivation F) u := by
  intro pre₀ post₀ inA I q α hα
  set x₀ : (boundarySpace n N ι G.aPart).Point := ⟨Sum.inr (inA, I, q), α⟩ with hx₀
  suffices h : ∀ pre l, x₀ ∈ pre ++ l → fieldDerivationAux F pre l = 0 from
    h [] _ (by simp [hx₀])
  intro pre l hmem
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    simp only [fieldDerivationAux]
    rw [ih (pre ++ [x]) (by simpa [List.mem_append, or_assoc] using hmem), add_zero]
    refine mul_eq_zero_of_right _ (List.sum_eq_zero fun z hz => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem h
      simpa [hx₀] using hF a (b ++ y :: l) inA I q α hα
    rcases List.mem_cons.1 h with h | h
    · subst h
      simp only [hx₀, fieldDifferential, List.mem_singleton] at hy
      subst hy
      refine hF pre l inA I (q + 1) _ fun z hz => signedDerivative_eq_zero_nhds _ _ _ _ ?_
      filter_upwards [hu.mem_nhds hz] with w hw
      exact hα w hw
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem h
      simpa [hx₀, List.append_assoc] using hF (pre ++ y :: a) b inA I q α hα

/-- **Each order of the boundary operator is additive over unions of components**, with the
Koszul sign. -/
theorem orderOperator_mul (hA : IsClopen G.aPart)
    (hsm : BoundaryFacesAreSmooth V (G.boundaryData η) oN) (s : TopologicalSpace.Clopens N)
    {f g : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ))
    (hg : g ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ))
    (hfs : IsSeenOn f (s : Set N)) (hgs : IsSeenOn g ((sᶜ : TopologicalSpace.Clopens N) : Set N))
    (K : ℕ) :
    orderOperator V G η oN K (mul f g) =
      mul (comap (partMap s) (orderOperator V G η oN K f)) g +
        mul (twist 1 f) (comap (partMap sᶜ) (orderOperator V G η oN K g)) := by
  rcases K with _ | K
  · have hderiv : ∀ p : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ,
        p ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ) →
        fieldDerivation p ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ) := by
      intro p hp
      rw [fieldDerivation_eq_derivation G η p hA]
      exact derivation_mem _ hp
    have hpart : ∀ (t : TopologicalSpace.Clopens N)
        (p : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ),
        p ∈ formalFunctionals (boundarySpace n N ι G.aPart) (LaurentSeries ℂ) →
        IsSeenOn p (t : Set N) →
        comap (partMap t) (orderOperator V G η oN 0 p) =
          HahnSeries.single (1 : ℤ) ((-1) ^ (n + 1) * Complex.I) • fieldDerivation p := by
      intro t p hp hps
      funext l
      rw [comap_partMap]
      exact congrArg (_ * ·) (map_fieldPart_eq t (isSeenOn_fieldDerivation G p t.isClopen.isOpen hps)
        (hderiv p hp) [] l)
    have hL : fieldDerivation (mul f g) =
        mul (fieldDerivation f) g + mul (twist 1 f) (fieldDerivation g) := by
      have hk : twist (-1) f = twist 1 f := funext fun l => by
        simp [twist, koszulSign, Int.negOnePow_neg]
      simp only [fieldDerivation_eq_derivation G η _ hA]
      refine (derivation_mul (boundaryMap (ι := ι) (G.boundaryData η) hA) f g).trans
        (congrArg₂ (· + ·) rfl ?_)
      exact congrArg (fun z => mul z _) hk
    rw [hpart s f hf hfs, hpart sᶜ g hg hgs, _root_.BVBFV.smul_mul', _root_.BVBFV.mul_smul',
      ← smul_add, ← hL]
    rfl
  · exact collapseField_mul s (length_le_of_mem_orderKernel oN K) hf hg hfs hgs
      (isSplitKernel_orderKernel oN s hsm K hf hg hfs hgs)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the boundary operator at a given number of vertices. -/
theorem isOrderSum_boundaryOperator (hn : n ≠ 0) (K : ℕ)
    (l : List (boundarySpace n N ι G.aPart).Point) (e : ℤ) :
    {e' : ℤ | (PowerSeries.coeff K
        (boundaryOperator V (G.boundaryData η) oN (orderPart F e') l)).coeff e ≠ 0}.Finite ∧
      (orderOperator V G η oN K F l).coeff e = ∑ᶠ e' : ℤ, (PowerSeries.coeff K
        (boundaryOperator V (G.boundaryData η) oN (orderPart F e') l)).coeff e := by
  have h0 := fun j => isOrderSum_boundaryDeRhamAux G η F j [] l e
  rcases K with _ | K
  · have hc : ∀ e', PowerSeries.coeff 0
        (boundaryOperator V (G.boundaryData η) oN (orderPart F e') l) =
        PowerSeries.coeff 0 (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          boundaryDeRhamAux (G.boundaryData η) (orderPart F e') [] l) := fun e' => by
      refine (map_add (PowerSeries.coeff 0) _ _).trans ((congrArg (_ + ·) ?_).trans (add_zero _))
      exact (PowerSeries.coeff_mk _ _).trans rfl
    simp only [hc]
    refine ⟨(h0 0).1, ?_⟩
    have := (h0 0).2
    rw [if_pos rfl] at this
    exact this
  · have hc : ∀ e', (PowerSeries.coeff (K + 1)
        (boundaryOperator V (G.boundaryData η) oN (orderPart F e') l)).coeff e =
        (PowerSeries.coeff (K + 1) (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          boundaryDeRhamAux (G.boundaryData η) (orderPart F e') [] l)).coeff e +
        ∑ k' ∈ Finset.range (K + 1), (PowerSeries.coeff (K + 1 - (k' + 1))
          (collapseTerm V (G.boundaryData η) oN k' (orderPart F e') l)).coeff e := fun e' => by
      refine (congrArg (fun z : LaurentPolynomial ℂ => z.coeff e)
        (map_add (PowerSeries.coeff (K + 1)) _ _)).trans ?_
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      refine congrArg (_ + ·) ?_
      refine (congrArg (fun z : LaurentPolynomial ℂ => z.coeff e)
        (PowerSeries.coeff_mk _ _)).trans ?_
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hk := fun k' => isOrderSum_collapseTerm V G η oN F hn (K + 1 - (k' + 1)) k' l e
    simp only [hc]
    have hf : ((Function.support fun e' => ∑ k' ∈ Finset.range (K + 1),
        (PowerSeries.coeff (K + 1 - (k' + 1))
          (collapseTerm V (G.boundaryData η) oN k' (orderPart F e') l)).coeff e)).Finite :=
      ((Finset.range (K + 1)).finite_toSet.biUnion fun k' _ => (hk k').1).subset fun e' he => by
        obtain ⟨k', h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
        exact Set.mem_biUnion h1 h2
    refine ⟨((h0 (K + 1)).1.union hf).subset fun e' he => ?_, ?_⟩
    · by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_support, not_or, not_not] at h
      exact he (by rw [h.1, h.2, add_zero])
    · rw [finsum_add_distrib (h0 (K + 1)).1 hf, ← (h0 (K + 1)).2, if_neg (Nat.succ_ne_zero K),
        zero_add, finsum_sum_comm _ _ fun k' _ => (hk k').1,
        Finset.sum_eq_single_of_mem K (Finset.self_mem_range_succ K) fun k' hk' hne => ?_]
      · rw [← (hk K).2, if_pos (Nat.sub_self _)]
        rfl
      · rw [← (hk k').2, if_neg]
        have := Finset.mem_range.1 hk'
        omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A formal image is the sum over the numbers of vertices**, coefficient by coefficient. -/
theorem coeff_formalImage (hn : n ≠ 0)
    {F' : List (boundarySpace n N ι G.aPart).Point → LaurentSeries ℂ}
    (h : IsFormalImage (W := boundarySpace n N ι G.aPart)
      (boundaryOperator V (G.boundaryData η) oN) F F')
    (l : List (boundarySpace n N ι G.aPart).Point) (e : ℤ) :
    {K : ℕ | (orderOperator V G η oN K F l).coeff e ≠ 0}.Finite ∧
      (F' l).coeff e = ∑ᶠ K : ℕ, (orderOperator V G η oN K F l).coeff e := by
  obtain ⟨hfin, hval⟩ := h l e
  set Z : ℤ × ℕ → ℂ := fun p =>
    (PowerSeries.coeff p.2 (boundaryOperator V (G.boundaryData η) oN (orderPart F p.1) l)).coeff e
  have hK : ∀ K, (orderOperator V G η oN K F l).coeff e = ∑ᶠ e', Z (e', K) := fun K =>
    (isOrderSum_boundaryOperator V G η oN F hn K l e).2
  have hswap : (Function.support fun p : ℕ × ℤ => Z (p.2, p.1)).Finite :=
    (hfin.image Prod.swap).subset fun p hp => ⟨Prod.swap p, hp, Prod.swap_swap p⟩
  refine ⟨(hswap.image Prod.fst).subset fun K hK' => ?_, ?_⟩
  · by_contra h'
    refine hK' ((hK K).trans (finsum_eq_zero_of_forall_eq_zero fun e' => ?_))
    by_contra hz
    exact h' ⟨(K, e'), hz, rfl⟩
  · simp only [hK]
    rw [hval, ← finsum_curry (fun p : ℕ × ℤ => Z (p.2, p.1)) hswap]
    exact (finsum_comp_equiv (Equiv.prodComm ℕ ℤ) (f := Z)).symm

end QuantisationTheory.BVBFV.Union
