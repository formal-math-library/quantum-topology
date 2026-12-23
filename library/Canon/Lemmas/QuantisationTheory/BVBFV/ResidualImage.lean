/-
The image of a functional with Laurent series as values under the boundary operator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.ConstantCoefficient
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualCollapseBound
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction
import Mathlib.Data.Set.Finite.List

/-!
# The boundary operator on Laurent series

If a formal functional has for the lists of given words its powers of `ħ` bounded below, then on
each list and at each power of `ħ` only finitely many orders and vertex numbers contribute to its
image under the boundary operator: the exponents grow with the vertices and the words that appear
are bounded.  So the image with the vertex variable set to one exists.

## Main definitions

* `QuantisationTheory.BVBFV.wordShape`: the words of a list.
* `QuantisationTheory.BVBFV.HasLowerOrders`: orders bounded below on lists of given words.

## Main results

* `QuantisationTheory.BVBFV.exists_shapes_boundaryOperator`,
  `QuantisationTheory.BVBFV.exists_bound_boundaryOperator`: the finitely many contributions.
* `QuantisationTheory.BVBFV.exists_isFormalImage_boundaryOperator`: the image exists.
* `QuantisationTheory.BVBFV.hasLowerOrders_of_mem_stateSpace`: states qualify.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

/-- The words and representations of a list of variables. -/
def wordShape (l : List (G.variables ι).Point) : List (Option (Bool × List ι)) :=
  l.map fun x => CompositeIndex.block? x.1

/-- The number of letters in a list of variables. -/
def letterCount (l : List (G.variables ι).Point) : ℕ :=
  (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum

/-- On the lists of given words the powers of `ħ` of `F` are bounded below. -/
def HasLowerOrders (F : List (G.variables ι).Point → LaurentSeries ℂ) : Prop :=
  ∀ ws : List (Option (Bool × List ι)), ∃ e₀ : ℤ, ∀ l, wordShape l = ws →
    ∀ a < e₀, (F l).coeff a = 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The collapsed vertices have at most the letters of the list. -/
theorem sum_blockAt_le {S l : List (G.variables ι).Point} (h : S.Sublist l) :
    ∑ b, (blockAt G S b).2.length ≤ letterCount l := by
  refine le_trans ?_ (List.Sublist.sum_le_sum
    (h.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length)
    fun _ _ => Nat.zero_le _)
  have e := Fin.sum_univ_fun_getElem (boundaryPositions G S)
    (fun a => ((CompositeIndex.block? (S.get a).1).getD (true, [])).2.length)
  refine le_trans (le_of_eq e) (le_trans (((List.filter_sublist (l := List.finRange S.length)).map _
    ).sum_le_sum fun _ _ => Nat.zero_le _) (le_of_eq ?_))
  conv_rhs => rw [← List.map_get_finRange S, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of a sublist is bounded by the degrees of the list. -/
theorem abs_listDegree_le {S l : List (G.variables ι).Point} (h : S.Sublist l) :
    |(G.variables ι).listDegree S| ≤
      ((l.map fun x => ((G.variables ι).degree x.1).natAbs).sum : ℕ) := by
  have h1 : |(G.variables ι).listDegree S| ≤
      ((S.map fun x => ((G.variables ι).degree x.1).natAbs).sum : ℕ) := by
    clear h
    induction S with
    | nil => simp [GradedSpace.listDegree]
    | cons x S ih =>
      simp only [GradedSpace.listDegree, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [Int.natCast_natAbs]
  exact h1.trans (Nat.cast_le.2 ((h.map _).sum_le_sum fun _ _ => Nat.zero_le _))

/-- The coefficient of a constant. -/
theorem coeff_coeff_constantCoefficient (a : ℂ) (e e' : ℤ) (K : ℕ) :
    (PowerSeries.coeff K (constantCoefficient a e)).coeff e' =
      if K = 0 ∧ e' = e then a else 0 := by
  rw [constantCoefficient, PowerSeries.coeff_C]
  by_cases hK : K = 0
  · subst hK
    simp [coeff_hbarMonomial]
  · simp [hK]

variable {V : Interaction n M ι} [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)
  {F : List (G.variables ι).Point → LaurentSeries ℂ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The value after a collapse of one order is a monomial of this order, which vanishes with the
coefficients it uses and with the form of the face. -/
theorem exists_collapsedValue_orderPart (hn : n ≠ 0)
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) (inA : Bool) (J : List ι) (q : ℕ)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) (a : ℤ)
    (T : List (G.variables ι).Point) :
    ∃ z, collapsedValue G oN inA J q σ (orderPart F a) T = constantCoefficient z a ∧
      ((∀ l, (wordShape l = some (inA, J) :: wordShape T ∨ wordShape l = wordShape T) →
        (F l).coeff a = 0) → z = 0) ∧
      (σ = 0 → z = 0) := by
  unfold collapsedValue
  split_ifs with hJ hσ
  · refine ⟨_, rfl, fun h => h _ (Or.inl rfl), fun h0 => ?_⟩
    subst h0
    have h := ResidualStates.map_zero_vector hF [] T
      (Sum.inr (inA, ⟨J, hJ⟩, q) : (G.variables ι).Index)
    rw [List.nil_append] at h
    exact (congrArg (HahnSeries.coeff · a) h).trans rfl
  · exact ⟨0, by simp [constantCoefficient, hbarMonomial], fun _ => rfl, fun _ => rfl⟩
  · refine ⟨((Manifold.integral (𝓡 n) oN σ : ℝ) : ℂ) * (F T).coeff a, ?_, fun h => ?_, fun h0 => ?_⟩
    · rw [orderPart, constantCoefficient_mul, zero_add]
    · rw [h T (Or.inr rfl), mul_zero]
    · subst h0
      refine mul_eq_zero_of_left (Complex.ofReal_eq_zero.2 ?_) _
      unfold Manifold.integral
      split_ifs
      · exact finsum_eq_zero_of_forall_eq_zero fun c =>
          (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => mul_zero _)).trans
            (MeasureTheory.integral_zero _ _)
      · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The derivation of one order is a monomial of this order. -/
theorem exists_boundaryDeRhamAux_orderPart (a : ℤ) (pre l : List (G.variables ι).Point) :
    ∃ z, boundaryDeRhamAux G (orderPart F a) pre l = constantCoefficient z a ∧
      ((∀ l', wordShape l' = wordShape (pre ++ l) → (F l').coeff a = 0) → z = 0) := by
  induction l generalizing pre with
  | nil => exact ⟨0, by simp [boundaryDeRhamAux, constantCoefficient, hbarMonomial], fun _ => rfl⟩
  | cons x l ih =>
    obtain ⟨z, hz, hz0⟩ := ih (pre ++ [x])
    obtain ⟨r | ⟨b, I, q⟩, α⟩ := x
    · refine ⟨z, ?_, fun h => hz0 fun l' hl' => h l' (by simpa using hl')⟩
      simp [boundaryDeRhamAux, boundaryDifferential, hz]
    · simp only [boundaryDeRhamAux, boundaryDifferential, hz, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      set y : (G.variables ι).Point := ⟨Sum.inr (b, I, q + 1),
        signedDerivative (bif b then G.aPart else G.aPartᶜ)
          (compositeDegree n b I.1.length - q) q α⟩
      refine ⟨((((-1 : ℤ) * (G.variables ι).listDegree pre).negOnePow : ℤˣ) : ℤ) *
        (F (pre ++ y :: l)).coeff a + z, ?_, fun h => ?_⟩
      · rw [koszulSign, orderPart, unit_mul_constantCoefficient]
        simp [constantCoefficient, hbarMonomial, map_add, add_mul]
      · rw [h _ (by simp [wordShape, y, CompositeIndex.block?]),
          hz0 fun l' hl' => h l' (by simpa using hl'), mul_zero, add_zero]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The derivation of one order is this order of the derivation of the fields. -/
theorem boundaryDeRhamAux_orderPart (F : List (G.variables ι).Point → LaurentSeries ℂ)
    (p : ℤ) : ∀ pre l : List (G.variables ι).Point,
      boundaryDeRhamAux G (orderPart F p) pre l = constantCoefficient
        ((fieldDerivationAux (aPart := G.aPart) (deg := G.deg) F pre l).coeff p) p
  | pre, [] => by simp [boundaryDeRhamAux, fieldDerivationAux, constantCoefficient, hbarMonomial]
  | pre, x :: l => by
    rw [boundaryDeRhamAux, fieldDerivationAux, boundaryDeRhamAux_orderPart F p (pre ++ [x]) l]
    obtain ⟨r | ⟨b, I, q⟩, α⟩ := x
    · simp [boundaryDifferential, fieldDifferential]
    · simp only [boundaryDifferential, fieldDifferential, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, koszulSign, orderPart, HahnSeries.coeff_add]
      rw [← zsmul_eq_mul, ← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul, zsmul_eq_mul,
        unit_mul_constantCoefficient]
      simp [constantCoefficient, hbarMonomial, map_add]
      erw [add_mul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- **Finitely many words and vertices contribute**, for all functionals and all lists of given
words with bounded degrees alike: to the power `ħ ^ e` on the list `l` contribute orders `a` of
the values on lists of finitely many words, and vertex numbers bounded by twice `e - a`, up to the
letters. -/
theorem exists_shapes_boundaryOperator_of_wordShape [Fintype ι] (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V G)
    (s : List (Option (Bool × List ι))) (D : ℕ) :
    ∃ Ws : Set (List (Option (Bool × List ι))), Ws.Finite ∧
      ∀ l : List (G.variables ι).Point, wordShape l = s →
      (l.map fun x => ((G.variables ι).degree x.1).natAbs).sum ≤ D →
      ∀ F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ), ∀ (a : ℤ) (K : ℕ) (e : ℤ),
        (PowerSeries.coeff K (boundaryOperator V G oN (orderPart F a) l)).coeff e ≠ 0 →
          (∃ m, wordShape m ∈ Ws ∧ (F m).coeff a ≠ 0) ∧ (K : ℤ) ≤ 2 * (e - a) + letterCount l := by
  set B : ℕ := (s.map fun o => (o.getD (true, [])).2.length).sum + D + (n + 1) with hB
  have hfin : (Set.range fun p : {t : List (Option (Bool × List ι)) | t.Sublist s} ×
      Option (Bool × {J : List ι | J.length ≤ B}) =>
      (p.2.elim [] fun q => [some (q.1, q.2.1)]) ++ p.1.1).Finite := by
    have : Finite {J : List ι | J.length ≤ B} := (List.finite_length_le ι B).to_subtype
    have : Finite {t : List (Option (Bool × List ι)) | t.Sublist s} :=
      (s.sublists.finite_toSet.subset fun t ht => List.mem_sublists.2 ht).to_subtype
    exact Set.finite_range _
  refine ⟨_, hfin.insert s, fun l hl hdeg F hF a K e hne => ?_⟩
  subst hl
  rw [boundaryOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
  by_cases h0 : (PowerSeries.coeff K (boundaryDeRhamOperator G (orderPart F a) l)).coeff e = 0
  · rw [h0, zero_add, perturbativeBoundaryOperator, PowerSeries.coeff_mk,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
    obtain ⟨k', hk', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [collapseTerm, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
    obtain ⟨inA, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
    obtain ⟨A, hA, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
    set S := ((List.finRange l.length).filter fun b => b ∈ A).map l.get with hS
    set T := ((List.finRange l.length).filter fun b => b ∉ A).map l.get with hT
    obtain ⟨τ, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨Q, hQ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨z, hz, hzlow, hzσ⟩ := exists_collapsedValue_orderPart oN hn hF inA
      (externalWord V G τ S Q) _ (boundaryFaceForm V G S τ Q oN inA) a T
    rw [hz, constantCoefficient_mul, coeff_coeff_constantCoefficient] at hne
    obtain ⟨⟨hK, he⟩, hcz⟩ : (K - (k' + 1) = 0 ∧ e = collapseExponent Q + a) ∧ _ :=
      ite_ne_right_iff.1 hne
    have hz0 : z ≠ 0 := fun h => hcz (by rw [h, mul_zero])
    have hsub : S.Sublist l := by
      rw [hS]
      exact (List.filter_sublist.map _).trans (by rw [List.map_get_finRange])
    have hkK := Finset.mem_range.1 hk'
    have hexp := vertices_le_collapseExponent h3 Q
    have hL := sum_blockAt_le hsub
    rw [← Nat.cast_sum] at hexp
    refine ⟨?_, by omega⟩
    have hon : IsOnPart G inA S := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hS ▸ hx)
      exact (Finset.mem_filter.1 hA).2 b (by simpa using (List.mem_filter.1 hb).2)
    have hdim : k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Q := by
      by_contra hd
      exact hz0 (hzσ (funext fun y => if_neg fun h => hd h.2))
    have hJ : (externalWord V G τ S Q).length ≤ B := by
      have h1 := hwords inA k' τ S Q hon (Finset.mem_filter.1 hQ).2 hdim
      have h2 := abs_listDegree_le hsub
      rw [← Nat.cast_sum] at h1
      have hsum : letterCount l =
          ((wordShape l).map fun o => (o.getD (true, [])).2.length).sum := by
        rw [letterCount, wordShape, List.map_map]
        rfl
      simp only [B]
      omega
    by_contra hm'
    refine hz0 (hzlow fun m hm => not_not.1 fun hc => hm' ⟨m, ?_, hc⟩)
    have hT' : wordShape T ∈ {t | t.Sublist (wordShape l)} := by
      rw [hT]
      exact ((List.filter_sublist.map _).trans (by rw [List.map_get_finRange])).map _
    rcases hm with hm | hm
    · exact Or.inr ⟨(⟨_, hT'⟩, some (inA, ⟨_, hJ⟩)), hm.symm⟩
    · exact Or.inr ⟨(⟨_, hT'⟩, none), hm.symm⟩
  · obtain ⟨z, hz, hz0⟩ := exists_boundaryDeRhamAux_orderPart (F := F) a [] l
    rw [boundaryDeRhamOperator, hz, constantCoefficient_mul,
      coeff_coeff_constantCoefficient] at h0
    obtain ⟨⟨hK, he⟩, hcz⟩ := ite_ne_right_iff.1 h0
    refine ⟨?_, by omega⟩
    by_contra hm'
    refine hcz ?_
    rw [hz0 fun m hm => not_not.1 fun hc => hm' ⟨m, Or.inl hm, hc⟩, mul_zero]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The finitely many words for one list. -/
theorem exists_shapes_boundaryOperator [Fintype ι] (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V G)
    (l : List (G.variables ι).Point) :
    ∃ Ws : Set (List (Option (Bool × List ι))), Ws.Finite ∧
      ∀ F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ), ∀ (a : ℤ) (K : ℕ) (e : ℤ),
        (PowerSeries.coeff K (boundaryOperator V G oN (orderPart F a) l)).coeff e ≠ 0 →
          (∃ m, wordShape m ∈ Ws ∧ (F m).coeff a ≠ 0) ∧ (K : ℤ) ≤ 2 * (e - a) + letterCount l := by
  obtain ⟨Ws, hfin, hWs⟩ := exists_shapes_boundaryOperator_of_wordShape oN hn h3 hwords
    (wordShape l) (l.map fun x => ((G.variables ι).degree x.1).natAbs).sum
  exact ⟨Ws, hfin, hWs l rfl le_rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Only finitely many orders and vertices contribute**: to the power `ħ ^ e` on the list `l`
contribute orders `a` bounded below and vertex numbers bounded by twice `e - a`, up to the
letters. -/
theorem exists_bound_boundaryOperator [Fintype ι] (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V G)
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) (hlow : HasLowerOrders F)
    (l : List (G.variables ι).Point) :
    ∃ e₀ : ℤ, ∀ (a : ℤ) (K : ℕ) (e : ℤ),
      (PowerSeries.coeff K (boundaryOperator V G oN (orderPart F a) l)).coeff e ≠ 0 →
        e₀ ≤ a ∧ (K : ℤ) ≤ 2 * (e - a) + letterCount l := by
  obtain ⟨Ws, hWs, hshapes⟩ := exists_shapes_boundaryOperator oN hn h3 hwords l
  choose low hlow using hlow
  obtain ⟨e₀, he₀⟩ := (hWs.image low).bddBelow
  refine ⟨e₀, fun a K e hne => ?_⟩
  obtain ⟨⟨m, hm, hne⟩, hK⟩ := hshapes F hF a K e hne
  exact ⟨(he₀ ⟨_, hm, rfl⟩).trans (not_lt.1 fun ha => hne (hlow _ m rfl a ha)), hK⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The image under the boundary operator exists.** -/
theorem exists_isFormalImage_boundaryOperator [Fintype ι] (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V G)
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) (hlow : HasLowerOrders F) :
    ∃ F', IsFormalImage (boundaryOperator V G oN) F F' := by
  choose low hbound using exists_bound_boundaryOperator oN hn h3 hwords hF hlow
  have hfin : ∀ l e, {p : ℤ × ℕ | (PowerSeries.coeff p.2
      (boundaryOperator V G oN (orderPart F p.1) l)).coeff e ≠ 0}.Finite := fun l e =>
    ((Set.finite_Icc (low l) (e + letterCount l)).prod
      (Set.finite_Iic (2 * (e - low l) + letterCount l).toNat)).subset fun p hp => by
        obtain ⟨h1, h2⟩ := hbound l p.1 p.2 e hp
        refine ⟨⟨h1, by omega⟩, ?_⟩
        simp only [Set.mem_Iic]
        omega
  refine ⟨fun l => HahnSeries.ofSuppBddBelow (fun e => ∑ᶠ p : ℤ × ℕ, (PowerSeries.coeff p.2
      (boundaryOperator V G oN (orderPart F p.1) l)).coeff e) ⟨low l - letterCount l,
      fun e he => ?_⟩,
    fun l e => ⟨hfin l e, rfl⟩⟩
  obtain ⟨p, hp⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
    (by simpa [finsum_mem_univ] using he)
  obtain ⟨h1, h2⟩ := hbound l p.1 p.2 e hp.2
  omega

section States

variable {ρ : Type} {deg : ρ → ℕ} {oN}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- A list of composite fields of given words is the list of fields of some form degrees. -/
theorem exists_variableList_eq {η : (p : M × M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    (l : List ((G.boundaryData η).variables ι).Point) (k : ℕ) (c : Fin k → WordKind ι)
    (hl : wordShape l = List.ofFn fun a => some ((c a).1, (c a).2.1)) :
    ∃ (q : Fin k → ℕ) (β : ∀ a, KindForms n N G.aPart ((c a).inDegree (q a))),
      variableList [] (fun a => (c a).inDegree (q a)) β = l := by
  induction l generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa [wordShape] using (congrArg List.length hl).symm
    exact ⟨fun a => a.elim0, fun a => a.elim0, rfl⟩
  | cons x l ih =>
    rcases k with _ | k
    · simp [wordShape] at hl
    · rw [List.ofFn_succ] at hl
      simp only [wordShape, List.map_cons, List.cons.injEq] at hl
      obtain ⟨q, β, hβ⟩ := ih k (fun a => c a.succ) hl.2
      obtain ⟨⟨_, _, r⟩ | ⟨b, I, q₀⟩, α⟩ := x
      · exact (r : Empty).elim
      have hx := Option.some.inj hl.1
      simp only [Prod.mk.injEq] at hx
      obtain ⟨hb, hI⟩ := hx
      obtain rfl : b = (c 0).1 := hb
      obtain rfl : I = (c 0).2 := Subtype.ext hI
      refine ⟨Fin.cons q₀ q, Fin.cons α β, ?_⟩
      simp only [variableList, List.map_nil, List.nil_append] at hβ ⊢
      rw [List.ofFn_succ, ← hβ]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **States without residual fields have lower orders on lists of given words.** -/
theorem hasLowerOrders_of_mem_stateSpace {η : (p : M × M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    {F : List ((G.boundaryData η).variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι G.aPart Empty (G.boundaryData η).deg oN) : HasLowerOrders F := by
  intro ws
  by_cases hws : ∃ k, ∃ c : Fin k → WordKind ι, ws = List.ofFn fun a => some ((c a).1, (c a).2.1)
  · obtain ⟨k, c, rfl⟩ := hws
    obtain ⟨⟨e₀, he⟩, -⟩ := hF.2.2 [] k c
    refine ⟨e₀, fun l hl a ha => ?_⟩
    obtain ⟨q, β, rfl⟩ := exists_variableList_eq l k c hl
    exact he a ha q β
  · refine ⟨0, fun l hl _ _ => absurd ?_ hws⟩
    subst hl
    clear hF
    induction l with
    | nil => exact ⟨0, fun a => a.elim0, rfl⟩
    | cons x l ih =>
      obtain ⟨k, c, hc⟩ : ∃ k, ∃ c : Fin k → WordKind ι,
          wordShape l = List.ofFn fun a => some ((c a).1, (c a).2.1) := by
        by_contra h
        exact hws (absurd (ih h) h)
      obtain ⟨⟨_, _, r⟩ | ⟨b, I, q₀⟩, α⟩ := x
      · exact (r : Empty).elim
      · refine ⟨k + 1, Fin.cons (b, I) c, ?_⟩
        rw [List.ofFn_succ]
        simp only [wordShape, List.map_cons] at hc ⊢
        rw [hc]
        rfl

end States

end QuantisationTheory.BVBFV
