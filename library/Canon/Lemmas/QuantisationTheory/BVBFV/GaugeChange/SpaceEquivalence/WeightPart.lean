/-
The grading of cubic theories and the weight part of a series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualCollapseBound
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundaryOrders
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.StateWindow

/-!
# Weight-bounded primitives

For cubic interactions `ħ² Δ + Ω` raises twice the power of `ħ` plus the weight of the list less
the number of vertices by exactly two.  So a series with a weight bound which is the value of
`ħ² Δ + Ω` at a formal functional is its value at the part of this functional within the bound.

## Main definitions

* `QuantisationTheory.BVBFV.weightPart`: the part of a series within a bound.

## Main results

* `QuantisationTheory.BVBFV.coeff_masterOperator_eq_of_grade`: the operator is homogeneous.
* `QuantisationTheory.BVBFV.exists_primitive_hasWeightBound`: the primitive within the bound.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] {V : Interaction n M ι} {G : GaugeData n M N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- A coefficient times a monomial. -/
theorem coeff_monomialCoefficient_mul (c : ℂ) (x : ℤ) (f : StateRing) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (constantCoefficient c x * f)).coeff e =
      c * (PowerSeries.coeff K f).coeff (e - x) := by
  rw [coeff_constantCoefficient_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e - x) fun m _ =>
    ⟨fun h => by omega, fun h => by omega⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The weight of the fields of a collapsing list. -/
theorem sum_variableWeight_eq_sum_blockAt {inA : Bool} {S : List (G.variables ι).Point}
    (hS : IsOnPart G inA S) :
    (S.map variableWeight).sum = ∑ b, (blockAt G S b).2.length := by
  rw [sum_variableWeight_eq_of_wordShape rfl]
  have e' := Fin.sum_univ_fun_getElem (boundaryPositions G S)
    (fun b => ((CompositeIndex.block? (S.get b).1).getD (true, [])).2.length)
  refine Eq.trans ?_ e'.symm
  rw [boundaryPositions_of_isOnPart hS, wordShape, List.map_map]
  conv_lhs => rw [← List.map_get_finRange S, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
  obtain ⟨J, hJ⟩ := hS (S.get b) (List.get_mem _ _)
  simp only [Function.comp_apply, hJ, Option.elim, Option.getD_some]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The operator is homogeneous**: its coefficient at `ħ ^ e` and `K` vertices on `l` sees the
coefficients two below in the grading only. -/
theorem coeff_masterOperator_eq_of_grade (hn : n ≠ 0) (hcubic : ∀ t, V.arity t = 3)
    {F F' : List (G.variables ι).Point → StateRing} {l : List (G.variables ι).Point} {K : ℕ}
    {e : ℤ}
    (h : ∀ (m : List (G.variables ι).Point) (j : ℕ) (a : ℤ),
      2 * a + ((m.map variableWeight).sum : ℕ) - j + 2 =
          2 * e + ((l.map variableWeight).sum : ℕ) - K →
        (PowerSeries.coeff j (F m)).coeff a = (PowerSeries.coeff j (F' m)).coeff a) :
    (PowerSeries.coeff K (masterOperator V G oN F l)).coeff e =
      (PowerSeries.coeff K (masterOperator V G oN F' l)).coeff e := by
  simp only [masterOperator, boundaryOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · simp only [residualLaplacian, Finset.mul_sum, map_sum, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [coeff_monomialCoefficient_mul, coeff_koszulSign_mul, hbarMonomial,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (h _ _ _ ?_))
    simp [residualPoint, variableWeight]
    omega
  · simp only [boundaryDeRhamOperator, coeff_monomialCoefficient_mul]
    refine congrArg₂ (· * ·) rfl ?_
    have haux : ∀ (l' pre : List (G.variables ι).Point),
        ((pre ++ l').map variableWeight).sum = (l.map variableWeight).sum →
          (PowerSeries.coeff K (boundaryDeRhamAux G F pre l')).coeff (e - 1) =
            (PowerSeries.coeff K (boundaryDeRhamAux G F' pre l')).coeff (e - 1) := by
      intro l'
      induction l' with
      | nil => intros; rfl
      | cons x l' ih =>
        intro pre hpre
        simp only [boundaryDeRhamAux, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          coeff_koszulSign_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single_mul_apply]
        refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl ?_)
          (ih (pre ++ [x]) (by rw [List.append_assoc]; exact hpre))
        obtain ⟨_ | ⟨inA, I, q⟩, v⟩ := x
        · rfl
        · simp only [boundaryDifferential, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          refine h _ _ _ ?_
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
            variableWeight, Sum.elim_inr] at hpre ⊢
          omega
    exact haux l [] rfl
  · simp only [perturbativeBoundaryOperator, PowerSeries.coeff_mk, collapseTerm, map_sum,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k' hk' => Finset.sum_congr rfl fun inA _ =>
      Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun Q hQ => ?_
    have hE := two_mul_internalEdgeCount (Finset.mem_filter.1 hQ).2.1
    have hJ := length_externalWord Q
    clear hQ
    revert hE hJ Q
    generalize hS : List.map l.get (List.filter _ (List.finRange l.length)) = S
    generalize hT : List.map l.get (List.filter _ (List.finRange l.length)) = T
    intro Q hE hJ
    have hon : IsOnPart G inA S := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hS.symm ▸ hx)
      exact (Finset.mem_filter.1 hA).2 b (by simpa using (List.mem_filter.1 hb).2)
    have hl : (l.map variableWeight).sum =
        (S.map variableWeight).sum + (T.map variableWeight).sum := by
      rw [← List.sum_append, ← List.map_append]
      refine List.Perm.sum_eq (List.Perm.map _ ?_)
      rw [← hS, ← hT, ← List.map_append]
      conv_lhs => rw [← List.map_get_finRange l]
      simpa only [decide_not] using
        (List.filter_append_perm (fun b => decide (b ∈ A)) (List.finRange l.length)).symm.map l.get
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (HalfEdge V G τ S))) (fun g => (Q g).isSome = true)
    have htot : (Finset.univ : Finset (HalfEdge V G τ S)).card =
        3 * (k' + 1) + ∑ b, (blockAt G S b).2.length := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
      simp only [Fintype.card_fin, hcubic, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.mul_comm (k' + 1)]
    rw [← hE, ← hJ, htot] at hcard
    rw [sum_variableWeight_eq_sum_blockAt hon] at hl
    have hk := Finset.mem_range.1 hk'
    simp only [coeff_monomialCoefficient_mul]
    refine congrArg₂ (· * ·) rfl ?_
    simp only [collapsedValue]
    split_ifs with hne
    · refine h _ _ _ ?_
      simp only [List.map_cons, List.sum_cons, variableWeight, Sum.elim_inr, Nat.cast_add, hl,
        ← Nat.cast_sum]
      omega
    · rfl
    · simp only [coeff_monomialCoefficient_mul, sub_zero]
      refine congrArg₂ (· * ·) rfl (h _ _ _ ?_)
      simp only [not_not] at hne
      simp only [hne, List.length_nil, hl, Nat.cast_add, ← Nat.cast_sum] at hcard ⊢
      omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The operator of the master equation is zero at zero. -/
theorem masterOperator_zero : masterOperator V G oN 0 = 0 := by
  have := StateScaling.masterOperator_smul (V := V) (G := G) (oN := oN) (0 : StateRing) 0
  simpa using this

/-- The coefficients of a series within the bound `c`. -/
def weightPart (c : ℤ) (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing := fun l =>
  PowerSeries.mk fun K => AddMonoidAlgebra.ofCoeff ((PowerSeries.coeff K (F l)).coeff.filter
    fun e => (K : ℤ) ≤ 2 * e + (((l.map variableWeight).sum : ℕ) + c))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- Its coefficients. -/
theorem coeff_weightPart (c : ℤ) (F : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (weightPart c F l)).coeff e =
      if (K : ℤ) ≤ 2 * e + (((l.map variableWeight).sum : ℕ) + c) then
        (PowerSeries.coeff K (F l)).coeff e else 0 := by
  simp [weightPart, Finsupp.filter_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- It has the bound. -/
theorem hasWeightBound_weightPart (c : ℤ) (F : List (G.variables ι).Point → StateRing) :
    HasWeightBound variableWeight c (weightPart c F) := fun l K e he => by
  rw [coeff_weightPart] at he
  exact (ite_ne_right_iff.1 he).1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- It is formal and symmetric in the letters, of the same degree and with the same window. -/
theorem weightPart_properties (c : ℤ) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    weightPart c F ∈ formalFunctionals (G.variables ι) StateRing ∧
      (IsWordSymmetric G F → IsWordSymmetric G (weightPart c F)) ∧
      (∀ {d : ℤ}, HasDegree d F → HasDegree d (weightPart c F)) ∧
      ∀ {w}, HasWindow w F → HasWindow w (weightPart c F) := by
  have hw : ∀ {a b : List (G.variables ι).Point}, a.map Sigma.fst = b.map Sigma.fst →
      (a.map variableWeight).sum = (b.map variableWeight).sum := fun {a b} hab => by
    have key : ∀ m : List (G.variables ι).Point, m.map variableWeight =
        (m.map Sigma.fst).map fun i => i.elim (fun _ => 1) fun q => q.2.1.1.length := fun m => by
      rw [List.map_map]
      rfl
    rw [key, key, hab]
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩,
    fun hs pre post inA u v a b q α => ?_, fun hd l hl => ?_, fun hwin l K e he => ?_⟩
  · refine ext_seriesCoefficient fun K e => ?_
    rw [(isLinearMap_seriesCoefficient K e).map_add]
    simp only [seriesCoefficient, coeff_weightPart,
      hw (a := pre ++ ⟨i, v + v'⟩ :: post) (b := pre ++ ⟨i, v⟩ :: post) (by simp),
      hw (a := pre ++ ⟨i, v'⟩ :: post) (b := pre ++ ⟨i, v⟩ :: post) (by simp), hF.1,
      map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split <;> simp
  · refine ext_seriesCoefficient fun K e => ?_
    simp only [seriesCoefficient, coeff_weightPart,
      hw (a := pre ++ ⟨i, a • v⟩ :: post) (b := pre ++ ⟨i, v⟩ :: post) (by simp), hF.2.1,
      Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul,
      LaurentPolynomial.algebraMap_apply, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
    split <;> simp [*]
  · refine ext_seriesCoefficient fun K e => ?_
    have hp : ((pre ++ x :: y :: post).map variableWeight).sum =
        ((pre ++ y :: x :: post).map variableWeight).sum :=
      List.Perm.sum_eq (List.Perm.map _ (List.Perm.append_left _ (List.Perm.swap _ _ _)))
    simp only [seriesCoefficient, coeff_weightPart, hF.2.2 pre post x y, coeff_koszulSign_mul,
      hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply,
      hp, neg_zero, zero_add]
    split <;> simp
  · refine ext_seriesCoefficient fun K e => ?_
    have hp : ((pre ++ (⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :
        (G.variables ι).Point) :: post).map variableWeight).sum =
        ((pre ++ (⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :
          (G.variables ι).Point) :: post).map variableWeight).sum := by
      simp [variableWeight]
    simp only [seriesCoefficient, coeff_weightPart, hs pre post inA u v a b q α,
      coeff_koszulSign_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single_mul_apply, hp, neg_zero, zero_add]
    split <;> simp
  · refine ext_seriesCoefficient fun K e => ?_
    simp [seriesCoefficient, coeff_weightPart, hd l hl]
  · show (PowerSeries.coeff K (weightPart c F l)).coeff e = 0
    rw [coeff_weightPart]
    split
    exacts [hwin l K e he, rfl]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A value with a weight bound has a primitive with one.** -/
theorem exists_primitive_hasWeightBound (hn : n ≠ 0) (hcubic : ∀ t, V.arity t = 3)
    {ζ y : List (G.variables ι).Point → StateRing}
    (hζ : ζ ∈ formalFunctionals (G.variables ι) StateRing) (hsymm : IsWordSymmetric G ζ)
    {d c : ℤ} (hdeg : HasDegree d ζ) (hy : HasWeightBound variableWeight c y)
    (h : masterOperator V G oN ζ = y) :
    ∃ ξ ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G ξ ∧ HasDegree d ξ ∧
      HasWeightBound variableWeight (c + 2) ξ ∧ masterOperator V G oN ξ = y := by
  obtain ⟨hmem, hs, hd, -⟩ := weightPart_properties (G := G) (c + 2) hζ
  refine ⟨weightPart (c + 2) ζ, hmem, hs hsymm, hd hdeg, hasWeightBound_weightPart _ _,
    funext fun l => ext_seriesCoefficient fun K e => ?_⟩
  simp only [seriesCoefficient]
  by_cases hle : (K : ℤ) ≤ 2 * e + (((l.map variableWeight).sum : ℕ) + c)
  · rw [coeff_masterOperator_eq_of_grade hn hcubic (F' := ζ) fun m j a hg => ?_, h]
    rw [coeff_weightPart, if_pos (by omega)]
  · rw [coeff_masterOperator_eq_of_grade hn hcubic (F' := 0) fun m j a hg => ?_,
      masterOperator_zero]
    · rw [show (PowerSeries.coeff K (y l)).coeff e = 0 from not_not.1 (mt (hy l K e) hle)]
      rfl
    · rw [coeff_weightPart, if_neg (by omega)]
      rfl

end QuantisationTheory.BVBFV
