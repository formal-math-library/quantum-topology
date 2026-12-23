/-
The boundary operator raises the perturbative order with the collapsing vertices.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Bound
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Linearity
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PolynomialFlow

/-!
# Orders under the boundary operator

With at least three fields at each vertex a collapse of `j` vertices raises the order, twice the
power of `ħ` plus the weight of the list, by more than `j`, and it moves the power of `ħ` by an
amount bounded in `j` and the letters.  An additive map that raises the order and commutes with
monomials in `ħ` commutes with Laurent series.

## Main results

* `QuantisationTheory.BVBFV.exists_order_of_coeff_perturbative_ne_zero`
* `QuantisationTheory.BVBFV.exists_order_of_coeff_boundaryOperator_ne_zero`
* `QuantisationTheory.BVBFV.map_series_smul_of_monomial`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- An additive map that raises the order and commutes with monomials commutes with series. -/
theorem map_series_smul_of_monomial {α : Type*} {wt : α → ℤ}
    {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)} {r : ℤ}
    {T : (α → LaurentSeries ℂ) → α → LaurentSeries ℂ}
    (hadd : ∀ F ∈ R, ∀ G ∈ R, T (F + G) = T F + T G)
    (hshift : ∀ F ∈ R, ∀ c, HasOrderAtLeast wt c F → HasOrderAtLeast wt (c + r) (T F))
    (hmono : ∀ (a : ℤ) (w : ℂ), ∀ F ∈ R,
      T ((HahnSeries.single a w : LaurentSeries ℂ) • F) =
        (HahnSeries.single a w : LaurentSeries ℂ) • T F)
    (z : LaurentSeries ℂ) {F : α → LaurentSeries ℂ} (hF : F ∈ R) {c : ℤ}
    (hc : HasOrderAtLeast wt c F) : T (z • F) = z • T F := by
  have hlow : ∀ {y : LaurentSeries ℂ} {N : ℤ} {c' : ℤ} {G : α → LaurentSeries ℂ},
      (∀ a < N, y.coeff a = 0) → HasOrderAtLeast wt c' G →
        HasOrderAtLeast wt (2 * N + c') (y • G) := by
    intro y N c' G hy hG l e he
    rw [Pi.smul_apply, smul_eq_mul, coeff_mul_eq_sum_Icc y (G l) e N
      ((2 * e + wt l - c') / 2) hy (fun a ha => hG _ _ (by omega)),
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hzero : T 0 = 0 := by
    have h := hadd 0 R.zero_mem 0 R.zero_mem
    rw [add_zero] at h
    exact left_eq_add.1 h
  funext l
  ext e
  set N : ℤ := max z.order ((2 * e + wt l - c - r) / 2 + 1)
  set A := Finset.Ico z.order N
  set z₁ : LaurentSeries ℂ := ∑ a ∈ A, HahnSeries.single a (z.coeff a)
  have hz₂ : ∀ b < N, (z - z₁).coeff b = 0 := fun b hb => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    by_cases h : z.order ≤ b
    · rw [Finset.sum_eq_single b (fun x _ hx => HahnSeries.coeff_single_of_ne hx.symm)
        (fun hb' => absurd (Finset.mem_Ico.2 ⟨h, hb⟩) hb'), HahnSeries.coeff_single_same, sub_self]
    · rw [Finset.sum_eq_zero fun x hx => HahnSeries.coeff_single_of_ne
        (fun (h' : b = x) => h (h'.symm ▸ (Finset.mem_Ico.1 hx).1)), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (not_le.1 h)
  have hmem : ∀ y : LaurentSeries ℂ, y • F ∈ R := fun y => R.smul_mem y hF
  have hfin : ∀ s : Finset ℤ, T ((∑ a ∈ s, HahnSeries.single a (z.coeff a) : LaurentSeries ℂ) • F) =
      (∑ a ∈ s, HahnSeries.single a (z.coeff a) : LaurentSeries ℂ) • T F := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp [hzero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, add_smul, add_smul, hadd _ (hmem _) _ (hmem _), ih, hmono a _ F hF]
  have hout : 2 * e + wt l < 2 * N + (c + r) := by
    have := le_max_right z.order ((2 * e + wt l - c - r) / 2 + 1)
    omega
  have h₁ := hshift _ (hmem (z - z₁)) _ (hlow hz₂ hc) l e (by omega)
  have h₂ := hlow hz₂ (hshift F hF c hc) l e hout
  have hsplit : z = z₁ + (z - z₁) := (add_sub_cancel _ _).symm
  rw [hsplit, add_smul, add_smul, hadd _ (hmem _) _ (hmem _), hfin A]
  simp only [Pi.add_apply, HahnSeries.coeff_add]
  rw [h₁, h₂]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The weight of a list by its words. -/
theorem listWeight_eq_of_wordShape (m : List (G.variables ι).Point) :
    listWeight m =
      ((((wordShape m).map fun o => o.elim 1 fun b => b.2.length).sum : ℕ) : ℤ) := by
  rw [← sum_variableWeight_eq_of_wordShape rfl]
  induction m with
  | nil => rfl
  | cons x m ih =>
    simp only [listWeight, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    refine congrArg (· + _) ?_
    obtain ⟨r | c, α⟩ := x <;> simp [variableWeight]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The weight of fields on one part is the number of their letters. -/
theorem listWeight_of_isOnPart {inA : Bool} {S : List (G.variables ι).Point}
    (hon : IsOnPart G inA S) :
    listWeight S = ((∑ b, (blockAt G S b).2.length : ℕ) : ℤ) := by
  rw [listWeight_eq_of_wordShape, wordShape, List.map_map]
  refine congrArg Nat.cast ?_
  have hbd : boundaryPositions G S = List.finRange S.length :=
    List.filter_eq_self.2 fun b _ => by
      obtain ⟨J, hJ⟩ := hon (S.get b) (List.get_mem _ _)
      exact Option.isSome_iff_exists.2 ⟨_, hJ⟩
  have e' := Fin.sum_univ_fun_getElem (boundaryPositions G S)
    (fun b => ((CompositeIndex.block? (S.get b).1).getD (true, [])).2.length)
  refine Eq.trans ?_ e'.symm
  rw [hbd]
  conv_lhs => rw [← List.map_get_finRange S, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
  obtain ⟨J, hJ⟩ := hon (S.get b) (List.get_mem _ _)
  simp only [Function.comp_apply, hJ, Option.elim, Option.getD_some]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The weight of a list is that of the fields at some positions and at the others. -/
theorem listWeight_eq_filter_add (l : List (G.variables ι).Point) (A : Finset (Fin l.length)) :
    listWeight l = listWeight (((List.finRange l.length).filter fun b => b ∈ A).map l.get) +
      listWeight (((List.finRange l.length).filter fun b => b ∉ A).map l.get) := by
  set S := ((List.finRange l.length).filter fun b => b ∈ A).map l.get with hS
  set T := ((List.finRange l.length).filter fun b => b ∉ A).map l.get with hT
  simp only [listWeight_eq_of_wordShape, wordShape, List.map_map]
  rw [← Nat.cast_add, ← List.sum_append, ← List.map_append]
  refine congrArg Nat.cast (List.Perm.sum_eq (List.Perm.map _ ?_))
  rw [hS, hT, ← List.map_append]
  conv_lhs => rw [← List.map_get_finRange l]
  simpa only [decide_not] using
    (List.filter_append_perm (fun b => decide (b ∈ A)) (List.finRange l.length)).symm.map l.get

variable (V : Interaction n M ι) [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- **A nonzero collapse raises the order by two more than its vertices**, and moves the power of
`ħ` boundedly in the vertices and the letters. -/
theorem exists_order_of_coeff_perturbative_ne_zero (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))
    {l : List (G.variables ι).Point} {a e : ℤ} {j : ℕ}
    (hne : (PowerSeries.coeff j
      (perturbativeBoundaryOperator V G oN (orderPart F a) l)).coeff e ≠ 0) :
    0 < j ∧ |e - a| ≤ 3 * ((j * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + j + 1 ∧
      ∃ m, (F m).coeff a ≠ 0 ∧ 2 * a + listWeight m + j + 2 ≤ 2 * e + listWeight l := by
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at hne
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
  obtain ⟨z, hz, hzlow, -⟩ := exists_collapsedValue_orderPart oN hn hF inA
    (externalWord V G τ S Q) _ (boundaryFaceForm V G S τ Q oN inA) a T
  rw [hz, constantCoefficient_mul, coeff_coeff_constantCoefficient] at hne
  obtain ⟨⟨hK, he⟩, hcz⟩ : (j - (k' + 1) = 0 ∧ e = collapseExponent Q + a) ∧ _ :=
    ite_ne_right_iff.1 hne
  have hkj := Finset.mem_range.1 hk'
  obtain rfl : j = k' + 1 := by omega
  have hon : IsOnPart G inA S := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hS ▸ hx)
    exact (Finset.mem_filter.1 hA).2 b (by simpa using (List.mem_filter.1 hb).2)
  have hblock := listWeight_of_isOnPart hon
  have hl : listWeight l = listWeight S + listWeight T := listWeight_eq_filter_add l A
  -- counting insertions
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (HalfEdge V G τ S))) (fun h => (Q h).isSome = true)
  have htot : (Finset.univ : Finset (HalfEdge V G τ S)).card =
      ∑ v, V.arity (τ v) + ∑ b, (blockAt G S b).2.length := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have h3' : 3 * (k' + 1) ≤ ∑ v, V.arity (τ v) :=
    calc 3 * (k' + 1) = ∑ _v : Fin (k' + 1), 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => h3 (τ v)
  have hmax : ∑ v, V.arity (τ v) ≤ (k' + 1) * maxArity V := sum_arity_le τ
  have hE : (Finset.univ.filter fun h => (Q h).isSome = true).card / 2 =
      internalEdgeCount V G τ S Q := rfl
  have hJ := length_externalWord Q
  have heven := two_mul_internalEdgeCount (Finset.mem_filter.1 hQ).2.1
  have hsub : S.Sublist l := by
    rw [hS]
    exact (List.filter_sublist.map _).trans (by rw [List.map_get_finRange])
  have hL := sum_blockAt_le hsub
  simp only [collapseExponent, ← Nat.cast_sum] at he
  refine ⟨by omega, abs_le.2 ⟨by omega, by omega⟩, ?_⟩
  by_contra hm'
  refine hcz ?_
  rw [hzlow fun m hm => ?_, mul_zero]
  by_contra hc
  refine hm' ⟨m, hc, ?_⟩
  rw [hl, hblock, listWeight_eq_of_wordShape m]
  rw [listWeight_eq_of_wordShape T]
  rcases hm with hm | hm <;> rw [hm] <;>
    simp only [List.map_cons, List.sum_cons, Option.elim, Nat.cast_add] <;> omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- **A nonzero contribution raises the order by more than its vertices**, and moves the power of
`ħ` boundedly in the vertices and the letters. -/
theorem exists_order_of_coeff_boundaryOperator_ne_zero (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))
    {l : List (G.variables ι).Point} {a e : ℤ} {j : ℕ}
    (hne : (PowerSeries.coeff j (boundaryOperator V G oN (orderPart F a) l)).coeff e ≠ 0) :
    |e - a| ≤ 3 * ((j * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + j + 1 ∧
      ∃ m, (F m).coeff a ≠ 0 ∧ 2 * a + listWeight m + j + 1 ≤ 2 * e + listWeight l := by
  rw [boundaryOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
  by_cases h0 : (PowerSeries.coeff j (boundaryDeRhamOperator G (orderPart F a) l)).coeff e = 0
  · rw [h0, zero_add] at hne
    obtain ⟨-, hea, m, hm, hle⟩ :=
      exists_order_of_coeff_perturbative_ne_zero V oN hn h3 hF hne
    exact ⟨hea, m, hm, by omega⟩
  · obtain ⟨z, hz, hz0⟩ := exists_boundaryDeRhamAux_orderPart (F := F) a [] l
    rw [boundaryDeRhamOperator, hz, constantCoefficient_mul,
      coeff_coeff_constantCoefficient] at h0
    obtain ⟨⟨rfl, rfl⟩, hcz⟩ := ite_ne_right_iff.1 h0
    refine ⟨abs_le.2 ⟨by omega, by omega⟩, ?_⟩
    by_contra hm'
    refine hcz ?_
    rw [hz0 fun m hm => ?_, mul_zero]
    by_contra hc
    refine hm' ⟨m, hc, ?_⟩
    rw [listWeight_eq_of_wordShape m, hm, List.nil_append, ← listWeight_eq_of_wordShape l]
    omega

end QuantisationTheory.BVBFV
