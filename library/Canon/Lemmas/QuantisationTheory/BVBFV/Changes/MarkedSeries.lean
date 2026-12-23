/-
The collapse with a mark as one operator on vertex series and on Laurent series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundaryOrders
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedOperator

/-!
# The series of the collapses with a mark

The collapses with a mark for each number of vertices form one operator on vertex series.  With at
least three fields at each vertex it raises the order with the vertices, so it acts on Laurent
series, as the simple operator of the coefficients of the faces with a mark plus the product with
a constant series.

## Main definitions

* `QuantisationTheory.BVBFV.markedSeries`: the operator on vertex series.

## Main results

* `QuantisationTheory.BVBFV.agreeUpTo_markedSeries`: it agrees with each truncation.
* `QuantisationTheory.BVBFV.order_of_coeff_markedSeries_ne_zero`: it raises the order.
* `QuantisationTheory.BVBFV.isFormalImage_markedSeries`,
  `QuantisationTheory.BVBFV.exists_isFormalImage_markedSeries`: its action on Laurent series.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

/-- The collapses with a mark, the coefficient of `j` vertices from those with fewer than `j`. -/
def markedSeries (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N)
    (f : List (G.variables ι).Point → StateRing) : List (G.variables ι).Point → StateRing :=
  fun l => PowerSeries.mk fun j =>
    PowerSeries.coeff j (collapseField (markedKernel V G lam oN j) f l)

variable {V G} {lam : P.PairForm q} {oN : Manifold.Orientation (𝓡 n) P.N}

/-- **The series agrees with each truncation.** -/
theorem agreeUpTo_markedSeries (hn : n ≠ 0) (K : ℕ) (f : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) :
    AgreeUpTo K (markedSeries V G lam oN f l) (collapseField (markedKernel V G lam oN K) f l) :=
  fun j hj => by
    rw [markedSeries, PowerSeries.coeff_mk, coeff_collapseField_markedKernel lam hn oN le_rfl f l,
      coeff_collapseField_markedKernel lam hn oN hj f l]

open Classical in
/-- **A nonzero contribution raises the order with the vertices**, and moves the power of `ħ`
boundedly in the vertices and the letters. -/
theorem order_of_coeff_markedSeries_ne_zero [Fintype ι] (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) {c : ℤ}
    (hc : HasOrderAtLeast listWeight c F) {l : List (G.variables ι).Point} {a e : ℤ} {j : ℕ}
    (hne : (PowerSeries.coeff j (markedSeries V G lam oN (orderPart F a) l)).coeff e ≠ 0) :
    |e - a| ≤ 3 * ((j * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + j + 1 ∧
      1 ≤ j ∧ c + j ≤ 2 * e + listWeight l := by
  rw [markedSeries, PowerSeries.coeff_mk, coeff_collapseField_markedKernel lam hn oN le_rfl,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨k', hk', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨inA, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨A, hA, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [← zsmul_eq_mul, map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_sum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.smul_sum] at hne
  set S := ((List.finRange l.length).filter fun b => b ∈ A).map l.get with hS
  set T := ((List.finRange l.length).filter fun b => b ∉ A).map l.get with hT
  obtain ⟨τ, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨Q, hQ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨h, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨z, hz, hzlow, -⟩ := exists_collapsedValue_orderPart oN hn hF inA
    (externalWord V G τ S Q) _ (markedFaceForm lam Q h oN inA) a T
  rw [hz, markedScalar_eq, constantCoefficient_mul, coeff_coeff_constantCoefficient] at hne
  obtain ⟨⟨hK, he⟩, hcz⟩ :
      (j - (k' + 1) = 0 ∧ e = collapseExponent Q - 1 + a) ∧ _ :=
    ite_ne_right_iff.1 (right_ne_zero_of_smul hne)
  have hkj := Finset.mem_range.1 hk'
  obtain rfl : j = k' + 1 := by omega
  have hon : IsOnPart G inA S := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hS ▸ hx)
    exact (Finset.mem_filter.1 hA).2 b (by simpa using (List.mem_filter.1 hb).2)
  have hblock := listWeight_of_isOnPart hon
  have hl : listWeight l = listWeight S + listWeight T := listWeight_eq_filter_add l A
  have hord := le_markOrder h3 (Finset.mem_filter.1 hQ).2.1
  -- counting insertions
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (HalfEdge V G τ S))) (fun h => (Q h).isSome = true)
  have htot : (Finset.univ : Finset (HalfEdge V G τ S)).card =
      ∑ v, V.arity (τ v) + ∑ b, (blockAt G S b).2.length := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hmax : ∑ v, V.arity (τ v) ≤ (k' + 1) * maxArity V := sum_arity_le τ
  have hE : (Finset.univ.filter fun h => (Q h).isSome = true).card / 2 =
      internalEdgeCount V G τ S Q := rfl
  have hJ := length_externalWord Q
  have hsub : S.Sublist l := by
    rw [hS]
    exact (List.filter_sublist.map _).trans (by rw [List.map_get_finRange])
  have hL := sum_blockAt_le hsub
  simp only [collapseExponent, ← Nat.cast_sum] at he hord
  refine ⟨abs_le.2 ⟨by omega, by omega⟩, by omega, ?_⟩
  by_contra hlt
  refine hcz ?_
  rw [hzlow fun m hm => hc m a ?_, mul_zero]
  rw [hl, hblock, listWeight_eq_of_wordShape T] at hlt
  rw [listWeight_eq_of_wordShape m]
  rcases hm with hm | hm
  · rw [hm, List.map_cons, List.sum_cons, Option.elim_some, Nat.cast_add]
    dsimp only
    omega
  · rw [hm]
    omega

open Classical in
/-- The constants of the faces with no fields start beyond half the number of vertices. -/
theorem coeff_markedVacuum_eq_zero (h3 : ∀ t, 3 ≤ V.arity t) {k' : ℕ} {e : ℤ}
    (he : 2 * e < k' + 1) : (markedVacuum V G lam oN k').coeff e = 0 := by
  simp only [markedVacuum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun τ _ =>
    Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun h _ => ?_
  split_ifs with hJ
  · refine HahnSeries.coeff_single_of_ne fun heq => ?_
    have := le_markOrder h3 (Finset.mem_filter.1 hQ).2.1
    have hb : (∑ b, ((blockAt G ([] : List (G.variables ι).Point) b).2.length : ℤ)) = 0 :=
      Finset.sum_eq_zero fun b _ => absurd b.isLt (by simp [boundaryCount, boundaryPositions])
    rw [hJ, List.length_nil, hb] at this
    omega
  · rfl

variable (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta) (hA : IsClopen G.aPart)
  (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) (h3 : ∀ t, 3 ≤ V.arity t) [Fintype ι]
  (hwords : HasBoundedWords V G)

include hincl heta hA hlam hq h3 hwords in
/-- **The action on Laurent series**, with the constants of the faces with no fields summed
in `z`. -/
theorem isFormalImage_markedSeries (hn : n ≠ 0) {z : LaurentSeries ℂ}
    (hz : ∀ e, z.coeff e = ∑ᶠ k, (markedVacuum V G lam oN k).coeff e)
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg) :
    IsFormalImage (markedSeries V G lam oN) F
      (functionalOfValues (seriesOperator oN (markedCoefficient V G hA lam oN) F) + z • F) := by
  classical
  intro l e
  obtain ⟨⟨hform, c, hc⟩, -⟩ := hF
  obtain ⟨m₀, hzero, hsum⟩ := exists_seriesOperator_markGenerator_eq_sum (V := V) (oN := oN)
    hincl heta hA hlam hq hform h3 hwords hc l e
  set m : ℕ := m₀ + (2 * e + listWeight l - c).toNat + 1 with hm
  set g := fun (p : ℤ × ℕ) =>
    (PowerSeries.coeff p.2 (markedSeries V G lam oN (orderPart F p.1) l)).coeff e with hg
  have hgbound : ∀ a j, g (a, j) ≠ 0 → 1 ≤ j ∧ c + j ≤ 2 * e + listWeight l :=
    fun a j h => (order_of_coeff_markedSeries_ne_zero hn h3 hform hc h).2
  have hrow : ∀ k, (Function.support fun a => g (a, k + 1)).Finite ∧
      ∑ᶠ a, g (a, k + 1) =
        seriesOperator oN (markCoefficient V G hA (markFamily V G G.eta lam oN) k) F l e +
          (markedVacuum V G lam oN k * F l).coeff e := fun k => by
    have h := finsum_coeff_markedKernel (V := V) (oN := oN) hincl heta hA hlam hq hform hn
      (Nat.lt_succ_self k) l e
    simpa only [hg, markedSeries, PowerSeries.coeff_mk] using h
  have hfin : (Function.support g).Finite := by
    refine (Set.Finite.biUnion (Finset.range m).finite_toSet fun k _ =>
      (hrow k).1.image fun a => (a, k + 1)).subset fun p hp => ?_
    obtain ⟨h1, h2⟩ := hgbound p.1 p.2 hp
    refine Set.mem_biUnion (x := p.2 - 1) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) ?_
    refine ⟨p.1, ?_, Prod.ext rfl (show p.2 - 1 + 1 = p.2 by omega)⟩
    rw [Function.mem_support, Nat.sub_add_cancel h1]
    exact hp
  refine ⟨hfin, ?_⟩
  rw [Pi.add_apply, HahnSeries.coeff_add, Pi.smul_apply, smul_eq_mul,
    coeff_functionalOfValues_seriesOperator
      (isSimpleGenerator_markedCoefficient hincl heta hA hlam hq h3 hwords) hform hc,
    ← finsum_comp_equiv (Equiv.prodComm ℕ ℤ), finsum_curry _ (hfin.preimage
      (Equiv.prodComm ℕ ℤ).injective.injOn)]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [finsum_eq_finsetSum_of_support_subset
    (s := (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩) _ fun j hj => ?_, Finset.sum_map]
  · simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, (hrow _).2,
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (hsum.trans (Finset.sum_subset
      (Finset.range_mono (show m₀ ≤ m by omega)) fun k _ hk => hzero k (by simpa using hk))) ?_
    rw [← HahnSeries.coeff_sum, ← Finset.sum_mul]
    set y : LaurentSeries ℂ := ∑ k ∈ Finset.range m, markedVacuum V G lam oN k
    have hlow : ∀ x : LaurentSeries ℂ, (∀ b : ℤ, 2 * b < m + 1 → x.coeff b = 0) →
        (x * F l).coeff e = 0 := fun x hx => by
      rw [coeff_mul_eq_sum_Icc x (F l) e (((m : ℤ) + 1) / 2) ((2 * e + listWeight l - c) / 2)
        (fun b hb => hx b (by omega)) (fun b hb => hc l (e - b) (by omega))]
      exact Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_Icc.1 hb
        omega
    have hdiff := hlow (y - z) fun b hb => by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, hz, sub_eq_zero]
      refine (finsum_eq_finsetSum_of_support_subset _ fun k hk => ?_).symm
      exact Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle =>
        hk (coeff_markedVacuum_eq_zero h3 (by omega))))
    rw [sub_mul, HahnSeries.coeff_sub, sub_eq_zero] at hdiff
    exact hdiff.symm
  · obtain ⟨a, ha⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
      (by simpa [finsum_mem_univ] using hj)
    obtain ⟨h1, h2⟩ := hgbound a j ha.2
    exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨j - 1, Finset.mem_range.2 (by omega),
      show j - 1 + 1 = j by omega⟩)

include hincl heta hA hlam hq h3 hwords in
/-- **The action on Laurent series**: the simple operator of the coefficients of the faces with a
mark plus the product with a constant series. -/
theorem exists_isFormalImage_markedSeries (hn : n ≠ 0) :
    ∃ z : LaurentSeries ℂ,
      ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
        IsFormalImage (markedSeries V G lam oN) F
          (functionalOfValues (seriesOperator oN (markedCoefficient V G hA lam oN) F) + z • F) := by
  set vac : ℤ → ℂ := fun e => ∑ᶠ k, (markedVacuum V G lam oN k).coeff e
  have hbdd : BddBelow (Function.support vac) := ⟨0, fun e he => not_lt.1 fun hlt =>
    he (finsum_eq_zero_of_forall_eq_zero fun k => coeff_markedVacuum_eq_zero h3 (by omega))⟩
  exact ⟨HahnSeries.ofSuppBddBelow vac hbdd, fun F hF =>
    isFormalImage_markedSeries hincl heta hA hlam hq h3 hwords hn (fun _ => rfl) hF⟩

end QuantisationTheory.BVBFV
