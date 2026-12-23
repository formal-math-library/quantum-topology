/-
Coefficients of simple operators from collapsing subgraphs with a marked edge.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.CoefficientSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.WordFields
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualCollapseBound

/-!
# The coefficients of the collapses with a mark

A form for each collapsing subgraph with a marked edge gives coefficients of a simple operator:
the entry of the word `J` on given words is the sum, over the subgraphs on fields equal to one
with these words and external word `J`, of their constants times their forms.  The entry of no
words at all is a constant and is left out.  With at least three fields at each vertex an entry of
`k` vertices has order at least `k`, so these are the coefficients of a generator, and a family
of forms that is polynomial in a parameter gives a polynomial family of generators.

## Main definitions

* `QuantisationTheory.BVBFV.MarkFamily`: forms for subgraphs with a marked edge.
* `QuantisationTheory.BVBFV.IsMarkFamily`: smooth on the part, zero off the degree of the mark.
* `QuantisationTheory.BVBFV.markCoefficient`: the coefficients with a given number of vertices.
* `QuantisationTheory.BVBFV.markGenerator`: the coefficients with all numbers of vertices.

## Main results

* `QuantisationTheory.BVBFV.le_markOrder`: **the order grows with the vertices.**
* `QuantisationTheory.BVBFV.isSimpleGenerator_markGenerator`: they are those of a generator.
* `QuantisationTheory.BVBFV.isPolynomialGenerator_markGenerator`: a polynomial family.
* `QuantisationTheory.BVBFV.timeCoefficient_markGenerator`: its value at a time.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

/-- The constant of one collapsed graph with a mark whose form has degree `r`, with the sign of
moving the parameters of the fields to the left of that form. -/
def markConstant (inA : Bool) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point) (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (r : ℕ) :
    ℂ :=
  (PowerSeries.coeff 0 (markedScalar V G inA τ S Q)).coeff (collapseExponent Q - 1) *
    ((((r : ℤ) * ListSplit.parameterTotal S).negOnePow : ℤˣ) : ℤ)

/-- A form of each degree for each collapsing subgraph with a marked edge. -/
abbrev MarkFamily : Type :=
  ∀ (_ : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (_ : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (_ : HalfEdge V G τ S) (r : ℕ),
    (y : P.N) → EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ

/-- The forms are smooth on the part, and vanish in degrees other than one less than that of the
face. -/
structure IsMarkFamily (φ : MarkFamily V G) : Prop where
  mem : ∀ {inA k' τ S Q h} (r : ℕ), IsOnPart G inA S → IsCollapsedGraph V G τ S inA Q →
    isInternalHead Q h = true →
      (show (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ from φ inA k' τ S Q h r) ∈
        sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) r
  degree : ∀ {inA k' τ S Q h} (r : ℕ), IsOnPart G inA S → IsCollapsedGraph V G τ S inA Q →
    isInternalHead Q h = true →
      internalDegree V G τ S Q ≠ r + 1 + (k' * (n + 1) + boundaryCount G S * n) →
        φ inA k' τ S Q h r = 0

open Classical in
/-- **The coefficients with `k' + 1` vertices.** -/
def markCoefficient (hA : IsClopen G.aPart) (φ : MarkFamily V G) (k' : ℕ) :
    OperatorCoefficients n P.N ι := fun inA J Is e b =>
  if (∀ I ∈ Is, I ≠ []) ∧ ¬(J = [] ∧ Is = []) then
    ∑ τ : Fin (k' + 1) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ (wordFields hA inA Is) inA),
        ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
          (if externalWord V G τ (wordFields hA inA Is) Q = J ∧ collapseExponent Q - 1 = e then
            bif b then (markConstant V G inA τ (wordFields hA inA Is) Q
                (coefficientDegree n ι inA J Is)).re
              else (markConstant V G inA τ (wordFields hA inA Is) Q
                (coefficientDegree n ι inA J Is)).im
          else 0) • φ inA k' τ (wordFields hA inA Is) Q h (coefficientDegree n ι inA J Is)
  else 0

/-- **The coefficients with any number of vertices.** -/
def markGenerator (hA : IsClopen G.aPart) (φ : MarkFamily V G) : OperatorCoefficients n P.N ι :=
  fun inA J Is e b => ∑ᶠ k', markCoefficient V G hA φ k' inA J Is e b

variable {V G}

/-- The constant with a mark. -/
theorem markedScalar_eq (inA : Bool) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point) (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    markedScalar V G inA τ S Q = constantCoefficient
      ((PowerSeries.coeff 0 (markedScalar V G inA τ S Q)).coeff (collapseExponent Q - 1))
      (collapseExponent Q - 1) := by
  obtain ⟨z, hz⟩ : ∃ z, markedScalar V G inA τ S Q =
      constantCoefficient z (collapseExponent Q - 1) := ⟨_, by
    rw [markedScalar, collapseExponent]
    congr 1
    ring⟩
  rw [hz, coeff_coeff_constantCoefficient, if_pos ⟨rfl, rfl⟩]

/-- **The order grows with the vertices.** -/
theorem le_markOrder (h3 : ∀ t, 3 ≤ V.arity t) {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
    {S : List (G.variables ι).Point} {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}
    (hQ : IsJoining V G τ S Q) :
    (k' : ℤ) + 1 ≤ 2 * (collapseExponent Q - 1) + (∑ b, ((blockAt G S b).2.length : ℤ)) -
      (externalWord V G τ S Q).length := by
  classical
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (HalfEdge V G τ S))) (fun h => (Q h).isSome = true)
  have htot : 3 * (k' + 1) + ∑ b, (blockAt G S b).2.length ≤
      (Finset.univ : Finset (HalfEdge V G τ S)).card := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine Nat.add_le_add_right ?_ _
    calc 3 * (k' + 1) = ∑ _v : Fin (k' + 1), 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => h3 (τ v)
  have hp := length_externalWord Q
  have hE := two_mul_internalEdgeCount hQ
  rw [collapseExponent, ← Nat.cast_sum]
  omega

/-- The letters at the boundary vertices are those of the words. -/
theorem sum_blockAt_wordFields (hA : IsClopen G.aPart) (inA : Bool) {Is : List (List ι)}
    (hIs : ∀ I ∈ Is, I ≠ []) :
    (∑ b, ((blockAt G (wordFields hA inA Is) b).2.length : ℤ)) =
      ((Is.map List.length).sum : ℕ) := by
  conv_rhs => rw [← map_fieldWord_wordFields hA inA hIs, List.map_map]
  rw [← Nat.cast_sum, Fin.sum_univ_def]
  refine congrArg Nat.cast (congrArg List.sum ?_)
  refine (map_boundaryPositions (isOnPart_wordFields hA inA)
    fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).trans
      (List.map_congr_left fun x hx => ?_)
  rw [block_eq_fieldWord (isOnPart_wordFields hA inA) hx]
  rfl

variable (hA : IsClopen G.aPart) {φ : MarkFamily V G} (hφ : IsMarkFamily V G φ)
  (h3 : ∀ t, 3 ≤ V.arity t) {inA : Bool} {J : List ι} {Is : List (List ι)} {e : ℤ} {b : Bool}
  {k' : ℕ}

open Classical in
/-- An entry that is not zero comes from one of the subgraphs. -/
theorem exists_of_markCoefficient_ne_zero (h : markCoefficient V G hA φ k' inA J Is e b ≠ 0) :
    (∀ I ∈ Is, I ≠ []) ∧ ¬(J = [] ∧ Is = []) ∧
      ∃ (τ : Fin (k' + 1) → V.Monomial)
        (Q : HalfEdge V G τ (wordFields hA inA Is) →
          Option (HalfEdge V G τ (wordFields hA inA Is)))
        (g : HalfEdge V G τ (wordFields hA inA Is)),
        IsCollapsedGraph V G τ (wordFields hA inA Is) inA Q ∧ isInternalHead Q g = true ∧
          externalWord V G τ (wordFields hA inA Is) Q = J ∧ collapseExponent Q - 1 = e ∧
            φ inA k' τ (wordFields hA inA Is) Q g (coefficientDegree n ι inA J Is) ≠ 0 := by
  rw [markCoefficient] at h
  split_ifs at h with hc
  swap
  · exact absurd rfl h
  refine ⟨hc.1, hc.2, ?_⟩
  obtain ⟨τ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨Q, hQ, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨g, hg, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, h₂⟩ := smul_ne_zero_iff.1 h
  split_ifs at h₁ with he
  · exact ⟨τ, Q, g, (Finset.mem_filter.1 hQ).2, (Finset.mem_filter.1 hg).2, he.1, he.2, h₂⟩
  · exact absurd rfl h₁

include h3 in
/-- **An entry of `k' + 1` vertices has at least this order.** -/
theorem le_entryOrder_markCoefficient (h : markCoefficient V G hA φ k' inA J Is e b ≠ 0) :
    (k' : ℤ) + 1 ≤ entryOrder J Is e := by
  obtain ⟨hIs, -, τ, Q, g, hQ, -, rfl, rfl, -⟩ := exists_of_markCoefficient_ne_zero hA h
  have := le_markOrder h3 hQ.1
  rw [sum_blockAt_wordFields hA inA hIs] at this
  exact this

include hφ in
/-- The degree of an entry that is not zero. -/
theorem degree_markCoefficient (h : markCoefficient V G hA φ k' inA J Is e b ≠ 0) :
    (coefficientDegree n ι inA J Is : ℤ) =
      compositeDegree n inA J.length - (Is.map fun I => compositeDegree n inA I.length).sum := by
  obtain ⟨hIs, -, τ, Q, g, hQ, hg, rfl, -, h⟩ := exists_of_markCoefficient_ne_zero hA h
  have hd := not_not.1 fun hne => h (hφ.degree _ (isOnPart_wordFields hA inA) hQ hg hne)
  have hadd := internalDegree_add (isOnPart_wordFields hA inA) hQ
  rw [listDegree_wordFields hA inA hIs, hd] at hadd
  push_cast at hadd ⊢
  linarith

include hφ in
/-- The entries are smooth on their part. -/
theorem markCoefficient_mem (k' : ℕ) (inA : Bool) (J : List ι) (Is : List (List ι)) (e : ℤ)
    (b : Bool) :
    (show (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (coefficientDegree n ι inA J Is)]→L[ℝ] ℝ from
        markCoefficient V G hA φ k' inA J Is e b) ∈
      sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) (coefficientDegree n ι inA J Is) := by
  classical
  unfold markCoefficient
  split_ifs
  · exact Submodule.sum_mem _ fun τ _ => Submodule.sum_mem _ fun Q hQ =>
      Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _
        (hφ.mem _ (isOnPart_wordFields hA inA) (Finset.mem_filter.1 hQ).2
          (Finset.mem_filter.1 hg).2)
  · exact Submodule.zero_mem _

include h3 in
/-- An entry is the sum over finitely many numbers of vertices. -/
theorem markGenerator_eq_sum {D : ℕ} (hD : entryOrder J Is e ≤ D) :
    markGenerator V G hA φ inA J Is e b =
      ∑ k ∈ Finset.range D, markCoefficient V G hA φ k inA J Is e b :=
  finsum_eq_finsetSum_of_support_subset _ fun k hk => Finset.mem_coe.2 (Finset.mem_range.2 (by
    have := le_entryOrder_markCoefficient hA h3 hk
    omega))

/-- An entry that is not zero has vertices. -/
theorem exists_of_markGenerator_ne_zero (h : markGenerator V G hA φ inA J Is e b ≠ 0) :
    ∃ k, markCoefficient V G hA φ k inA J Is e b ≠ 0 := by
  by_contra h0
  exact h (finsum_eq_zero_of_forall_eq_zero fun k => not_not.1 fun hk => h0 ⟨k, hk⟩)

/-- **The words for given multiplied fields are bounded**, alike for all families of forms. -/
theorem exists_finset_markCoefficient [Fintype ι] (hwords : HasBoundedWords V G) (inA : Bool)
    (Is : List (List ι)) :
    ∃ s : Finset (List ι), ∀ φ : MarkFamily V G, IsMarkFamily V G φ → ∀ k J e b,
      markCoefficient V G hA φ k inA J Is e b ≠ 0 → J ∈ s := by
  classical
  set B : ℕ := (Is.map List.length).sum +
    ((Is.map fun I => compositeDegree n inA I.length).sum).natAbs + (n + 1)
  refine ⟨(List.finite_length_le ι B).toFinset, fun φ hφ k J e b h => ?_⟩
  obtain ⟨hIs, -, τ, Q, g, hQ, hg, rfl, -, h⟩ := exists_of_markCoefficient_ne_zero hA h
  have hd := not_not.1 fun hne => h (hφ.degree _ (isOnPart_wordFields hA inA) hQ hg hne)
  have hb := hwords inA k τ _ Q (isOnPart_wordFields hA inA) hQ (by omega)
  rw [sum_blockAt_wordFields hA inA hIs, listDegree_wordFields hA inA hIs] at hb
  refine (Set.Finite.mem_toFinset _).2 ?_
  show (externalWord V G τ _ Q).length ≤ B
  rw [Int.abs_eq_natAbs] at hb
  simp only [B]
  omega

include hφ h3 in
/-- **They are the coefficients of a generator.** -/
theorem isSimpleGenerator_markGenerator [Fintype ι] (hwords : HasBoundedWords V G) :
    IsSimpleGenerator G.aPart (markGenerator V G hA φ) := by
  intro inA Is
  obtain ⟨s, hs⟩ := exists_finset_markCoefficient hA hwords inA Is
  refine ⟨s.finite_toSet.subset fun J ⟨e, b, h⟩ => ?_, fun J e b => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_of_markGenerator_ne_zero hA h
    exact hs φ hφ k J e b hk
  · rw [markGenerator_eq_sum hA h3 (D := (entryOrder J Is e).toNat) (Int.self_le_toNat _)]
    exact Submodule.sum_mem _ fun k _ => markCoefficient_mem hA hφ k inA J Is e b
  · obtain ⟨k, hk⟩ := exists_of_markGenerator_ne_zero hA h
    have ho := le_entryOrder_markCoefficient hA h3 hk
    exact ⟨degree_markCoefficient hA hφ hk, lt_of_lt_of_le (by omega) ho,
      (exists_of_markCoefficient_ne_zero hA hk).2.1⟩

section Family

variable {ψ : ℕ → MarkFamily V G} (hψ : ∀ i, IsMarkFamily V G (ψ i)) {c : ℕ}
  (hbound : ∀ i inA k' τ S Q h r, IsOnPart G inA S → IsCollapsedGraph V G τ S inA Q →
    isInternalHead Q h = true → (k' + 1) * c < i → ψ i inA k' τ S Q h r = 0)

include hbound in
/-- Members far out have no entries of few vertices. -/
theorem markCoefficient_eq_zero_of_lt {i : ℕ} (hi : (k' + 1) * c < i) :
    markCoefficient V G hA (ψ i) k' inA J Is e b = 0 := by
  by_contra h
  obtain ⟨-, -, τ, Q, g, hQ, hg, -, -, h⟩ := exists_of_markCoefficient_ne_zero hA h
  exact h (hbound i inA k' τ _ Q g _ (isOnPart_wordFields hA inA) hQ hg hi)

include hψ hbound h3 in
/-- **A polynomial family of forms gives a polynomial family of generators.** -/
theorem isPolynomialGenerator_markGenerator [Fintype ι] (hwords : HasBoundedWords V G) :
    IsPolynomialGenerator G.aPart fun i => markGenerator V G hA (ψ i) := by
  refine ⟨fun i => isSimpleGenerator_markGenerator hA (hψ i) h3 hwords, fun inA Is => ?_,
    fun D => ⟨D.toNat * c + 1, fun i hi inA J Is e b he => ?_⟩⟩
  · obtain ⟨s, hs⟩ := exists_finset_markCoefficient hA hwords inA Is
    refine s.finite_toSet.subset (Set.iUnion_subset fun i => fun J ⟨e, b, h⟩ => ?_)
    obtain ⟨k, hk⟩ := exists_of_markGenerator_ne_zero hA h
    exact hs _ (hψ i) k J e b hk
  · by_contra h
    obtain ⟨k, hk⟩ := exists_of_markGenerator_ne_zero hA h
    have ho := le_entryOrder_markCoefficient hA h3 hk
    refine hk (markCoefficient_eq_zero_of_lt hA hbound ?_)
    calc (k + 1) * c ≤ D.toNat * c := Nat.mul_le_mul_right _ (by omega)
      _ < i := hi

include hbound h3 in
/-- **The value at a time of a polynomial family.** -/
theorem timeCoefficient_markGenerator {t : ℝ}
    (hsum : ∀ inA k' τ S Q h r, IsOnPart G inA S → IsCollapsedGraph V G τ S inA Q →
      isInternalHead Q h = true → φ inA k' τ S Q h r =
        ∑ i ∈ Finset.range ((k' + 1) * c + 1), t ^ i • ψ i inA k' τ S Q h r) :
    timeCoefficient (fun i => markGenerator V G hA (ψ i)) t = markGenerator V G hA φ := by
  funext inA J Is e b
  set D := (entryOrder J Is e).toNat
  have hD : entryOrder J Is e ≤ D := Int.self_le_toNat _
  have hcoef : ∀ k < D, markCoefficient V G hA φ k inA J Is e b =
      ∑ i ∈ Finset.range (D * c + 1), t ^ i • markCoefficient V G hA (ψ i) k inA J Is e b := by
    intro k hk
    rw [markCoefficient]
    split_ifs with hc
    · simp only [markCoefficient, if_pos hc, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g hg => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ hg
      rw [hsum inA k τ _ Q g _ (isOnPart_wordFields hA inA) hQ hg, Finset.smul_sum]
      refine (Finset.sum_subset (Finset.range_subset_range.2
        (Nat.add_le_add_right (Nat.mul_le_mul_right c hk) 1)) fun i _ hi => ?_).trans
          (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
      rw [hbound i inA k τ _ Q g _ (isOnPart_wordFields hA inA) hQ hg
        (not_le.1 fun h => hi (Finset.mem_range.2 (Nat.lt_succ_of_le h))), smul_zero, smul_zero]
    · exact (Finset.sum_eq_zero fun i _ => by rw [markCoefficient, if_neg hc, smul_zero]).symm
  rw [markGenerator_eq_sum hA h3 hD, timeCoefficient,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range (D * c + 1)) fun i hi => ?_]
  · simp only [markGenerator_eq_sum hA h3 hD, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk => (hcoef k (Finset.mem_range.1 hk)).symm
  · refine Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle => hi ?_))
    show t ^ i • markGenerator V G hA (ψ i) inA J Is e b = 0
    rw [markGenerator_eq_sum hA h3 hD, Finset.sum_eq_zero fun k hk => ?_, smul_zero]
    refine markCoefficient_eq_zero_of_lt hA hbound ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right c (Finset.mem_range.1 hk)) hle

end Family

end QuantisationTheory.BVBFV
