/-
The collapse with a mark acts on series as a simple operator and a constant.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Plugging

/-!
# The collapse with a mark as a simple operator

The coefficient of each number of vertices of the collapse with a mark, summed over the orders of
a functional of bounded order, is the simple operator of the coefficients of the faces with a mark
with that number of vertices, plus the product with a constant series, that of the faces with no
fields at all.

## Main definitions

* `QuantisationTheory.BVBFV.markedVacuum`: the constant of the faces with no fields.

## Main results

* `QuantisationTheory.BVBFV.finsum_coeff_markedKernel`: **the collapse with a mark on series.**
* `QuantisationTheory.BVBFV.exists_seriesOperator_markGenerator_eq_sum`: the sum over the vertices.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- A finite sum of functions of finite support has finite support and the sum of their sums. -/
theorem finsum_finsetSum_of_finite {α β : Type*} (s : Finset α) {f : α → β → ℂ} {v : α → ℂ}
    (h : ∀ a ∈ s, (Function.support (f a)).Finite ∧ ∑ᶠ b, f a b = v a) :
    (Function.support fun b => ∑ a ∈ s, f a b).Finite ∧ ∑ᶠ b, ∑ a ∈ s, f a b = ∑ a ∈ s, v a := by
  refine ⟨(Set.Finite.biUnion s.finite_toSet fun a ha => (h a ha).1).subset fun b hb => ?_, ?_⟩
  · obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact Set.mem_biUnion (Finset.mem_coe.2 ha) hne
  · rw [finsum_sum_comm s (fun b a => f a b) fun a ha => (h a ha).1]
    exact Finset.sum_congr rfl fun a ha => (h a ha).2

/-- One value at one place. -/
theorem finsum_ite_of_eq {β : Type*} [DecidableEq β] (f : β → ℂ) (b₀ : β) :
    (Function.support fun b => if b = b₀ then f b else 0).Finite ∧
      (∑ᶠ b, if b = b₀ then f b else 0) = f b₀ := by
  refine ⟨(Set.finite_singleton b₀).subset fun b hb => ?_, ?_⟩
  · by_contra hne
    exact hb (if_neg hne)
  · exact (finsum_eq_single _ b₀ fun b hb => if_neg hb).trans (if_pos rfl)

section Linear

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  (oN : Manifold.Orientation (𝓡 n) N)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- A term is linear in the coefficient. -/
theorem collapsedTerm_sum
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (inA : Bool) (J : List ι) {k : ℕ} {α : Type*} (s : Finset α) (w : α → ℝ)
    (γ : α → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ)
    (hγ : ∀ a ∈ s, γ a ∈ sideForms n N (bif inA then aPart else aPartᶜ) k)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    collapsedTerm oN inA J ⟨k, ∑ a ∈ s, w a • γ a⟩ F S T m =
      ∑ a ∈ s, (w a : ℂ) * collapsedTerm oN inA J ⟨k, γ a⟩ F S T m := by
  induction s using Finset.cons_induction with
  | empty => simpa using collapsedTerm_zero oN hF inA J k S T m
  | cons a s ha ih =>
    have hrest : ∑ b ∈ s, w b • γ b ∈ sideForms n N (bif inA then aPart else aPartᶜ) k :=
      Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (hγ b (Finset.mem_cons.2 (Or.inr hb)))
    have ha' := hγ a (Finset.mem_cons_self a s)
    have hadd : ∀ A B : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ,
        A ∈ sideForms n N (bif inA then aPart else aPartᶜ) k →
        B ∈ sideForms n N (bif inA then aPart else aPartᶜ) k →
        collapsedTerm oN inA J ⟨k, A + B⟩ F S T m =
          collapsedTerm oN inA J ⟨k, A⟩ F S T m + collapsedTerm oN inA J ⟨k, B⟩ F S T m := by
      intro A B hA hB
      have h := substitutedValue_add_coefficient (oN := oN) hF inA J
        (show (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ from A)
        (show (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ from B) hA hB S
        (k + (S.map fieldDegree).sum) T
      have h' := (substitutedValue_eq_collapsedValue inA J _ S _ T).symm.trans (h.trans
        (congrArg₂ (· + ·) (substitutedValue_eq_collapsedValue inA J _ S _ T)
          (substitutedValue_eq_collapsedValue inA J _ S _ T)))
      unfold collapsedTerm
      rw [← mul_add, ← HahnSeries.coeff_add]
      exact congrArg (fun z : LaurentSeries ℂ => _ * z.coeff m) h'
    rw [Finset.sum_cons, Finset.sum_cons, hadd _ _ (Submodule.smul_mem _ _ ha') hrest,
      ih fun b hb => hγ b (Finset.mem_cons.2 (Or.inr hb))]
    exact congrArg (· + _) (collapsedTerm_scaled oN (γ := ⟨k, γ a⟩) hF ha' (w a) S T)

end Linear

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

open Classical in
/-- **The constant series of the faces with a mark and no fields**, with `k' + 1` vertices. -/
def markedVacuum (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N) (k' : ℕ) :
    LaurentSeries ℂ :=
  ∑ inA : Bool, ∑ τ : Fin (k' + 1) → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ [] inA),
      ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
        if externalWord V G τ [] Q = [] then
          HahnSeries.single (collapseExponent Q - 1) (markConstant V G inA τ [] Q 0 *
            ((Manifold.integral (𝓡 n) oN (markedFaceForm lam Q h oN inA) : ℝ) : ℂ))
        else 0

variable {V G} {lam : P.PairForm q} {oN : Manifold.Orientation (𝓡 n) P.N}
  {F : List (G.variables ι).Point → LaurentSeries ℂ}

open Classical in
/-- One collapse with a mark of one order of a series. -/
theorem coeff_markedScalar_mul_collapsedValue (hn : n ≠ 0) (inA : Bool) {k' : ℕ}
    (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (J : List ι) {r : ℕ}
    {σ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ}
    (hσ : σ ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) r)
    (T : List (G.variables ι).Point) (j : ℕ) (p e : ℤ) :
    (PowerSeries.coeff j (markedScalar V G inA τ S Q *
        _root_.BVBFV.collapsedValue G oN inA J r σ (orderPart F p) T)).coeff e =
      if j = 0 ∧ p = e - (collapseExponent Q - 1) then
        markConstant V G inA τ S Q 0 * (collapsedValue oN inA J σ F T).coeff p
      else 0 := by
  rw [collapsedValue_eq_listKernelValue G hn, markedScalar_eq,
    coeff_collapsedEntry_orderPart (oN := oN) _ _ p e j inA J σ hσ T]
  refine if_congr (and_congr_right fun _ => ⟨fun h => by omega, fun h => by omega⟩) ?_ rfl
  refine congrArg₂ (· * ·) (by simp [markConstant]) ?_
  by_cases hJ : J ≠ []
  · rw [dif_pos hJ, collapsedValue, dif_pos hJ, dif_pos hσ]
  · rw [dif_neg hJ, collapsedValue, dif_neg hJ, HahnSeries.coeff_smul, smul_eq_mul]

variable (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta) (hA : IsClopen G.aPart)
  (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
  (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))

/-- The degree of a face with a mark on fields equal to one is that of the coefficient. -/
theorem boundaryFaceDegree_wordFields {inA : Bool} {Is : List (List ι)} (hIs : ∀ I ∈ Is, I ≠ [])
    {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
    {Q : HalfEdge V G τ (wordFields hA inA Is) → Option (HalfEdge V G τ (wordFields hA inA Is))}
    (hQ : IsCollapsedGraph V G τ (wordFields hA inA Is) inA Q) :
    boundaryFaceDegree V G (wordFields hA inA Is) τ Q - 1 =
      coefficientDegree n ι inA (externalWord V G τ (wordFields hA inA Is) Q) Is := by
  have h := internalDegree_add (isOnPart_wordFields hA inA) hQ
  rw [listDegree_wordFields hA inA hIs] at h
  rw [boundaryFaceDegree, coefficientDegree]
  omega

include hincl heta hlam hq hF in
open Classical in
/-- **The collapses of one list**: those with a word or fields give the simple terms of the
coefficients. -/
theorem sum_collapsedValue_eq_finsum {inA : Bool} {k' : ℕ} {S : List (G.variables ι).Point}
    (hS : IsOnPart G inA S) (T : List (G.variables ι).Point) (e : ℤ) :
    (∑ τ : Fin (k' + 1) → V.Monomial, ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA),
      ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
        if externalWord V G τ S Q = [] ∧ S = [] then 0 else
          markConstant V G inA τ S Q 0 *
            (collapsedValue oN inA (externalWord V G τ S Q) (markedFaceForm lam Q h oN inA)
              F T).coeff (e - (collapseExponent Q - 1))) =
      ∑ᶠ Je, simpleTerm oN (markCoefficient V G hA (markFamily V G G.eta lam oN) k') F e inA Je
        S T := by
  obtain ⟨f, hf, hblock⟩ := exists_boundaryPositions_wordFields hA (inA := inA) hS
  have hφ := isMarkFamily_markFamily (V := V) (oN := oN) hincl heta hA hlam hq
  have hIs := fieldWord_ne_nil hS
  set l := wordFields hA inA (S.map fieldWord) with hl
  set φ := markFamily V G G.eta lam oN
  let val : ∀ (τ : Fin (k' + 1) → V.Monomial) (Q : HalfEdge V G τ l → Option (HalfEdge V G τ l))
      (h : HalfEdge V G τ l), List ι × ℤ → ℂ := fun τ Q h Je =>
    if Je = (externalWord V G τ l Q, collapseExponent Q - 1) then
      if Je.1 = [] ∧ S = [] then 0 else
        markConstant V G inA τ l Q (coefficientDegree n ι inA Je.1 (S.map fieldWord)) *
          collapsedTerm oN inA Je.1 ⟨_, φ inA k' τ l Q h
            (coefficientDegree n ι inA Je.1 (S.map fieldWord))⟩ F S T (e - Je.2)
    else 0
  have hterm : ∀ Je, simpleTerm oN (markCoefficient V G hA φ k') F e inA Je S T =
      ∑ τ, ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ l inA),
        ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true), val τ Q h Je := by
    intro Je
    rw [simpleTerm, if_pos (show OnPart inA S from hS)]
    by_cases hc : Je.1 = [] ∧ S = []
    · have h0 : ∀ b, coefficientForm (markCoefficient V G hA φ k') inA Je.1 (S.map fieldWord) Je.2
          b = ⟨_, 0⟩ := fun b => by
        refine congrArg (Sigma.mk _) (if_neg ?_)
        simp [hc.1, hc.2]
      rw [h0, h0]
      erw [collapsedTerm_zero oN hF]
      rw [mul_zero, add_zero]
      refine (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q _ =>
        Finset.sum_eq_zero fun h _ => ?_).symm
      simp [val, hc]
    · have hcond : (∀ I ∈ S.map fieldWord, I ≠ []) ∧ ¬(Je.1 = [] ∧ S.map fieldWord = []) :=
        ⟨hIs, by rwa [List.map_eq_nil_iff]⟩
      have hlin : ∀ b, collapsedTerm oN inA Je.1 (coefficientForm (markCoefficient V G hA φ k')
          inA Je.1 (S.map fieldWord) Je.2 b) F S T (e - Je.2) =
          ∑ x ∈ (Finset.univ : Finset (Fin (k' + 1) → V.Monomial)).sigma fun τ =>
              (Finset.univ.filter (IsCollapsedGraph V G τ l inA)).sigma fun Q =>
                Finset.univ.filter fun h => isInternalHead Q h = true,
            (((if externalWord V G x.1 l x.2.1 = Je.1 ∧ collapseExponent x.2.1 - 1 = Je.2 then
              bif b then (markConstant V G inA x.1 l x.2.1
                  (coefficientDegree n ι inA Je.1 (S.map fieldWord))).re
                else (markConstant V G inA x.1 l x.2.1
                  (coefficientDegree n ι inA Je.1 (S.map fieldWord))).im
              else 0 : ℝ) : ℂ)) * collapsedTerm oN inA Je.1 ⟨_, φ inA k' x.1 l x.2.1 x.2.2
                (coefficientDegree n ι inA Je.1 (S.map fieldWord))⟩ F S T (e - Je.2) := by
        intro b
        refine Eq.trans ?_ (collapsedTerm_sum oN hF inA Je.1
          ((Finset.univ : Finset (Fin (k' + 1) → V.Monomial)).sigma fun τ =>
            (Finset.univ.filter (IsCollapsedGraph V G τ l inA)).sigma fun Q =>
              Finset.univ.filter fun h => isInternalHead Q h = true)
          (fun x => if externalWord V G x.1 l x.2.1 = Je.1 ∧ collapseExponent x.2.1 - 1 = Je.2 then
            bif b then (markConstant V G inA x.1 l x.2.1
                (coefficientDegree n ι inA Je.1 (S.map fieldWord))).re
              else (markConstant V G inA x.1 l x.2.1
                (coefficientDegree n ι inA Je.1 (S.map fieldWord))).im
            else 0)
          (fun x => φ inA k' x.1 l x.2.1 x.2.2 (coefficientDegree n ι inA Je.1 (S.map fieldWord)))
          (fun x hx => ?_) S T _)
        · refine congrArg (fun γ => collapsedTerm oN inA Je.1 γ F S T (e - Je.2))
            (congrArg (Sigma.mk _) ?_)
          rw [markCoefficient, if_pos hcond]
          simp only [Finset.sum_sigma]
          rfl
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hφ.mem _ (isOnPart_wordFields hA inA) hx.1 hx.2
      rw [hlin, hlin, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q _ =>
        Finset.sum_congr rfl fun h _ => ?_
      simp only [val, cond_true, cond_false, if_neg hc, Prod.ext_iff]
      by_cases hd : externalWord V G τ l Q = Je.1 ∧ collapseExponent Q - 1 = Je.2
      · rw [if_pos hd, if_pos hd, if_pos ⟨hd.1.symm, hd.2.symm⟩, ← mul_assoc,
          ← add_mul, mul_comm Complex.I,
          Complex.re_add_im]
      · rw [if_neg hd, if_neg hd, if_neg fun h => hd ⟨h.1.symm, h.2.symm⟩]
        simp
  rw [finsum_congr hterm, (finsum_finsetSum_of_finite _ fun τ _ => finsum_finsetSum_of_finite _
    fun Q _ => finsum_finsetSum_of_finite _ fun h _ => finsum_ite_of_eq
      (fun Je : List ι × ℤ => if Je.1 = [] ∧ S = [] then 0 else
        markConstant V G inA τ l Q (coefficientDegree n ι inA Je.1 (S.map fieldWord)) *
          collapsedTerm oN inA Je.1 ⟨_, φ inA k' τ l Q h
            (coefficientDegree n ι inA Je.1 (S.map fieldWord))⟩ F S T (e - Je.2))
      (externalWord V G τ l Q, collapseExponent Q - 1)).2]
  refine Finset.sum_congr rfl fun τ _ => (Finset.sum_equiv (joinsRelabel V hf hblock τ)
    (fun Q => ?_)
    fun Q hQ => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isCollapsedGraph_joinsRelabel hf hblock Q inA).symm
  refine Finset.sum_equiv (relabel V hf hblock τ) (fun h => ?_) fun h hh => ?_
  · simp [isInternalHead_joinsRelabel]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ hh
  simp only [externalWord_joinsRelabel, collapseExponent_joinsRelabel]
  refine if_congr Iff.rfl rfl ?_
  rw [markConstant_mul_collapsedValue hincl heta hA hlam hq hF (isOnPart_wordFields hA inA) hS
    (sum_fst_fieldData_wordFields hA inA _) (boundaryForm_wordFields hA inA) hf hblock hQ hh]
  exact congrArg (fun r => markConstant V G inA τ l Q r * collapsedTerm oN inA _
    ⟨r, φ inA k' τ l Q h r⟩ F S T _) (boundaryFaceDegree_wordFields hA hIs hQ).symm

include hincl heta hlam hq hF in
open Classical in
/-- **The collapse with a mark on series**: with `k' + 1` vertices it is the simple operator of
the coefficients plus the product with a constant series. -/
theorem finsum_coeff_markedKernel (hn : n ≠ 0) {K k' : ℕ} (hk : k' < K)
    (l : List (G.variables ι).Point) (e : ℤ) :
    (Function.support fun p => (PowerSeries.coeff (k' + 1)
        (collapseField (markedKernel V G lam oN K) (orderPart F p) l)).coeff e).Finite ∧
      ∑ᶠ p, (PowerSeries.coeff (k' + 1)
          (collapseField (markedKernel V G lam oN K) (orderPart F p) l)).coeff e =
        seriesOperator oN (markCoefficient V G hA (markFamily V G G.eta lam oN) k') F l e +
          (markedVacuum V G lam oN k' * F l).coeff e := by
  set inside := fun A : Finset (Fin l.length) =>
    ((List.finRange l.length).filter fun a => a ∈ A).map l.get
  set outside := fun A : Finset (Fin l.length) =>
    ((List.finRange l.length).filter fun a => a ∉ A).map l.get
  set sgn := fun A : Finset (Fin l.length) =>
    ((sortingSign ((((List.finRange l.length).filter fun a => a ∈ A) ++
      (List.finRange l.length).filter fun a => a ∉ A).map (positionItem l)) : ℤ) : ℂ)
  set parts := fun inA : Bool => (Finset.univ : Finset (Fin l.length)).powerset.filter fun A =>
    ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)
  have hon : ∀ inA, ∀ A ∈ parts inA, IsOnPart G inA (inside A) := by
    intro inA A hA' x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (Finset.mem_filter.1 hA').2 a (by simpa using (List.mem_filter.1 ha).2)
  have hfun : ∀ p, (PowerSeries.coeff (k' + 1)
      (collapseField (markedKernel V G lam oN K) (orderPart F p) l)).coeff e =
      ∑ inA : Bool, ∑ A ∈ parts inA, ∑ τ : Fin (k' + 1) → V.Monomial,
        ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ (inside A) inA),
          ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
            if p = e - (collapseExponent Q - 1) then
              sgn A * (markConstant V G inA τ (inside A) Q 0 *
                (collapsedValue oN inA (externalWord V G τ (inside A) Q)
                  (markedFaceForm lam Q h oN inA) F (outside A)).coeff p)
            else 0 := by
    intro p
    rw [coeff_collapseField_markedKernel lam hn oN (Nat.succ_le_iff.2 hk),
      Finset.sum_eq_single k' (fun k hk' hne => ?_) fun h =>
        absurd (Finset.self_mem_range_succ k') h]
    · simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', ← zsmul_eq_mul, map_zsmul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA' =>
        Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q hQ =>
          Finset.sum_congr rfl fun h _ => ?_
      rw [coeff_markedScalar_mul_collapsedValue hn inA τ _ Q _ (markedFaceForm_mem_sideForms hincl
        heta hA hlam (hon inA A hA') (Finset.mem_filter.1 hQ).2.1 h oN)]
      simp only [Nat.sub_self, true_and, smul_ite, smul_zero]
      exact if_congr Iff.rfl (zsmul_eq_mul _ _) rfl
    · refine LaurentPolynomial.ext fun e' => ?_
      simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', ← zsmul_eq_mul, map_zsmul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finset.smul_sum]
      refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A hA' =>
        Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
          Finset.sum_eq_zero fun h _ => ?_
      rw [coeff_markedScalar_mul_collapsedValue hn inA τ _ Q _ (markedFaceForm_mem_sideForms hincl
        heta hA hlam (hon inA A hA') (Finset.mem_filter.1 hQ).2.1 h oN),
        if_neg fun h => (by have := Finset.mem_range.1 hk'; omega), smul_zero]
  have htot := finsum_finsetSum_of_finite (Finset.univ : Finset Bool) fun inA _ =>
    finsum_finsetSum_of_finite (parts inA) fun A _ =>
      finsum_finsetSum_of_finite (Finset.univ : Finset (Fin (k' + 1) → V.Monomial)) fun τ _ =>
        finsum_finsetSum_of_finite (Finset.univ.filter (IsCollapsedGraph V G τ (inside A) inA))
          fun Q _ => finsum_finsetSum_of_finite
            (Finset.univ.filter fun h => isInternalHead Q h = true) fun h _ => finsum_ite_of_eq
              (fun p => sgn A * (markConstant V G inA τ (inside A) Q 0 *
                (collapsedValue oN inA (externalWord V G τ (inside A) Q)
                  (markedFaceForm lam Q h oN inA) F (outside A)).coeff p))
              (e - (collapseExponent Q - 1))
  refine ⟨htot.1.subset fun p hp => by rwa [Function.mem_support, hfun p] at hp, ?_⟩
  rw [finsum_congr hfun, htot.2, seriesOperator_eq_sum_terms, markedVacuum, Finset.sum_mul,
    HahnSeries.coeff_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun inA _ => ?_
  set value := fun A (τ : Fin (k' + 1) → V.Monomial)
      (Q : HalfEdge V G τ (inside A) → Option (HalfEdge V G τ (inside A)))
      (h : HalfEdge V G τ (inside A)) =>
    markConstant V G inA τ (inside A) Q 0 *
      (collapsedValue oN inA (externalWord V G τ (inside A) Q) (markedFaceForm lam Q h oN inA) F
        (outside A)).coeff (e - (collapseExponent Q - 1))
  have hsplit : ∀ A τ Q h, sgn A * value A τ Q h =
      sgn A * (if externalWord V G τ (inside A) Q = [] ∧ inside A = [] then 0 else value A τ Q h) +
        if A = ∅ then (if externalWord V G τ (inside A) Q = [] then sgn A * value A τ Q h else 0)
          else 0 := by
    intro A τ Q h
    have hiff : inside A = [] ↔ A = ∅ := by
      simp [inside, Finset.eq_empty_iff_forall_notMem]
    by_cases h2 : A = ∅
    · rw [if_pos h2]
      by_cases h1 : externalWord V G τ (inside A) Q = [] <;> simp [h1, hiff.2 h2]
    · rw [if_neg h2, if_neg fun h => h2 (hiff.1 h.2), add_zero]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl
    fun Q _ => Finset.sum_congr rfl fun h _ => hsplit A τ Q h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun A hA' => ?_) ?_
  · erw [sum_collapsedValue_eq_finsum hincl heta hA hlam hq hF (hon inA A hA') (outside A) e]
    rw [mul_finsum]
    refine finsum_congr fun Je => ?_
    rw [simpleTerm, if_pos (show OnPart inA (inside A) from hon inA A hA'), mul_add, mul_add,
      mul_left_comm, mul_left_comm _ Complex.I, operatorSign_mul_operatorTerm,
      operatorSign_mul_operatorTerm]
    rfl
  · rw [Finset.sum_eq_single ∅ (fun A _ hne => by simp [hne])
      (fun h => absurd (by simp [parts]) h)]
    have hsgn : sgn ∅ = 1 := by
      simp only [sgn]
      rw [sortingSign_eq_one]
      · simp
      · refine List.Pairwise.map _ (fun a b hab => ?_) (R := (· < ·)) ?_
        · exact le_of_lt hab
        · simpa using List.pairwise_lt_finRange l.length
    simp only [if_true, hsgn, one_mul, value]
    have hin : inside ∅ = [] := by simp [inside]
    have hout : outside ∅ = l := by simp [outside]
    rw [hout]
    clear_value value
    clear hsplit
    revert hin
    generalize inside ∅ = S
    rintro rfl
    simp only [Finset.sum_mul, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q _ =>
      Finset.sum_congr rfl fun h _ => ?_
    split_ifs with hJ
    · rw [hJ, collapsedValue, dif_neg (not_not.2 rfl), HahnSeries.coeff_smul, smul_eq_mul,
        HahnSeries.coeff_single_mul, mul_assoc]
    · rw [zero_mul, HahnSeries.coeff_zero]

include hincl heta hlam hq in
/-- **The coefficients of one number of vertices are those of a generator.** -/
theorem isSimpleGenerator_markCoefficient (h3 : ∀ t, 3 ≤ V.arity t) [Fintype ι]
    (hwords : HasBoundedWords V G) (k' : ℕ) :
    IsSimpleGenerator G.aPart (markCoefficient V G hA (markFamily V G G.eta lam oN) k') := by
  intro inA Is
  obtain ⟨s, hs⟩ := exists_finset_markCoefficient hA hwords inA Is
  have hφ := isMarkFamily_markFamily (V := V) (oN := oN) hincl heta hA hlam hq
  refine ⟨s.finite_toSet.subset fun J ⟨e, b, h⟩ => hs _ hφ k' J e b h, fun J e b =>
    ⟨markCoefficient_mem hA hφ k' inA J Is e b, fun h => ⟨degree_markCoefficient hA hφ h,
      lt_of_lt_of_le (by omega) (le_entryOrder_markCoefficient hA h3 h),
      (exists_of_markCoefficient_ne_zero hA h).2.1⟩⟩⟩

include hincl heta hlam hq hF in
/-- **The operator of the faces with a mark is the sum over the numbers of vertices**, finite at
each order. -/
theorem exists_seriesOperator_markGenerator_eq_sum (h3 : ∀ t, 3 ≤ V.arity t) [Fintype ι]
    (hwords : HasBoundedWords V G) {c : ℤ} (hc : VanishesBelow F c)
    (l : List (G.variables ι).Point) (e : ℤ) :
    ∃ m, (∀ k ≥ m,
        seriesOperator oN (markCoefficient V G hA (markFamily V G G.eta lam oN) k) F l e = 0) ∧
      seriesOperator oN (markedCoefficient V G hA lam oN) F l e =
        ∑ k ∈ Finset.range m,
          seriesOperator oN (markCoefficient V G hA (markFamily V G G.eta lam oN) k) F l e := by
  set D := 2 * e + listWeight l - c
  refine ⟨D.toNat, fun k hk => ?_, ?_⟩
  · rw [seriesOperator_congr_coefficient hc (L' := 0) (fun inA J Is e' b ho => ?_) l e
      (show 2 * e + listWeight l ≤ c + D by omega), seriesOperator_zero_coefficient hF]
    by_contra h
    have := le_entryOrder_markCoefficient hA h3 h
    omega
  · rw [seriesOperator_congr_coefficient hc (L' := ∑ k ∈ Finset.range D.toNat, (1 : ℝ) •
      markCoefficient V G hA (markFamily V G G.eta lam oN) k)
        (fun inA J Is e' b ho => ?_) l e (show 2 * e + listWeight l ≤ c + D by omega),
      seriesOperator_sum_coefficient _ _
        (isSimpleGenerator_markCoefficient hincl heta hA hlam hq h3 hwords) hF hc]
    · simp
    · rw [markedCoefficient, markGenerator_eq_sum hA h3 (D := D.toNat)
        (le_trans ho (Int.self_le_toNat _))]
      simp

end QuantisationTheory.BVBFV
