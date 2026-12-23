/-
The graph sum of a disjoint union over the assignments of the bulk vertices.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitConstant
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionIntegral

/-!
# The graph sum on a disjoint union

The weight of a graph on a disjoint union is the sum over the assignments of its bulk vertices to
the pieces of the weights over these configurations.  For each assignment only two graphs side by
side remain, so the sum over all graphs is a sum of products of those of the pieces.

## Main definitions

* `QuantisationTheory.BVBFV.Union.pieceCoefficient`: the graph sum of a piece, read on the union.

## Main results

* `QuantisationTheory.BVBFV.Union.configurationIntegral_eq_sum_patterns`: the weight as a sum.
* `QuantisationTheory.BVBFV.Union.sum_graphWeight_union`: **the sum of products.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV.ProductValue

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {ι : Type} {P₁ P₂ P : PolarisedManifold n}

open Classical in
/-- The sum over the graphs of `k` vertices of a piece, mapped by `f` and `g`, of their weights. -/
def pieceCoefficient {Q : PolarisedManifold n} (W : ResidualSpace P) (V : Interaction n P.M ι)
    (f : Q.M → P.M) (g : Q.N → P.N) (k : ℕ) (X : List (W.gaugeData.variables ι).Point) :
    LaurentPolynomial ℂ :=
  ∑ τ : Fin k → V.Monomial, ∑ Q' ∈ Finset.univ.filter (IsGraph V W.gaugeData τ X),
    hbarMonomial (graphConstant Q' * configurationIntegral Q.orientation Q.boundaryOrientation
      (piecePullback f g (graphIntegrand V W.gaugeData τ X Q'))) (graphExponent Q')

variable {G : BoundaryGluing P₁ P₂ P} [IsEmpty G.S] {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}
  {W : ResidualSpace P} {r : W.Res ≃ W₁.Res ⊕ W₂.Res} {V : Interaction n P.M ι}
  {S R l : List (W.gaugeData.variables ι).Point} (L : ListSplit S R l)
  (hR : ∀ x ∈ R, IsOfPiece Sum.isLeft (fun s => (r s).isLeft) G x)
  (hS : ∀ x ∈ S, IsOfPiece Sum.isRight (fun s => (r s).isRight) G x)
  {K : ℕ}

/-- The assignment of a configuration is the set of its points in the second piece. -/
theorem isOverPattern_iff (s : Finset (Fin K)) (x : Fin K → P.M) :
    IsOverPattern G (patternEquiv s) x ↔
      ∀ v, v ∈ s ↔ x v ∈ range (G.fold ∘ Sum.inr) := by
  refine ⟨fun h v => ?_, fun h => ⟨fun i => ?_, fun i => ?_⟩⟩
  · obtain ⟨i | i, rfl⟩ := (patternEquiv s).surjective v
    · refine iff_of_true ?_ (h.2 i)
      rw [finSumEquivOfFinset_inl]
      exact Finset.orderEmbOfFin_mem s _ i
    · refine iff_of_false ?_ fun hi => ?_
      · rw [finSumEquivOfFinset_inr]
        exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem sᶜ _ i)
      · obtain ⟨p, hp⟩ := h.1 i
        obtain ⟨q, hq⟩ := hi
        exact left_ne_right G p q (hp.trans hq.symm)
  · obtain ⟨a, ha⟩ | ⟨b, hb⟩ := (forall_pieces G (p := fun z =>
        z ∈ range (G.fold ∘ Sum.inl) ∨ z ∈ range (G.fold ∘ Sum.inr))).2
      ⟨fun a => Or.inl ⟨a, rfl⟩, fun b => Or.inr ⟨b, rfl⟩⟩ (x (patternEquiv s (Sum.inr i)))
    · exact ⟨a, ha⟩
    · refine absurd ((h _).2 ⟨b, hb⟩) ?_
      rw [finSumEquivOfFinset_inr]
      exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem sᶜ _ i)
  · refine (h _).1 ?_
    rw [finSumEquivOfFinset_inl]
    exact Finset.orderEmbOfFin_mem s _ i

open Classical in
/-- An integrand restricted to an assignment. -/
abbrev patternIntegrand (G : BoundaryGluing P₁ P₂ P) {m : ℕ} (s : Finset (Fin K))
    (F : (Fin K → P.M) → (Fin m → P.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ) :
    (Fin K → P.M) → (Fin m → P.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ :=
  fun x y w => if IsOverPattern G (patternEquiv s) x then F x y w else 0

/-- **An integral is the sum over the assignments.** -/
theorem configurationIntegral_eq_sum_patterns {m : ℕ}
    {F : (Fin K → P.M) → (Fin m → P.N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}
    (hi : ∀ s : Finset (Fin K), IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (patternIntegrand G s F)) :
    configurationIntegral P.orientation P.boundaryOrientation F =
      ∑ s : Finset (Fin K), configurationIntegral P.orientation P.boundaryOrientation
        (patternIntegrand G s F) := by
  classical
  rw [← (configurationIntegral_finsetSum Finset.univ _ fun s _ => hi s).2]
  congr 1
  funext x y w
  rw [Finset.sum_eq_single (Finset.univ.filter fun v => x v ∈ range (G.fold ∘ Sum.inr))]
  · rw [patternIntegrand, if_pos ((isOverPattern_iff _ x).2 fun v => by simp)]
  · intro s _ hs
    refine if_neg fun h => hs (Finset.ext fun v => ?_)
    rw [(isOverPattern_iff s x).1 h v]
    simp
  · simp

include hR hS in
/-- The integrand of a graph over an assignment is integrable if those of the graphs of the
pieces are. -/
theorem isConfigurationIntegrable_pattern (hW : IsUnionSpace G W₁ W₂ W r)
    (hfirst : ∀ i, (L.outer.position i).1 = i.1)
    (hsecond : ∀ j, (L.inner.position j).1 = R.length + j.1)
    (hi₁ : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Q', IsGraph V W.gaugeData τ R Q' →
      IsConfigurationIntegrable P₁.orientation P₁.boundaryOrientation
        (piecePullback (G.fold ∘ Sum.inl) (boundaryLeft G) (graphIntegrand V W.gaugeData τ R Q')))
    (hi₂ : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Q', IsGraph V W.gaugeData τ S Q' →
      IsConfigurationIntegrable P₂.orientation P₂.boundaryOrientation
        (piecePullback (G.fold ∘ Sum.inr) (boundaryRight G) (graphIntegrand V W.gaugeData τ S Q')))
    {τ : Fin K → V.Monomial}
    {P' : HalfEdge V W.gaugeData τ l → HalfEdge V W.gaugeData τ l ⊕ Fin l.length}
    (hP : IsGraph V W.gaugeData τ l P') (s : Finset (Fin K)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (patternIntegrand G s (graphIntegrand V W.gaugeData τ l P')) := by
  classical
  by_cases h : ∃ Q₁ Q₂, P' = splitGraph L (patternEquiv s) Q₁ Q₂
  · obtain ⟨Q₁, Q₂, rfl⟩ := h
    obtain ⟨h₁, h₂⟩ := (isGraph_splitGraph L (patternEquiv s) Q₁ Q₂).1 hP
    exact (configurationIntegral_splitGraph L (patternEquiv s) hR hS hfirst hsecond h₁ h₂
      (hi₁ _ _ _ h₁) (hi₂ _ _ _ h₂)).1
  · rw [show patternIntegrand G s (graphIntegrand V W.gaugeData τ l P') = fun _ _ _ => 0 from by
      funext x y w
      by_cases hx : IsOverPattern G (patternEquiv s) x
      · rw [patternIntegrand, if_pos hx, graphIntegrand_eq_zero_of_crossing L _ hR hS hW hP h hx]
      · exact if_neg hx]
    refine ⟨fun _ _ _ _ _ => ⟨0, fun _ => by simp⟩, fun c e => ?_⟩
    refine MeasureTheory.integrableOn_zero.congr_fun (fun u _ => ?_) measurableSet_target
    simp [configurationIntegrand]

open Classical in
include hR hS in
/-- **The sum over all graphs is a sum of products of those of the pieces.** -/
theorem sum_graphWeight_union (hW : IsUnionSpace G W₁ W₂ W r)
    (hfirst : ∀ i, (L.outer.position i).1 = i.1)
    (hsecond : ∀ j, (L.inner.position j).1 = R.length + j.1)
    (hi₁ : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Q', IsGraph V W.gaugeData τ R Q' →
      IsConfigurationIntegrable P₁.orientation P₁.boundaryOrientation
        (piecePullback (G.fold ∘ Sum.inl) (boundaryLeft G) (graphIntegrand V W.gaugeData τ R Q')))
    (hi₂ : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Q', IsGraph V W.gaugeData τ S Q' →
      IsConfigurationIntegrable P₂.orientation P₂.boundaryOrientation
        (piecePullback (G.fold ∘ Sum.inr) (boundaryRight G)
          (graphIntegrand V W.gaugeData τ S Q'))) :
    ∑ τ : Fin K → V.Monomial, ∑ P' ∈ Finset.univ.filter (IsGraph V W.gaugeData τ l),
        graphWeight V W.gaugeData P.orientation P.boundaryOrientation τ l P' =
      ∑ s : Finset (Fin K),
        pieceCoefficient W V (G.fold ∘ Sum.inl) (boundaryLeft G) sᶜ.card R *
          pieceCoefficient W V (G.fold ∘ Sum.inr) (boundaryRight G) s.card S := by
  have hweight : ∀ (τ : Fin K → V.Monomial), ∀ P' ∈ Finset.univ.filter (IsGraph V W.gaugeData τ l),
      graphWeight V W.gaugeData P.orientation P.boundaryOrientation τ l P' =
        ∑ s : Finset (Fin K), hbarMonomial (graphConstant P' *
          configurationIntegral P.orientation P.boundaryOrientation
            (patternIntegrand G s (graphIntegrand V W.gaugeData τ l P'))) (graphExponent P') := by
    intro τ P' hP'
    rw [← hbarMonomial_sum, ← Finset.mul_sum, ← configurationIntegral_eq_sum_patterns fun s =>
      isConfigurationIntegrable_pattern L hR hS hW hfirst hsecond hi₁ hi₂
        (Finset.mem_filter.1 hP').2 s]
    rfl
  rw [Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (hweight τ),
    Finset.sum_congr rfl fun τ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  set e := patternEquiv s
  set w₁ := fun (τ' : Fin sᶜ.card → V.Monomial) => ∑ Q' ∈ Finset.univ.filter
    (IsGraph V W.gaugeData τ' R), hbarMonomial (graphConstant Q' * configurationIntegral
      P₁.orientation P₁.boundaryOrientation (piecePullback (G.fold ∘ Sum.inl) (boundaryLeft G)
        (graphIntegrand V W.gaugeData τ' R Q'))) (graphExponent Q')
  set w₂ := fun (τ' : Fin s.card → V.Monomial) => ∑ Q' ∈ Finset.univ.filter
    (IsGraph V W.gaugeData τ' S), hbarMonomial (graphConstant Q' * configurationIntegral
      P₂.orientation P₂.boundaryOrientation (piecePullback (G.fold ∘ Sum.inr) (boundaryRight G)
        (graphIntegrand V W.gaugeData τ' S Q'))) (graphExponent Q')
  have hτ : ∀ τ : Fin K → V.Monomial,
      ∑ P' ∈ Finset.univ.filter (IsGraph V W.gaugeData τ l), hbarMonomial (graphConstant P' *
          configurationIntegral P.orientation P.boundaryOrientation
            (patternIntegrand G s (graphIntegrand V W.gaugeData τ l P'))) (graphExponent P') =
        w₁ (fun i => τ (e (Sum.inr i))) * w₂ (fun i => τ (e (Sum.inl i))) := by
    intro τ
    simp only [w₁, w₂, Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_of_injOn (fun q => splitGraph L e q.1 q.2) ?_ ?_ ?_ ?_).symm
    · intro q _ q' _ h
      exact Prod.ext_iff.2 (splitGraph_injective L e h)
    · intro q hq
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_prod, Set.mem_ofPred_eq] at hq ⊢
      exact (isGraph_splitGraph L e _ _).2 hq
    · intro P' hP' hne
      have hP := (Finset.mem_filter.1 hP').2
      rw [show configurationIntegral P.orientation P.boundaryOrientation
          (patternIntegrand G s (graphIntegrand V W.gaugeData τ l P')) = 0 from ?_,
        mul_zero, hbarMonomial_zero]
      rw [show patternIntegrand G s (graphIntegrand V W.gaugeData τ l P') = fun _ _ _ => 0 from by
        funext x y w
        by_cases hx : IsOverPattern G e x
        · rw [patternIntegrand, if_pos hx]
          refine graphIntegrand_eq_zero_of_crossing L e hR hS hW hP ?_ hx y w
          rintro ⟨Q₁, Q₂, rfl⟩
          refine hne ⟨(Q₁, Q₂), ?_, rfl⟩
          simpa using (isGraph_splitGraph L e Q₁ Q₂).1 hP
        · exact if_neg hx]
      simp [configurationIntegral, configurationIntegrand]
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hc, he⟩ := graphConstant_splitGraph L e (Q₂ := q.2) hq.1
      have hI := (configurationIntegral_splitGraph L e hR hS hfirst hsecond hq.1 hq.2
        (hi₁ _ _ _ hq.1) (hi₂ _ _ _ hq.2)).2
      rw [hbarMonomial_mul, hc, he]
      refine congrArg (hbarMonomial · _) (Eq.trans ?_ (congrArg (_ * ·) hI).symm)
      exact mul_mul_mul_comm _ _ _ _
  rw [Finset.sum_congr rfl fun τ _ => hτ τ, pieceCoefficient, pieceCoefficient,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ((Equiv.arrowCongr (((Equiv.sumComm _ _).trans e).symm) (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun τ => rfl

end QuantisationTheory.BVBFV.Union
