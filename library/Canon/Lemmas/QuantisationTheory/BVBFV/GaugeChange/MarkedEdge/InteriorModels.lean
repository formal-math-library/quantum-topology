/-
The interior faces with a mark of BF theory and of split Chern–Simons theory.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorPairs
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorReflection
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorConstants
import Canon.FieldTheory.BVBFV.Interaction

/-!
# The interior faces with a mark in the models

Where each monomial has at most one field `B`, as in BF theory, the faces with a mark at an
interior collapse vanish in total.  So they do, apart from the closed clusters, for constant
coefficients of at most three fields each in odd dimension if the forms are symmetric up to smooth
forms, as in split Chern–Simons theory.

## Main results

* `QuantisationTheory.BVBFV.markedClusterTotal_eq_zero_of_single_target`: one `B` per monomial.
* `QuantisationTheory.BVBFV.markedClusterTotal_eq_zero_of_symmetric`: symmetric forms.
* `QuantisationTheory.BVBFV.sum_openCluster_markedFaceValue_eq_zero_bf`: **BF theory.**
* `QuantisationTheory.BVBFV.sum_openCluster_markedFaceValue_eq_zero_splitChernSimons`: **split
  Chern–Simons theory.**
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n q j r d : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {lam : P.PairForm q} {p : P.M}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- With one field `B` per monomial a vertex has one insertion of a field `B` at most. -/
theorem eq_of_insertionVertex_eq
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    {τ : Fin (j + 2) → V.Monomial} {g g' : HalfEdge V G τ ([] : List (G.variables ι).Point)}
    (h : insertionVertex g = insertionVertex g') (hg : g.field.isRight = true)
    (hg' : g'.field.isRight = true) : g = g' := by
  rcases g with ⟨x, a⟩ | ⟨x, y⟩
  swap
  · exact x.elim0
  rcases g' with ⟨x', a'⟩ | ⟨x', y'⟩
  swap
  · exact x'.elim0
  obtain rfl : x = x' := h
  obtain rfl : a = a' := hB _ a a' hg hg'
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- With one field `B` per monomial each vertex is the second end of at most one edge. -/
theorem clusterEdges_nodup_snd
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    {τ : Fin (j + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q) :
    ((clusterEdges Q).map Prod.snd).Nodup := by
  rw [clusterEdges, List.map_map]
  refine List.Nodup.map_on (fun g hg g' hg' he => ?_) (nodup_insertionList.filter _)
  obtain ⟨h, hh, hl⟩ := exists_join_of_mem_clusterHeads hg
  obtain ⟨h', hh', hl'⟩ := exists_join_of_mem_clusterHeads hg'
  simp only [Function.comp_apply, hh, hh', Option.getD_some] at he
  have hright : ∀ {a a'}, Q a = some a' → a.field.isLeft = true → a'.field.isRight = true := by
    intro a a' ha hla
    rcases (hQ a a' ha).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp_all
  have hr := hright hh hl
  have hr' := hright hh' hl'
  obtain rfl : h = h' := eq_of_insertionVertex_eq hB he hr hr'
  exact Option.some.inj ((hQ g h hh).1.symm.trans (hQ g' h hh').1)

/-- **Clusters with one field `B` per monomial** give nothing. -/
theorem markedClusterTotal_eq_zero_of_single_target (hq : q + 1 = n) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hlam : IsSmoothOnTwoPoints P lam)
    (hμr : ∀ w, w ≠ 0 → ∀ (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin q) (c : ℝ), v i = (0, c • w) → μ w v = 0)
    (hαr : ∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0)
    (hμ : IsClusterEdgeLimit lam p μ) (hα : IsClusterEdgeLimit G.eta p α)
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    (w : Fin r → ι ⊕ ι) (a : Fin d → Fin (n + 1)) :
    markedClusterTotal V G μ α j w p
      (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine markedClusterTotal_two_eq_zero hq hincl heta hlam hμ hα hp w
      (fun τ Q hQ _ => ?_) (Or.inl fun τ r w π d₀ hπ hpat => ?_) a
    · have h := (clusterEdges_nodup_snd hB hQ).length_le_card
      simpa using h
    obtain ⟨c, -, h1⟩ := hπ.1
    obtain ⟨c', -, h3⟩ := hπ.2.1
    have hne : π.symm (Fin.castAdd r 1) ≠ π.symm (Fin.castAdd r 3) := fun h => by
      simpa [Fin.ext_iff] using π.symm.injective h
    exact hne (eq_of_insertionVertex_eq hB ((hpat 1).trans (hpat 3).symm) (by simp [h1])
      (by simp [h3]))
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
    Finset.sum_eq_zero fun s _ => ?_
  have hJ := (Finset.mem_filter.1 hQ).2
  rw [markedTotal_eq_zero_of_nodup _ _ hq hμr hαr hj (clusterEdges_loopless hJ)
    (clusterEdges_nodup_snd hB hJ)]
  simp [hbarMonomial_zero]

/-- **Clusters of constant coefficients with an external field** give nothing, if the forms are
symmetric. -/
theorem markedClusterTotal_eq_zero_of_symmetric (hn : Even n) (hq : q + 1 = n)
    (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hlam : IsSmoothOnTwoPoints P lam)
    {δ' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ} (hμ' : IsSymmetricEdgeForm μ δ')
    {δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ} (hα' : IsSymmetricEdgeForm α δ)
    (hμ : IsClusterEdgeLimit lam p μ) (hα : IsClusterEdgeLimit G.eta p α)
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (harity : ∀ t, V.arity t ≤ 3) (hcme : V.SatisfiesCME) (hU : V.IsUnimodular)
    (w : Fin r → ι ⊕ ι) (hr : r ≠ 0) (a : Fin d → Fin (n + 1)) :
    markedClusterTotal V G μ α j w p
      (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine markedClusterTotal_two_eq_zero hq hincl heta hlam hμ hα hp w (fun τ Q hQ s => ?_)
      (Or.inr ⟨hn, hcme, hU⟩) a
    have := two_mul_length_clusterEdges_add_le hQ s harity
    omega
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
    Finset.sum_eq_zero fun s _ => ?_
  have hJ := (Finset.mem_filter.1 hQ).2
  have hloop := clusterEdges_loopless hJ
  obtain ⟨v, hv⟩ : ∃ v, ((clusterEdges Q).filter fun e => e.1 = v ∨ e.2 = v).length ≤ 2 := by
    by_contra hex
    push Not at hex
    have hsum : 3 * (j + 2) ≤ 2 * (clusterEdges Q).length := by
      rw [← sum_countP_incident _ hloop]
      calc 3 * (j + 2) = ∑ _w : Fin (j + 2), 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hex v
    have := two_mul_length_clusterEdges_add_le hJ s harity
    omega
  rw [markedTotal_eq_zero_of_symmetric hn hincl heta hlam hμ hα hμ' hα' hp hc hj τ hloop hv a]
  simp [hbarMonomial_zero]

section Models

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : ℕ}

omit [DecidableEq ι] in
open Classical in
/-- **The interior faces with a mark of BF theory**, apart from the closed clusters, vanish in
total. -/
theorem sum_openCluster_markedFaceValue_eq_zero_bf (b : Module.Basis ι ℝ 𝔤)
    (hG : IsStokesGaugeData P G) (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (l : List (G.variables ι).Point) (S : InteriorStratum K) :
    ∑ τ : Fin K → (Interaction.bf n P.M b).Monomial, ∑ Γ ∈ Finset.univ.filter
        (fun Γ => IsGraph (Interaction.bf n P.M b) G τ l Γ ∧ ¬IsClosedCluster Γ S.1),
      hbarMonomial (graphConstant Γ *
        ∑ i ∈ (edgeSlotSet Γ).filter (fun i => Sum.inr S ∈ markStrata Γ i),
          markedFaceValue lam Γ i (Sum.inr S)) (graphExponent Γ) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => Finset.sum_congr (by congr!) fun _ _ => rfl)
    (sum_markedFaceValue_eq_zero_of_clusters (allowClosed := False) hG hlam hq
      (fun p hp => ?_) K l S)
  obtain ⟨μ, hμr, hμ⟩ := exists_clusterEdgeLimit hlam hp
  obtain ⟨α, hαr, hα⟩ := exists_clusterEdgeLimit hG.smooth_eta hp
  refine ⟨μ, α, hμ, hα, fun j r w d a _ => markedClusterTotal_eq_zero_of_single_target hq
    hG.incl_eq hG.smooth_eta hlam hμr hαr hμ hα hp (fun t x y hx hy => ?_) w a⟩
  have h : ∀ z : Fin 3, ((![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2] : Fin 3 → ι ⊕ ι) z
      ).isRight = true → z = 0 := by
    intro z hz
    fin_cases z <;> simp_all
  exact (h x hx).trans (h y hy).symm

open Classical in
/-- **The interior faces with a mark of split Chern–Simons theory**, apart from the closed
clusters, vanish in total for symmetric forms. -/
theorem sum_openCluster_markedFaceValue_eq_zero_splitChernSimons {P : PolarisedManifold 2}
    {G : GaugeData 2 P.M P.N} {lam D : P.PairForm q} (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons P.M B e).IsUnimodular) (hG : IsStokesGaugeData P G)
    (hsym : IsSymmetricUpToSmooth G.eta) (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = 2)
    (hD : ∀ y : P.M, (𝓡∂ (2 + 1)).IsInteriorPoint y →
      ContDiffAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (y, y) D)
        (extChartAt ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (y, y) (y, y)))
    (hDeq : ∀ y : P.M × P.M, y.1 ≠ y.2 → ∀ w,
      D y w = lam y w + lam y.swap fun i => ((w i).2, (w i).1))
    (l : List (G.variables ι).Point) (S : InteriorStratum K) :
    ∑ τ : Fin K → (Interaction.splitChernSimons P.M B e).Monomial, ∑ Γ ∈ Finset.univ.filter
        (fun Γ => IsGraph (Interaction.splitChernSimons P.M B e) G τ l Γ ∧
          ¬IsClosedCluster Γ S.1),
      hbarMonomial (graphConstant Γ *
        ∑ i ∈ (edgeSlotSet Γ).filter (fun i => Sum.inr S ∈ markStrata Γ i),
          markedFaceValue lam Γ i (Sum.inr S)) (graphExponent Γ) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => Finset.sum_congr (by congr!) fun _ _ => rfl)
    (sum_markedFaceValue_eq_zero_of_clusters (allowClosed := False) hG hlam hq
      (fun p hp => ?_) K l S)
  obtain ⟨μ, δ', hμ', hμ⟩ := exists_symmetricEdgeLimit_of_add_swap hlam hD hDeq hp
  obtain ⟨α, δ, hα', hα⟩ := exists_symmetricEdgeLimit even_two hG.smooth_eta hsym hp
  exact ⟨μ, α, hμ, hα, fun j r w d a hr => markedClusterTotal_eq_zero_of_symmetric even_two hq
    hG.incl_eq hG.smooth_eta hlam hμ' hα' hμ hα hp (fun _ _ => rfl) (fun _ => le_rfl) hcme hU w
    (fun h => hr h) a⟩

end Models

end QuantisationTheory.BVBFV
