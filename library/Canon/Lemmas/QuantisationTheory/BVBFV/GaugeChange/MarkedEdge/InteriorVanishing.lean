/-
The faces with a mark inside vanish as those of the clusters do.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorFace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.InteriorFaceSum

/-!
# The interior faces with a mark, by clusters

The faces with a mark at an interior collapse are integrals over the configurations with the point
of collapse as a vertex of combinations, with coefficients of the outer graphs, of the sums over
the marks of all clusters with given external fields.  So they vanish in total if these sums do.

## Main definitions

* `QuantisationTheory.BVBFV.markedClusterTotal`: the sum over the marks of all clusters.

## Main results

* `QuantisationTheory.BVBFV.sum_markedClusterFace_eq_zero`: pointwise.
* `QuantisationTheory.BVBFV.sum_markedFaceValue_eq_zero_of_clusters`: **the faces vanish.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

open Classical in
/-- The sums over the marks of all clusters with given external fields, with their signs and
powers of `ħ`. -/
def markedClusterTotal
    (μ : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (j : ℕ) {r : ℕ} (w : Fin r → ι ⊕ ι) (p : P.M) {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : LaurentPolynomial ℂ :=
  ∑ τ'' : Fin (j + 2) → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (IsJoining V G τ'' ([] : List (G.variables ι).Point)),
      ∑ s : {h // Q h = none} ≃ Fin r,
        if ∀ g, w (s g) = g.1.field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ'' [] Q *
              (((sortingSign (actionOrder V G τ'' []
                (collapsedRank V G τ'' [] Q fun h =>
                  if hh : Q h = none then (s ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
              (markedTotal μ α (coeffList V τ'' p) (clusterEdges Q) v : ℂ))
            (internalEdgeCount V G τ'' [] Q)
        else 0

variable {V G} {lam : P.PairForm q} {K j o : ℕ} {l : List (G.variables ι).Point} [Fintype ι]
  {allowClosed : Prop} {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

open Classical in
/-- **The faces with the marks of all graphs at one configuration add up to zero**, given that the
sums over the marks of the clusters do. -/
theorem sum_markedClusterFace_eq_zero (e : Fin (j + 2) ⊕ Fin o ≃ Fin K)
    (hG : IsStokesGaugeData P G) (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    {S : InteriorStratum K} (hin : ∀ v, e (Sum.inl v) ∈ S.1) (hout : ∀ v, e (Sum.inr v) ∉ S.1)
    {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N} (hx : Injective x')
    (hy : Injective y) (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (hμ : IsClusterEdgeLimit lam (x' 0) μ) (hα : IsClusterEdgeLimit G.eta (x' 0) α)
    (hcluster : ∀ (r : ℕ) (w : Fin r → ι ⊕ ι) (d : ℕ) (a : Fin d → Fin (n + 1)),
      (r = 0 → allowClosed) → markedClusterTotal V G μ α j w (x' 0)
        (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) = 0)
    (v : Fin ((o + 1) * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n (o + 1) (boundaryCount G l)) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter
        (fun Γ => IsGraph V G τ l Γ ∧ (IsClosedCluster Γ S.1 → allowClosed)),
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l Γ *
        ((∑ i ∈ (edgeSlotSet Γ).filter
            (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) *
            interiorClusterFace e P.orientation (valueList G (markedFactors lam Γ i)) x' y v : ℝ) :
          ℂ)) (edgeCount V G τ l Γ) = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ L, interiorClusterFace e P.orientation L x' y v = C *
      ((∫ u in interiorDomain (n := n) (j := j) 1, limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' 1 t u) y)
            (interiorClusterDeriv e (x' 0) 1 t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) -
        ∫ u in interiorDomain (n := n) (j := j) (-1), limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' (-1) t u) y)
            (interiorClusterDeriv e (x' 0) (-1) t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) :=
    ⟨_, fun L => rfl⟩
  have hcoef : ∀ (τ' : Fin o → V.Monomial) (r : ℕ) (w : Fin r → ι ⊕ ι)
      (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length),
      ∃ d coef, IsFaceCoefficient j (outerForms w P' x' y) v d coef :=
    fun τ' r w P' => exists_isFaceCoefficient _ _ _
  choose d coef hc using hcoef
  -- the factor of an outer graph and that of the clusters
  let mono : ∀ (τ' : Fin o → V.Monomial) (r : ℕ) (w : Fin r → ι ⊕ ι)
      (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length),
      (Fin (d τ' r w P') → Fin (n + 1)) → LaurentPolynomial ℂ := fun τ' r w P' i =>
    hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ outerEdgeCount P' *
      ((C * (signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l))) *
        (-1) ^ outerDegreeSum w P') * coef τ' r w P' i : ℝ) : ℂ)) (outerEdgeCount P')
  let total : (Fin (j + 2) → V.Monomial) → ∀ (r : ℕ), (Fin r → ι ⊕ ι) → ∀ {d : ℕ},
      (Fin d → Fin (n + 1)) → LaurentPolynomial ℂ := fun τ'' r w {_} i =>
    if r = 0 → allowClosed then
      ∑ Q ∈ Finset.univ.filter (IsJoining V G τ'' ([] : List (G.variables ι).Point)),
        ∑ s : {h // Q h = none} ≃ Fin r,
          if ∀ g, w (s g) = g.1.field then
            hbarMonomial
              (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ'' [] Q *
                (((sortingSign (actionOrder V G τ'' []
                  (collapsedRank V G τ'' [] Q fun h =>
                    if hh : Q h = none then (s ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
                (markedTotal μ α (coeffList V τ'' (x' 0)) (clusterEdges Q)
                  (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) : ℂ))
              (internalEdgeCount V G τ'' [] Q)
          else 0
    else 0
  let size : (Fin (j + 2) → V.Monomial) → ℕ := fun τ'' =>
    Fintype.card (HalfEdge V G τ'' ([] : List (G.variables ι).Point)) + 1
  let parts : (Fin (j + 2) → V.Monomial) → (Fin o → V.Monomial) → LaurentPolynomial ℂ :=
    fun τ'' τ' => ∑ r ∈ Finset.range (Finset.univ.sup size), (r.factorial : ℂ)⁻¹ •
      ∑ w : Fin r → ι ⊕ ι, ∑ P' ∈ Finset.univ.filter (IsOuterGraph (τ' := τ') (l := l) w),
        ∑ i, mono τ' r w P' i * total τ'' r w i
  have hsplit : ∀ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter
        (fun Γ => IsGraph V G τ l Γ ∧ (IsClosedCluster Γ S.1 → allowClosed)),
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l Γ *
        ((∑ i ∈ (edgeSlotSet Γ).filter
            (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) *
            interiorClusterFace e P.orientation (valueList G (markedFactors lam Γ i)) x' y v : ℝ) :
          ℂ)) (edgeCount V G τ l Γ) =
      parts (fun i => τ (e (Sum.inl i))) (fun i => τ (e (Sum.inr i))) := by
    intro τ
    rw [← Finset.filter_filter, Finset.sum_filter, sum_graphs_eq_sum_parts e]
    have hsub : Finset.range (size fun i => τ (e (Sum.inl i))) ⊆
        Finset.range (Finset.univ.sup size) :=
      Finset.range_subset_range.2 (Finset.le_sup (Finset.mem_univ _))
    refine Eq.trans ?_ (Finset.sum_subset hsub fun r _ hr => ?_)
    · refine Finset.sum_congr rfl fun r _ => congrArg ((r.factorial : ℂ)⁻¹ • ·) ?_
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun P' hP' => ?_
      by_cases hr : r = 0 → allowClosed
      swap
      · simp only [total, if_neg hr, mul_zero, Finset.sum_const_zero]
        refine Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun s _ => ?_
        split_ifs with hw h
        · exact absurd (fun h0 => h ((isClosedCluster_glueGraph_iff e s hin hout
            (Finset.mem_filter.1 hP').2).2 h0)) hr
        · rfl
        · rfl
      simp only [total, if_pos hr, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (d _ r w P') → Fin (n + 1)))]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (d _ r w P') → Fin (n + 1)))]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hw : ∀ g, w (s g) = g.1.field
      · simp only [if_pos hw]
        rw [if_pos (fun h => hr ((isClosedCluster_glueGraph_iff e s hin hout
            (Finset.mem_filter.1 hP').2).1 h)),
          edgeCount_glueGraph e s P' (Finset.mem_filter.1 hQ).2,
          sum_markedClusterFace_glue e s hG hlam hq hin hout (Finset.mem_filter.1 hQ).2 hw
            (Finset.mem_filter.1 hP').2 hx hy hint hμ hα v hC (hc _ r w P'),
          Complex.ofReal_sum, Finset.mul_sum, hbarMonomial_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mono, hbarMonomial_mul]
        rw [pow_add, Nat.cast_add, add_comm ((internalEdgeCount _ _ _ _ _ : ℕ) : ℤ)]
        simp only [clusterSign, signValue, Complex.ofReal_mul, Complex.ofReal_intCast]
        refine congrArg₂ hbarMonomial ?_ rfl
        ring
      · simp only [if_neg hw, mul_zero, Finset.sum_const_zero]
    · have hempty : ∀ Q : HalfEdge V G (fun i => τ (e (Sum.inl i)))
          ([] : List (G.variables ι).Point) → Option (HalfEdge V G (fun i => τ (e (Sum.inl i)))
            ([] : List (G.variables ι).Point)), IsEmpty ({h // Q h = none} ≃ Fin r) := fun Q =>
        ⟨fun s => hr (Finset.mem_range.2 (Nat.lt_succ_of_le (by
          simpa using (Fintype.card_congr s).symm.le.trans (Fintype.card_subtype_le _))))⟩
      simp [total]
  rw [Finset.sum_congr rfl fun τ _ => hsplit τ,
    Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl V.Monomial)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))
      (fun τ => parts (fun i => τ (e (Sum.inl i))) (fun i => τ (e (Sum.inr i))))
      (fun z => parts z.1 z.2) fun τ => rfl,
    Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun τ' _ => ?_
  simp only [parts]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_zero fun w _ => ?_, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun P' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum]
  by_cases hr : r = 0 → allowClosed
  · refine mul_eq_zero_of_right _ (Eq.trans ?_ (hcluster r w _ i hr))
    simp only [total, if_pos hr, markedClusterTotal]
  · simp only [total, if_neg hr, Finset.sum_const_zero, mul_zero]

open Classical in
/-- **The faces with a mark at an interior collapse vanish in total**, given that the sums over the
marks of the clusters do at every interior point; with `allowClosed` false the graphs with a
closed cluster are left out. -/
theorem sum_markedFaceValue_eq_zero_of_clusters (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hcluster : ∀ p : P.M, (𝓡∂ (n + 1)).IsInteriorPoint p →
      ∃ μ α, IsClusterEdgeLimit lam p μ ∧ IsClusterEdgeLimit G.eta p α ∧
        ∀ (j r : ℕ) (w : Fin r → ι ⊕ ι) (d : ℕ) (a : Fin d → Fin (n + 1)),
          (r = 0 → allowClosed) → markedClusterTotal V G μ α j w p
            (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) = 0)
    (K : ℕ) (l : List (G.variables ι).Point) (S : InteriorStratum K) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter
        (fun Γ => IsGraph V G τ l Γ ∧ (IsClosedCluster Γ S.1 → allowClosed)),
      hbarMonomial (graphConstant Γ * ∑ i ∈ (edgeSlotSet Γ).filter
          (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
        markedFaceValue lam Γ i (Sum.inr S)) (graphExponent Γ) = 0 := by
  set a₀ : ℂ := Complex.I ^ K * ∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length
  set b₀ : ℤ := -K - ∑ b, ((blockAt G l b).2.length : ℤ)
  have h := sum_hbarMonomial_configurationIntegral_eq_zero (oM := P.orientation)
    (oN := P.boundaryOrientation)
    ((Finset.univ : Finset (Fin K → V.Monomial)).sigma fun τ =>
      (Finset.univ.filter
        (fun Γ => IsGraph V G τ l Γ ∧ (IsClosedCluster Γ S.1 → allowClosed))).sigma fun Γ =>
          (edgeSlotSet Γ).filter
            (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata Γ i))
    (fun z => ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G z.1 l z.2.1 *
      ((signValue (graphSign z.2.1) *
        (-1) ^ slotDegreeSum z.2.1 ((graphSlots V G z.1 l z.2.1).take z.2.2) : ℝ) : ℂ))
    (fun z => (edgeCount V G z.1 l z.2.1 : ℤ))
    (fun z x' y w => (interiorClusterFace S.points P.orientation
      (valueList G (markedFactors lam z.2.1 z.2.2)) x' y w : ℂ))
    (fun z hz => by
      obtain ⟨-, hz⟩ := Finset.mem_sigma.1 hz
      obtain ⟨hΓ, hi⟩ := Finset.mem_sigma.1 hz
      exact isStratumFaceIntegrable hG.incl_eq hG.smooth_eta
        (isRegular_markedFactors hG (Finset.mem_filter.1 hΓ).2.1 (Finset.mem_filter.1 hi).1 hlam)
        (Sum.inr S))
    fun x' y hx hy hint w => by
      obtain ⟨μ, α, hμ, hα, hcl⟩ := hcluster (x' 0) (hint 0)
      rw [Finset.sum_sigma]
      refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_)
        (sum_markedClusterFace_eq_zero S.points hG hlam hq S.points_inl_mem S.points_inr_notMem
          hx hy hint hμ hα (hcl _) w)
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun Γ _ => ?_
      rw [Complex.ofReal_sum, Finset.mul_sum, hbarMonomial_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [mul_assoc]
  rw [Finset.sum_sigma] at h
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ _ => ?_)
    ((Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ (hbarMonomial a₀ b₀)).symm).trans
      ((Finset.mul_sum _ _ _).symm.trans (by
        rw [Finset.sum_congr rfl fun τ _ => Finset.sum_sigma _ _ _] at h
        rw [h, mul_zero])))
  rw [Finset.mul_sum, Finset.mul_sum, hbarMonomial_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbarMonomial_mul]
  refine congrArg₂ hbarMonomial ?_ (by simp only [b₀, graphExponent]; ring)
  simp only [markedFaceValue, stratumFace, graphConstant, a₀, signValue, Complex.ofReal_one,
    one_mul]
  push_cast
  ring

end QuantisationTheory.BVBFV
