/-
The faces of closed clusters with a mark depend on the clusters alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedClusters
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorVanishing

/-!
# The faces of closed clusters

The value of the clusters alone is an integral over the point of collapse.  At each point it is a
combination of the sums over the marks of the clusters, with coefficients that are the same for all
gauge fixings.  So data with the same sums over the marks have the same value.

## Main results

* `StatementNotions.BVBFV.exists_sum_closedFace_eq`: the combination at one point.
* `StatementNotions.BVBFV.closedClusterSum_congr`: **the value of the clusters alone.**
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {K j : ℕ}

section Outer

variable {G : GaugeData n P.M P.N} {τ' : Fin 0 → V.Monomial}

/-- Without other vertices and variables the external insertions of a cluster cannot be joined. -/
theorem not_isOuterGraph_succ {r : ℕ} (w : Fin (r + 1) → ι ⊕ ι)
    (P' : Fin (r + 1) ⊕ HalfEdge V G τ' ([] : List (G.variables ι).Point) →
      (Fin (r + 1) ⊕ HalfEdge V G τ' ([] : List (G.variables ι).Point)) ⊕
        Fin ([] : List (G.variables ι).Point).length) : ¬ IsOuterGraph w P' := by
  intro h
  rcases hP : P' (Sum.inl 0) with (s | g | g) | c
  · exact (h.1 _ _ hP).2.2.1 _ _ rfl rfl
  · exact (g.1 : Fin 0).elim0
  · exact (g.1 : Fin 0).elim0
  · exact (c : Fin 0).elim0

variable (w : Fin 0 → ι ⊕ ι)
  (P' : Fin 0 ⊕ HalfEdge V G τ' ([] : List (G.variables ι).Point) →
    (Fin 0 ⊕ HalfEdge V G τ' ([] : List (G.variables ι).Point)) ⊕
      Fin ([] : List (G.variables ι).Point).length)

/-- The sign of a closed cluster of all vertices is that of their order. -/
theorem outerSign_nil (e : Fin (j + 2) ⊕ Fin 0 ≃ Fin K) (dim : ℕ) :
    outerSign e w P' dim = sortingSign ((List.finRange K).map fun v =>
      ((n : ℤ) + 1, (e.symm v).elim (fun i => 0 + 0 + i.1) Fin.val)) := by
  have h1 : keyed unitDegree (unitPlace G ([] : List (G.variables ι).Point) e)
      (actionUnits G K []) = (List.finRange K).map fun v =>
        ((n : ℤ) + 1, (e.symm v).elim (fun i => 0 + 0 + i.1) Fin.val) := by
    show ((List.finRange K).map Sum.inl ++ []).map _ = _
    rw [List.append_nil, List.map_map]
    rfl
  have h2 : sortingSign (keyed (outerItemDegree w) (outerItemKey w P')
      (outerActionSlots (V := V) (G := G) (l := ([] : List (G.variables ι).Point)) (τ' := τ'))) =
        1 := rfl
  have h3 : ((List.finRange 0).map fun i => fieldDegree n (w i)).sum = 0 := rfl
  rw [outerSign, h1, h2, h3, mul_zero, Int.negOnePow_zero, mul_one, mul_one]
  exact mul_one _

/-- There are no outer insertions. -/
local instance isEmpty_outerInsertion :
    IsEmpty (Fin 0 ⊕ HalfEdge V G τ' ([] : List (G.variables ι).Point)) :=
  ⟨by
    rintro (i | g | g)
    exacts [i.elim0, (g.1 : Fin 0).elim0, (g.1 : Fin 0).elim0]⟩

/-- Without them the only graph is an outer graph. -/
theorem isOuterGraph_nil : IsOuterGraph w P' :=
  ⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun c => (c : Fin 0).elim0⟩

/-- It has no edge. -/
theorem outerEdgeCount_nil [Fintype ι] : outerEdgeCount P' = 0 := by
  rw [outerEdgeCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.zero_div]

end Outer

attribute [local instance] isEmpty_outerInsertion

variable [Fintype ι] {G : GaugeData n P.M P.N} {θ : P.PairForm q}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {x' : Fin (0 + 1) → P.M} {y : Fin 0 → P.N}

open Classical in
/-- The faces of closed clusters with given vertices at one point. -/
theorem sum_closedFace_eq (hG : IsStokesGaugeData P G) (hθ : IsSmoothOnTwoPoints P θ)
    (hq : q + 1 = n) (e : Fin (j + 2) ⊕ Fin 0 ≃ Fin K) {S : InteriorStratum K}
    (hS : ∀ v, v ∈ S.1) (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (hμ : IsClusterEdgeLimit θ (x' 0) μ) (hα : IsClusterEdgeLimit G.eta (x' 0) α)
    {v : Fin ((0 + 1) * (n + 1) + 0 * n) → ConfigurationVector n (0 + 1) 0} {C : ℝ}
    (hC : ∀ L, interiorClusterFace e P.orientation L x' y v = C *
      ((∫ u in interiorDomain (n := n) (j := j) 1, limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' 1 t u) y)
            (interiorClusterDeriv e (x' 0) 1 t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) -
        ∫ u in interiorDomain (n := n) (j := j) (-1), limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' (-1) t u) y)
            (interiorClusterDeriv e (x' 0) (-1) t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))))
    {d : ℕ} {coef : (Fin d → Fin (n + 1)) → ℝ}
    (hc : IsFaceCoefficient j ([] : List (HomForm (ConfigurationVector n (0 + 1) 0))) v d coef)
    (w : Fin 0 → ι ⊕ ι) (τ : Fin K → V.Monomial) :
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
        hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ [] Γ *
          ((∑ i ∈ (edgeSlotSet Γ).filter
              (fun i => (Sum.inr S : Stratum K (boundaryCount G [])) ∈ markStrata Γ i),
            signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ [] Γ).take i) *
              interiorClusterFace e P.orientation (valueList G (markedFactors θ Γ i)) x' y v :
                ℝ) : ℂ)) (edgeCount V G τ [] Γ) =
      ∑ a, hbarMonomial ((C * signValue (sortingSign ((List.finRange K).map fun v =>
          ((n : ℤ) + 1, (e.symm v).elim (fun i => 0 + 0 + i.1) Fin.val))) * coef a : ℝ) : ℂ) 0 *
        ∑ Q ∈ Finset.univ.filter (IsJoining V G (fun i => τ (e (Sum.inl i)))
            ([] : List (G.variables ι).Point)), ∑ s : {h // Q h = none} ≃ Fin 0,
          if ∀ g, w (s g) = g.1.field then
            hbarMonomial
              (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G _ [] Q *
                (((sortingSign (actionOrder V G _ []
                  (collapsedRank V G _ [] Q fun h =>
                    if hh : Q h = none then (s ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
                (markedTotal μ α (coeffList V (fun i => τ (e (Sum.inl i))) (x' 0))
                  (clusterEdges Q) (fun b =>
                    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) : ℂ))
              (internalEdgeCount V G _ [] Q)
          else 0 := by
  rw [sum_graphs_eq_sum_parts e, Finset.sum_eq_single 0]
  rotate_left
  · rintro (_ | r) - hr
    · exact absurd rfl hr
    · refine (congrArg _ (Finset.sum_eq_zero fun w _ => ?_)).trans (smul_zero _)
      rw [Finset.filter_false_of_mem fun P' _ => not_isOuterGraph_succ w P', Finset.sum_empty]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Fintype.sum_subsingleton _ w,
    Finset.filter_true_of_mem fun P' _ => isOuterGraph_nil _ P',
    Fintype.sum_subsingleton _ isEmptyElim]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hw : ∀ g, w (s g) = g.1.field
  swap
  · simp only [if_neg hw, mul_zero, Finset.sum_const_zero]
  simp only [if_pos hw]
  rw [edgeCount_glueGraph e s _ (Finset.mem_filter.1 hQ).2, outerEdgeCount_nil, add_zero,
    sum_markedClusterFace_glue e s hG hθ hq (fun _ => hS _) (fun i => i.elim0)
      (Finset.mem_filter.1 hQ).2 hw (isOuterGraph_nil _ _)
      (fun a b _ => Subsingleton.elim (α := Fin 1) a b) (fun a => (a : Fin 0).elim0) hint hμ hα v
      hC hc, Complex.ofReal_sum, Finset.mul_sum, hbarMonomial_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hbarMonomial_mul]
  refine congrArg₂ hbarMonomial ?_ (zero_add _).symm
  rw [outerSign_nil, show outerDegreeSum w
    (isEmptyElim : Fin 0 ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) [] →
      (Fin 0 ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) []) ⊕
        Fin ([] : List (G.variables ι).Point).length) = 0 from rfl, pow_zero, mul_one]
  simp only [clusterSign, signValue, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

/-- A sum over functions on all vertices, by their restrictions. -/
theorem sum_comp_inl {R J : Type*} [AddCommMonoid R] [Fintype J]
    (e : Fin (j + 2) ⊕ Fin 0 ≃ Fin K) (T : (Fin (j + 2) → J) → R) :
    ∑ τ : Fin K → J, T (fun i => τ (e (Sum.inl i))) = ∑ τ, T τ :=
  Fintype.sum_equiv (Equiv.arrowCongr ((Equiv.sumEmpty (Fin (j + 2)) (Fin 0)).symm.trans e).symm
    (Equiv.refl J)) _ _ fun _ => rfl

variable (V) in
open Classical in
/-- **The faces of closed clusters at one point** are a combination of the sums over the marks of
the clusters, the same for all gauge fixings. -/
theorem exists_sum_closedFace_eq (hq : q + 1 = n) {o : ℕ} (ho : o = 0)
    (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {S : InteriorStratum K} (hS : ∀ v, v ∈ S.1)
    {x' : Fin (o + 1) → P.M} (y : Fin 0 → P.N) (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (v : Fin ((o + 1) * (n + 1) + 0 * n) → ConfigurationVector n (o + 1) 0) (w : Fin 0 → ι ⊕ ι) :
    ∃ (d : ℕ) (c : (Fin d → Fin (n + 1)) → ℂ), ∀ (G : GaugeData n P.M P.N) (θ : P.PairForm q)
      (μ : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)
      (α : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ),
      IsStokesGaugeData P G → IsSmoothOnTwoPoints P θ → IsClusterEdgeLimit θ (x' 0) μ →
      IsClusterEdgeLimit G.eta (x' 0) α →
      ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
          hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ [] Γ *
            ((∑ i ∈ (edgeSlotSet Γ).filter
                (fun i => (Sum.inr S : Stratum K (boundaryCount G [])) ∈ markStrata Γ i),
              signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ [] Γ).take i) *
                interiorClusterFace e P.orientation (valueList G (markedFactors θ Γ i)) x' y v :
                  ℝ) : ℂ)) (edgeCount V G τ [] Γ) =
        ∑ a, hbarMonomial (c a) 0 * markedClusterTotal V G μ α j w (x' 0)
          fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b) := by
  subst ho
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
  obtain ⟨d, coef, hc⟩ := exists_isFaceCoefficient j
    ([] : List (HomForm (ConfigurationVector n (0 + 1) 0))) v
  refine ⟨d, fun a => ((C * signValue (sortingSign ((List.finRange K).map fun v =>
    ((n : ℤ) + 1, (e.symm v).elim (fun i => 0 + 0 + i.1) Fin.val))) * coef a : ℝ) : ℂ),
      fun G θ μ α hG hθ hμ hα => ?_⟩
  rw [Finset.sum_congr rfl fun τ _ => sum_closedFace_eq hG hθ hq e hS hint hμ hα hC hc w τ,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (HMul.hMul _) ?_
  conv_rhs => rw [markedClusterTotal, ← sum_comp_inl e]

omit [Fintype ι] in
/-- Integrals of two combinations in powers of `ħ` that agree at distinct points with interior bulk
points agree. -/
theorem sum_hbarMonomial_configurationIntegral_congr {k m : ℕ} {J J' : Type*} (S : Finset J)
    (S' : Finset J') (a : J → ℂ) (a' : J' → ℂ) (E : J → ℤ) (E' : J' → ℤ)
    (F : J → (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (F' : J' → (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (hF : ∀ i ∈ S, IsConfigurationIntegrable P.orientation P.boundaryOrientation (F i))
    (hF' : ∀ i ∈ S', IsConfigurationIntegrable P.orientation P.boundaryOrientation (F' i))
    (h : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) → ∀ w,
      ∑ i ∈ S, hbarMonomial (a i * F i x y w) (E i) =
        ∑ i ∈ S', hbarMonomial (a' i * F' i x y w) (E' i)) :
    ∑ i ∈ S, hbarMonomial (a i * configurationIntegral P.orientation P.boundaryOrientation (F i))
        (E i) =
      ∑ i ∈ S', hbarMonomial (a' i * configurationIntegral P.orientation P.boundaryOrientation
        (F' i)) (E' i) := by
  have hneg : ∀ (z b : ℂ) (e : ℤ), hbarMonomial (-z * b) e = -hbarMonomial (z * b) e :=
    fun z b e => by simp [hbarMonomial]
  have key := sum_hbarMonomial_configurationIntegral_eq_zero (oM := P.orientation)
    (oN := P.boundaryOrientation) (S.disjSum S') (Sum.elim a fun i => -a' i) (Sum.elim E E')
    (Sum.elim F F') (fun i hi => by
      rcases Finset.mem_disjSum.1 hi with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
      exacts [hF i h, hF' i h]) fun x y hx hy hint w => by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, hneg, Finset.sum_neg_distrib, h x y hx hy hint w,
        add_neg_cancel]
  rw [Finset.sum_disjSum] at key
  simp only [Sum.elim_inl, Sum.elim_inr, hneg, Finset.sum_neg_distrib] at key
  exact add_neg_eq_zero.1 key

variable (V G θ j) in
omit [Fintype ι] in
open Classical in
/-- The value of the closed clusters as a combination of integrals. -/
theorem closedClusterSum_eq_sum : closedClusterSum V G θ j =
    hbarMonomial (Complex.I ^ (j + 2)) (-((j + 2 : ℕ) : ℤ)) *
      ∑ z ∈ (Finset.univ : Finset (Fin (j + 2) → V.Monomial)).sigma fun τ =>
          (Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point))).sigma fun Γ =>
            edgeSlotSet Γ,
        hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G z.1 [] z.2.1 *
          ((signValue (graphSign z.2.1) *
            (-1) ^ slotDegreeSum z.2.1 ((graphSlots V G z.1 [] z.2.1).take z.2.2) : ℝ) : ℂ) *
          configurationIntegral P.orientation P.boundaryOrientation fun x' (y : Fin 0 → P.N) w =>
            (interiorClusterFace (topStratum j).points P.orientation
              (valueList G (markedFactors θ z.2.1 z.2.2)) x' y w : ℂ))
          (edgeCount V G z.1 [] z.2.1) := by
  have hprod : (∏ b, blockConstant n (blockAt G ([] : List (G.variables ι).Point) b).1
      (blockAt G [] b).2.length) = 1 := Fin.prod_univ_zero _
  have hsum : (∑ b, ((blockAt G ([] : List (G.variables ι).Point) b).2.length : ℤ)) = 0 :=
    Fin.sum_univ_zero _
  rw [closedClusterSum, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, hbarMonomial_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbarMonomial_mul]
  refine congrArg₂ hbarMonomial ?_ ?_
  · have key : ∀ a b c d e : ℂ, a * 1 * b * (c * d * e) = a * (b * (c * d) * e) := by
      intros
      ring
    simp only [markedFaceValue, stratumFace, graphConstant, hprod, signValue, Complex.ofReal_one,
      one_mul]
    push_cast
    exact key _ _ _ _ _
  · rw [graphExponent, hsum]
    ring

variable (V G θ j) in
omit [Fintype ι] in
open Classical in
/-- The faces of the closed clusters at one point, by graphs. -/
theorem sum_closedFace_sigma (x' : Fin ((topStratum j).1ᶜ.card + 1) → P.M) (y : Fin 0 → P.N)
    (v : Fin (((topStratum j).1ᶜ.card + 1) * (n + 1) + 0 * n) →
      ConfigurationVector n ((topStratum j).1ᶜ.card + 1) 0) :
    ∑ z ∈ (Finset.univ : Finset (Fin (j + 2) → V.Monomial)).sigma fun τ =>
        (Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point))).sigma fun Γ =>
          edgeSlotSet Γ,
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G z.1 [] z.2.1 *
        ((signValue (graphSign z.2.1) *
          (-1) ^ slotDegreeSum z.2.1 ((graphSlots V G z.1 [] z.2.1).take z.2.2) : ℝ) : ℂ) *
        (interiorClusterFace (topStratum j).points P.orientation
          (valueList G (markedFactors θ z.2.1 z.2.2)) x' y v : ℂ))
        (edgeCount V G z.1 [] z.2.1) =
      ∑ τ : Fin (j + 2) → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
          hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ [] Γ *
            ((∑ i ∈ (edgeSlotSet Γ).filter (fun i =>
                (Sum.inr (topStratum j) : Stratum (j + 2) (boundaryCount G [])) ∈ markStrata Γ i),
              signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ [] Γ).take i) *
                interiorClusterFace (topStratum j).points P.orientation
                  (valueList G (markedFactors θ Γ i)) x' y v : ℝ) : ℂ))
            (edgeCount V G τ [] Γ) := by
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  have hv : ∀ g : HalfEdge V G τ ([] : List (G.variables ι).Point),
      g.vertex ∈ stratumMembers
        (Sum.inr (topStratum j) : Stratum (j + 2) (boundaryCount G [])) := by
    rintro (g | g)
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
    · exact (g.1 : Fin 0).elim0
  rw [Finset.filter_true_of_mem fun i hi => by
      obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
      exact (mem_markStrata_iff hget hg _).2 ⟨hv g, hv g'⟩,
    Complex.ofReal_sum, Finset.mul_sum, hbarMonomial_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul (_ * _), mul_assoc]

/-- **The value of the closed clusters depends on the sums over the marks of the clusters
alone.** -/
theorem closedClusterSum_congr {G' : GaugeData n P.M P.N} (hG : IsStokesGaugeData P G)
    (hG' : IsStokesGaugeData P G') (hθ : IsSmoothOnTwoPoints P θ) (hq : q + 1 = n)
    (h : ∀ p : P.M, (𝓡∂ (n + 1)).IsInteriorPoint p →
      ∃ μ α α', IsClusterEdgeLimit θ p μ ∧ IsClusterEdgeLimit G.eta p α ∧
        IsClusterEdgeLimit G'.eta p α' ∧ ∀ (j : ℕ) (w : Fin 0 → ι ⊕ ι) (d : ℕ)
          (a : Fin d → Fin (n + 1)),
          markedClusterTotal V G μ α j w p
              (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) =
            markedClusterTotal V G' μ α' j w p
              fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) (j : ℕ) :
    closedClusterSum V G θ j = closedClusterSum V G' θ j := by
  classical
  rw [closedClusterSum_eq_sum, closedClusterSum_eq_sum]
  refine congrArg (HMul.hMul _) (sum_hbarMonomial_configurationIntegral_congr _ _ _ _ _ _ _ _
    (fun z hz => ?_) (fun z hz => ?_) fun x' y hx hy hint v => ?_)
  · obtain ⟨-, hz⟩ := Finset.mem_sigma.1 hz
    obtain ⟨hΓ, hi⟩ := Finset.mem_sigma.1 hz
    exact isStratumFaceIntegrable hG.incl_eq hG.smooth_eta
      (isRegular_markedFactors hG (Finset.mem_filter.1 hΓ).2 hi hθ) (Sum.inr (topStratum j))
  · obtain ⟨-, hz⟩ := Finset.mem_sigma.1 hz
    obtain ⟨hΓ, hi⟩ := Finset.mem_sigma.1 hz
    exact isStratumFaceIntegrable hG'.incl_eq hG'.smooth_eta
      (isRegular_markedFactors hG' (Finset.mem_filter.1 hΓ).2 hi hθ) (Sum.inr (topStratum j))
  · obtain ⟨μ, α, α', hμ, hα, hα', hp⟩ := h (x' 0) (hint 0)
    obtain ⟨d, c, hc⟩ := exists_sum_closedFace_eq (q := q) V hq (by simp [topStratum])
      (topStratum j).points (S := topStratum j) (fun _ => Finset.mem_univ _) y hint v Fin.elim0
    refine (sum_closedFace_sigma V j G θ x' y v).trans ((hc G θ μ α hG hθ hμ hα).trans
      (Eq.trans ?_ ((hc G' θ μ α' hG' hθ hμ hα').symm.trans
        (sum_closedFace_sigma V j G' θ x' y v).symm)))
    exact Finset.sum_congr rfl fun a _ => congrArg (HMul.hMul _) (hp _ _ _ _)

end StatementNotions.BVBFV
