/-
The contraction along the seam of two Feynman states, graph by graph.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.KernelPair
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontEnds

/-!
# The contraction of two Feynman states graph by graph

The contraction along the seam of the Feynman states of two pieces on given outer variables is the
sum over pairs of graphs with seam ends of their terms.  A graph has no more seam ends than other
ends, so at each order the sum is finite.

## Main definitions

* `QuantisationTheory.BVBFV.frontPairWeight`: the number of a pair of graphs.
* `QuantisationTheory.BVBFV.frontPairSeries`: the sum over the pairs.

## Main results

* `QuantisationTheory.BVBFV.card_le_of_isGraph_frontRef`: no more fields in front than ends.
* `QuantisationTheory.BVBFV.isCompositeSeamContraction_frontPairSeries`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff Classical
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A sum over the values of a function of sums over its fibres. -/
theorem finsum_sum_fibres {T A Z : Type*} {J : T → Type*} [AddCommMonoid A] [Fintype T]
    [∀ t, Fintype (J t)] [DecidableEq Z] (p : ∀ t, J t → Prop) [∀ t, DecidablePred (p t)]
    (ex : ∀ t, J t → Z) (f : Z → ∀ t, J t → A) :
    ∑ᶠ e, ∑ t, ∑ j ∈ Finset.univ.filter (fun j => p t j ∧ ex t j = e), f e t j =
      ∑ t, ∑ j ∈ Finset.univ.filter (p t), f (ex t j) t j := by
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.univ.biUnion fun t =>
    Finset.univ.image (ex t)), Finset.sum_comm]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [← Finset.filter_filter, Finset.sum_filter (p := fun j => ex t j = _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos]
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  · intro e he
    obtain ⟨t, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨j, hj, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _,
      Finset.mem_image.2 ⟨j, Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩⟩

/-- A graph has no more fields in front than ends of the other variables and vertices. -/
theorem card_le_of_isGraph_frontRef {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k K : ℕ}
    {inA : Bool} {i : Fin k → ι} {a : List (G.variables ι).Point} {τ : Fin K → V.Monomial}
    {Γ : HalfEdge V G τ (frontRef inA i a) →
      HalfEdge V G τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length}
    (hΓ : IsGraph V G τ (frontRef inA i a) Γ) : k ≤ Fintype.card (GraphEnd V G τ a) := by
  obtain ⟨p, hp⟩ := (frontPairingEquiv inA i a τ).symm (graphPairingEquiv V G τ _ ⟨Γ, hΓ⟩)
  have hleft := hp.isLeft_seam (g := fun r => bif inA then Sum.inr r else Sum.inl r)
    (fun r s => by cases inA <;> simp)
  have hinv : Function.Involutive p := fun x => (hp x).1
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ _ := Fintype.card_le_of_injective (fun r => (p (Sum.inr r)).getLeft (hleft r))
      fun r s h => Sum.inr_injective (hinv.injective (by
        rw [← Sum.inl_getLeft _ (hleft r), ← Sum.inl_getLeft _ (hleft s)]
        exact congrArg Sum.inl h))

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}

/-- The number of a pair of graphs with `k` seam ends: the value of the pairs on the seam times
both constants, the sign and the integral over the seam. -/
def frontPairWeight {k K₁ K₂ : ℕ} {i : Fin k → ι} {a : List (c₁.gaugeData.variables ι).Point}
    {c : List (c₂.gaugeData.variables ι).Point} {τ₁ : Fin K₁ → V₁.Monomial}
    {τ₂ : Fin K₂ → V₂.Monomial}
    (Γ₁ : HalfEdge V₁ c₁.gaugeData τ₁ (frontRef false i a) →
      HalfEdge V₁ c₁.gaugeData τ₁ (frontRef false i a) ⊕ Fin (frontRef false i a).length)
    (Γ₂ : HalfEdge V₂ c₂.gaugeData τ₂ (frontRef true i c) →
      HalfEdge V₂ c₂.gaugeData τ₂ (frontRef true i c) ⊕ Fin (frontRef true i c).length) : ℂ :=
  ((-1) ^ (n + 1) * Complex.I) ^ k *
    (graphConstant Γ₁ * graphConstant Γ₂ * (-1) ^ k *
      (signValue ((pairKernelExponent Γ₁ Γ₂
          ((c₁.gaugeData.variables ι).listDegree a)).negOnePow *
        frontRestSign k Γ₁ * frontRestSign k Γ₂) : ℂ) *
      configurationIntegral P.orientation Gl.seamOrientation
        (frontPairIntegrand Gl Γ₁ Γ₂ (frontDegree Γ₁) (frontDegree Γ₂)))

variable [Fintype ι]

variable (V₁ V₂) in
/-- The sum over the pairs of graphs with seam ends. -/
def frontPairSeries (a : List (c₁.gaugeData.variables ι).Point)
    (c : List (c₂.gaugeData.variables ι).Point) : StateRing :=
  PowerSeries.mk fun K => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
    ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) •
      ∑ τ₁ : Fin p.1 → V₁.Monomial, ∑ τ₂ : Fin p.2 → V₂.Monomial,
        ∑ k ∈ Finset.range (Fintype.card (GraphEnd V₁ c₁.gaugeData τ₁ a) + 1),
          (k.factorial : ℂ)⁻¹ • ∑ i : Fin k → ι,
            ∑ Γ₁ ∈ Finset.univ.filter (IsGraph V₁ c₁.gaugeData τ₁ (frontRef false i a)),
              ∑ Γ₂ ∈ Finset.univ.filter (IsGraph V₂ c₂.gaugeData τ₂ (frontRef true i c)),
                hbarMonomial (frontPairWeight Gl Γ₁ Γ₂)
                  (graphExponent Γ₁ + graphExponent Γ₂ + k)

set_option maxHeartbeats 400000 in
/-- **The contraction of two Feynman states is the sum over the pairs of graphs.** -/
theorem isCompositeSeamContraction_frontPairSeries
    (a : List (c₁.gaugeData.variables ι).Point) (c : List (c₂.gaugeData.variables ι).Point) :
    IsCompositeSeamContraction Gl
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) a c
      (frontPairSeries Gl V₁ V₂ a c) := by
  intro K
  let m : ℕ := (Finset.range (K + 1)).sup fun K' =>
    Finset.univ.sup fun τ : Fin K' → V₁.Monomial =>
      Fintype.card (GraphEnd V₁ c₁.gaugeData τ a)
  have hm : ∀ K' ≤ K, ∀ τ : Fin K' → V₁.Monomial,
      Fintype.card (GraphEnd V₁ c₁.gaugeData τ a) ≤ m := fun K' hK' τ =>
    (Finset.le_sup (f := fun τ : Fin K' → V₁.Monomial =>
        Fintype.card (GraphEnd V₁ c₁.gaugeData τ a)) (Finset.mem_univ τ)).trans
      (Finset.le_sup (f := fun K' => Finset.univ.sup fun τ : Fin K' → V₁.Monomial =>
          Fintype.card (GraphEnd V₁ c₁.gaugeData τ a))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hK')))
  have hnone : ∀ {k K' : ℕ} (i : Fin k → ι) (τ : Fin K' → V₁.Monomial),
      Fintype.card (GraphEnd V₁ c₁.gaugeData τ a) < k →
        Finset.univ.filter (IsGraph V₁ c₁.gaugeData τ (frontRef false i a)) = ∅ :=
    fun i τ h => Finset.filter_eq_empty_iff.2 fun Γ _ hΓ =>
      absurd (card_le_of_isGraph_frontRef hΓ) (Nat.not_le.2 h)
  have hle : ∀ {k : ℕ} (q : Fin k → Fin (n + 1)) r, (q r : ℕ) ≤ n :=
    fun q r => Nat.le_of_lt_succ (q r).2
  choose κ₁ hκ₁ hprod₁ using fun k (i : Fin k → ι) K' => exists_frontKernels Gl V₁ c₁.gaugeData
    false i a (isSeamMap_seam₁ Gl) rfl gf₁.isPropagator.1
    (fun r => (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1)
    (fun r => (gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.1) (fun r => Nat.le_of_lt_succ r.1.2)
    Gl.seam₁_spec.2.2.2.2 K' (fun q r => (q r : ℕ)) (fun q r => n - (q r : ℕ))
    fun q r => Nat.add_sub_cancel' (hle q r)
  choose κ₂ hκ₂ hprod₂ using fun k (i : Fin k → ι) K' => exists_frontKernels Gl V₂ c₂.gaugeData
    true i c (isSeamMap_seam₂ Gl) rfl gf₂.isPropagator.1
    (fun r => (gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.1)
    (fun r => (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1) (fun r => Nat.le_of_lt_succ r.1.2)
    Gl.seam₂_spec.2.2.2.2 K' (fun q r => n - (q r : ℕ)) (fun q r => (q r : ℕ))
    fun q r => Nat.sub_add_cancel (hle q r)
  have hpair := fun k (i : Fin k → ι) K' K'' e e' =>
    configurationIntegral_signedKernelSum_front Gl (i := i) (a := a) (c := c) rfl
      gf₁.isPropagator.1 rfl gf₂.isPropagator.1
      (fun r => (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1)
      (fun r => (gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.1)
      (fun r => (gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.1)
      (fun r => (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1)
      (κ := fun q => κ₁ k i K' q e) (μ := fun q => κ₂ k i K'' q e')
      (fun q ν x y w => (hprod₁ k i K' q e ν x y w).1)
      (fun q ν x y w => (hprod₂ k i K'' q e' ν x y w).2)
      ((c₁.gaugeData.variables ι).listDegree a)
  refine ⟨m, fun k i q K' e => κ₁ k i K' q e, fun k i q K' e => κ₂ k i K' q e,
    fun k hk K' hK' i q β => ?_, fun k _ i q K' _ e => ⟨hκ₁ k i K' q e, hκ₂ k i K' q e⟩,
    fun k _ i K' _ e e' => (hpair k i K' (K - K') e e').1, fun e => ?_⟩
  · -- no graph has that many fields in front
    refine (coeff_feynmanState_frontList V₁ false i a (fun r => Nat.le_of_lt_succ r.1.2)
      P₁.orientation P₁.boundaryOrientation K' (fun r => (q r : ℕ)) fun r =>
        seamField Gl c₁.gaugeData false Gl.seam₁_spec.2.2.2.2 (β r)).trans ?_
    simp [hnone i _ ((hm K' hK' _).trans_lt hk)]
  -- the value
  simp only [(hpair _ _ _ _ _ _).2]
  rw [frontPairSeries, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, coeff_hbarMonomial_apply, smul_eq_mul]
  simp only [finsum_sum_fibres]
  simp only [← Finset.filter_filter, Finset.sum_filter (p := fun Γ => graphExponent Γ = _),
    Finset.mul_sum, mul_ite, mul_zero]
  refine Eq.symm ?_
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun K' hK' => ?_
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine (Finset.sum_congr rfl fun k _ =>
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun τ' _ => ?_
  have hcard := hm K' (Nat.le_of_lt_succ (Finset.mem_range.1 hK')) τ
  refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun Γ' _ => ?_)
    (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hcard 1)) fun k _ hk => ?_).symm
  · refine ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => ?_) fun _ => rfl
    rw [frontPairWeight, mul_comm Complex.I ((-1 : ℂ) ^ (n + 1))]
    ring
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [hnone i τ (by simpa [Nat.lt_succ_iff] using hk), Finset.sum_empty]

end QuantisationTheory.BVBFV
