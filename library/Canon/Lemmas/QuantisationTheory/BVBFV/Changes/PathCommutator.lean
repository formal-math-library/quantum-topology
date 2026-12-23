/-
The commutator equation for the operators along a polynomial path on Laurent series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PathOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.VertexComposition
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState

/-!
# The commutator equation on Laurent series

The coefficients of `Ω` along a polynomial path raise the order with the vertices.  So if their
derivative at each vertex number is the commutator with operators `T i` that do so too, and act on
Laurent series as `op i` plus a constant, the operators on Laurent series satisfy
`(p + 1) Ω_{p+1} = ∑ [op i, Ω_{p-i}]`: the constants drop out.

## Main results

* `QuantisationTheory.BVBFV.isVertexRaising_pathSeries`
* `QuantisationTheory.BVBFV.coeff_smul_pathSeries_succ`: the equation at each vertex number.
* `QuantisationTheory.BVBFV.pathOperator_commutator`: the equation on Laurent series.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι]
  (G : GaugeData n M N) (hA : IsClopen G.aPart)
  (κ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- A coefficient of `Ω` is a combination of values. -/
theorem isCombination_coefficientOperator
    (κ₀ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (i : ℕ) (l : List (G.variables ι).Point) :
    IsCombination (fun _ => True) fun f => coefficientOperator G hA κ₀ i f l := by
  have h₂ := isCombination_collapseField_apply (liftKernel G (κ₀ i)) l
  by_cases hi : i = 0
  · simp only [coefficientOperator, if_pos hi]
    exact ((isCombination_derivation_apply (boundaryMap G hA) l).const_mul _).add h₂
  · simpa only [coefficientOperator, if_neg hi, zero_add] using h₂

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- A coefficient of `Ω` reads its argument coefficient by coefficient. -/
theorem agreeUpTo_coefficientOperator
    (κ₀ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (i : ℕ) {K : ℕ} {f g : List (G.variables ι).Point → StateRing}
    (h : ∀ m, AgreeUpTo K (f m) (g m)) (l : List (G.variables ι).Point) :
    AgreeUpTo K (coefficientOperator G hA κ₀ i f l) (coefficientOperator G hA κ₀ i g l) := by
  intro j hj
  have h₂ := AgreeUpTo.collapseField (liftKernel G (κ₀ i)) h l j hj
  simp only [coefficientOperator, map_add, h₂]
  split_ifs
  · rw [(AgreeUpTo.derivation (boundaryMap G hA) h l).mul_left _ j hj]
  · rfl

variable (V : Interaction n M ι) (oN : Manifold.Orientation (𝓡 n) N)
  {η : ℝ → (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {d : ℕ}
  (hκ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
    (∀ i, K * d + 1 ≤ i → κ K i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ s : ℝ,
        listKernelValue (operatorKernel V (G.boundaryData (η s)) oN K S) g =
          ∑ i ∈ Finset.range (K * d + 1), s ^ i • listKernelValue (κ K i S) g)
  (hn : n ≠ 0)

include hκ hn

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The coefficients of any truncation agree** with those of the series below it. -/
theorem agreeUpTo_pathSeries {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (K i : ℕ)
    (l : List (G.variables ι).Point) :
    AgreeUpTo K (pathSeries G hA κ i f l) (coefficientOperator G hA (κ K) i f l) := by
  intro j hj
  rw [pathSeries, PowerSeries.coeff_mk, ← sub_eq_zero, ← map_sub]
  refine ((isPolynomialFamily_truncatedOperator_const G hA κ V oN hκ j hf l).sub
    (isPolynomialFamily_truncatedOperator_const G hA κ V oN hκ K hf l)).coeff_eq_zero
      (fun t => ?_) i
  rw [map_sub, sub_eq_zero]
  exact ((agreeUpTo_boundaryOperator { G with eta := η t } hA V hn oN j f l j le_rfl).symm).trans
    (agreeUpTo_boundaryOperator { G with eta := η t } hA V hn oN K f l j hj)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The coefficients of `Ω` along the path raise the order with the vertices.** -/
theorem isVertexRaising_pathSeries (h3 : ∀ t, 3 ≤ V.arity t)
    (hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η t } oN f)) (i : ℕ) :
    IsVertexRaising 1 (pathSeries G hA κ i) where
  mem f hf := isSymmetricFunctional_pathSeries G hA κ V oN hκ hn hsym hf i
  combinations K l := by
    obtain ⟨q, -, hq⟩ := isCombination_coefficientOperator G hA (κ K) i l
    refine ⟨q, fun f hf j hj => ?_⟩
    rw [agreeUpTo_pathSeries G hA κ V oN hκ hn hf.1 K i l j hj]
    exact congrArg (PowerSeries.coeff j) (hq f)
  range j l := by
    refine ⟨3 * ((j * maxArity V : ℕ) : ℤ) + 3 * (letterCount l : ℤ) + j + 1,
      fun F hF a e hne => ?_⟩
    obtain ⟨c, hc⟩ := hF.1.2
    exact (bounds_of_coeff_pathSeries_ne_zero G hA κ V oN hκ hn h3 hF.1.1 hc (p := (a, j))
      hne).2.1
  raise F hF c hc a j l e hne :=
    (bounds_of_coeff_pathSeries_ne_zero G hA κ V oN hκ hn h3 hF.1.1 hc (p := (a, j)) hne).2.2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The series act on Laurent series as the operators along the path. -/
theorem isFormalImage_pathOperator (h3 : ∀ t, 3 ≤ V.arity t) (i : ℕ)
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg) :
    IsFormalImage (pathSeries G hA κ i) F (pathOperator G hA κ i F) := by
  obtain ⟨c, hc⟩ := hF.1.2
  exact fun l e => ⟨finite_coeff_pathSeries G hA κ V oN hκ hn h3 hF.1.1 hc i l e,
    coeff_pathOperator G hA κ V oN hκ hn h3 hF.1.1 hc i l e⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The commutator equation at each vertex number**, from that of the truncations: the operators
`T` agree up to `K` vertices with the collapsing fields `τ K`. -/
theorem coeff_smul_pathSeries_succ
    (hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η t } oN f))
    {T : ℕ → (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}
    {τ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    {mτ : ℕ → List ((G.boundaryData G.eta).variables ι).Point → ℕ}
    (hτ : ∀ K S i, mτ K S ≤ i → τ K i S = [])
    {f : List (G.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f) (j : ℕ)
    (hTτ : ∀ i g, IsSymmetricFunctional g → ∀ l,
      AgreeUpTo j (T i g l) (collapseField (liftKernel G (τ j i)) g l))
    (hT : ∀ i, IsSymmetricFunctional (T i f))
    (l : List (G.variables ι).Point)
    (h : ∀ r : ℕ, PowerSeries.coeff j
        (collapseField (liftKernel G (derivativeKernel (κ j) (r : ℝ) fun _ => j * d + 1)) f l) =
      PowerSeries.coeff j
        (collapseField (liftKernel G (weightedKernel (τ j) (fun i => (r : ℝ) ^ i) (mτ j)))
          (truncatedOperator { G with eta := η r } V hA oN j f) l -
        truncatedOperator { G with eta := η r } V hA oN j
          (collapseField (liftKernel G (weightedKernel (τ j) (fun i => (r : ℝ) ^ i) (mτ j))) f) l))
    (p : ℕ) :
    PowerSeries.coeff j (((p + 1 : ℕ) : ℝ) • pathSeries G hA κ (p + 1) f l) =
      PowerSeries.coeff j (∑ i ∈ Finset.range (p + 1),
        (T i (pathSeries G hA κ (p - i) f) l - pathSeries G hA κ (p - i) (T i f) l)) := by
  have hτf : ∀ i, (fun k => truncateSeries j (collapseField (liftKernel G (τ j i)) f k)) ∈
      formalFunctionals (G.variables ι) StateRing := fun i => by
    simp only [fun k => (truncateSeries_congr (hTτ i f hf k)).symm]
    exact comp_mem_formalFunctionals (truncateSeries j).toAddMonoidHom
      (fun c x => map_smul (truncateSeries j) c x) (hT i).1
  have h0 := coeff_commutator_coefficient G V hA oN j (hκ j) (hτ j) hf.1 hτf l h p
  have e₁ : PowerSeries.coeff j (pathSeries G hA κ (p + 1) f l) =
      PowerSeries.coeff j (collapseField (liftKernel G (κ j (p + 1))) f l) := by
    simp [pathSeries, coefficientOperator]
  rw [PowerSeries.coeff_smul, e₁, ← PowerSeries.coeff_smul, h0, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_sub]
  refine congrArg₂ _ ?_ ?_
  · rw [hTτ i _ (isSymmetricFunctional_pathSeries G hA κ V oN hκ hn hsym hf _) l j le_rfl]
    exact (AgreeUpTo.collapseField _ (fun m => agreeUpTo_pathSeries G hA κ V oN hκ hn hf.1 j _ m) l
      j le_rfl).symm
  · rw [agreeUpTo_pathSeries G hA κ V oN hκ hn (hT i).1 j (p - i) l j le_rfl]
    exact (agreeUpTo_coefficientOperator G hA (κ j) _ (fun m => hTτ i f hf m) l j le_rfl).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The commutator equation on Laurent series.** -/
theorem pathOperator_commutator (h3 : ∀ t, 3 ≤ V.arity t)
    (hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η t } oN f))
    {r : ℤ} {T : ℕ → (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point →
      StateRing}
    (hT : ∀ i, IsVertexRaising r (T i))
    {op : ℕ → (List (G.variables ι).Point → LaurentSeries ℂ) → List (G.variables ι).Point →
      LaurentSeries ℂ}
    (hop : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg,
      op i F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg)
    {z : ℕ → LaurentSeries ℂ}
    (himage : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg,
      IsFormalImage (T i) F (op i F + z i • F))
    (hrel : ∀ (p : ℕ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      ∀ (l : List (G.variables ι).Point) (j : ℕ),
        PowerSeries.coeff j (((p + 1 : ℕ) : ℝ) • pathSeries G hA κ (p + 1) f l) =
          PowerSeries.coeff j (∑ i ∈ Finset.range (p + 1),
            (T i (pathSeries G hA κ (p - i) f) l - pathSeries G hA κ (p - i) (T i f) l)))
    (p : ℕ) {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg) :
    (HahnSeries.C (p + 1 : ℂ) : LaurentSeries ℂ) • pathOperator G hA κ (p + 1) F =
      ∑ i ∈ Finset.range (p + 1),
        (op i (pathOperator G hA κ (p - i) F) - pathOperator G hA κ (p - i) (op i F)) := by
  have hΩ := isOrderFamily_pathOperator hA hκ hn h3 hsym
  have hP := isVertexRaising_pathSeries G hA κ V oN hκ hn h3 hsym
  have himΩ := fun i {F} hF => isFormalImage_pathOperator G hA κ V oN hκ hn h3 i (F := F) hF
  have hmem : ∀ i, op i F + z i • F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg :=
    fun i => Submodule.add_mem _ (hop i F hF) (Submodule.smul_mem _ _ hF)
  have h₁ := fun i => (hT i).isFormalImage_comp (hP (p - i)) hF (hΩ.mem _ F hF) (himΩ _ hF)
    (himage i _ (hΩ.mem (p - i) F hF))
  have h₂ := fun i => (hP (p - i)).isFormalImage_comp (hT i) hF (hmem i) (himage i F hF)
    (himΩ _ (hmem i))
  funext l
  ext e
  have hscal : ∀ q : ℤ × ℕ, ((p + 1 : ℕ) : ℂ) *
      (PowerSeries.coeff q.2 (pathSeries G hA κ (p + 1) (orderPart F q.1) l)).coeff e =
      ∑ i ∈ Finset.range (p + 1),
        ((PowerSeries.coeff q.2 (T i (pathSeries G hA κ (p - i) (orderPart F q.1)) l)).coeff e -
          (PowerSeries.coeff q.2 (pathSeries G hA κ (p - i) (T i (orderPart F q.1)) l)).coeff e) :=
    fun q => by
    have h := congrArg (fun x : LaurentPolynomial ℂ => x.coeff e)
      (hrel p _ (isSymmetricFunctional_orderPart hF.1.1 hF.2 q.1) l q.2)
    simpa only [PowerSeries.coeff_smul, map_sum, map_sub, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.finsetSum_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, Complex.real_smul, Complex.ofReal_natCast] using h
  rw [coeff_const_smul, Finset.sum_apply, HahnSeries.coeff_sum, (himΩ (p + 1) hF l e).2,
    mul_finsum' _ _ (himΩ (p + 1) hF l e).1, ← Nat.cast_add_one, finsum_congr hscal,
    finsum_sum_comm _ _ fun i _ => ((h₁ i l e).1.union (h₂ i l e).1).subset fun q hq =>
      or_iff_not_imp_left.2 fun hq₁ hq₂ => hq (by
        simp only [Set.mem_ofPred_eq, not_not] at hq₁ hq₂
        simp [hq₁, hq₂])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_sub_distrib (h₁ i l e).1 (h₂ i l e).1, ← (h₁ i l e).2, ← (h₂ i l e).2,
    hΩ.map_add _ _ (hop i F hF) _ (Submodule.smul_mem _ _ hF), hΩ.map_smul _ _ _ hF]
  simp only [Pi.sub_apply, Pi.add_apply, HahnSeries.coeff_sub, HahnSeries.coeff_add,
    Pi.smul_apply]
  ring

end QuantisationTheory.BVBFV
