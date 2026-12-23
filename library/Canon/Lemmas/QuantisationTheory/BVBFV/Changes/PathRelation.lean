/-
The commutator equation on Laurent series with the collapses with a mark.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedPathSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Extension
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelDegree

/-!
# `Ω' = [τ, Ω]` on Laurent series

If at each natural parameter the derivative of `Ω` is, vertex number by vertex number, the
commutator with the collapses with a mark, then the operators along the path on Laurent series
satisfy the commutator equation with the simple operators of the marked faces.

## Main results

* `QuantisationTheory.BVBFV.exists_pathOperator_commutator`: **the equation on Laurent series.**
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N) (hA : IsClopen G.aPart) {lam : P.PairForm q}
  {oN : Manifold.Orientation (𝓡 n) P.N}

variable (κ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
  (τ : ℕ → ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
  {η : ℝ → P.PairForm n} {d : ℕ}
  (hκ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
    (∀ i, K * d + 1 ≤ i → κ K i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ s : ℝ,
        listKernelValue (operatorKernel V (G.boundaryData (η s)) oN K S) g =
          ∑ i ∈ Finset.range (K * d + 1), s ^ i • listKernelValue (κ K i S) g)
  {mτ : ℕ → List ((G.boundaryData G.eta).variables ι).Point → ℕ}
  (hτ : ∀ (K : ℕ) (S : List ((G.boundaryData G.eta).variables ι).Point),
    (∀ i, mτ K S ≤ i → τ K i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ t : ℝ,
        listKernelValue (markedKernel V (G.boundaryData (η t)) lam oN K S) g =
          ∑ i ∈ Finset.range (mτ K S), t ^ i • listKernelValue (τ K i S) g)

include hτ in
omit [Fintype ι] in
/-- At one parameter the collapse with a mark is that of the polynomial kernel. -/
theorem collapseField_weightedKernel_eq_markedKernel (K : ℕ) (t : ℝ)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) :
    collapseField (liftKernel G (weightedKernel (τ K) (fun i => t ^ i) (mτ K))) f =
      collapseField (markedKernel V { G with eta := η t } lam oN K) f := by
  funext l
  refine splitSum_congr fun S T _ => ?_
  by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
  · rw [liftKernel_eq_nil_of_mem _ hS,
      markedKernel_eq_nil_of_mem V { G with eta := η t } lam oN K hS]
  obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
  rw [listKernelValue_liftKernel, listKernelValue_weightedKernel,
    listKernelValue_markedKernel_with_eta_inclusion]
  exact ((hτ K S').2 _ (mem_formalFunctionals_inclusion_append G hf T) t).symm

include hκ hτ in
/-- **The commutator equation on Laurent series**, with operators that keep the bounded symmetric
functionals. -/
theorem exists_pathOperator_commutator (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hincl : G.incl = P.incl) (heta : ∀ t, IsSmoothOnTwoPoints P (η t))
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hwords : ∀ t, HasBoundedWords V { G with eta := η t })
    (hsym : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (boundaryOperator V { G with eta := η t } oN f))
    (hsymτ : ∀ (t : ℝ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
      IsSymmetricFunctional (G := G) (markedSeries V { G with eta := η t } lam oN f))
    (heq : ∀ (r : ℕ) (j : ℕ) (f : List (G.variables ι).Point → StateRing),
      IsSymmetricFunctional f → ∀ l,
      PowerSeries.coeff j
          (collapseField (liftKernel G (derivativeKernel (κ j) (r : ℝ) fun _ => j * d + 1)) f l) =
        PowerSeries.coeff j
          (collapseField (markedKernel V { G with eta := η r } lam oN j)
              (truncatedOperator { G with eta := η r } V hA oN j f) l -
            truncatedOperator { G with eta := η r } V hA oN j
              (collapseField (markedKernel V { G with eta := η r } lam oN j) f) l))
    {L : ℕ → OperatorCoefficients n P.N ι} (hL : IsPolynomialGenerator G.aPart L)
    (hLt : ∀ t, timeCoefficient L t = markedCoefficient V { G with eta := η t } hA lam oN) :
    (∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
      functionalOfValues (seriesOperator oN (L i) F) ∈
        boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg) ∧
    ∀ j : ℕ, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
      (HahnSeries.C (j + 1 : ℂ) : LaurentSeries ℂ) • pathOperator G hA κ (j + 1) F =
        ∑ i ∈ Finset.range (j + 1),
          (functionalOfValues (seriesOperator oN (L i) (pathOperator G hA κ (j - i) F)) -
            pathOperator G hA κ (j - i) (functionalOfValues (seriesOperator oN (L i) F))) := by
  obtain ⟨z, hz⟩ := exists_isFormalImage_markedPathSeries G τ V hτ hn h3 hincl heta hA hlam hq
    hwords hL hLt
  have hT := isVertexRaising_markedPathSeries G τ V hτ hn h3 hsymτ
  have hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
      functionalOfValues (seriesOperator oN (L i) F) ∈
        boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg :=
    fun i F hF => mem_of_isFormalImage_add_smul (hT i) hF (hz i F hF)
  refine ⟨hkeep, fun j F hF => pathOperator_commutator G hA κ V oN hκ hn h3 hsym hT hkeep hz
    (fun p f hf l k => ?_) j hF⟩
  refine coeff_smul_pathSeries_succ G hA κ V oN hκ hn hsym (fun K S => (hτ K S).1) hf k
    (fun i g hg => agreeUpTo_markedPathSeries G τ V hτ hn hg.1 k i)
    (fun i => (hT i).mem f hf) l (fun r => ?_) p
  have hΩ : ∀ m, AgreeUpTo k (boundaryOperator V { G with eta := η r } oN f m)
      (truncatedOperator { G with eta := η r } V hA oN k f m) :=
    agreeUpTo_boundaryOperator { G with eta := η r } hA V hn oN k f
  rw [map_sub, collapseField_weightedKernel_eq_markedKernel V G τ hτ k r hf.1,
    ← AgreeUpTo.collapseField _ hΩ l k le_rfl,
    collapseField_weightedKernel_eq_markedKernel V G τ hτ k r (hsym r f hf).1,
    AgreeUpTo.collapseField _ hΩ l k le_rfl, ← map_sub]
  exact heq r k f hf l

end QuantisationTheory.BVBFV
