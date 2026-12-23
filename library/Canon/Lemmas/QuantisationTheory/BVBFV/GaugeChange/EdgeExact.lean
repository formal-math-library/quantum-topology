/-
Variations of the propagator that are limits of exact ones are exact.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Path
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ContractionProperties
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeContinuity
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.NegligibleShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ProductsDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Shift

/-!
# Exact variations in one window

For every family of pairs of forms the variation of the state along `d Σ a × b` has a primitive
with powers of `ħ` in one window, fixed by the graphs of the space.  So the variation along a form
approximated by such differentials, with errors combinations of fixed forms with small
coefficients, has a primitive in that window.

## Main definitions

* `QuantisationTheory.BVBFV.edgeWindow`: the window.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_edgeVariation_pair`
* `QuantisationTheory.BVBFV.exists_primitive_edgeVariation_of_tendsto`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N)

/-- The powers of `ħ` between those without edges and those with every insertion on an edge. -/
def edgeWindow (l : List (G.variables ι).Point) (K : ℕ) : Finset ℤ :=
  Finset.univ.biUnion fun τ : Fin K → V.Monomial =>
    Finset.Icc (-(K : ℤ) - ∑ b, ((blockAt G l b).2.length : ℤ))
      ((Fintype.card (HalfEdge V G τ l) : ℤ) - K - ∑ b, ((blockAt G l b).2.length : ℤ))

variable {V} (W : ResidualSpace P) {S : Type} [Fintype S] {pa pb : S → ℕ}
  (hpq : ∀ s, pa s + pb s + 1 = n)
  {a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ}
  {b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ}
  [Fintype ι]

/-- The window of the contraction of any pairs lies in that of the space. -/
theorem contractionWindow_subset_edgeWindow (l : List (W.gaugeData.variables ι).Point) (K : ℕ) :
    contractionWindow W hpq a b V l K ⊆ edgeWindow V W.gaugeData l K := by
  classical
  intro e he
  obtain ⟨⟨j, s⟩, -, he⟩ := Finset.mem_biUnion.1 he
  set G' := pairTests W hpq a b
  set r := leftTest W hpq a b s false
  set r' := rightTest W hpq a b s false
  set L := liftList W hpq a b l
  obtain ⟨τ, -, he⟩ := Finset.mem_biUnion.1 he
  obtain ⟨Γ, -, rfl⟩ := Finset.mem_image.1 he
  refine Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, ?_⟩
  have h : HaveSameForms (G := W.gaugeData) (G' := G') l L :=
    haveSameForms_includeResidual W W.propagator W.propagator l
  have hcard : Fintype.card (HalfEdge V G' τ (pairList L j r r')) =
      Fintype.card (HalfEdge V W.gaugeData τ l) :=
    (Fintype.card_congr ((h.insertions τ).trans (pairRelabel V j r r'))).symm
  have hsum : (∑ b, ((blockAt G' (pairList L j r r') b).2.length : ℤ)) =
      ∑ b, ((blockAt W.gaugeData l b).2.length : ℤ) := by
    rw [(prod_blockConstant_relabel (boundaryPositions_pairList (l := L)) block_pairList).2,
      ← (finCongr h.boundaryCount_eq.symm).sum_comp fun b => ((blockAt G' L b).2.length : ℤ)]
    simp only [finCongr_apply, h.blockAt_eq]
  have hle : edgeCount V G' τ (pairList L j r r') Γ ≤
      Fintype.card (HalfEdge V W.gaugeData τ l) :=
    ((Nat.div_le_self _ 2).trans (Finset.card_le_univ _)).trans_eq hcard
  have hexp : graphExponent Γ =
      (edgeCount V G' τ (pairList L j r r') Γ : ℤ) - K - ∑ b,
          ((blockAt W.gaugeData l b).2.length : ℤ) :=
    congrArg (fun z : ℤ => (edgeCount V G' τ (pairList L j r r') Γ : ℤ) - K - z) hsum
  refine Finset.mem_Icc.2 ⟨le_of_le_of_eq ?_ hexp.symm, le_of_eq_of_le hexp ?_⟩ <;> omega

variable [DecidableEq ι] (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)

include hn hcme hV hhidden

/-- **The variation along the differential of products is exact**, in the window of the space. -/
theorem exists_primitive_edgeVariation_pair
    (ha : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (a s))
    (hb : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (b s))
    (ha0 : ∀ s, ∀ y ∈ P.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a s) y = 0)
    (hb0 : ∀ s, ∀ y ∈ P.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b s) y = 0) :
    ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ l K e, seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ξ l) =
          (edgeVariation V W.gaugeData (pairDifferential hpq a b) K l).coeff e := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := contraction_properties W hpq V ha hb
  have hG : IsStokesGaugeData P W.gaugeData := isStokesGaugeData W
  refine ⟨contraction W hpq a b V, h₁, h₂, h₃, fun l K e he => h₄ l K e fun h => he
    (contractionWindow_subset_edgeWindow W hpq l K h), fun l K e => ?_⟩
  exact (hasDerivAt_state_pairDifferential W hpq hn hcme hV hhidden ha hb ha0 hb0 K e l).unique
    (hasDerivAt_edgeVariation rfl hG.smooth_eta hG.smooth_chi hG.smooth_chiDual
      (isSmoothOnTwoPoints_of_isSmoothForm (pairDifferential_smooth_closed hpq ha hb).1) K e l)

omit hcme hV hhidden [DecidableEq ι] in
/-- **A limit of exact variations is exact**, in the window. -/
theorem exists_primitive_edgeVariation_of_tendsto
    {μ : P.PairForm n} (hμ : IsSmoothOnTwoPoints P μ) {J : Type} [Fintype J]
    {θ : J → P.PairForm n} (hθ : ∀ j, IsSmoothOnTwoPoints P (θ j))
    {ν : ℕ → P.PairForm n} {c : ℕ → J → P.M × P.M → ℝ} {bound : ℕ → ℝ}
    (hν : ∀ N p, ν N p = μ p + ∑ j, c N j p • θ j p) (hc : ∀ N j, Continuous (c N j))
    (hbound : ∀ N j p, |c N j p| ≤ bound N) (hlim : Tendsto bound atTop (𝓝 0))
    (hexact : ∀ N, ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ l K e, seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ξ l) =
          (edgeVariation V W.gaugeData (ν N) K l).coeff e) :
    ∃ ξ : List (W.gaugeData.variables ι).Point → StateRing,
      ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        ∀ l K e, seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ξ l) =
          (edgeVariation V W.gaugeData μ K l).coeff e := by
  choose ξ h₁ h₂ h₃ h₄ h₅ using hexact
  have hG : IsStokesGaugeData P W.gaugeData := isStokesGaugeData W
  obtain ⟨ζ, g₁, g₂, g₃, g₄, g₅⟩ := exists_primitive_of_tendsto V W.gaugeData
    P.boundaryOrientation hn
    (R := fun l F => constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      derivation (residualDifferential W ι) F l)
    (fun l => (isFiniteLinear_derivation _ l).constMul _) (edgeWindow V W.gaugeData) (f := atTop)
    (ξ := ξ) (fun N => ⟨h₁ N, h₂ N, h₃ N, h₄ N⟩)
    (y := fun l => PowerSeries.mk fun K => edgeVariation V W.gaugeData μ K l) fun l K e => by
      rw [show seriesCoefficient K e (PowerSeries.mk fun K => edgeVariation V W.gaugeData μ K l) =
        (edgeVariation V W.gaugeData μ K l).coeff e by rw [seriesCoefficient, PowerSeries.coeff_mk]]
      exact (tendsto_edgeVariation rfl hG.smooth_eta hG.smooth_chi hG.smooth_chiDual hμ hθ hν hc
        hbound hlim K e l).congr fun N => (h₅ N l K e).symm
  exact ⟨ζ, g₁, g₂, g₃, g₄, fun l K e => by rw [g₅ l, seriesCoefficient, PowerSeries.coeff_mk]⟩

end QuantisationTheory.BVBFV
