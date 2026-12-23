/-
Complex structures which exchange the cores of two three-manifolds whose metrics move.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyExchange

/-!
# The exchange of two copies while the metrics move

Two copies of functions on a strip stand beside fields over the slices of two families of data. A
complex structure exchanges the fields in the cores of the slices. If the metrics of both copies
move together, it stays the same, and its commutator with the equations depends continuously on the
metrics.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_areCopiesStructures`
-/

open ContinuousLinearMap (adjoint)
open Manifold
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P P' : DataPath Y V) {H H' X ι W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace W]

/-- **The exchange of two copies** over families of data. The linear maps `K`, `K'` and the factors
`χ`, `χ'` of the exchanged fields may move, too. -/
theorem exists_areCopiesStructures {s : W → V} (hs : Continuous s) (t : V)
    {c c' : ι → OpenPartialHomeomorph X Y} {B : Matrix ι ι ℝ} {χ χ' : V → Y → ℝ}
    (h : ∀ v, SliceDatum.AreCores (P.datum (s v)) (P'.datum (s v)) c c' B (χ (s v)) (χ' (s v)))
    (hχ : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × Y => χ p.1 p.2)
    (hχ' : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × Y => χ' p.1 p.2)
    (hB : B ∈ Matrix.orthogonalGroup ι ℝ) {K K' : V → C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hKs : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun p : V × Y =>
      K p.1 p.2)
    (hKs' : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun p : V × Y =>
      K' p.1 p.2)
    (hKσ : ∀ v i y p, K v y (sliceSymbol i p) = sliceSymbol i (K v y p))
    (hKσ' : ∀ v i y p, K' v y (sliceSymbol i p) = sliceSymbol i (K' v y p))
    (hK : ∀ v y p, K (s v) y (K (s v) y p) = (χ (s v) y ^ 2 - 1) • p)
    (hK' : ∀ v y p, K' (s v) y (K' (s v) y p) = (χ' (s v) y ^ 2 - 1) • p)
    (hKa : ∀ v y p q, ⟪K v y p, q⟫ = -⟪p, K v y q⟫)
    (hKa' : ∀ v y p q, ⟪K' v y p, q⟫ = -⟪p, K' v y q⟫)
    (hKK' : ∀ v {k i}, B k i ≠ 0 → ∀ p ∈ (c i).source, χ (s v) (c i p) ≠ 0 →
      K' (s v) (c' k p) = -K (s v) (c i p))
    {R : PathOperator H} {R' : PathOperator H'} {w w₀ : H →L[ℝ] H} {w' w₀' : H' →L[ℝ] H'}
    {a a₀ : H →L[ℝ] H'} {a₀' : H' →L[ℝ] H} (hw : IsExchange w w' a) (hw₀ : HasCommutator R R w w₀)
    (hw₀' : HasCommutator R' R' w' w₀') (ha₀ : HasCommutator R R' a a₀)
    (ha₀' : HasCommutator R' R (adjoint a) a₀') {β : ∀ v, (P.datum (s v)).ZeroTerm}
    {β' : ∀ v, (P'.datum (s v)).ZeroTerm}
    (hβ : Continuous fun v => (P.sliceChange (s v) t).arrowCongr (P.sliceChange (s v) t) (β v))
    (hβ' : Continuous fun v => (P'.sliceChange (s v) t).arrowCongr (P'.sliceChange (s v) t) (β' v))
    (hi : ∀ v, ((P.datum (s v)).line (.const ℝ (β v))).IsInvertible)
    (hi' : ∀ v, ((P'.datum (s v)).line (.const ℝ (β' v))).IsInvertible) :
    ∃ C, AreCopiesStructures (fun v => P.sliceChange (s v) t) (fun v => P'.sliceChange (s v) t) R
      (fun v => -(P.datum (s v)).green (β v)) R' (fun v => -(P'.datum (s v)).green (β' v))
      (fun v => copiesExchange w w' a ((P.datum (s v)).fieldTerm (K (s v)))
        ((P'.datum (s v)).fieldTerm (K' (s v))) (h v).coreTerm) C := by
  have h1 (v : V) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (K v) :=
    hKs.comp (contMDiff_const.prodMk contMDiff_id)
  have h1' (v : V) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (K' v) :=
    hKs'.comp (contMDiff_const.prodMk contMDiff_id)
  exact exists_areCopiesStructures_copiesExchange hw hw₀ hw₀' ha₀ ha₀'
    (fun v => (h v).isExchange hB (h1 (s v)) (h1' (s v)) (hK v) (hK' v) (hKa (s v)) (hKa' (s v))
      (hKK' v)) (fun v => (h v).adjoint_coreTerm)
    (P.continuous_fieldTerm hs hKs t) (P'.continuous_fieldTerm hs hKs' t)
    (P.continuous_coreTerm P' hs h hχ' t) (P'.continuous_coreTerm P hs (fun v => (h v).symm) hχ t)
    (P.exists_hasCommutator_fieldTerm hs hKs hKσ t hβ hi)
    (P'.exists_hasCommutator_fieldTerm hs hKs' hKσ' t hβ' hi')
    (P.exists_hasCommutator_coreTerm P' hs h hχ' t hβ hβ' hi hi')
    (P'.exists_hasCommutator_coreTerm P hs (fun v => (h v).symm) hχ t hβ' hβ hi' hi)

end FurtherProofs.MonopoleKnot.DataPath
