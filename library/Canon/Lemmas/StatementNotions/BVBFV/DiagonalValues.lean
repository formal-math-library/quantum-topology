/-
Gauge fixings whose propagators are known near the pairs of a compact set up to smooth forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.OffDiagonal
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.FieldTheoryResults.BV.BlownGlue

/-!
# Propagators known near a set up to smooth forms

The values of a propagator at pairs of equal points play no part: they may be changed, and the sums
over graphs stay the same.  If near every pair `(j s, j s)` of points of a compact set a propagator
is a given form less a smooth form, at pairs of different points, then after such a change one
smooth form on all pairs serves, and the equality holds at all pairs near the set.

## Main definitions

* `StatementNotions.BVBFV.changeDiagonal`: other values on the diagonal.

## Main results

* `StatementNotions.BVBFV.feynmanState_changeDiagonal`: the sums over graphs.
* `StatementNotions.BVBFV.exists_changeDiagonal_germ`: one smooth form for all points.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {g : GaugeFixing P} {η : P.PairForm n}

/-- A form that agrees with a propagator at pairs of different points is one. -/
theorem isPropagator_of_offDiagonal (h : ∀ q : P.M × P.M, q.1 ≠ q.2 → η q = g.propagator q) :
    IsPropagator P g.repA g.repB η := by
  obtain ⟨h₁, h₂, h₃, ⟨r, eA, eB, hd, h₄⟩, h₅⟩ := g.isPropagator
  refine ⟨isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 h₁).congr isOpen_univ
      fun q _ hq => h q hq), fun z hz y hy u w => ?_, fun z hz x hx u w => ?_,
    ⟨r, eA, eB, hd, fun x hx w => ?_⟩, fun y hy => (h₅ y hy).congr' ?_⟩
  · rw [h _ hy]
    exact h₂ z hz y hy u w
  · rw [h _ hx]
    exact h₃ z hz x hx u w
  · rw [Manifold.extDeriv_congr_of_eqOn isClosed_diagonal.isOpen_compl (fun q hq => h q hq) hx]
    exact h₄ x hx w
  · filter_upwards [eventually_contMDiff_spherePair hy] with r hr
    refine congrArg (fun θ => _ * Manifold.integral _ _ θ) (funext fun u => ?_)
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [Manifold.pullback_apply, Manifold.pullback_apply, h _ (hr.2 u)]

variable (g η) in
/-- **The gauge fixing with other values of the propagator at pairs of equal points.** -/
def changeDiagonal (h : ∀ q : P.M × P.M, q.1 ≠ q.2 → η q = g.propagator q) : GaugeFixing P :=
  { g with
    propagator := η
    isPropagator := isPropagator_of_offDiagonal h }

/-- **The sums over graphs do not see the values at pairs of equal points.** -/
theorem feynmanState_changeDiagonal {ι : Type} [Fintype ι]
    (h : ∀ q : P.M × P.M, q.1 ≠ q.2 → η q = g.propagator q) (c : ResidualBases g)
    (V : Interaction n P.M ι) :
    feynmanState V (transportedBases c (changeDiagonal g η h)).gaugeData P.orientation
        P.boundaryOrientation =
      feynmanState V c.gaugeData P.orientation P.boundaryOrientation :=
  funext fun l => feynmanState_congr_offDiagonal (G := c.gaugeData) rfl η h l

/-- **One smooth form for all points of a compact set**: a propagator that near the pairs of each of
them is `η₀` less a smooth form, at pairs of different points, has other values at pairs of equal
points with which it is `η₀` less one smooth form near all of them. -/
theorem exists_changeDiagonal_germ {S : Type*} [TopologicalSpace S] [CompactSpace S] {j : S → P.M}
    (hj : Continuous j) {η₀ : P.PairForm n}
    (h : ∀ s, ∃ (O : Set (P.M × P.M)) (γ : P.PairForm n), IsOpen O ∧ (j s, j s) ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O γ ∧
      ∀ q ∈ O, q.1 ≠ q.2 → g.propagator q = η₀ q - γ q) :
    ∃ η : P.PairForm n, (∀ q : P.M × P.M, q.1 ≠ q.2 → η q = g.propagator q) ∧
      ∃ γ : P.PairForm n, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
        ∀ s, ∀ᶠ q in 𝓝 (j s, j s), η q = η₀ q - γ q := by
  classical
  choose O γ hO hs hγ he using h
  -- the smooth forms agree where two of them are given
  have hagree : ∀ s s' q, q ∈ O s → q ∈ O s' → γ s q = γ s' q := fun s s' q hq hq' =>
    FieldTheoryResults.BV.eq_of_eq_offDiagonal ((hO s).inter (hO s')) ((hγ s).mono inter_subset_left)
      ((hγ s').mono inter_subset_right) (fun z hz hne => by
        have h₁ := he s z hz.1 hne
        rw [he s' z hz.2 hne] at h₁
        exact (sub_right_injective h₁).symm) ⟨hq, hq'⟩
  set D : P.PairForm n := fun q => if h : ∃ s, q ∈ O s then γ h.choose q else 0
  have hD : ∀ s, ∀ q ∈ O s, D q = γ s q := fun s q hq => by
    have h : ∃ s, q ∈ O s := ⟨s, hq⟩
    simp only [D, dif_pos h]
    exact hagree _ _ _ h.choose_spec hq
  have hDs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (⋃ s, O s) D := fun q hq => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hq
    exact (hγ s).congr (hO s) (hD s) q hs
  have hU : IsOpen (⋃ s, O s) := isOpen_iUnion hO
  have hK : IsCompact (range fun s => (j s, j s)) := isCompact_range (hj.prodMk hj)
  obtain ⟨f, hf, hfO, hf1⟩ := FieldTheoryResults.BV.exists_cutoff hK hU (by
    rintro _ ⟨s, rfl⟩
    exact mem_iUnion.2 ⟨s, hs s⟩)
  refine ⟨fun q => if q.1 ≠ q.2 then g.propagator q else η₀ q - f q • D q, fun q hq => if_pos hq,
    fun q => f q • D q, (Manifold.IsSmoothFormOn.fun_smul (W := univ)
      (hDs.mono inter_subset_right) hf hfO).isSmoothForm, fun s => ?_⟩
  filter_upwards [hf1 _ (mem_range_self s), (hO s).mem_nhds (hs s)] with q hq hqO
  split_ifs with hne
  · rw [he s q hqO hne, hq, one_smul, hD s q hqO]
  · rfl

end StatementNotions.BVBFV

end
