/-
First lemmas: degrees of critical points.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TermDegrees

/-!
# Degrees of critical points: first lemmas
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace MonopoleFloer Module
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)

attribute [local instance 10000] NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d)

include hd

/-- **The parity of an invertible operator** which extends an evolution operator is the sum of the
degrees of its limits. -/
theorem IsDegree.eq_of_corner_eq {b : ℝ →ᵇ D.ZeroTerm} {s t : D.InvertibleTerm}
    (h₀ : Tendsto b atBot (𝓝 s.1)) (h₁ : Tendsto b atTop (𝓝 t.1)) {p q : ℕ}
    {S : D.pairs.cylinder.jets × (Fin p → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S = D.pairs.evolution slicePairSymbol b) (i : S.IsInvertible) :
    ((p + q : ℕ) : ZMod 2) = d s + d t := by
  have h2 (x : D.pairs.cylinder.jets) : D.line b (D.pairJets.symm x) =
      D.pairLp.symm (D.pairs.evolution slicePairSymbol b x) :=
    (D.pairLp.symm_apply_eq.2 ((congrArg (D.pairs.evolution slicePairSymbol b)
      (D.pairJets.apply_symm_apply x).symm).trans (evolution_pairJets b _))).symm
  have h3 := Orientation.corner_carried_eq (a := D.pairJets.symm) (b := D.pairLp.symm)
    (D := fun _ : Unit => D.pairs.evolution slicePairSymbol b) (D' := fun _ : Unit => D.line b)
    (z := ()) (z' := ()) h2 hS
  have h4 : D.line b ∈ D.lines 1 (one_mul 1) s.1 t.1 :=
    ⟨b, h₀.congr fun t => congrArg b (one_mul t).symm,
      h₁.congr fun t => congrArg b (one_mul t).symm, rfl⟩
  exact hd.hasParity s t (mem_of_eq_of_mem h3 h4) (isInvertible_carried i)

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, D.TripleTerm)}

omit hd in
/-- The late limit at a critical point. -/
theorem sliceTerms_top_point (h : AreSwitchedTerms hT D.perturbation γ K N k B) {a : EReal}
    {c : D.Point} (hc : γ a = c.1) (δ : ℝ) :
    D.sliceTerms B δ (⊤, a) = D.pointTerm c.1 - δ • .id ℝ _ := by
  have h1 := h.isPointTerm a
  rw [hc] at h1
  exact congrArg (· - δ • .id ℝ _) (h1.eq (isPointTerm_pointTerm c))

/-- The degrees of the early limits are zero. -/
theorem IsDegree.eventually_eq_zero (h : AreSwitchedTerms hT D.perturbation γ K N k B) (a : EReal) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ s : D.InvertibleTerm, s.1 = D.sliceTerms B δ (⊥, a) ∧ d s = 0 := by
  filter_upwards [eventually_exists_complexTerm h a] with δ ⟨β, hβ⟩
  exact ⟨⟨β.1, β.2.2⟩, hβ, hd.eq_zero _ (line_comp_jetsI β.2.1)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
