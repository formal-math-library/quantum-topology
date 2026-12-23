/-
A path between critical points of monopole Floer theory has one sign.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.OneSign
import Canon.Lemmas.FurtherTheory.MonopoleFloer.PathTerms
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap

/-!
# One sign for a path

## Main result

* `MonopoleFloer.exists_forall_isGluingSign`: a path which converges with its operators has one
  sign for all borders without unknowns that are positive on given solutions.
-/

open Set Module UniformSpace Manifold MeasureTheory
open FurtherProofs.InstantonKnot (switchTime)
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [i : MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp Y}
  {K : EReal → End ℝ (FrameFields he SpinorPair)}
  {f g : Border (ExtendedPath Y) (ExtendedPath Y)}

/-- **A path which converges with its operators has one sign** for all borders without unknowns that
are positive on given solutions. -/
theorem exists_forall_isGluingSign
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hK : K ∈ convergingTerms hT) (h : HaveOperators q γ hn 0 K)
    (hγ : IsNondegenerate he u q (γ ⊤))
    (hf : f.IsFraming (endOperator he u q (γ ⊥)) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
    (hg : g.IsFraming (endOperator he u q (γ ⊤)) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
    {k : ℕ} {v : Fin k → ExtendedPath Y} (hv : ∀ j, v j ∈ weightedPaths Y ∧
      pathOperator he u q (fun t : ℝ => γ t) (fun _ => 0) (v j) = 0) :
    ∃ ε : ℤ, ∀ {b : Border (ExtendedPath Y) (ExtendedPath Y)},
      b.IsFraming (pathOperator he u q (fun t : ℝ => γ t) fun _ => 0) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) → b.m = 0 → HasPositiveValues b v →
      ∀ σ, IsGluingSign he u q (fun t : ℝ => γ t) b f g σ ↔ σ = ε := by
  obtain rfl : i = borel Y := BorelSpace.measurable_eq
  let D : SliceDatum :=
    { Slice := Y
      frame := e
      isLocalFrameOn := he
      field := u
      contMDiff_field := hu
      field_ne_zero := hu0
      perturbation := q
      isTame := hq }
  let _ : MeasurableSpace Y := borel Y
  obtain ⟨N, hN, h1⟩ := FurtherTheory.exists_haveOperators_one hu hu0 hK h
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN isConverging_switchTime
  obtain ⟨ε, hε⟩ := SliceDatum.exists_forall_isGluingSign_iff (D := D) h h1 hB hB'
    (fun τ x y => eq_zero_of_isWeakEigenvector hu hu0 hq hγ (h ⊤) fun v w => by
      rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← hB',
        ContinuousLinearMap.adjoint_inner_right, hB.apply_coe]
      simp [switchTime]) hf hg (fun j => (hv j).1) (fun j => (hv j).2) zero_le_one 0
  refine ⟨ε, fun {b} h2 h3 h4 => ?_⟩
  have h5 := hε 0 (b := b)
  have h6 (v : ExtendedPath Y) : shift 0 v = v := funext fun t => by simp [shift]
  simp only [neg_zero, EReal.coe_zero, add_zero] at h5
  exact h5 h2 h3 (by simpa only [h6] using h4) fun j => (Fin.cast h3 j).elim0

end MonopoleFloer
