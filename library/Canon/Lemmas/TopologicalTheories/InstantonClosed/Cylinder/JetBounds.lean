/-
The jet norms bound the derivatives along the frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameJet

/-!
# Bounds of derivatives by jet norms

The derivatives of a function along a word in the frame are bounded in every jet norm by the jet
norm raised by the length of the word, and in the supremum by two orders more.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_norm_foldr_le_jetNorm`: the supremum.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (he : IsLocalFrameOn I E ∞ e univ)

include he

omit [BoundarylessManifold I M] [CompactSpace M] he in
/-- The derivative along a word costs its length. -/
theorem jetNorm_foldr_le (m : ℕ) (w : List ι) (f : M → V) :
    jetNorm e m (w.foldr (frameDeriv e) f) ≤ jetNorm e (w.length + m) f := by
  induction w generalizing m with
  | nil => simp
  | cons a v ih =>
    refine (jetNorm_frameDeriv_le m _ a).trans ((ih (m + 1)).trans (le_of_eq ?_))
    rw [List.length_cons]
    congr 1
    omega

/-- **The supremum of a derivative is bounded by two more orders.** -/
theorem exists_norm_foldr_le_jetNorm [FiniteDimensional ℝ V] [T2Space M] [ConnectedSpace M]
    (hE : finrank ℝ E = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : List ι) (f : M → V), ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ x,
      ‖w.foldr (frameDeriv e) f x‖ ≤ C * jetNorm e (w.length + 2) f := by
  obtain ⟨C, hC, hle⟩ := exists_norm_le_jetNorm (V := V) he hE
  refine ⟨C, hC, fun w f hf x => ?_⟩
  have hw : ContMDiff I 𝓘(ℝ, V) ∞ (w.foldr (frameDeriv e) f) := by
    induction w with
    | nil => exact hf
    | cons a v ih => exact contMDiff_frameDeriv' he a ih
  exact (hle _ hw x).trans (mul_le_mul_of_nonneg_left (jetNorm_foldr_le 2 w f) hC)

end FarTopology.InstantonClosed.Cylinder
