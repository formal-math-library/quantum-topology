/-
Covers of a manifold by small cells.
-/
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction

/-!
# Covers by small cells

Eigenfunctions of a large operator are nearly constant on small cells.  So the small eigenvalues of
an operator which has a gap off some of the cells are as many as these cells.

## Main definitions

* `SeibergWitten.FlowAsymptotics.IsComparable`: frames with common bounds.
* `SeibergWitten.FlowAsymptotics.IsCellCover`: covers by cells of size `1 / n`.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set MeasureTheory Module Manifold

namespace SeibergWitten.FlowAsymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {e e' : ι → (x : M) → TangentSpace I x}

/-- The frames `e` and `e'` are bounded in terms of each other, and so are the structure functions
of `e'`. -/
structure IsComparable (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (K : ℝ) : Prop where
  matrix_le (x : M) (i j : ι) : |frameMatrix he e' x i j| ≤ K
  matrix_symm_le (x : M) (i j : ι) : |frameMatrix he' e x i j| ≤ K
  structureFunction_le (x : M) (i j k : ι) : |structureFunction he' i j k x| ≤ K

omit [FiniteDimensional ℝ E] in
/-- The bounds may be enlarged. -/
theorem IsComparable.mono {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
    {K L : ℝ} (h : IsComparable he he' K) (hKL : K ≤ L) : IsComparable he he' L :=
  ⟨fun x i j => (h.matrix_le x i j).trans hKL, fun x i j => (h.matrix_symm_le x i j).trans hKL,
    fun x i j k => (h.structureFunction_le x i j k).trans hKL⟩

variable [Fintype ι] [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

/-- Cells of size `1 / n` which cover a manifold, up to the constant `C`: their volumes are of order
`n⁻ᵈ` in dimension `d`, their overlaps are bounded, functions have small oscillations on them and
satisfy the inequality of Poincaré. -/
structure IsCellCover (he : IsLocalFrameOn I E ∞ e univ) (C : ℝ≥0) (n : ℕ) (s : Finset (Set M)) :
    Prop where
  measurableSet {A} (hA : A ∈ s) : MeasurableSet A
  exists_mem (x : M) : ∃ A ∈ s, x ∈ A
  one_le {A} (hA : A ∈ s) : 1 ≤ C * n ^ finrank ℝ E * frameVolume e A
  sum_lintegral_le (g : M → ℝ≥0∞) :
    ∑ A ∈ s, ∫⁻ x in A, g x ∂frameVolume e ≤ C * ∫⁻ x, g x ∂frameVolume e
  abs_sub_le {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i x, |frameDeriv e i f x| ≤ L) {A} (hA : A ∈ s) {x y} (hx : x ∈ A) (hy : y ∈ A) :
    |f x - f y| ≤ C * L / n
  eLpNorm_le {v : M → ℝ} {g : ι → M → ℝ} (hv : MemLp v 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (h : ∀ i, IsWeakFrameDeriv he i v (g i)) {A}
    (hA : A ∈ s) (h0 : ∫ x in A, v x ∂frameVolume e = 0) :
    eLpNorm v 2 ((frameVolume e).restrict A) ≤
      (C / n : ℝ≥0) * eLpNorm (fun x i => g i x) 2 ((frameVolume e).restrict A)

end SeibergWitten.FlowAsymptotics
