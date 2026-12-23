/-
The structure functions of a smooth frame.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.SeibergWitten.Monopole

/-!
# The structure functions of a smooth frame

* `Manifold.contMDiff_structureFunction`: the structure functions of a smooth frame are smooth.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace Manifold

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The structure functions of a smooth frame are smooth functions. -/
theorem contMDiff_structureFunction (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) :
    ContMDiff I 𝓘(ℝ) ∞ (structureFunction he i j k) := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have h3 : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ∞ := rfl
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
    rw [h3]
    infer_instance
  have hb : ContMDiff I I.tangent ∞
      (fun x => (⟨x, VectorField.mlieBracket I (e i) (e j) x⟩ : TangentBundle I M)) :=
    ContDiff.mlieBracket_vectorField (I := I) (m := ⊤) (n := ⊤)
      (U := e i) (V := e j) (contMDiffOn_univ.1 (he.contMDiffOn i))
      (contMDiffOn_univ.1 (he.contMDiffOn j)) (by simp)
  exact contMDiff_frame_coeff_apply he hb k

end Structure

end Manifold
