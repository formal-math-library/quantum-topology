/-
The data of a family of variants.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantFamily
import Canon.Lemmas.SeibergWitten.LargeField.CoefficientBound

/-!
# The data of a family of variants

The variants of the field of a plug that depend smoothly on the points of a vector space give a
smooth family of data of monopole Floer theory.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariantFamily.exists_dataPath`
-/

open Manifold FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField.IsVariantFamily

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E μ : ℝ} {K : V → ExactField o}

theorem isFrameFamily (h : F.IsVariantFamily A E μ K) :
    LargeField.IsFrameFamily fun p => (K p).frame :=
  ⟨F.frame, F.isFrame, h.contMDiff_frame⟩

/-- The fields of a family of variants depend smoothly on the parameter and the point together. -/
theorem isSmoothFunctionFamily_field (h : F.IsVariantFamily A E μ K) :
    IsSmoothFunctionFamily fun p => (K p).field := by
  have h1 : IsSmoothFunctionFamily fun p x k => (K p).form x fun _ => (K p).frame k x := by
    refine contMDiff_pi_space.2 fun k => ?_
    refine ContMDiff.congr (f := fun p : V × M => ∑ j, frameMatrix F.isFrame (K p.1).frame p.2 k j *
      (K p.1).form p.2 fun _ => F.frame j p.2) (contMDiff_finsetSum fun j _ =>
        (h.contMDiff_frame k j).mul (h.contMDiff_form j)) fun p => ?_
    let f := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      (0 : Fin 1)).symm ((K p.1).form p.2)
    exact (congrArg f (sum_frameMatrix_smul F.isFrame (K p.1).frame k p.2).symm).trans
      ((map_sum f _ _).trans (Finset.sum_congr rfl fun j _ => map_smul f _ _))
  exact (h.isFrameFamily.frameCurl (he := fun p => (K p).isFrame) h1).congr fun p =>
    (congrFun (K p.1).exactForm_eq p.2).symm

/-- **The data of a family of variants.** -/
theorem exists_dataPath {M V : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {F : PlugField o ι a b c thin T L} {A : Set M} {K : V → ExactField o}
    (h : F.IsVariantFamily A E μ K) {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn0 : ∀ x, n x ≠ 0) (r : ℝ) : ∃ P : DataPath M V,
      (∀ p, P.frame p = fun k x => -(K p).frame k x) ∧ P.direction = n ∧
        ∀ p, P.form p = r • (K p).field :=
  ExactField.exists_dataPath h.isFrameFamily h.isSmoothFunctionFamily_field hn hn0 r

end SeibergWitten.HeegaardPlug.PlugField.IsVariantFamily
