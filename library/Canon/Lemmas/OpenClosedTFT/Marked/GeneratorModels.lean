/-
Representatives of the generators of the category of words.
-/
import Canon.Bordism.OpenClosed.WordGenerators
import Canon.Lemmas.OpenClosedTFT.Marked.WordTensor

/-!
# Representatives of the generators between words

Each generator between words is the class of its planar cobordism with the ends relabelled by
diffeomorphisms which carry the letters of the words to the summands in their order.

## Main results

* `OpenClosedWord.circleDiffeo`, `OpenClosedWord.intervalDiffeo`: the words of one letter.
* `OpenClosedWord.exists_intervalsDiffeo`: the word of two intervals, letter by letter.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT Manifold
open scoped ContDiff

noncomputable section

namespace OpenClosedWord

open OpenClosedBordism CompactOrientedCurve

/-- The one-manifold of the word of one circle is the circle. -/
def circleDiffeo : circle.toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ CompactOrientedCurve.circle.carrier :=
  sumEmpty CompactOrientedCurve.circle

/-- The identification of the word of one circle preserves orientation. -/
theorem preserves_circleDiffeo :
    circle.toCurve.orientation.Preserves CompactOrientedCurve.circle.orientation circleDiffeo :=
  preserves_sumEmpty CompactOrientedCurve.circle

/-- The one-manifold of the word of one interval is the interval. -/
def intervalDiffeo :
    interval.toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ CompactOrientedCurve.interval.carrier :=
  sumEmpty CompactOrientedCurve.interval

/-- The identification of the word of one interval preserves orientation. -/
theorem preserves_intervalDiffeo :
    interval.toCurve.orientation.Preserves CompactOrientedCurve.interval.orientation
      intervalDiffeo :=
  preserves_sumEmpty CompactOrientedCurve.interval

/-- The word of two intervals is the disjoint union of two intervals, letter by letter. -/
theorem exists_intervalsDiffeo :
    ∃ (φ : (interval ⊗ interval).toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯
        (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval).carrier)
      (hφ : (interval ⊗ interval).toCurve.orientation.Preserves
        (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval).orientation φ),
      (tensorIso interval interval).inv ≫ (intervalIso.hom ⊗ₘ intervalIso.hom) =
        Hom.ofDiffeo φ hφ ∧
      (∀ s, φ ((CurvePieces.ofSeq (interval ⊗ interval).seq).interval
        (Sum.inl ⟨rfl⟩) s) = Sum.inl s) ∧
      ∀ s, φ ((CurvePieces.ofSeq (interval ⊗ interval).seq).interval
        (Sum.inr (Sum.inl ⟨rfl⟩)) s) = Sum.inr s := by
  obtain ⟨ψ, hψ, he, hc⟩ := exists_tensorIso_eq interval interval
  refine ⟨ψ.symm.trans (sumCongr intervalDiffeo intervalDiffeo),
    hψ.diffeomorph_symm.diffeomorph_trans (preserves_sumCongr preserves_intervalDiffeo
      preserves_intervalDiffeo), ?_, fun s => ?_, fun s => ?_⟩
  · rw [he]
    exact (congrArg (Hom.comp (Hom.ofDiffeo ψ.symm hψ.diffeomorph_symm))
      (Hom.ofDiffeo_tensor_ofDiffeo intervalDiffeo preserves_intervalDiffeo intervalDiffeo
        preserves_intervalDiffeo)).trans (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)
  · have h := hc.interval (Sum.inl (Sum.inl ⟨rfl⟩)) s
    exact (congrArg (fun x => sumCongr _ _ (ψ.symm x)) h.symm).trans
      (congrArg (sumCongr _ _) (ψ.symm_apply_apply _))
  · have h := hc.interval (Sum.inr (Sum.inl ⟨rfl⟩)) s
    exact (congrArg (fun x => sumCongr _ _ (ψ.symm x)) h.symm).trans
      (congrArg (sumCongr _ _) (ψ.symm_apply_apply _))

end OpenClosedWord
