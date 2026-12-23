/-
Paths and segments of exact fields with mild zeros.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily

/-!
# Paths of exact fields

An exact field is given by its frame and its one-form. We look at smooth paths of such fields, with
zeros that are mild in the same way for all of them. On a segment all fields have one frame, and
their one-forms lie on a segment.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsMildPath`: these paths of fields.
* `SeibergWitten.HeegaardPlug.IsMildSegment`: these segments.
-/

open Manifold MeasureTheory Set
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The frames, the one-forms and the components of the exact fields `G s` depend smoothly on `s`.
For `s` between zero and one their zeros are mild, with the same constants. -/
structure IsMildPath (G : ℝ → ExactField o) : Prop where
  isFrameFamily : IsFrameFamily fun s => (G s).frame
  isSmoothFunctionFamily_form :
    IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => (G s).frame k x
  isSmoothFunctionFamily_field : IsSmoothFunctionFamily fun s => (G s).field
  hasMildZeros (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (G s).HasMildZeros
  exists_volume_le :
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    ∃ C p : ℝ, 2 < p ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0,
      (frameVolume (G s).frame).real {x | √((G s).field x ⬝ᵥ (G s).field x) ≤ ε} ≤ C * ε ^ p
  exists_energy : ∃ K k : ℝ, 0 < k ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ f : M → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
      let l (v : Fin 3 → ℝ) : ℝ := (G s).form x (fun _ => (G s).vector v x) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ((G s).vector v x))
      |l v| ≤ K ∧ k * √((G s).field x ⬝ᵥ (G s).field x) - ε ≤ l ((G s).field x)

/-- The exact fields `G s` have the same frame, and their one-forms are those between the ones of
`G 0` and `G 1`. For `s` between zero and one their zeros are mild, with the same constants. -/
structure IsMildSegment (G : ℝ → ExactField o) : Prop extends IsMildPath G where
  frame_eq (s : ℝ) : (G s).frame = (G 0).frame
  form_eq (s : ℝ) (x : M) : (G s).form x = (1 - s) • (G 0).form x + s • (G 1).form x

namespace ExactField

variable {G : ℝ → ExactField o} (hframe : ∀ s, (G s).frame = (G 0).frame)
  (hform : ∀ s x, (G s).form x = (1 - s) • (G 0).form x + s • (G 1).form x)

include hframe hform

/-- The fields of a segment lie on a segment. -/
theorem field_eq_of_segment (s : ℝ) (x : M) :
    (G s).field x = (1 - s) • (G 0).field x + s • (G 1).field x := by
  have h1 : Manifold.extDeriv (𝓡 3) (G s).form x = (1 - s) • Manifold.extDeriv (𝓡 3) (G 0).form x +
      s • Manifold.extDeriv (𝓡 3) (G 1).form x := by
    rw [show (G s).form = (1 - s) • (G 0).form + s • (G 1).form from funext (hform s),
      extDeriv_add (IsSmoothForm.const_smul (G 0).isSmoothForm _)
        (IsSmoothForm.const_smul (G 1).isSmoothForm _),
      Manifold.extDeriv_smul, Manifold.extDeriv_smul]
    rfl
  funext k
  rw [(G s).field_apply, h1, hframe, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    (G 0).field_apply, (G 1).field_apply, hframe 1]
  rfl

/-- The fields of a segment are a smooth family. -/
theorem isSmoothFunctionFamily_field_of_segment :
    IsSmoothFunctionFamily fun s => (G s).field := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) := contMDiff_fst
  exact (((contMDiff_const.sub h1).smul ((G 0).contMDiff.comp contMDiff_snd)).add
    (h1.smul ((G 1).contMDiff.comp contMDiff_snd))).congr fun p =>
      field_eq_of_segment hframe hform p.1 p.2

/-- The one-forms of a segment are a smooth family. -/
theorem isSmoothFunctionFamily_form_of_segment :
    IsSmoothFunctionFamily fun s y k => (G s).form y fun _ => (G s).frame k y := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) := contMDiff_fst
  refine ((((contMDiff_const (c := (1 : ℝ))).sub h1).smul
    ((G 0).contMDiff_form.comp contMDiff_snd)).add
      (h1.smul ((G 1).contMDiff_form.comp contMDiff_snd))).congr fun p => funext fun k => ?_
  change (G p.1).form p.2 (fun _ => (G p.1).frame k p.2) =
    (1 - p.1) * (G 0).form p.2 (fun _ => (G 0).frame k p.2) +
      p.1 * (G 1).form p.2 fun _ => (G 1).frame k p.2
  rw [hform, hframe p.1, hframe 1]
  rfl

end ExactField

end SeibergWitten.HeegaardPlug
