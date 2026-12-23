/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tangent vectors that are carried by differentials

Some tangent vectors are given at every point of a manifold, as the directions of the framing along
a curve.  A map carries them if its differentials do.

## Main definitions

* `Supplements.GraphHQFT.CarriesAt`: the vectors at a point are carried onto those at its image.

## Main results

* `Supplements.GraphHQFT.CarriesAt.comp`, `of_comp_left`, `of_comp_right`: composite maps.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {E E' E'' H H' H'' M M' M'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace M''] [ChartedSpace H'' M'']
  {F : M → Set E} {F' : M' → Set E'} {F'' : M'' → Set E''}
  {f g : M → M'} {h : M' → M''} {p : M}

/-- The differential of `f` at `p` carries the vectors in `F p` onto those in `F' (f p)`. -/
def CarriesAt (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (F : M → Set E)
    (F' : M' → Set E') (f : M → M') (p : M) : Prop :=
  (mfderiv I I' f p : E →L[ℝ] E') '' F p = F' (f p)

theorem CarriesAt.congr (hf : CarriesAt I I' F F' f p) (h : g =ᶠ[𝓝 p] f) :
    CarriesAt I I' F F' g p := by
  unfold CarriesAt at *
  rw [h.mfderiv_eq, h.eq_of_nhds]
  exact hf

theorem carriesAt_id : CarriesAt I I F F id p := by
  unfold CarriesAt
  rw [mfderiv_id]
  exact image_id _

theorem CarriesAt.nonempty_iff (hf : CarriesAt I I' F F' f p) :
    (F' (f p)).Nonempty ↔ (F p).Nonempty :=
  (iff_of_eq (congrArg Set.Nonempty (Eq.symm hf))).trans image_nonempty

theorem mfderiv_comp_image (hf : MDifferentiableAt I I' f p) (hh : MDifferentiableAt I' I'' h (f p))
    (S : Set E) : (mfderiv I I'' (h ∘ f) p : E →L[ℝ] E'') '' S =
      (mfderiv I' I'' h (f p) : E' →L[ℝ] E'') '' ((mfderiv I I' f p : E →L[ℝ] E') '' S) :=
  (congrArg (fun L : E →L[ℝ] E'' => L '' S) (mfderiv_comp p hh hf)).trans
    (image_comp (mfderiv I' I'' h (f p) : E' →L[ℝ] E'') (mfderiv I I' f p : E →L[ℝ] E') S)

theorem CarriesAt.comp (hh : CarriesAt I' I'' F' F'' h (f p)) (hf : CarriesAt I I' F F' f p)
    (hfd : MDifferentiableAt I I' f p) (hhd : MDifferentiableAt I' I'' h (f p)) :
    CarriesAt I I'' F F'' (h ∘ f) p := by
  unfold CarriesAt at *
  rw [mfderiv_comp_image hfd hhd, hf, hh]
  rfl

theorem CarriesAt.of_comp_left (hhf : CarriesAt I I'' F F'' (h ∘ f) p)
    (hf : CarriesAt I I' F F' f p) (hfd : MDifferentiableAt I I' f p)
    (hhd : MDifferentiableAt I' I'' h (f p)) : CarriesAt I' I'' F' F'' h (f p) := by
  unfold CarriesAt at *
  rw [mfderiv_comp_image hfd hhd, hf] at hhf
  exact hhf

theorem CarriesAt.of_comp_right (hhf : CarriesAt I I'' F F'' (h ∘ f) p)
    (hh : CarriesAt I' I'' F' F'' h (f p)) (hfd : MDifferentiableAt I I' f p)
    (hhd : MDifferentiableAt I' I'' h (f p))
    (hi : Injective (mfderiv I' I'' h (f p) : E' →L[ℝ] E'')) : CarriesAt I I' F F' f p := by
  unfold CarriesAt at *
  rw [mfderiv_comp_image hfd hhd] at hhf
  exact hi.image_injective (hhf.trans hh.symm)

/-- The inverse of a diffeomorphism carries the vectors back. -/
theorem CarriesAt.symm {n : WithTop ℕ∞} (hn : n ≠ 0) {Φ : M ≃ₘ^n⟮I, I'⟯ M'}
    (h : CarriesAt I I' F F' Φ p) : CarriesAt I' I F' F Φ.symm (Φ p) := by
  refine CarriesAt.of_comp_left (f := Φ) (h := Φ.symm) (F := F) (carriesAt_id.congr ?_) h
    (Φ.mdifferentiable hn p) (Φ.symm.mdifferentiable hn _)
  exact Eventually.of_forall Φ.symm_apply_apply

end Supplements.GraphHQFT
