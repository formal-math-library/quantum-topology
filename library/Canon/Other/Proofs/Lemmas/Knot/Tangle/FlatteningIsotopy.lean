import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationFlattening
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Flattening is an isotopy

The affine map into the cube of drawings keeps the orientation of space: it is the end of a family
of affine isomorphisms that starts with the identity, so a closed graph is isotopic to its image.

## Main results

* `Canon.SlicedTangle.exists_isIsotopic_flatPicture`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.SlicedTangle

open Skein Skein.RibbonExamples RibbonGraphExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The linear part at the time `s` of the motion: a turn about the first axis followed by a
scaling of the axes. -/
private def motionLinear (W N s : ℝ) : Space →L[ℝ] Space :=
  let x : Fin 3 → Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  (exp (s * log (2 / W)) • x 0).smulRight (EuclideanSpace.single 0 1) +
    (exp (s * log (2 / N)) • (cos (s * (π / 2)) • x 1 + sin (s * (π / 2)) • x 2)).smulRight
      (EuclideanSpace.single 1 1) +
      (exp (s * log (1 / 2)) • (cos (s * (π / 2)) • x 2 - sin (s * (π / 2)) • x 1)).smulRight
        (EuclideanSpace.single 2 1)

private lemma motionLinear_apply (W N s : ℝ) (v : Space) :
    motionLinear W N s v = !₂[exp (s * log (2 / W)) * v 0,
      exp (s * log (2 / N)) * (cos (s * (π / 2)) * v 1 + sin (s * (π / 2)) * v 2),
      exp (s * log (1 / 2)) * (cos (s * (π / 2)) * v 2 - sin (s * (π / 2)) * v 1)] := by
  ext i
  fin_cases i <;> simp [motionLinear, mul_add, mul_sub]

private lemma injective_motionLinear (W N s : ℝ) : Function.Injective (motionLinear W N s) := by
  intro v w h
  have hc := sin_sq_add_cos_sq (s * (π / 2))
  have h0 := congrArg (fun z : Space => z 0) h
  have h1 := congrArg (fun z : Space => z 1) h
  have h2 := congrArg (fun z : Space => z 2) h
  simp [motionLinear_apply] at h0 h1 h2
  ext i
  fin_cases i <;> simp
  · exact h0
  · linear_combination cos (s * (π / 2)) * h1 - sin (s * (π / 2)) * h2 + (w 1 - v 1) * hc
  · linear_combination sin (s * (π / 2)) * h1 + cos (s * (π / 2)) * h2 + (w 2 - v 2) * hc

/-- A closed graph is isotopic to one whose picture is its flattened picture. -/
theorem exists_isIsotopic_flatPicture (G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    {W N : ℝ} (hW : 0 < W) (hN : 0 < N) :
    ∃ G' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      G.IsIsotopic G' ∧ RibbonPicture.ofGraph G'.1 = flatPicture G.1 W N := by
  let g : ℝ → Space → Space := fun s p => motionLinear W N s p + s • !₂[-1, -1, 0]
  have hsm : ContDiff ℝ ∞ fun q : ℝ × Space => g q.1 q.2 := by
    have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have he : ∀ a : ℝ, ContDiff ℝ ∞ fun q : ℝ × Space => exp (q.1 * a) := fun a =>
      contDiff_exp.comp (contDiff_fst.mul contDiff_const)
    have hc : ContDiff ℝ ∞ fun q : ℝ × Space => cos (q.1 * (π / 2)) :=
      contDiff_cos.comp (contDiff_fst.mul contDiff_const)
    have hs : ContDiff ℝ ∞ fun q : ℝ × Space => sin (q.1 * (π / 2)) :=
      contDiff_sin.comp (contDiff_fst.mul contDiff_const)
    have hb : ContDiff ℝ ∞ fun q : ℝ × Space => q.1 • (!₂[-1, -1, 0] : Space) :=
      contDiff_fst.smul contDiff_const
    simp only [g, motionLinear_apply]
    refine ContDiff.add ?_ hb
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(he _).mul (hi 0), (he _).mul ((hc.mul (hi 1)).add (hs.mul (hi 2))),
      (he _).mul ((hc.mul (hi 2)).sub (hs.mul (hi 1)))]
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × Space => g q.1 q.2 := by
    have h := hsm.contMDiff
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at *
  have himm : ∀ s x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (g s) x) := fun s x => by
    have h : HasFDerivAt (g s) (motionLinear W N s) x :=
      (motionLinear W N s).hasFDerivAt.add_const _
    rw [mfderiv_eq_fderiv, h.fderiv]
    exact injective_motionLinear W N s
  have h1 : g 1 = flatten W N := by
    funext p
    ext i
    fin_cases i <;>
      simp [g, motionLinear_apply, flatten, flattenLinear_apply, exp_log, exp_neg, hW, hN]
    ring
  refine ⟨_, ClosedEmbeddedRibbonGraph.isIsotopic_map (g := g) G hg
    (fun s p q h => injective_motionLinear W N s (add_right_cancel h)) himm
    fun p => by ext i; fin_cases i <;> simp [g, motionLinear_apply], ?_⟩
  rw [flatPicture, ← h1]
  exact EmbeddedRibbonGraph.ofGraph_map G.1
    (hg.comp (contMDiff_const.prodMk contMDiff_id)) (fun p q h => injective_motionLinear W N 1
      (add_right_cancel h)) (himm 1)

end Canon.SlicedTangle

end
