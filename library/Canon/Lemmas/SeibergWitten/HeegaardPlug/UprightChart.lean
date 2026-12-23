/-
Coordinates near a sheet of a holomorphic disc which keep the position in the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart

/-!
# Upright coordinates near a sheet of a disc

Where a holomorphic disc in a symmetric product has one point in a coordinate disc of the surface,
this point is a function of the position in the strip.  The position and the difference from this
point are coordinates of the product of the strip and the surface.

## Main results

* `SeibergWitten.HeegaardPlug.isSheetChart_of_contMDiffAt`: holomorphic families of tuples.
* `SeibergWitten.HeegaardPlug.isSheetChart_of_onePoint`: holomorphic discs.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Manifold
open Metric Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

/-- **Upright coordinates** near a sheet of a holomorphic family of tuples: the strip, and a chart
of the surface. -/
theorem isSheetChart_of_contMDiffAt {q : ℂ → SymmetricProductSpace S g}
    (hq : ∀ ζ ∈ verticalStrip 0 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) :
    let s (ζ : ℂ) : ℂ := c + coordinate φ c r (q ζ)
    IsSheetChart q {x | x.1 ∈ verticalStrip 0 1 ∧ q x.1 ∈ onePoint φ c r g ∧ s x.1 + x.2 ∈ ball c r}
      (fun x => (x.1, φ.symm (s x.1 + x.2))) fun _ => I • .id ℝ (ℂ × ℂ) := by
  intro s
  obtain ⟨h1, h2, -⟩ := onePoint_props (d := g) hφ hc
  have hs {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) (h : q ζ ∈ onePoint φ c r g) : ContDiffAt ℂ ω s ζ :=
    contDiffAt_const.add ((h2.contMDiffAt (h1.mem_nhds h)).comp ζ (hq ζ hζ)).contDiffAt
  have hφd : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  let N := {x : ℂ × ℂ | x.1 ∈ verticalStrip 0 1 ∧ q x.1 ∈ onePoint φ c r g ∧ s x.1 + x.2 ∈ ball c r}
  let G (x : ℂ × ℂ) : ℂ × S := (x.1, φ.symm (s x.1 + x.2))
  have hN {x : ℂ × ℂ} (hx : x ∈ N) : ContDiffAt ℂ ω (fun x : ℂ × ℂ => s x.1 + x.2) x ∧
      s x.1 + x.2 ∈ φ.target :=
    ⟨(ContDiffAt.comp x (hs hx.1 hx.2.1) contDiffAt_fst).add contDiffAt_snd,
      hc (ball_subset_closedBall hx.2.2)⟩
  have hG {x : ℂ × ℂ} (hx : x ∈ N) : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω G x :=
    contDiffAt_fst.contMDiffAt.prodMk ((contMDiffAt_symm_of_mem_maximalAtlas hφ (hN hx).2).comp x
      (hN hx).1.contMDiffAt)
  have hG' {x : ℂ × ℂ} (hx : x ∈ N) :
      Function.Injective (mfderiv 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) G x) := by
    have h3 : HasFDerivAt (fun x : ℂ × ℂ => s x.1 + x.2) _ x :=
      (((hs hx.1 hx.2.1).differentiableAt (by simp)).hasFDerivAt.comp x hasFDerivAt_fst).add
        hasFDerivAt_snd
    have h4 : HasMFDerivAt 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) G x _ := hasFDerivAt_fst.hasMFDerivAt.prodMk
      ((hφd.symm.mdifferentiableAt (hN hx).2).hasMFDerivAt.comp x h3.hasMFDerivAt)
    rw [h4.mfderiv]
    intro (a : ℂ × ℂ) (b : ℂ × ℂ) hab
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 hab
    replace h5 : a.1 = b.1 := h5
    replace h6 : fderiv ℂ s x.1 a.1 + a.2 = fderiv ℂ s x.1 b.1 + b.2 :=
      hφd.symm.mfderiv_injective (hN hx).2 h6
    rw [h5] at h6
    exact Prod.ext h5 (add_left_cancel h6)
  have hG'' {x : ℂ × ℂ} (hx : x ∈ N) : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G x =
      (mfderiv 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) G x : ℂ × ℂ →L[ℂ] ℂ × ℂ).restrictScalars ℝ :=
    have h3 := ((hG hx).mdifferentiableAt (by simp)).hasMFDerivAt
    HasMFDerivAt.mfderiv ⟨h3.1, h3.2.restrictScalars ℝ⟩
  refine ⟨isOpen_iff_eventually.2 fun x hx => ?_, fun x hx => ContMDiffAt.contMDiffWithinAt
    ⟨(hG hx).1, ((hG hx).2.restrict_scalars ℝ).of_le le_top⟩, contDiffOn_const, fun x hx => ?_,
    fun x hx a => ?_, fun z _ w _ h => congrArg Prod.fst h, fun z hz => ?_⟩
  · filter_upwards [continuousAt_fst.eventually ((isOpen_Ioo.preimage continuous_re).mem_nhds hx.1),
      continuousAt_fst.eventually ((hq _ hx.1).continuousAt.preimage_mem_nhds (h1.mem_nhds hx.2.1)),
      (hN hx).1.continuousAt.eventually_mem (isOpen_ball.mem_nhds hx.2.2)]
      with y h3 h4 h5 using ⟨h3, h4, h5⟩
  · exact hG'' hx ▸ hG' hx
  · rw [hG'' hx]
    exact map_smul (mfderiv 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) G x : ℂ × ℂ →L[ℂ] ℂ × ℂ) I a
  · obtain ⟨p, t, h3, h4, h5, h6⟩ := hz.2.1
    show φ.symm (c + coordinate φ c r (q z) + 0) ∈ points (q z)
    rw [add_zero, coordinate_eq h3 h4 h5 h6, add_sub_cancel, φ.left_inv h4, h3]
    exact Multiset.mem_cons_self _ _

/-- **Upright coordinates** near a sheet of a disc: the strip, and a chart of the surface. -/
theorem isSheetChart_of_onePoint {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) :
    let q (ζ : ℂ) : SymmetricProductSpace S g := stripForm u (ζ.re, ζ.im)
    let s (ζ : ℂ) : ℂ := c + coordinate φ c r (q ζ)
    IsSheetChart q {x | x.1 ∈ verticalStrip 0 1 ∧ q x.1 ∈ onePoint φ c r g ∧ s x.1 + x.2 ∈ ball c r}
      (fun x => (x.1, φ.symm (s x.1 + x.2))) fun _ => I • .id ℝ (ℂ × ℂ) :=
  isSheetChart_of_contMDiffAt (fun _ => contMDiffAt_stripForm hhol) hφ hc

end SeibergWitten.HeegaardPlug
