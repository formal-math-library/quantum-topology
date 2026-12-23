/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.BoxChart
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.Skein.CompressInterval

/-!
# A chart of a slab of the thickened strip

The thickened strip `([0, 1] × ℝ) × ℝ` of the bigon has the three coordinates
`Skein.Bigon.thickCoord`.  Over a slab `a ≤ x ≤ b` inside the strip they are inverted by an
injective oriented coordinate ball which is defined on the whole of `ℝ³`: outside the slab the
first coordinate is compressed into the open interval `(0, 1)`.  Compactly supported isotopies of
`ℝ³` are implanted in the thickened strip through such a chart.

## Main results

* `Skein.Bigon.exists_slabChart`: the chart of the slab.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Bigon

open BallStandard GaussLinking

/-- **A chart of a slab of the thickened strip.**  Over a slab `a ≤ x ≤ b` inside the strip the
three coordinates of the thickened strip are inverted by an injective oriented coordinate ball
defined on the whole of `ℝ³`. -/
theorem exists_slabChart {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ χ : E3 → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsOrientedBall (thickenedOrientation orientation) χ ∧ Function.Injective χ ∧
      ∀ z : E3, z 0 ∈ Icc a b → ofCoords3 (thickCoord (χ z)) = z := by
  obtain ⟨g, hg, hgd, hg01, hgid⟩ := exists_compressIcc ha hab hb
  have hgmono : StrictMono g := strictMono_of_deriv_pos hgd
  have hval : ∀ t, ((projIcc (0 : ℝ) 1 zero_le_one (g t) : Icc (0 : ℝ) 1) : ℝ) = g t := fun t =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hg01 t)))
  -- the first coordinate, as a map of the line to the segment
  have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (g t) :=
    (contMDiffOn_projIcc (x := 0) (y := 1)).comp_contMDiff hg.contMDiff
      fun t => Ioo_subset_Icc_self (hg01 t)
  have hpo : Manifold3.realLine.Preserves (Manifold.Orientation.icc 0 1)
      (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (g t)) := preserves_projIcc_comp hg hg01 hgd
  have hpd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 1) fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (g t) :=
    hp.mdifferentiable (by simp)
  -- the map of the plane to the strip
  have h1 : (Manifold3.realLine.prod Manifold3.realLine).Preserves orientation
      (Prod.map (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (g t)) (id : ℝ → ℝ)) :=
    preserves_prodMap_realLine hpo hpd
  have h1d : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (Prod.map (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (g t)) (id : ℝ → ℝ)) := fun z =>
    (hpd _).prodMap' mdifferentiableAt_id
  have h2 := preserves_prodMap_realLine h1 h1d
  have h2d : MDifferentiable ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Prod.map (Prod.map (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (g t)) (id : ℝ → ℝ))
        (id : ℝ → ℝ)) := fun z => (h1d _).prodMap' mdifferentiableAt_id
  have hcoord : ∀ i : Fin 3, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ fun z : E3 => z i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contMDiff
  have hinj : Function.Injective fun z : E3 =>
      (((projIcc (0 : ℝ) 1 zero_le_one (g (z 0)), z 1), z 2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
    intro z z' hzz
    simp only [Prod.mk.injEq] at hzz
    have h0 : g (z 0) = g (z' 0) := by
      have h3 := congrArg (fun p : Icc (0 : ℝ) 1 => (p : ℝ)) hzz.1.1
      simpa only [hval] using h3
    ext k
    fin_cases k
    · exact hgmono.injective h0
    · exact hzz.1.2
    · exact hzz.2
  refine ⟨fun z => ((projIcc (0 : ℝ) 1 zero_le_one (g (z 0)), z 1), z 2),
    ⟨((hp.comp (hcoord 0)).prodMk (hcoord 1)).prodMk (hcoord 2), fun z => ?_, hinj.injOn⟩,
    hinj, fun z hz => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp
      (f := fun p : E3 => ((p 0, p 1), p 2)) (h2 _) (preserves_splitPlane z) (h2d _)
      (hasMFDerivAt_splitPlane z).mdifferentiableAt
  · rw [ofCoords3_apply]
    simp only [thickCoord]
    rw [hval, hgid _ hz]
    ext k
    fin_cases k <;> rfl
