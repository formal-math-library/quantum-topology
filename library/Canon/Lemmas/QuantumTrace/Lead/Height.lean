/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Changing the heights of the vertical band over a system of simple closed curves

Let `γ i` be pairwise disjoint smooth simple closed curves of a surface without boundary, and
let the bands of a stated tangle `K` be the product of the curves with the interval `[-1, 1]` of
heights.  For every smooth function `g` on the surface the vertical bands of half-width `1` over
the same curves, with the heights `g ∘ γ i`, form a stated tangle, and `K` is isotopic to it: the
heights `u • g ∘ γ i`, `0 ≤ u ≤ 1`, give a band family at every time, since the curves are simple
and pairwise disjoint.

## Main statements

* `Skein.isBandFamily_verticalBand_comp`: the band family of the heights `u • g ∘ γ i`.
* `Skein.exists_isotopicB_verticalBand_height`: the isotopy.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {γ : Fin n → ℝ → S}

omit [IsManifold I ∞ S] in
/-- The vertical bands of half-width `1` over pairwise disjoint smooth simple closed curves of a
surface without boundary, with the heights `u • g ∘ γ i` for a smooth function `g` on the
surface, form a band family. -/
theorem isBandFamily_verticalBand_comp [BoundarylessManifold I S]
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hper : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i i' t t', γ i t = γ i' t' → i = i' ∧ ∃ z : ℤ, t' = t + z)
    {g : S → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (u : ℝ) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (fun t => u * g (γ i t)) 1 :=
  isBandFamily_verticalBand (r := fun _ => 1) (fun _ => one_pos) hγ
    (fun i => contDiff_const.mul (contMDiff_iff_contDiff.1 (hg.comp (hγ i)))) hper
    (fun i t => by show u * g (γ i (t + 1)) = u * g (γ i t); rw [hper i t]) himm
    (fun i j t t' e => Or.inl (hinj i j t t' e))
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

/-- **The heights of a system of simple closed curves can be changed.**  Let `γ i` be pairwise
disjoint smooth simple closed curves of a surface without boundary and `K` a stated tangle whose
bands are the product of the curves with `[-1, 1]`.  For every smooth function `g` on the
surface, the vertical bands of half-width `1` over the curves with the heights `g ∘ γ i`
parametrise a stated tangle, and `K` is isotopic to it. -/
theorem exists_isotopicB_verticalBand_height [BoundarylessManifold I S]
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hper : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i i' t t', γ i t = γ i' t' → i = i' ∧ ∃ z : ℤ, t' = t + z)
    {K : StatedSurfaceTangle I S} (hK : K.1.1 = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1)
    {g : S → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ∃ h : IsTangleParam I (I.boundary S)
        (fun i => verticalBand (γ i) (g ∘ γ i) 1) (fun j : Fin 0 => j.elim0),
      K.IsotopicB (StatedTangle.ofParam h fun j _ => j.elim0) := by
  have hband := isBandFamily_verticalBand_comp hγ hper himm hinj hg
  have h1 : (fun i => verticalBand (γ i) (fun t => 1 * g (γ i t)) 1) =
      fun i => verticalBand (γ i) (g ∘ γ i) 1 := by
    funext i
    congr 1
    funext t
    exact one_mul _
  have h0 : (fun i => verticalBand (γ i) (fun t => 0 * g (γ i t)) 1) =
      fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1 := by
    funext i
    congr 1
    funext t
    exact zero_mul _
  have hpar : IsTangleParam I (I.boundary S)
      (fun i => verticalBand (γ i) (g ∘ γ i) 1) (fun j : Fin 0 => j.elim0) := by
    rw [← h1]
    exact isTangleParam_of_isBandFamily (hband 1) _
  refine ⟨hpar, n, 0, fun u i => verticalBand (γ i) (fun t => u * g (γ i t)) 1,
    fun _ j => j.elim0, fun j _ => j.elim0, ⟨fun i => ?_, fun j => j.elim0⟩,
    fun u _ => isTangleParam_of_isBandFamily (hband u) _, ?_, ?_⟩
  · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ i q.2)
      ((hγ i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) (h := fun q : ℝ × ℝ => q.1 * g (γ i q.2))
      (contDiff_fst.mul ((contMDiff_iff_contDiff.1 (hg.comp (hγ i))).comp contDiff_snd))
      (r := fun _ => 1) contDiff_const
  · refine Prod.ext ?_ (funext fun l => ?_)
    · show K.1.1 = bandSystemSet (fun i => verticalBand (γ i) (fun t => 0 * g (γ i t)) 1) _
      rw [bandSystemSet_fin_zero_right, h0, bandSet_verticalBand_const_const γ 0 one_pos, hK]
      norm_num
    · show K.1.2 l = bandEnds (fun j : Fin 0 => j.elim0) (fun j _ => j.elim0) l
      rw [bandEnds_fin_zero]
      exact K.ends_eq_empty_of_isInteriorPoint
        (fun p _ => isInteriorPoint_prod_real_iff.2 BoundarylessManifold.isInteriorPoint) l
  · rw [StatedTangle.ofParam_val]
    show _ = (bandSystemSet (fun i => verticalBand (γ i) (fun t => 1 * g (γ i t)) 1) _, _)
    rw [h1]

end Skein
