/-
Pairs squashed at a seam.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashMaps

/-!
# Collars and squashed pairs

The collar of a seam with its coordinates, the squashing map of pairs at a width, and widths
varying along a line.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar`: the collar with its coordinates.
* `QuantisationTheory.BVBFV.SeamRegularisation.squashPair`: the squashing map of pairs.
* `QuantisationTheory.BVBFV.SeamRegularisation.widthBetween`: the widths along a line.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

/-- The collar `B` of a seam on the open set `V`, with retraction `p`, height `t` and size `δ`. -/
structure IsSeamCollar (seam : S → M) (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ)
    (δ : ℝ) : Prop where
  pos : 0 < δ
  isOpen : IsOpen V
  range_subset : range seam ⊆ V
  isInteriorPoint : ∀ x ∈ V, (𝓡∂ (k + 1)).IsInteriorPoint x
  contMDiffOn_param : ContMDiffOn ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B (univ ×ˢ Ioo (-δ) δ)
  contMDiffOn_retraction : ContMDiffOn (𝓡∂ (k + 1)) (𝓡 k) ∞ p V
  contMDiff_height : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t
  param_mem : ∀ q ∈ (univ : Set S) ×ˢ Ioo (-δ) δ, B q ∈ V ∧ p (B q) = q.1 ∧ t (B q) = q.2
  param_inverse : ∀ x ∈ V, |t x| < δ ∧ B (p x, t x) = x
  param_zero : ∀ s, B (s, 0) = seam s

variable {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ : ℝ}

/-- The squashing map of pairs. -/
def squashPair (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (ε : ℝ) : M × M → M × M :=
  Prod.map (seamSquash V B p t ε) (seamSquash V B p t ε)

/-- The widths along a line, from `ε` at zero to `ε'` at one. -/
def widthBetween (ε ε' s : ℝ) : ℝ :=
  ε + (ε' - ε) * Real.smoothTransition s

/-- The widths along a line stay between the two. -/
theorem widthBetween_mem {a b ε ε' : ℝ} (hε : ε ∈ Ioo a b) (hε' : ε' ∈ Ioo a b) (s : ℝ) :
    widthBetween ε ε' s ∈ Ioo a b := by
  have h := convex_Ioo a b hε hε' (sub_nonneg.2 (Real.smoothTransition.le_one s))
    (Real.smoothTransition.nonneg s) (sub_add_cancel 1 _)
  simp only [smul_eq_mul] at h
  convert h using 1
  rw [widthBetween]
  ring

end QuantisationTheory.BVBFV.SeamRegularisation
