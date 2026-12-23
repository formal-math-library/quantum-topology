/-
Smooth curves in open sets: one after the other, and there and back along another.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# Smooth curves in an open set

Two points of a connected open set of a manifold are the ends of a smooth curve in it.  Two smooth
curves are run one after the other, or the first there and the second back, with pauses at the
ends, so that the new curves are smooth.

## Main definitions

* `WebFoams.concat`: the first curve and then the second.
* `WebFoams.thereAndBack`: the closed curve along the first and back along the second.

## Main results

* `WebFoams.exists_curve`: curves between the points of a connected open set.
* `WebFoams.contMDiff_concat`, `WebFoams.contMDiff_thereAndBack`: smoothness.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Real

noncomputable section

namespace WebFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {O : Set M}

/-- Two points of a connected open set are the ends of a smooth curve in it. -/
theorem exists_curve [IsManifold I ∞ M] (hO : IsOpen O) (hconn : IsConnected O) {x y : M}
    (hx : x ∈ O) (hy : y ∈ O) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c ∧ (∀ t, c t ∈ O) ∧ c 0 = x ∧ c 1 = y := by
  have : LocallyPathConnectedSpace H := by
    have := I.convex_range.locallyPathConnectedSpace
    exact I.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H M
  have := isPathConnected_iff_pathConnectedSpace.1 (hO.isConnected_iff_isPathConnected.1 hconn)
  let U : TopologicalSpace.Opens M := ⟨O, hO⟩
  obtain ⟨f, -, hf, ⟨ε, hε, h0, h1⟩, -⟩ := Manifold.exists_contMDiff_path_homotopic (I := I)
    (PathConnectedSpace.somePath (⟨x, hx⟩ : U) ⟨y, hy⟩)
  exact ⟨fun t => f t, contMDiff_subtype_val.comp hf, fun t => (f t).2,
    congrArg Subtype.val (h0 0 hε.le), congrArg Subtype.val (h1 1 (by linarith))⟩

/-- The curve along `c` for the times from `0` to `1 / 2` and along `e` for those up to `1`. -/
def concat (c e : ℝ → M) (t : ℝ) : M :=
  if t ≤ 1 / 2 then c (smoothTransition (3 * t)) else e (smoothTransition (3 * t - 2))

/-- The closed curve along `c` for the times from `0` to `π` and back along `e` for those up to
`2 π`. -/
def thereAndBack (c e : ℝ → M) (t : ℝ) : M :=
  if 0 ≤ sin t then c (smoothTransition (1 / 2 - cos t)) else e (smoothTransition (1 / 2 - cos t))

variable {c e : ℝ → M}

omit [TopologicalSpace M] in
theorem concat_mem (hc : ∀ t, c t ∈ O) (he : ∀ t, e t ∈ O) (t : ℝ) : concat c e t ∈ O := by
  unfold concat
  split_ifs
  exacts [hc _, he _]

omit [TopologicalSpace M] in
theorem thereAndBack_mem (hc : ∀ t, c t ∈ O) (he : ∀ t, e t ∈ O) (t : ℝ) :
    thereAndBack c e t ∈ O := by
  unfold thereAndBack
  split_ifs
  exacts [hc _, he _]

omit [TopologicalSpace M] in
theorem concat_of_le {t : ℝ} (ht : t ≤ 1 / 2) : concat c e t = c (smoothTransition (3 * t)) :=
  if_pos ht

omit [TopologicalSpace M] in
theorem concat_of_ge (h : c 1 = e 0) {t : ℝ} (ht : 1 / 2 ≤ t) :
    concat c e t = e (smoothTransition (3 * t - 2)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [concat_of_le le_rfl, smoothTransition.one_of_one_le (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num), h]
  · exact if_neg ht.not_ge

omit [TopologicalSpace M] in
theorem periodic_thereAndBack : Function.Periodic (thereAndBack c e) (2 * π) := fun t => by
  simp [thereAndBack]

omit [TopologicalSpace M] in
theorem thereAndBack_of_le {t : ℝ} (ht : t ∈ Icc 0 π) :
    thereAndBack c e t = c (smoothTransition (1 / 2 - cos t)) :=
  if_pos (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

omit [TopologicalSpace M] in
theorem thereAndBack_of_ge (h : c 0 = e 0) (h' : c 1 = e 1) {t : ℝ} (ht : t ∈ Icc π (2 * π)) :
    thereAndBack c e t = e (smoothTransition (1 / 2 - cos t)) := by
  by_cases hs : 0 ≤ sin t
  · have hs' : sin t = 0 := le_antisymm (by
      rw [← sub_add_cancel t π, sin_add_pi]
      exact neg_nonpos.2 (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])))
      hs
    rw [thereAndBack, if_pos hs]
    rcases sin_eq_zero_iff_cos_eq.1 hs' with hc | hc
    · rw [hc, smoothTransition.zero_of_nonpos (by norm_num), h]
    · rw [hc, smoothTransition.one_of_one_le (by norm_num), h']
  · exact if_neg hs

/-- The first curve and then the second is a smooth curve. -/
theorem contMDiff_concat (hc : ContMDiff 𝓘(ℝ) I ∞ c) (he : ContMDiff 𝓘(ℝ) I ∞ e) (h : c 1 = e 0) :
    ContMDiff 𝓘(ℝ) I ∞ (concat c e) := by
  have hs (a : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => smoothTransition (3 * t - a) :=
    (smoothTransition.contDiff.comp (by fun_prop)).contMDiff
  intro t
  rcases lt_or_ge t (1 / 2) with ht | ht
  · refine ((hc.comp (by simpa using hs 0)) t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with r hr using concat_of_le (le_of_lt hr)
  · refine ((he.comp (hs 2)) t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (1 / 3 : ℝ) < t by linarith)] with r hr
    rw [mem_Ioi] at hr
    rcases le_total r (1 / 2) with h' | h'
    · rw [concat_of_le h', smoothTransition.one_of_one_le (by linarith), h, Function.comp_apply,
        smoothTransition.zero_of_nonpos (by linarith)]
    · exact concat_of_ge h h'

/-- The closed curve along the first curve and back along the second is smooth. -/
theorem contMDiff_thereAndBack (hc : ContMDiff 𝓘(ℝ) I ∞ c) (he : ContMDiff 𝓘(ℝ) I ∞ e)
    (h : c 0 = e 0) (h' : c 1 = e 1) : ContMDiff 𝓘(ℝ) I ∞ (thereAndBack c e) := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => smoothTransition (1 / 2 - cos t) :=
    (smoothTransition.contDiff.comp (by fun_prop)).contMDiff
  intro t
  rcases lt_trichotomy (sin t) 0 with ht | ht | ht
  · refine ((he.comp hs) t).congr_of_eventuallyEq ?_
    filter_upwards [continuous_sin.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with r hr
    exact if_neg (not_le.2 hr)
  · refine (contMDiffAt_const (c := thereAndBack c e t)).congr_of_eventuallyEq ?_
    rcases sin_eq_zero_iff_cos_eq.1 ht with hco | hco
    · filter_upwards [continuous_cos.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 1 / 2 < cos t by rw [hco]; norm_num))] with r hr
      have hr' : 1 / 2 < cos r := hr
      simp only [thereAndBack, hco]
      rw [smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by norm_num), h]
      simp
    · filter_upwards [continuous_cos.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show cos t < -(1 / 2) by rw [hco]; norm_num))] with r hr
      have hr' : cos r < -(1 / 2) := hr
      simp only [thereAndBack, hco]
      rw [smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by norm_num), h']
      simp
  · refine ((hc.comp hs) t).congr_of_eventuallyEq ?_
    filter_upwards [continuous_sin.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht)] with r hr
    exact if_pos (le_of_lt hr)

end WebFoams
