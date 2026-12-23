/-
An open arc through a point of a curve diagram where the diagram is a line.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# An open arc through a line point of a curve diagram

At an unmarked point where a subset `K` of a space is a line in a planar chart, and near which
`K` has no marked point, the unmarked part of `K` contains an open arc through the point: an
open embedding of the real line.

## Main results

* `MarkedSurface.PlanarAt.exists_isOpenEmbedding_of_line`: the open arc through a line point.
-/

open Topology

namespace MarkedSurface

/-- A continuous map is an open embedding as soon as it takes its values in an open set on which
a map that is continuous there is a two-sided inverse of it. -/
theorem isOpenEmbedding_of_continuousOn_inverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {φ : X → Y} {ψ : Y → X} {W : Set Y} (hφ : Continuous φ)
    (hW : IsOpen W) (hψ : ContinuousOn ψ W) (hmem : ∀ x, φ x ∈ W) (hl : ∀ x, ψ (φ x) = x)
    (hr : ∀ y ∈ W, φ (ψ y) = y) : IsOpenEmbedding φ := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hφ
    (Function.LeftInverse.injective hl) fun U hU => ?_
  have himage : φ '' U = W ∩ ψ ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hmem x, ?_⟩
      rw [Set.mem_preimage, hl x]
      exact hx
    · rintro ⟨hy, hyU⟩
      exact ⟨ψ y, hyU, hr y hy⟩
  rw [himage]
  exact hψ.isOpen_inter_preimage hW hU

/-- The map `t ↦ r * (t / (1 + |t|))` takes its values in the open interval `(-r, r)`. -/
theorem abs_mul_div_one_add_abs_lt {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |r * (t / (1 + |t|))| < r := by
  have h1 : (0 : ℝ) < 1 + |t| := by positivity
  rw [abs_mul, abs_of_pos hr, abs_div, abs_of_pos h1]
  have h2 : |t| / (1 + |t|) < 1 := by
    rw [div_lt_one h1]
    linarith
  exact mul_lt_of_lt_one_right hr h2

/-- The map `s ↦ s / (r - |s|)` is a left inverse of `t ↦ r * (t / (1 + |t|))`. -/
theorem mul_div_one_add_abs_div_sub_abs {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r * (t / (1 + |t|)) / (r - |r * (t / (1 + |t|))|) = t := by
  have h1 : (0 : ℝ) < 1 + |t| := by positivity
  have h2 : r - |r * (t / (1 + |t|))| = r / (1 + |t|) := by
    rw [abs_mul, abs_of_pos hr, abs_div, abs_of_pos h1]
    field_simp
    ring
  rw [h2]
  field_simp

/-- The map `s ↦ s / (r - |s|)` is a right inverse of `t ↦ r * (t / (1 + |t|))` on the open
interval `(-r, r)`. -/
theorem mul_div_sub_abs_div_one_add_abs {r s : ℝ} (hs : |s| < r) :
    r * (s / (r - |s|) / (1 + |s / (r - |s|)|)) = s := by
  have hd : 0 < r - |s| := sub_pos.2 hs
  have hr : 0 < r := (abs_nonneg s).trans_lt hs
  have h1 : 1 + |s / (r - |s|)| = r / (r - |s|) := by
    rw [abs_div, abs_of_pos hd]
    field_simp
    ring
  rw [h1]
  field_simp

section diagrams

variable {S : Type*} [TopologicalSpace S]

/-- At an unmarked point `p` where `K` is a line in a planar chart and near which `K`
has no marked point, the unmarked part of `K` near `p` lies in an open arc of the unmarked part
of `K`. -/
theorem PlanarAt.exists_isOpenEmbedding_of_line {M K : Set S} {p : S}
    (h : PlanarAt K p {z | z.im = 0})
    (hM : ∃ O₀ : Set S, IsOpen O₀ ∧ p ∈ O₀ ∧ K ∩ M ∩ O₀ = ∅) :
    ∃ (O : Set S) (F : Set (ℝ → ↥(K \ M))), IsOpen O ∧ p ∈ O ∧ F.Finite ∧
      (∀ φ ∈ F, IsOpenEmbedding φ) ∧
      ∀ x : ↥(K \ M), (x : S) ∈ O → ∃ φ ∈ F, x ∈ Set.range φ := by
  obtain ⟨e, hp, he0, hK⟩ := h
  obtain ⟨O₀, hO₀, hpO₀, hKM⟩ := hM
  -- a disc in the chart whose points come from `O₀`
  have hU : IsOpen (e.target ∩ e.symm ⁻¹' O₀) := e.isOpen_inter_preimage_symm hO₀
  have h0U : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' O₀ := by
    rw [← he0]
    refine ⟨e.map_source hp, ?_⟩
    rw [Set.mem_preimage, e.left_inv hp]
    exact hpO₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hseg : ∀ s : ℝ, |s| < r → (s : ℂ) ∈ Metric.ball (0 : ℂ) r := fun s hs => by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hs
  -- the points of the real segment of the disc come from unmarked points of `K`
  have hmemK : ∀ s : ℝ, |s| < r → e.symm (s : ℂ) ∈ K \ M := by
    intro s hs
    have h1 := hball (hseg s hs)
    have h2 : (s : ℂ) ∈ e '' (K ∩ e.source) := by
      rw [hK]
      exact ⟨Complex.ofReal_im s, h1.1⟩
    obtain ⟨x, ⟨hxK, hxs⟩, hx⟩ := h2
    have hx' : e.symm (s : ℂ) = x := by rw [← hx, e.left_inv hxs]
    refine ⟨hx' ▸ hxK, fun hxM => ?_⟩
    have h3 : e.symm (s : ℂ) ∈ K ∩ M ∩ O₀ := ⟨⟨hx' ▸ hxK, hxM⟩, h1.2⟩
    rw [hKM] at h3
    exact h3
  -- the arc
  set ρ : ℝ → ℝ := fun t => r * (t / (1 + |t|)) with hρ
  have hρlt : ∀ t, |ρ t| < r := abs_mul_div_one_add_abs_lt hr
  have hρc : Continuous ρ :=
    continuous_const.mul (continuous_id.div (continuous_const.add continuous_abs) fun t => by
      positivity)
  set φ : ℝ → ↥(K \ M) := fun t => ⟨e.symm (ρ t : ℂ), hmemK _ (hρlt t)⟩ with hφ
  set ψ : ↥(K \ M) → ℝ := fun y => (e y.1).re / (r - |(e y.1).re|) with hψ
  set O : Set S := e.source ∩ e ⁻¹' Metric.ball 0 r with hO
  have hOopen : IsOpen O := e.isOpen_inter_preimage Metric.isOpen_ball
  -- a point of `K` in `O` is on the real segment
  have hline : ∀ y : ↥(K \ M), (y : S) ∈ O →
      e y.1 = (((e y.1).re : ℝ) : ℂ) ∧ |(e y.1).re| < r := by
    intro y hy
    have h1 : e y.1 ∈ e '' (K ∩ e.source) := ⟨y.1, ⟨y.2.1, hy.1⟩, rfl⟩
    rw [hK] at h1
    have h2 : (e y.1).im = 0 := h1.1
    have h3 : ‖e y.1‖ < r := by
      have := hy.2
      rwa [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at this
    exact ⟨Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact h2),
      (Complex.abs_re_le_norm _).trans_lt h3⟩
  have hright : ∀ y : ↥(K \ M), (y : S) ∈ O → φ (ψ y) = y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hline y hy
    apply Subtype.ext
    show e.symm ((ρ (ψ y) : ℝ) : ℂ) = y.1
    have h3 : ρ (ψ y) = (e y.1).re := mul_div_sub_abs_div_one_add_abs h2
    rw [h3, ← h1, e.left_inv hy.1]
  refine ⟨O, {φ}, hOopen, ⟨hp, ?_⟩, Set.finite_singleton _, ?_, fun x hx =>
    ⟨φ, rfl, ψ x, hright x hx⟩⟩
  · rw [Set.mem_preimage, he0]
    exact Metric.mem_ball_self hr
  · rintro _ rfl
    have htarget : ∀ t, ((ρ t : ℝ) : ℂ) ∈ e.target := fun t => (hball (hseg _ (hρlt t))).1
    refine isOpenEmbedding_of_continuousOn_inverse (ψ := ψ) (W := Subtype.val ⁻¹' O) ?_
      (hOopen.preimage continuous_subtype_val) ?_ (fun t => ?_) (fun t => ?_) hright
    · exact Continuous.subtype_mk (e.continuousOn_symm.comp_continuous
        (Complex.continuous_ofReal.comp hρc) htarget) _
    · have hre : ContinuousOn (fun y : ↥(K \ M) => (e y.1).re) (Subtype.val ⁻¹' O) :=
        Complex.continuous_re.comp_continuousOn
          (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy.1)
      refine hre.div (continuousOn_const.sub (continuous_abs.comp_continuousOn hre))
        fun y hy => ?_
      exact (sub_pos.2 (hline y hy).2).ne'
    · refine ⟨e.map_target (htarget t), ?_⟩
      show e (e.symm ((ρ t : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) r
      rw [e.right_inv (htarget t)]
      exact hseg _ (hρlt t)
    · show (e (e.symm ((ρ t : ℝ) : ℂ))).re / (r - |(e (e.symm ((ρ t : ℝ) : ℂ))).re|) = t
      rw [e.right_inv (htarget t), Complex.ofReal_re]
      exact mul_div_one_add_abs_div_sub_abs hr t

end diagrams

end MarkedSurface

