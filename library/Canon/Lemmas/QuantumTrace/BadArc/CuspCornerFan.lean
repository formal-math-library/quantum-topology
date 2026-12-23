/-
The corner band of a chart that reads as the squeeze around a cusp on the boundary has the class
of the fan arc of the cusp.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerChartExists
import Canon.Lemmas.QuantumTrace.BadArc.FanArc

/-!
# The corner band of a cusp corner and the fan arc

Let `ψ` be a map from the half-plane to a glued space of ideal triangles which reads, in the
chart around the cusps, as the squeeze of the half-plane around the centre of a cusp on the
boundary (`Surface.IdealRealization.IsCuspCorner`): the charts at the boundary punctures of the
glued space are built from such maps.  The standard corner band of `ψ`, the vertical band over
the image of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, lies over the half-disc of the cusp
and goes from its lower boundary ray to its upper one with the height going up, so it is
isotopic to the fan arc of the cusp, the vertical band over a half-circle around the cusp
(`Surface.IdealRealization.class_eq_arcTangle_par_halfCircle`).  No non-triviality of the corner
arc is used.

## Main statements

* `Surface.IdealRealization.IsCuspCorner.exists_mk_arcTangle_arch_eq_mk_halfCircle`: the class
  of the corner band of a cusp corner, with any states, is the class of the band over any small
  half-circle around the cusp.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealRealization

open Skein Skein.PuncturedHalfPlane

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {f : F} {k : Fin 3} {c : ℝ}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- **The corner band of a cusp corner has the class of the fan arc.**  Let `ψ` read, in the
chart around the cusps, as the squeeze of the half-plane of scale `c ≤ 1 / 16` around the centre
`C` of the cusp at the first vertex of the boundary side `(f, k)`.  For every radius `ρ < 1 / 4`
and every half-width `w < 1 / 2`, the half-circle `t ↦ C + ρ exp (i (π t - π / 2))`,
`t ∈ [0, 1]`, is the image under the chart of a curve `γ` of the glued space, the vertical band
of half-width `w` over `γ` with the height `t` is a boundary tangle, and with any states it has
the class, in the stated skein algebra, of the standard corner band of `ψ` with the same states:
the vertical band of half-width `1 / 4` over the image under `ψ` of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, with the height `t`. -/
theorem IsCuspCorner.exists_mk_arcTangle_arch_eq_mk_halfCircle (h : IsCuspCorner f k c ψ)
    (hb : IsBoundarySide side f k) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (ha : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
        verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)))
    (ε ε' : ℤˣ) (R : Type*) [CommRing R] (r : Rˣ) {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    (hw : 0 < w) (hw' : w < 1 / 2) :
    ∃ γ : ℝ → IdealRealization side,
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧
        bCuspMapC hs.out (γ t) = bCuspCentre hs.out (Sum.inl f, k) +
          ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I)) ∧
      ∃ hfan : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
          (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ (fun t => t) w),
        StatedSkein.mk orientation R r (arcTangle ha ε ε') =
          StatedSkein.mk orientation R r (arcTangle hfan ε ε') := by
  have hm := isMixed_of_isBoundarySide hs.out hb
  obtain ⟨V, par, pl, hV, hpc, hΦ⟩ := exists_isPlaneCoordinates_cusp hm
  have hfan := isTangleParam_verticalBand_par_halfCircle hpc hρ hρ' hw hw'
  refine ⟨_, bCuspMapC_par_halfCircle hV hpc hΦ hρ hρ', hfan, ?_⟩
  -- the image of the chart lies over the half-disc of the cusp
  have hmemV : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ψ x ∈ V := fun x hx => by
    obtain ⟨hz, he⟩ := h x hx
    refine (hV _).2 ⟨hz, ?_⟩
    rw [he, add_sub_cancel_left]
    linarith [norm_cuspSqueezeC_lt hc x]
  have hinj : InjOn (fun t => ψ (arch (fun t => 2 * t - 1) t)) (Icc 0 1) := by
    intro t _ t' _ e
    have e1 := h.injOn hc (arch_ne_zero t) (arch_ne_zero t') e
    have e2 : (arch (fun t => 2 * t - 1) t).val 1 = (arch (fun t => 2 * t - 1) t').val 1 := by
      rw [e1]
    rw [arch_val_one, arch_val_one] at e2
    linarith
  have hT := isVerticalArc_arcTangle_verticalBand (by norm_num : (0 : ℝ) < 1 / 4) ha hinj ε ε'
  -- the two ends of the corner band lie on the two rays
  have hend : ∀ b : ℝ, b ≠ 0 → ψ (halfPlanePt 0 b) ∈ (𝓡∂ 2).boundary (IdealRealization side) ∧
      (bCuspMapC hs.out (ψ (halfPlanePt 0 b))).im =
        (bCuspCentre hs.out (Sum.inl f, k)).im + c * Real.arctan b := by
    intro b hb0
    have hne := halfPlanePt_zero_ne_zero hb0
    refine ⟨(h.mem_boundary_iff hb hc hne).2 (by rw [halfPlanePt_val_zero, max_self]), ?_⟩
    rw [(h _ hne).2, cuspSqueezeC_halfPlanePt, Complex.add_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one]
  have hp₁ : ∃ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 < 0 ∧ ‖x‖ < 1 / 4},
      (par x : IdealRealization side) = ψ (arch (fun t => 2 * t - 1) 0) := by
    rw [arch_zero_eq_halfPlanePt]
    obtain ⟨hzb, him⟩ := hend (-1) (by norm_num)
    refine exists_mem_par_eq_of_im_lt hpc hΦ
      (hmemV _ (halfPlanePt_zero_ne_zero (by norm_num))) hzb ?_
    rw [him, Real.arctan_neg, Real.arctan_one]
    have := Real.pi_pos
    nlinarith
  have hp₂ : ∃ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ ‖x‖ < 1 / 4},
      (par x : IdealRealization side) = ψ (arch (fun t => 2 * t - 1) 1) := by
    rw [arch_one_eq_halfPlanePt]
    obtain ⟨hzb, him⟩ := hend 1 one_ne_zero
    refine exists_mem_par_eq_of_lt_im hpc hΦ
      (hmemV _ (halfPlanePt_zero_ne_zero one_ne_zero)) hzb ?_
    rw [him, Real.arctan_one]
    have := Real.pi_pos
    nlinarith
  have key := class_eq_arcTangle_par_halfCircle hpc hT (fun p hp => by
    rw [arcTangle_bands] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact hmemV _ (arch_ne_zero _)) hp₁ hp₂ (fun _ => zero_lt_one) hρ hρ' hw hfan
  unfold StatedSkein.mk
  rw [key]

end Surface.IdealRealization
