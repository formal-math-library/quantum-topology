/-
Strips about the cross sections of a band.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfSpaceCoordinates
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Polar
import Canon.Lemmas.StatementNotions.OpenModuli.CutSystem

/-!
# Strips in bands

A band of a surface is an embedding of the product of the closed interval `[0, 1]`, whose ends lie
in the boundary, and an open interval. Each cross section of a band is the arc of a strip of the
surface in the band.

## Main results

* `StatementNotions.OpenModuli.exists_strip`: the strip.
-/

open Set Function Manifold HalfPlanePolar
open scoped ContDiff unitInterval Real

noncomputable section

namespace StatementNotions.OpenModuli

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]

/-- The direction and norm of the points of the middle half-circle. -/
theorem polar_middlePoint (s : I) : polar (middlePoint s).1.1 = (↑s, 3) := by
  have h : (middlePoint s).1.1 = point (↑s, 3) := rfl
  rw [h, polar_point s.2 (by norm_num)]

/-- A band of a surface contains strips about its cross sections. -/
theorem exists_strip {F : ℝ × ℝ → P} {G : P → ℝ × ℝ} {a b : ℝ}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F (Icc 0 1 ×ˢ Ioo a b))
    (ho : IsOpen (F '' (Icc 0 1 ×ˢ Ioo a b)))
    (hG : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ G (F '' (Icc 0 1 ×ˢ Ioo a b)))
    (hGF : ∀ p ∈ Icc 0 1 ×ˢ Ioo a b, G (F p) = p) {t ε : ℝ} (hε : 0 < ε)
    (ht : Icc (t - ε) (t + ε) ⊆ Ioo a b) :
    ∃ κ : Strip P, (∀ s : I, κ.arc.1 s = F (s, t)) ∧
      range κ.toFun ⊆ F '' (Icc 0 1 ×ˢ Icc (t - ε) (t + ε)) := by
  let A : halfAnnulus → ℝ × ℝ := fun w => ((polar w.1.1).1, t + ε * ((‖w.1.1‖ - 3) / 6))
  have hA : ∀ w, A w ∈ Icc 0 1 ×ˢ Icc (t - ε) (t + ε) := fun w => by
    refine ⟨polar_fst_mem w.1.2, ?_, ?_⟩ <;> simp only [A] <;>
      nlinarith [w.2.1, w.2.2]
  have hA' : ∀ w, A w ∈ Icc 0 1 ×ˢ Ioo a b := fun w => ⟨(hA w).1, ht (hA w).2⟩
  have hAs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ A := fun w => by
    have h0 : w.1.1 ≠ 0 := norm_pos_iff.1 (one_pos.trans w.2.1)
    have h1 := contDiffAt_polar w.1.2 h0
    have h2 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) =>
        ((polar x).1, t + ε * ((‖x‖ - 3) / 6))) w.1.1 :=
      h1.fst.prodMk (contDiffAt_const.add (contDiffAt_const.mul
        (((contDiffAt_norm ℝ h0).sub contDiffAt_const).div_const 6)))
    exact h2.contMDiffAt.comp w (((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val) w)
  have hrad : ∀ w : halfAnnulus, 3 + 6 * (((A w).2 - t) / ε) = ‖w.1.1‖ := fun w => by
    simp only [A]
    field_simp
    ring
  let g : P → EuclideanSpace ℝ (Fin 2) := fun y => point ((G y).1, 3 + 6 * (((G y).2 - t) / ε))
  have hgf : ∀ w : halfAnnulus, g (F (A w)) = w.1.1 := fun w => by
    simp only [g, hGF _ (hA' w), hrad]
    exact point_polar _
  have hr : range (fun w => F (A w)) =
      F '' (Icc 0 1 ×ˢ Ioo a b) ∩ G ⁻¹' {p | 1 < 3 + 6 * ((p.2 - t) / ε) ∧
        3 + 6 * ((p.2 - t) / ε) < 8} := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨⟨A w, hA' w, rfl⟩, ?_⟩
      simp only [mem_preimage, mem_ofPred_eq, hGF _ (hA' w), hrad]
      exact w.2
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      simp only [mem_preimage, mem_ofPred_eq, hGF _ hp] at h
      have hpp := polar_point hp.1 (one_pos.trans h.1)
      have hn : ‖point (p.1, 3 + 6 * ((p.2 - t) / ε))‖ = 3 + 6 * ((p.2 - t) / ε) :=
        congrArg Prod.snd hpp
      have h0 : 0 ≤ point (p.1, 3 + 6 * ((p.2 - t) / ε)) 0 :=
        mul_nonneg (one_pos.trans h.1).le (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hp.1.1) (mul_le_of_le_one_right Real.pi_pos.le hp.1.2))
      refine ⟨⟨⟨_, h0⟩, by show 1 < ‖_‖ ∧ ‖_‖ < 8; rwa [hn]⟩, congrArg F (Prod.ext ?_ ?_)⟩
      · exact (Prod.ext_iff.1 hpp).1
      · show t + ε * ((‖point (p.1, 3 + 6 * ((p.2 - t) / ε))‖ - 3) / 6) = p.2
        rw [hn]
        field_simp
        ring
  have hfs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun w => F (A w) := hF.comp_contMDiff hAs hA'
  have hro : IsOpen (range fun w => F (A w)) := by
    rw [hr]
    have hc : Continuous fun p : ℝ × ℝ => 3 + 6 * ((p.2 - t) / ε) := by fun_prop
    exact hG.continuousOn.isOpen_inter_preimage ho
      ((isOpen_lt continuous_const hc).and (isOpen_lt hc continuous_const))
  have hgs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ g (range fun w => F (A w)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => point (p.1, 3 + 6 * ((p.2 - t) / ε)) :=
      contDiff_point.comp (by fun_prop)
    exact h1.contMDiff.comp_contMDiffOn (hG.mono (hr.le.trans inter_subset_left))
  obtain ⟨h1, h2⟩ := isLocalDiffeomorph_of_coordinates hfs hro hgs hgf
  refine ⟨⟨fun w => F (A w), h1, h2⟩, fun s => ?_, ?_⟩
  · show F (A (middlePoint s)) = F (s, t)
    refine congrArg F (Prod.ext (Prod.ext_iff.1 (polar_middlePoint s)).1 ?_)
    have h3 : ‖(middlePoint s).1.1‖ = 3 := congrArg Prod.snd (polar_middlePoint s)
    simp [A, h3]
  · rintro _ ⟨w, rfl⟩
    exact ⟨A w, hA w, rfl⟩

end StatementNotions.OpenModuli
