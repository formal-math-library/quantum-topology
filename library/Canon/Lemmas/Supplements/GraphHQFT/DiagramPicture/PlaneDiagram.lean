/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkSupport
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Crossings

/-!
# The plane diagram of a surgery link

In a diagram of a surgery presentation, the link is in general position: seen from above, it is a
plane diagram.

## Main results

* `Supplements.DiagramPicture.exists_isProjectionOf`: the plane diagram of the link.
-/

open Set FurtherTheory.GraphHQFT
open Braid Braid.ClosedBraid Diagram
open FieldTheoryResults.SurgeryHQFT (spacePoint drawnPoint eq_of_spacePoint_eq)
open scoped Real ContDiff

universe v'

noncomputable section

namespace Supplements.DiagramPicture

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : SurgeryPresentation P}
  (D : ClosedBraidDiagram Q)

/-- A component of the link runs along a strand with constant angular speed. -/
theorem exists_link_eq (c : Fin Q.components) : ∃ (i : Fin D.slots) (m : ℕ), 0 < m ∧
    ∀ s, Q.link c s = spacePoint D.slots (drawnPoint D.word i (m * s)) (m * s) := by
  have hc : some (.inr c) ∈ D.boxes := by
    obtain ⟨i, hi, -⟩ := D.existsUnique_boxes (.inr c)
    exact List.mem_of_getElem? hi
  have h := slotsBefore_add_le (boxWidth P false) hc
  rw [D.sum_width] at h
  exact ⟨⟨_, h⟩, _, minimalPeriod_pos _ _, D.link_eq c _ rfl⟩

/-- Equal points of drawn strands are on one strand. -/
theorem eq_of_drawnPoint_eq {n : ℕ} {w : List (Fin (n - 1) × Bool)} {i j : Fin n} {θ : ℝ}
    (h : drawnPoint w i θ = drawnPoint w j θ) : i = j := by
  by_contra hij
  have := FieldTheoryResults.SurgeryHQFT.Exact.one_le_norm_drawnPoint_sub w hij θ
  rw [h, sub_self, norm_zero] at this
  linarith

/-- The velocity of a component of the link, seen from above. -/
theorem deriv_link_apply {c : Fin Q.components} {i j : Fin D.slots} {m : ℕ}
    (h : ∀ s, Q.link c s = spacePoint D.slots (drawnPoint D.word i (m * s)) (m * s)) {s θ ρ : ℝ}
    (e : Q.link c s = spacePoint D.slots (drawnPoint D.word j θ) θ)
    (hρ : HasDerivAt (fun θ => (drawnPoint D.word j θ).re) ρ θ) :
    deriv (Q.link c) s 0 = -(m * ρ) * Real.cos θ -
        m * (D.slots - (drawnPoint D.word j θ).re) * Real.sin θ ∧
      deriv (Q.link c) s 1 = -(m * ρ) * Real.sin θ +
        m * (D.slots - (drawnPoint D.word j θ).re) * Real.cos θ := by
  obtain ⟨hz, k, hk⟩ := eq_of_spacePoint_eq (drawnPoint_re_lt _ _ _).le (drawnPoint_re_lt _ _ _)
    ((h s).symm.trans e)
  have hi (u : ℝ) : drawnPoint D.word i (m * u) = drawnPoint D.word j (m * u - k * (2 * π)) := by
    have hj : j = (strandPerm D.word ^ k) i := eq_of_drawnPoint_eq (θ := θ) (by
      rw [← hz, hk, FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_add_int_mul])
    rw [hj, ← FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_add_int_mul, sub_add_cancel]
  have hP : ContDiff ℝ ∞ fun θ => pagePos D.slots (drawnPoint D.word i θ) := by
    have := FieldTheoryResults.SurgeryHQFT.Exact.contDiff_drawnPoint D.word i
    exact (contDiff_const.sub (Complex.reCLM.contDiff.comp this)).prodMk
      (Complex.imCLM.contDiff.comp this).neg
  have hd : deriv (fun u : ℝ => (pagePos D.slots (drawnPoint D.word i (m * u))).1) s =
      -(m * ρ) := by
    have hu : HasDerivAt (fun u : ℝ => m * u - k * (2 * π)) m s := by
      simpa using ((hasDerivAt_id s).const_mul (m : ℝ)).sub_const (k * (2 * π))
    rw [show θ = m * s - k * (2 * π) by linarith] at hρ
    have := (hρ.comp s hu).const_sub (D.slots : ℝ)
    simp only [pagePos, hi]
    exact (this.congr_deriv (by ring)).deriv
  have hl : Q.link c = fun u => cyl (pagePos D.slots (drawnPoint D.word i (m * u))) (m * u) :=
    funext h
  obtain ⟨h₀, h₁⟩ := deriv_cyl_apply hP m s
  rw [hl, h₀, h₁, hd, hk, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, ← hk, hz]
  simp only [pagePos]
  constructor <;> ring

/-- The speed of the first coordinate of a drawn strand at a crossing. -/
theorem hasDerivAt_drawnPoint_re {n : ℕ} {w : List (Fin (n - 1) × Bool)} {i : Fin n} {θ v : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * π))
    (h : HasDerivAt (fun u => (strand w i u).re) v (w.length * (θ / π - 1 / 2))) :
    HasDerivAt (fun θ => (drawnPoint w i θ).re) (v * (w.length / π)) θ := by
  have hu : HasDerivAt (fun θ : ℝ => w.length * (θ / π - 1 / 2)) (w.length / π) θ :=
    ((((hasDerivAt_id θ).div_const π).sub_const (1 / 2)).const_mul _).congr_deriv (by ring)
  refine (h.comp θ hu).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ' h'
  rw [drawnPoint_eq_strand w i h', Function.comp_apply]

/-- At a crossing of two drawn strands their first coordinates have opposite speeds. -/
theorem exists_hasDerivAt {n : ℕ} {w : List (Fin (n - 1) × Bool)} {i i' : Fin n} (hi : i ≠ i')
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) (h : (drawnPoint w i θ).re = (drawnPoint w i' θ).re) :
    ∃ ρ ≠ 0, HasDerivAt (fun θ => (drawnPoint w i θ).re) ρ θ ∧
      HasDerivAt (fun θ => (drawnPoint w i' θ).re) (-ρ) θ := by
  rw [drawnPoint_eq_strand w i hθ, drawnPoint_eq_strand w i' hθ, strand_re_eq_iff w hi] at h
  obtain ⟨j, hj, h⟩ := h
  have hl : (0 : ℝ) < w.length := by exact_mod_cast j.pos
  have hpi := Real.pi_pos
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · refine ⟨π * (w.length / π), by positivity, hasDerivAt_drawnPoint_re hθ ?_,
      (hasDerivAt_drawnPoint_re hθ ?_).congr_deriv (neg_mul π _)⟩
    · exact hj ▸ hasDerivAt_strand_re_left w i j h
    · exact hj ▸ hasDerivAt_strand_re_right w i' j h'
  · refine ⟨-π * (w.length / π), mul_ne_zero (neg_ne_zero.2 hpi.ne') (by positivity),
      hasDerivAt_drawnPoint_re hθ ?_,
      (hasDerivAt_drawnPoint_re (v := π) hθ ?_).congr_deriv (by ring)⟩
    · exact hj ▸ hasDerivAt_strand_re_right w i j h
    · exact hj ▸ hasDerivAt_strand_re_left w i' j h'

include D in
/-- **The link is seen from above as a plane diagram.** -/
theorem exists_isProjectionOf : ∃ E : PlaneDiagram Q.components, E.IsProjectionOf Q.link := by
  have hK (c s) : Q.link c s ∈ spaceGraph Q := Q.link_mem_support c s
  have hs {p p' : EuclideanSpace ℝ (Fin 3)} : vertProj p = vertProj p' ↔ shadow p = shadow p' := by
    simp [vertProj, shadow]
  have e₀ (v : EuclideanSpace ℝ (Fin 3)) : vertProj v 0 = v 0 := by simp [vertProj]
  have e₁ (v : EuclideanSpace ℝ (Fin 3)) : vertProj v 1 = v 1 := by simp [vertProj]
  refine ⟨PlaneDiagram.ofLink Q.link (fun c s h => ?_) (fun c c' s t h hne => ?_)
    fun c c' c'' s t u h h' => ?_, PlaneDiagram.isProjectionOf_ofLink ..⟩
  · obtain ⟨i, m, hm, hl⟩ := exists_link_eq D c
    have hd := ((FieldTheoryResults.SurgeryHQFT.Exact.contDiff_drawnPoint D.word i).differentiable
      (by simp) (m * s)).hasDerivAt
    obtain ⟨h₀, h₁⟩ := deriv_link_apply D hl (hl s)
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd)
    rw [← e₀, h] at h₀
    rw [← e₁, h] at h₁
    have hR : 0 < m * (D.slots - (drawnPoint D.word i (m * s)).re) :=
      mul_pos (by exact_mod_cast hm) (sub_pos.2 (drawnPoint_re_lt _ _ _))
    simp only [PiLp.zero_apply] at h₀ h₁
    refine hR.ne' ?_
    linear_combination Real.sin (m * s) * h₀ - Real.cos (m * s) * h₁ -
      m * (D.slots - (drawnPoint D.word i (m * s)).re) * Real.cos_sq_add_sin_sq (m * s)
  · obtain ⟨i, m, hm, hl⟩ := exists_link_eq D c
    obtain ⟨i', m', hm', hl'⟩ := exists_link_eq D c'
    obtain ⟨j, j', θ, hθ, hj, hr, hp, hp'⟩ := exists_strands D (hK c s) (hK c' t)
      (fun e => hne (Q.link.injective e)) (hs.1 h)
    obtain ⟨ρ, hρ, h₁, h₂⟩ := exists_hasDerivAt hj (mem_turn hθ) hr
    obtain ⟨v₀, v₁⟩ := deriv_link_apply D hl hp h₁
    obtain ⟨w₀, w₁⟩ := deriv_link_apply D hl' hp' h₂
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [planeDet, e₀, e₁, e₀, e₁, v₀, v₁, w₀, w₁, hr]
    have hR : (D.slots - (drawnPoint D.word j' θ).re : ℝ) ≠ 0 :=
      (sub_pos.2 (drawnPoint_re_lt _ _ _)).ne'
    have h₀ : (m : ℝ) * m' * ρ * (D.slots - (drawnPoint D.word j' θ).re) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) hρ) hR
    generalize (D.slots - (drawnPoint D.word j' θ).re : ℝ) = R at h₀ ⊢
    intro h
    refine h₀ ?_
    linear_combination (-1 / 2) * h - m * m' * ρ * R * Real.cos_sq_add_sin_sq θ
  · rcases eq_or_eq_of_shadow_eq D (hK c s) (hK c' t) (hK c'' u) (hs.1 h) (hs.1 (h.trans h')) with
      e | e | e
    · exact .inl (Q.link.injective e)
    · exact .inr (.inr (Q.link.injective e))
    · exact .inr (.inl (Q.link.injective e))

end Supplements.DiagramPicture

end
