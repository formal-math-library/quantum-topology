import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Nested discs in the plane

The discs bounded by disjoint images of the unit circle under diffeomorphisms of the plane are
nested or disjoint.

## Main results

* `Canon.Alexander.closedDisc_subset_disc`: a circle inside a disc bounds a closed disc inside it;
* `Canon.Alexander.disjoint_closedDisc`: otherwise the closed discs are disjoint.
-/

noncomputable section

open Set Metric Bornology
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

variable (φ : ℂ ≃ₘ[ℝ] ℂ)

/-- The part of the plane outside the open unit disc is connected and not bounded. -/
lemma isConnected_compl_disc :
    IsConnected (ball (0 : ℂ) 1)ᶜ ∧ ¬ IsBounded (ball (0 : ℂ) 1)ᶜ := by
  have h : (ball (0 : ℂ) 1)ᶜ = (fun q : ℝ × ℂ => q.1 • q.2) '' (Ici (1 : ℝ) ×ˢ sphere 0 1) := by
    ext w
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    refine ⟨fun hw => ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨hw, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]
    · show ‖w‖ • ‖w‖⁻¹ • w = w
      rw [smul_smul, mul_inv_cancel₀ (show ‖w‖ ≠ 0 by linarith), one_smul]
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      rw [mem_Ici] at ht
      show 1 ≤ ‖t • u‖
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ht
  refine ⟨?_, fun hb => ?_⟩
  · rw [h]
    exact (isConnected_Ici.prod (isConnected_sphere
      (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)).image _
        continuous_smul.continuousOn
  · obtain ⟨R, hR⟩ := hb.exists_norm_le
    have hn : ‖((|R| + 2 : ℝ) : ℂ)‖ = |R| + 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := hR ((|R| + 2 : ℝ) : ℂ) (by rw [mem_compl_iff, mem_ball_zero_iff, hn]; linarith [abs_nonneg R])
    linarith [le_abs_self R]

/-- The outside of a disc is not bounded. -/
lemma not_isBounded_image_compl_disc : ¬ IsBounded (φ '' (ball (0 : ℂ) 1)ᶜ) := fun h => by
  refine isConnected_compl_disc.2 ?_
  simpa using ((isCompact_of_isClosed_isBounded isClosed_closure h.closure).image
    φ.symm.continuous).isBounded.subset (image_mono subset_closure)

/-- A connected set off a circle lies in its disc or outside. -/
lemma subset_disc_or_compl {Y : Set ℂ} (hY : IsPreconnected Y)
    (hd : Disjoint Y (φ '' sphere 0 1)) :
    Y ⊆ φ '' ball 0 1 ∨ Y ⊆ φ '' (closedBall 0 1)ᶜ := by
  refine hY.subset_or_subset (φ.toHomeomorph.isOpenMap _ isOpen_ball)
    (φ.toHomeomorph.isOpenMap _ isClosed_closedBall.isOpen_compl) ?_ fun y hy => ?_
  · exact (disjoint_image_iff φ.injective).2
      (disjoint_compl_right.mono_left ball_subset_closedBall)
  · obtain ⟨p, rfl⟩ := φ.surjective y
    have hne : p ∉ sphere (0 : ℂ) 1 := fun h => disjoint_left.1 hd hy ⟨p, h, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨p, mem_ball_zero_iff.2 h, rfl⟩
    · exact Or.inr ⟨p, by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le], rfl⟩

variable {φ} {ψ : ℂ ≃ₘ[ℝ] ℂ}

/-- A circle inside a disc bounds a closed disc inside it. -/
theorem closedDisc_subset_disc (h : ψ '' sphere 0 1 ⊆ φ '' ball 0 1) :
    ψ '' closedBall 0 1 ⊆ φ '' ball 0 1 := by
  have hd : Disjoint (φ '' (ball 0 1)ᶜ) (ψ '' sphere 0 1) :=
    ((disjoint_image_iff φ.injective).2 disjoint_compl_left).mono_right h
  rcases subset_disc_or_compl ψ (isConnected_compl_disc.1.image _
      φ.continuous.continuousOn).isPreconnected hd with h' | h'
  · exact absurd (((isCompact_closedBall (0 : ℂ) 1).image ψ.continuous).isBounded.subset
      (h'.trans (image_mono ball_subset_closedBall))) (not_isBounded_image_compl_disc φ)
  · intro y hy
    by_contra hy'
    obtain ⟨p, rfl⟩ := φ.surjective y
    obtain ⟨q, hq, hqp⟩ := h' ⟨p, fun hp => hy' ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨r, hr, hrp⟩ := hy
    exact hq (ψ.injective (hrp.trans hqp.symm) ▸ hr)

/-- Two circles cannot lie in each other's discs. -/
theorem not_subset_disc_both (h : ψ '' sphere 0 1 ⊆ φ '' ball 0 1) :
    ¬ φ '' sphere 0 1 ⊆ ψ '' ball 0 1 := fun h' => by
  have hsub : ψ '' closedBall 0 1 ⊆ ψ '' ball 0 1 :=
    ((closedDisc_subset_disc h).trans (image_mono ball_subset_closedBall)).trans
      (closedDisc_subset_disc h')
  obtain ⟨q, hq, e⟩ := hsub ⟨1, by simp, rfl⟩
  rw [ψ.injective e, mem_ball_zero_iff, norm_one] at hq
  exact lt_irrefl _ hq

/-- Disjoint circles neither of which is in the disc of the other bound disjoint closed discs. -/
theorem disjoint_closedDisc (hd : Disjoint (φ '' sphere 0 1) (ψ '' sphere 0 1))
    (h1 : ¬ ψ '' sphere 0 1 ⊆ φ '' ball 0 1) (h2 : ¬ φ '' sphere 0 1 ⊆ ψ '' ball 0 1) :
    Disjoint (φ '' closedBall 0 1) (ψ '' closedBall 0 1) := by
  have hs : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
  have hφ : φ '' sphere 0 1 ⊆ ψ '' (closedBall 0 1)ᶜ :=
    (subset_disc_or_compl ψ (hs.image _ φ.continuous.continuousOn).isPreconnected
      hd).resolve_left h2
  have hd' : Disjoint (ψ '' closedBall 0 1) (φ '' sphere 0 1) :=
    ((disjoint_image_iff ψ.injective).2 disjoint_compl_right).mono_right hφ
  have hψ : ψ '' closedBall 0 1 ⊆ φ '' (closedBall 0 1)ᶜ :=
    (subset_disc_or_compl φ ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      ψ.continuous.continuousOn) hd').resolve_left
      fun h => h1 ((image_mono sphere_subset_closedBall).trans h)
  exact ((disjoint_image_iff φ.injective).2 disjoint_compl_right).mono_right hψ

end Canon.Alexander

end
