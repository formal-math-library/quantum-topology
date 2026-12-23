/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport

/-!
# The fixed point of a parabolic goes to a puncture

Far out in the coordinate of a parabolic deck element, the element moves points arbitrarily
little, and it moves no point near a given point of the surface so little.  So a vertical ray
there leaves every compact part of the surface and, the punctures being finitely many, tends to
one of them.

## Main statements

* `Teichmuller.exists_nhds_lt_im`: the ray avoids a neighbourhood of each point.
* `Teichmuller.exists_puncture_of_trans`: **the puncture of a parabolic**.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)}
  {p : ℍ → S} {ι : S → Sbar}

/-- A translation by `t` moves a point at height `y` by at most `|t| / y`. -/
theorem dist_trans_smul_le (t : ℝ) (w : ℍ) : dist w (trans t • w) ≤ |t| / w.im := by
  have h2 : 0 ≤ dist w (trans t • w) := dist_nonneg
  rw [UpperHalfPlane.dist_eq]
  have hnorm : dist (w : ℂ) ((trans t • w : ℍ) : ℂ) = |t| := by
    have e : ((trans t • w : ℍ) : ℂ) - w = (t : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [trans_smul_re]
      · simp [trans_smul_im]
    rw [dist_comm, dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, trans_smul_im, Real.sqrt_mul_self w.im_pos.le]
  have h0 : (0 : ℝ) ≤ |t| / (2 * w.im) := div_nonneg (abs_nonneg t) (by linarith [w.im_pos])
  calc 2 * Real.arsinh (|t| / (2 * w.im)) ≤ 2 * (|t| / (2 * w.im)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        conv_rhs => rw [← Real.arsinh_sinh (|t| / (2 * w.im))]
        exact Real.arsinh_le_arsinh.2 (Real.self_le_sinh_iff.2 h0)
    _ = |t| / w.im := by field_simp

/-- **A deep ray avoids a neighbourhood of each point.** -/
theorem exists_nhds_lt_im (hp : IsUniformization Δ p) {γ g : SL(2, ℝ)} (hγ : γ ∈ Δ) {t : ℝ}
    (ht : t ≠ 0) (hg : ∀ w : ℍ, γ • g • w = g • trans t • w) (a : S) :
    ∃ W ∈ 𝓝 a, ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → p (g • w) ∉ W := by
  obtain ⟨z, rfl⟩ := hp.2.1.surjective a
  obtain ⟨e, hze, he⟩ := hp.2.2.1 z
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds hze)
  refine ⟨p '' Metric.ball z (r / 2), ?_, 2 * |t| / r, fun w hw hmem => ?_⟩
  · exact (hp.2.2.1.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨z, Metric.mem_ball_self (half_pos hr), rfl⟩
  obtain ⟨u, hu, hpu⟩ := hmem
  obtain ⟨δ, hδ, hδu⟩ := (hp.2.2.2 _ _).1 hpu.symm
  have hd : dist u (δ • g • trans t • w) < r / 2 := by
    rw [← hδu, dist_smul, dist_smul]
    refine (dist_trans_smul_le t w).trans_lt ?_
    rw [div_lt_div_iff₀ w.im_pos two_pos]
    rw [div_lt_iff₀ hr] at hw
    linarith
  have hu' : δ • g • trans t • w ∈ Metric.ball z r := by
    rw [Metric.mem_ball] at hu ⊢
    have := dist_triangle_left (δ • g • trans t • w) z u
    linarith
  have heq : e u = e (δ • g • trans t • w) := by
    rw [← he, hp.apply_smul hδ, ← hg, hp.apply_smul hγ]
    exact hpu
  have hfix := e.injOn (hball (Metric.ball_subset_ball (half_le_self hr.le) hu)) (hball hu') heq
  rw [← hδu, smul_left_cancel_iff, smul_left_cancel_iff] at hfix
  have := congrArg UpperHalfPlane.re hfix
  rw [trans_smul_re] at this
  exact ht (by linarith)

/-- **The puncture of a parabolic.** The vertical ray of the coordinate of a parabolic element
tends to a puncture. -/
theorem exists_puncture_of_trans (hp : IsUniformization Δ p) {gg nn : ℕ}
    (hS : Surface.IsPuncturedSurface ι gg nn) {γ g : SL(2, ℝ)} (hγ : γ ∈ Δ) {t : ℝ} (ht : t ≠ 0)
    (hg : ∀ w : ℍ, γ • g • w = g • trans t • w) :
    ∃ v, v ∉ range ι ∧ Tendsto (fun w : ℍ => ι (p (g • w))) (comap im atTop) (𝓝 v) := by
  classical
  have := t2Space_of_isPuncturedSurface hS
  have : CompactSpace Sbar := Surface.IsOfType.compactSpace hS.1
  set f := fun w : ℍ => ι (p (g • w))
  have hf : Continuous f := hS.2.1.continuous.comp
    (hp.2.1.continuous.comp (continuous_const_smul g))
  set P := (range ι)ᶜ with hPdef
  obtain ⟨N, hN, hdisj⟩ := hS.2.2.1.t2_separation
  -- the ray ends in the chosen neighbourhoods of the punctures
  have key : ∀ V : Sbar → Set Sbar, (∀ v, v ∈ V v ∧ IsOpen (V v)) →
      ∃ Y, ∀ w : ℍ, Y < w.im → f w ∈ ⋃ v ∈ P, V v := by
    intro V hV
    choose W hW Y hY using fun a => exists_nhds_lt_im hp hγ ht hg a
    have hK : IsCompact (ι ⁻¹' (⋃ v ∈ P, V v)ᶜ) := by
      refine hS.2.1.isInducing.isCompact_preimage'
        ((isOpen_biUnion fun v _ => (hV v).2).isClosed_compl.isCompact) fun x hx => ?_
      by_contra hxr
      exact hx (mem_biUnion hxr (hV x).1)
    obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover W fun a _ => hW a
    obtain ⟨B, hB⟩ := (T.image Y).bddAbove
    refine ⟨B, fun w hw => ?_⟩
    by_contra hnot
    obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.1 (hT hnot)
    exact hY a w ((hB (Finset.mem_coe.2 (Finset.mem_image_of_mem Y ha))).trans_lt hw) hmem
  obtain ⟨Y, hY⟩ := key N hN
  set H := {w : ℍ | max Y 0 < w.im}
  have hH : IsPreconnected H := by
    have e : H = UpperHalfPlane.coe ⁻¹' {z : ℂ | max Y 0 < z.im} := rfl
    rw [e, ← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
      image_preimage_eq_inter_range, inter_eq_left.2 fun z hz => by
        exact ⟨⟨z, (le_max_right Y 0).trans_lt hz⟩, rfl⟩]
    exact (convex_halfSpace_im_gt _).isPreconnected
  set w₀ : ℍ := ⟨⟨0, max Y 0 + 1⟩, by
    show (0 : ℝ) < max Y 0 + 1
    linarith [le_max_right Y 0]⟩
  have hw₀ : w₀ ∈ H := by show max Y 0 < max Y 0 + 1; linarith
  obtain ⟨v, hv, hv₀⟩ := mem_iUnion₂.1 (hY w₀ ((le_max_left Y 0).trans_lt hw₀))
  refine ⟨v, hv, ?_⟩
  have hsub : ∀ w ∈ H, f w ∈ N v := by
    intro w hw
    have h1 : H ⊆ f ⁻¹' N v ∪ f ⁻¹' ⋃ u ∈ P \ {v}, N u := fun u hu => by
      obtain ⟨a, ha, hau⟩ := mem_iUnion₂.1 (hY u ((le_max_left Y 0).trans_lt hu))
      by_cases hav : a = v
      · exact Or.inl (hav ▸ hau)
      · exact Or.inr (mem_biUnion ⟨ha, hav⟩ hau)
    have h2 : Disjoint (f ⁻¹' N v) (f ⁻¹' ⋃ u ∈ P \ {v}, N u) :=
      Disjoint.preimage f (disjoint_iUnion₂_right.2 fun u hu => hdisj hv hu.1 (Ne.symm hu.2))
    rcases hH.subset_or_subset ((hN v).2.preimage hf)
      ((isOpen_biUnion fun u _ => (hN u).2).preimage hf) h2 h1 with h | h
    · exact h hw
    · exact absurd (h hw₀) (disjoint_left.1 h2 hv₀)
  rw [tendsto_nhds]
  intro O hO hvO
  set V : Sbar → Set Sbar := fun u => if u = v then O ∩ N v else N u
  obtain ⟨Y', hY'⟩ := key V fun u => by
    by_cases hu : u = v
    · simp only [V, hu, if_true]
      exact ⟨⟨hvO, (hN v).1⟩, hO.inter (hN v).2⟩
    · simp only [V, if_neg hu]
      exact hN u
  rw [mem_comap]
  refine ⟨Ioi (max Y' (max Y 0)), Ioi_mem_atTop _, fun w hw => ?_⟩
  rw [mem_preimage, mem_Ioi, max_lt_iff] at hw
  obtain ⟨a, ha, haw⟩ := mem_iUnion₂.1 (hY' w hw.1)
  have hv' := hsub w hw.2
  by_cases hav : a = v
  · simp only [V, hav, if_true] at haw
    exact haw.1
  · simp only [V, if_neg hav] at haw
    exact absurd hv' (disjoint_left.1 (hdisj ha hv hav) haw)

end Teichmuller
