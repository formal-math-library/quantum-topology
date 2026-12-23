/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.RigidCollar

/-!
# Isotopy extension through the members of a family

The isotopy extension theorem gives an ambient isotopy whose last stage carries a curve to its last
position.  Here every stage carries the first curve to a member of the family, so that properties
that all members share hold at all stages.

## Main results

* `IsotopyExtension.exists_isAmbientIsotopyRel_through_family`: isotopy extension with a cut-off,
  through the members of the family.
-/

open Set Function
open scoped ContDiff NNReal Topology

namespace IsotopyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An ambient isotopy may be run at another speed. -/
theorem IsAmbientIsotopyRel.comp_time {B : Set E} {H : ℝ → E → E} (h : IsAmbientIsotopyRel B H)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, H (φ 0) x = x) :
    IsAmbientIsotopyRel B fun u => H (φ u) :=
  ⟨h.1.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd), h0, fun u => h.2.2 (φ u)⟩

variable [FiniteDimensional ℝ E]

/-- **Isotopy extension with a cut-off, through the members of the family.**  The curves `c i s t`
are jointly smooth in the time `s` and the parameter `t`, compact and embedded at every time, with
nonzero velocities, and the points of the curves at which the smooth function `lam` is not `1` do
not move.  Then there is an ambient isotopy, constant outside the times between `0` and `1` and the
identity where `lam` vanishes, that carries the curves at time `0` to those at time `1`, and whose
stages carry them to the curves at some time, parameter by parameter. -/
theorem exists_isAmbientIsotopyRel_through_family {I : Type*} (D : I → Set ℝ)
    (c : I → ℝ → ℝ → E) (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c i p.1 p.2)
    (hcompact : ∀ s₀, IsCompact (⋃ i, c i s₀ '' D i))
    (hsep : ∀ s₀ i, ∀ t₁ ∈ D i, ∀ ε > 0, ∃ U ∈ 𝓝 (c i s₀ t₁), ∀ i', ∀ t' ∈ D i',
      c i' s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c i' s t' = c i s t)
    (hreg : ∀ s₀ i, ∀ t₁ ∈ D i, deriv (c i s₀) t₁ ≠ 0)
    {lam : E → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hfix : ∀ s₀ i, ∀ t ∈ D i, lam (c i s₀ t) ≠ 1 → ∀ s, c i s t = c i s₀ t) :
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel ∅ H ∧ (∀ u x, lam x = 0 → H u x = x) ∧
      (∀ u ≤ 0, ∀ x, H u x = x) ∧ (∀ u ≥ 1, H u = H 1) ∧
      (∀ i, ∀ t ∈ D i, H 1 (c i 0 t) = c i 1 t) ∧
      ∀ u, ∃ s, ∀ i, ∀ t ∈ D i, H u (c i 0 t) = c i s t := by
  let Rel : ℝ → ℝ → Prop := fun s s' =>
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel ∅ H ∧ (∀ u x, lam x = 0 → H u x = x) ∧
      (∀ u ≤ 0, ∀ x, H u x = x) ∧ (∀ u ≥ 1, H u = H 1) ∧
      (∀ i, ∀ t ∈ D i, H 1 (c i s t) = c i s' t) ∧
      ∀ u, ∃ r, ∀ i, ∀ t ∈ D i, H u (c i s t) = c i r t
  have hsymm : ∀ s s', Rel s s' → Rel s' s := by
    rintro s s' ⟨H, hH, hZ, h0, h1, hs, hr⟩
    obtain ⟨⟨K, hK, hl, hi⟩, -⟩ := hH.2.2 1
    have hKc : ∀ i, ∀ t ∈ D i, K (c i s' t) = c i s t := fun i t ht => by rw [← hs i t ht, hl]
    refine ⟨fun u x => H (1 - u) (K x), ⟨?_, fun x => ?_, fun u => ⟨?_, by simp, by simp, by simp⟩⟩,
      fun u x hx => ?_, fun u hu x => ?_, fun u hu => ?_, fun i t ht => ?_, fun u => ?_⟩ <;>
      beta_reduce
    · exact hH.1.comp ((contDiff_const.sub contDiff_fst).prodMk (hK.comp contDiff_snd))
    · rw [sub_zero, hi]
    · obtain ⟨⟨L, hL, hLl, hLr⟩, -⟩ := hH.2.2 (1 - u)
      exact ⟨H 1 ∘ L, (hH.1.comp (contDiff_const.prodMk contDiff_id)).comp hL,
        fun x => by simp [hLl _, hi _], fun x => by simp [hl _, hLr _]⟩
    · have := hl x
      rw [hZ 1 x hx] at this
      rw [this, hZ _ x hx]
    · rw [h1 _ (by linarith), hi]
    · funext x
      rw [h0 _ (by linarith), h0 _ (by simp)]
    · rw [sub_self, h0 0 le_rfl, hKc i t ht]
    · obtain ⟨r, hr⟩ := hr (1 - u)
      exact ⟨r, fun i t ht => by rw [hKc i t ht, hr i t ht]⟩
  have htrans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'' := by
    rintro s s' s'' ⟨H, hH, hZ, h0, h1, hs, hr⟩ ⟨K, hK, hZ', h0', h1', hs', hr'⟩
    refine ⟨fun u x => K (2 * u - 1) (H (2 * u) x),
      (hH.comp_time (φ := fun u => 2 * u) (contDiff_const.mul contDiff_id)
        (by simpa using hH.2.1)).comp (hK.comp_time (φ := fun u => 2 * u - 1)
          ((contDiff_const.mul contDiff_id).sub contDiff_const) fun x => h0' _ (by norm_num) x),
      fun u x hx => ?_, fun u hu x => ?_, fun u hu => ?_, fun i t ht => ?_, fun u => ?_⟩ <;>
      beta_reduce
    · rw [hZ _ x hx, hZ' _ x hx]
    · rw [h0 _ (by linarith), h0' _ (by linarith)]
    · funext x
      rw [h1 _ (by linarith), h1' _ (by linarith), h1 (2 * 1) (by norm_num),
        h1' (2 * 1 - 1) (by norm_num)]
    · rw [h1 (2 * 1) (by norm_num), hs i t ht, h1' (2 * 1 - 1) (by norm_num), hs' i t ht]
    · rcases le_total u (1 / 2) with hu | hu
      · obtain ⟨r, hr⟩ := hr (2 * u)
        exact ⟨r, fun i t ht => by rw [h0' _ (by linarith), hr i t ht]⟩
      · obtain ⟨r, hr⟩ := hr' (2 * u - 1)
        exact ⟨r, fun i t ht => by rw [h1 _ (by linarith), hs i t ht, hr i t ht]⟩
  have hlocal : ∀ s₀, ∃ δ > 0, ∀ s', |s' - s₀| < δ → Rel s₀ s' := by
    intro s₀
    obtain ⟨g₀, hg₀, hg₀0, -, hg₀c, R, hR⟩ :=
      exists_displacement_field (∅ : Set E) D c s₀ hc (hcompact s₀) (hsep s₀)
        fun i t₁ ht₁ => Or.inl ⟨hreg s₀ i t₁ ht₁, by simp⟩
    let g : ℝ × E → E := fun p => lam p.2 • g₀ p
    have hg : ContDiff ℝ ∞ g := (hlam.comp contDiff_snd).smul hg₀
    have hg0 : ∀ x, g (s₀, x) = 0 := fun x => by simp [g, hg₀0]
    have hgc : ∀ s i, ∀ t ∈ D i, g (s, c i s₀ t) = c i s t - c i s₀ t := by
      intro s i t ht
      show lam (c i s₀ t) • g₀ (s, c i s₀ t) = c i s t - c i s₀ t
      rw [hg₀c s i t ht]
      by_cases h1 : lam (c i s₀ t) = 1
      · rw [h1, one_smul]
      · rw [hfix s₀ i t ht h1 s, sub_self, smul_zero]
    obtain ⟨δ, hδ, hsmall⟩ := exists_forall_nnnorm_fderiv_le (R := R) hg hg0
      (fun s x hx => by simp [g, hR s x hx]) (η := 1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun s' hs' => ?_⟩
    let τ : ℝ → ℝ := fun u => s₀ + Real.smoothTransition u * (s' - s₀)
    have hτ : ContDiff ℝ ∞ τ :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hτ0 : ∀ u ≤ 0, τ u = s₀ := fun u hu => by simp [τ, Real.smoothTransition.zero_of_nonpos hu]
    have hτ1 : ∀ u ≥ 1, τ u = s' := fun u hu => by simp [τ, Real.smoothTransition.one_of_one_le hu]
    refine ⟨fun u x => x + g (τ u, x),
      isAmbientIsotopyRel_id_add isClosed_empty hg hτ (fun x => by rw [hτ0 0 le_rfl, hg0])
        (by simp) fun u x => hsmall (τ u) ?_ x,
      fun u x hx => by simp [g, hx], fun u hu x => by simp [hτ0 u hu, hg0],
      fun u hu => by simp only [hτ1 u hu, hτ1 1 le_rfl],
      fun i t ht => by simp [hτ1 1 le_rfl, hgc s' i t ht],
      fun u => ⟨τ u, fun i t ht => by simp [hgc (τ u) i t ht]⟩⟩
    have h1 : τ u - s₀ = Real.smoothTransition u * (s' - s₀) := by simp [τ]
    rw [h1, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one u)).trans_lt hs'
  have hopen : IsOpen {s | Rel 0 s} := by
    refine Metric.isOpen_iff.mpr fun s hs => ?_
    obtain ⟨δ, hδ, hloc⟩ := hlocal s
    exact ⟨δ, hδ, fun s' hs' => htrans 0 s s' hs (hloc s' (by simpa [Real.dist_eq] using hs'))⟩
  have hclosed : IsClosed {s | Rel 0 s} := by
    refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun s hs => ?_)
    obtain ⟨δ, hδ, hloc⟩ := hlocal s
    exact ⟨δ, hδ, fun s' hs' hcon =>
      hs (htrans 0 s' s hcon (hsymm s s' (hloc s' (by simpa [Real.dist_eq] using hs'))))⟩
  have h0 : Rel 0 0 := by
    obtain ⟨δ, hδ, hloc⟩ := hlocal 0
    exact hloc 0 (by simpa using hδ)
  exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩ ▸ mem_univ (1 : ℝ) : (1 : ℝ) ∈ {s | Rel 0 s})

end IsotopyExtension

namespace TangleB

variable {a c : ℕ}

/-- **The ambient isotopy of a collared family, through its members.**  The members of a collared
family with fixed end points that does not move before the time `0` and after the time `1` are, up
to a change of parametrisation, the stages of an ambient isotopy applied to the first member.  The
isotopy is the identity outside a smaller box, at a positive distance from the faces. -/
theorem exists_isAmbientIsotopyRel_through_members {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) (h0 : ∀ u ≤ 0, F u = F 0) (h1 : ∀ u ≥ 1, F u = F 1) {η ζ : ℝ}
    (hcol : IsCollared F η ζ) :
    ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧
      IsotopyExtension.IsAmbientIsotopyRel ∅ H ∧
      (∀ u x,
        x ∉ Ioo ρ ((F 0).width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ ((F 0).height - ρ)) →
          H u x = x) ∧
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (H 1 q.1, fderiv ℝ (H 1) q.1 q.2)) ''
        (F 0).orientedCarrier = (F 1).orientedCarrier ∧
      ∀ u, ∃ s, (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (H u q.1, fderiv ℝ (H u) q.1 q.2)) ''
        (F 0).orientedCarrier = (F s).orientedCarrier := by
  obtain ⟨R, ε, ρ₀, hε, hε2, hρ₀, hR, hFR, hR0, hR1, hrig, hzarc, hzcirc, -⟩ :=
    exists_rigid_collar_family hF hE h0 h1 hcol
  obtain ⟨m, hm, hmargin⟩ := exists_family_margin hR hR0 hR1
  have hw : (R 0).width = (F 0).width := (hFR 0).width_eq.symm
  have hh : (R 0).height = (F 0).height := (hFR 0).height_eq.symm
  rw [hw] at hmargin
  set ρ := min m ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min hm hρ₀)
  have hρm : 2 * ρ ≤ m := by linarith [min_le_left m ρ₀]
  have hρρ : 2 * ρ ≤ ρ₀ := by linarith [min_le_right m ρ₀]
  -- the cut-off function
  obtain ⟨P₁, hP₁, hP₁1, hP₁0⟩ := exists_contDiff_plateau (2 * ρ) ((F 0).width - 2 * ρ) hρ
  obtain ⟨P₂, hP₂, hP₂1, hP₂0⟩ := exists_contDiff_plateau (-1 + 2 * ρ) (1 - 2 * ρ) hρ
  obtain ⟨P₃, hP₃, hP₃1, hP₃0⟩ := exists_contDiff_plateau (2 * ρ) ((F 0).height - 2 * ρ) hρ
  have hlam1 : ∀ p : ℝ × ℝ × ℝ, m < p.1 → p.1 < (F 0).width - m → -1 + m < p.2.1 →
      p.2.1 < 1 - m → ρ₀ ≤ p.2.2 → p.2.2 ≤ (F 0).height - ρ₀ →
        P₁ p.1 * P₂ p.2.1 * P₃ p.2.2 = 1 := by
    intro p a1 a2 a3 a4 a5 a6
    rw [hP₁1 _ ⟨by linarith, by linarith⟩, hP₂1 _ ⟨by linarith, by linarith⟩,
      hP₃1 _ ⟨by linarith, by linarith⟩]
    norm_num
  have hlam0 : ∀ p : ℝ × ℝ × ℝ,
      p ∉ Ioo ρ ((F 0).width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ ((F 0).height - ρ)) →
        P₁ p.1 * P₂ p.2.1 * P₃ p.2.2 = 0 := by
    intro p hp
    by_contra h
    simp only [mul_eq_zero, not_or] at h
    refine hp ⟨?_, ?_, ?_⟩
    · by_contra h1
      exact h.1.1 (hP₁0 _ fun h2 => h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    · by_contra h1
      exact h.1.2 (hP₂0 _ fun h2 => h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    · by_contra h1
      exact h.2 (hP₃0 _ fun h2 => h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
  obtain ⟨H, hH, hfz, -, -, hcarry, hstage⟩ :=
    IsotopyExtension.exists_isAmbientIsotopyRel_through_family
      (familyDomain (a := a) (c := c)) (familyCurve R) hR.contDiff_familyCurve
      (fun s₀ => by
        refine isCompact_iUnion ?_
        rintro (i | j)
        · exact isCompact_Icc.image ((R s₀).arc_contDiff i).continuous
        · have : familyCurve R (Sum.inr j) s₀ '' familyDomain (a := a) (c := c) (Sum.inr j) =
              range ((R s₀).circle j) := image_univ
          rw [this]
          exact ((R s₀).circle_periodic j).compact_of_continuous one_ne_zero
            ((R s₀).circle_contDiff j).continuous)
      (by
        rintro s₀ (i | j) t₁ ht₁ ε' hε'
        · obtain ⟨U, hU, hUarc, hUcirc⟩ := (R s₀).arc_separated i ht₁ hε'
          refine ⟨U, hU, ?_⟩
          rintro (i' | j') t' ht' hmem
          · obtain ⟨rfl, hlt⟩ := hUarc i' t' ht' hmem
            exact ⟨t', hlt, fun s => rfl⟩
          · exact absurd hmem (hUcirc j' t')
        · obtain ⟨U, hU, hUarc, hUcirc⟩ := (R s₀).circle_separated j t₁ hε'
          refine ⟨U, hU, ?_⟩
          rintro (i' | j') t' ht' hmem
          · exact absurd hmem (hUarc i' t' ht')
          · obtain ⟨rfl, n, hlt⟩ := hUcirc j' t' hmem
            exact ⟨t' - n, hlt, fun s => by
              simpa [familyCurve] using (R s).circle_add_int j' (t' - n) n⟩)
      (by
        rintro s₀ (i | j) t₁ ht₁
        · exact (R s₀).arc_deriv_ne_zero i t₁ ht₁
        · exact (R s₀).circle_deriv_ne_zero j t₁)
      (lam := fun p => P₁ p.1 * P₂ p.2.1 * P₃ p.2.2)
      (((hP₁.comp contDiff_fst).mul (hP₂.comp (contDiff_fst.comp contDiff_snd))).mul
        (hP₃.comp (contDiff_snd.comp contDiff_snd)))
      (by
        rintro s₀ (i | j) t ht hne s
        · by_cases hmid : t ∈ Icc ε (1 - ε)
          · obtain ⟨x1, x2, y1, y2⟩ := hmargin s₀ (Sum.inl i) t ht
            obtain ⟨z1, z2⟩ := hzarc s₀ i t hmid
            exact absurd (hlam1 _ x1 x2 y1 y2 z1 z2) hne
          · rw [mem_Icc, not_and_or, not_le, not_le] at hmid
            have ht' := hmid.imp le_of_lt le_of_lt
            exact (hrig s i t ht').trans (hrig s₀ i t ht').symm
        · obtain ⟨x1, x2, y1, y2⟩ := hmargin s₀ (Sum.inr j) t ht
          obtain ⟨z1, z2⟩ := hzcirc s₀ j t
          exact absurd (hlam1 _ x1 x2 y1 y2 z1 z2) hne)
  have hoff : ∀ u x,
      x ∉ Ioo ρ ((F 0).width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ ((F 0).height - ρ)) →
        H u x = x := fun u x hx => hfz u x (hlam0 x hx)
  have hB : IsotopyExtension.IsAmbientIsotopyRel (closedBox (R 0).width (R 0).height) H := by
    refine hH.of_fixed_off hoff ?_
    rw [interior_closedBox, hw, hh]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have key : ∀ u s, (∀ i, ∀ t ∈ familyDomain (a := a) (c := c) i,
      H u (familyCurve R i 0 t) = familyCurve R i s t) →
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (H u q.1, fderiv ℝ (H u) q.1 q.2)) ''
        (F 0).orientedCarrier = (F s).orientedCarrier := by
    intro u s h
    have hT : ((R 0).stageImage H hB u).IsReparam (R s) :=
      isReparam_of_eqOn (hR.width_eq 0 s) (hR.height_eq 0 s)
        (fun i t ht => (h (Sum.inl i) t ht).symm) fun j t => (h (Sum.inr j) t (mem_univ t)).symm
    rw [← (hFR 0).orientedCarrier_eq, ← (hFR s).orientedCarrier_eq, hT.orientedCarrier_eq,
      orientedCarrier_stageImage]
  exact ⟨H, ρ, hρ, hH, hoff, key 1 1 hcarry, fun u => (hstage u).imp fun s hs => key u s hs⟩

end TangleB
