/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Path

/-!
# The singular disc of two homotopic paths

Two paths which are homotopic relative to their ends span a singular disc: the upper half of the
circle follows the first path and the lower half the second.  When both paths are simple and meet
at their common ends only, the disc is injective on the circle.

## Main statements

* `Skein.MullerBasisProof.exists_spanning_disc`: the singular disc.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Skein.MullerBasisProof

variable {X : Type*} [TopologicalSpace X]

/-- **The singular disc of two homotopic paths.**  Simple paths which are homotopic relative to
the ends and meet at the ends only span a singular disc which is injective on the circle and
carries the circle onto their union. -/
theorem exists_spanning_disc {g₀ g₁ : C(I, X)} (hh : g₀.HomotopicRel g₁ {0, 1})
    (h₀ : Function.Injective g₀) (h₁ : Function.Injective g₁)
    (hmeet : ∀ s t, g₀ s = g₁ t → s = 0 ∨ s = 1) :
    ∃ Φ : ℂ → X, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (sphere 0 1) ∧
      Φ '' sphere 0 1 = range g₀ ∪ range g₁ := by
  obtain ⟨H⟩ := hh
  have hfix : ∀ (u : I) (e : I), e = 0 ∨ e = 1 → H (u, e) = g₀ e := fun u e he => H.eq_fst u he
  -- the place in the square
  set top : ℂ → ℝ := fun z => √(1 - z.re ^ 2) with htop
  set τ : ℂ → I := fun z => projIcc 0 1 zero_le_one ((z.re + 1) / 2) with hτ
  set sel : ℂ → I := fun z => projIcc 0 1 zero_le_one ((top z - z.im) / (2 * top z)) with hsel
  set Φ : ℂ → X := fun z => H (sel z, τ z) with hΦ
  have hτval : ∀ z ∈ closedBall (0 : ℂ) 1, (τ z : ℝ) = (z.re + 1) / 2 := fun z hz => by
    have h := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
    obtain ⟨a, b⟩ := abs_le.1 h
    simp only [hτ]
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hτc : Continuous τ :=
    continuous_projIcc.comp ((Complex.continuous_re.add continuous_const).div_const 2)
  have htopc : Continuous top :=
    Real.continuous_sqrt.comp (continuous_const.sub (Complex.continuous_re.pow 2))
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hz1 : z.re ^ 2 < 1
    · have hpos : 0 < top z := Real.sqrt_pos.2 (by linarith)
      have hselc : ContinuousAt sel z :=
        continuous_projIcc.continuousAt.comp
          ((htopc.sub Complex.continuous_im).continuousAt.div
            (continuous_const.mul htopc).continuousAt (by positivity))
      exact (H.continuous.continuousAt.comp (hselc.prodMk hτc.continuousAt)).continuousWithinAt
    · -- at the two ends the homotopy is constant
      have hle : z.re ^ 2 ≤ 1 := by
        have h := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
        nlinarith [sq_abs z.re, abs_nonneg z.re]
      have he : τ z = 0 ∨ τ z = 1 := by
        have hsq : z.re ^ 2 = 1 := le_antisymm hle (not_lt.1 hz1)
        rcases sq_eq_one_iff.1 hsq with h | h
        · exact Or.inr (Subtype.ext (by rw [hτval z hz, h]; norm_num))
        · exact Or.inl (Subtype.ext (by rw [hτval z hz, h]; norm_num))
      intro V hV
      obtain ⟨V', hV'V, hV'o, hV'z⟩ := mem_nhds_iff.1 hV
      have hline : (univ : Set I) ×ˢ ({τ z} : Set I) ⊆ H ⁻¹' V' := by
        rintro ⟨u, e⟩ ⟨-, rfl⟩
        show H (u, τ z) ∈ V'
        rw [hfix u _ he, ← hfix (sel z) _ he]
        exact hV'z
      obtain ⟨U₁, U₂, -, hU₂, h1, h2, hsub⟩ := generalized_tube_lemma isCompact_univ
        isCompact_singleton (hV'o.preimage H.continuous) hline
      refine Filter.mem_map.2 (mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset ((hU₂.preimage hτc).mem_nhds (h2 rfl)) fun w hw => hV'V ?_))
      exact hsub (mk_mem_prod (h1 (mem_univ _)) hw)
  · intro z hz w hw e
    have hz' := mem_sphere_zero_iff_norm.1 hz
    have hw' := mem_sphere_zero_iff_norm.1 hw
    have key : ∀ v : ℂ, ‖v‖ = 1 → (0 ≤ v.im → v.im = top v ∧ Φ v = g₀ (τ v)) ∧
        (v.im ≤ 0 → v.im = -top v ∧ Φ v = g₁ (τ v)) := by
      intro v hv
      have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
        have := Complex.sq_norm v
        rw [hv, Complex.normSq_apply] at this
        linarith
      have htv : top v = |v.im| := by
        rw [htop]
        simp only
        rw [show 1 - v.re ^ 2 = v.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      have hend : top v = 0 → τ v = 0 ∨ τ v = 1 := by
        intro h0
        rw [htv, abs_eq_zero] at h0
        rw [h0] at hv2
        rcases sq_eq_one_iff.1 (by linarith : v.re ^ 2 = 1) with h | h
        · exact Or.inr (Subtype.ext (by rw [hτval v (sphere_subset_closedBall
            (mem_sphere_zero_iff_norm.2 hv)), h]; norm_num))
        · exact Or.inl (Subtype.ext (by rw [hτval v (sphere_subset_closedBall
            (mem_sphere_zero_iff_norm.2 hv)), h]; norm_num))
      refine ⟨fun h => ⟨by rw [htv, abs_of_nonneg h], ?_⟩,
        fun h => ⟨by rw [htv, abs_of_nonpos h, neg_neg], ?_⟩⟩
      · by_cases h0 : top v = 0
        · exact hfix _ _ (hend h0)
        · show H (sel v, τ v) = g₀ (τ v)
          rw [show sel v = 0 from ?_, H.apply_zero]
          simp only [hsel, htv, abs_of_nonneg h, sub_self, zero_div]
          exact projIcc_left _
      · by_cases h0 : top v = 0
        · show H (sel v, τ v) = g₁ (τ v)
          rw [hfix _ _ (hend h0), ← hfix 1 _ (hend h0), H.apply_one]
        · show H (sel v, τ v) = g₁ (τ v)
          rw [show sel v = 1 from ?_, H.apply_one]
          have h1 : (top v - v.im) / (2 * top v) = 1 := by
            rw [htv, abs_of_nonpos h] at h0 ⊢
            have : v.im ≠ 0 := neg_ne_zero.1 h0
            field_simp
            ring
          simp only [hsel, h1]
          exact projIcc_right _
    have hre : τ z = τ w → z.re = w.re := fun h => by
      have := congrArg (fun u : I => (u : ℝ)) h
      simp only [hτval z (sphere_subset_closedBall hz), hτval w (sphere_subset_closedBall hw)]
        at this
      linarith
    have hcirc : ∀ v : ℂ, τ v = 0 ∨ τ v = 1 → v ∈ sphere (0 : ℂ) 1 → v.im = 0 := by
      intro v hv hvs
      have hv1 := mem_sphere_zero_iff_norm.1 hvs
      have hval := hτval v (sphere_subset_closedBall hvs)
      have h2 := Complex.sq_norm v
      rw [hv1, Complex.normSq_apply] at h2
      rcases hv with h | h <;> rw [h] at hval <;> simp only [Icc.coe_zero, Icc.coe_one] at hval
      · rw [show v.re = -1 by linarith] at h2
        nlinarith
      · rw [show v.re = 1 by linarith] at h2
        nlinarith
    have hcross : ∀ z w : ℂ, z ∈ sphere (0 : ℂ) 1 → w ∈ sphere (0 : ℂ) 1 →
        g₀ (τ z) = g₁ (τ w) → τ z = τ w ∧ z.im = 0 ∧ w.im = 0 := by
      intro z w hzs hws e
      have hz0 := hmeet _ _ e
      have e' : τ z = τ w := h₁ (by
        rw [← e, ← hfix 1 _ hz0, H.apply_one])
      exact ⟨e', hcirc z hz0 hzs, hcirc w (e' ▸ hz0) hws⟩
    rcases le_total 0 z.im with a | a <;> rcases le_total 0 w.im with b | b
    · obtain ⟨ea, fa⟩ := (key z hz').1 a
      obtain ⟨eb, fb⟩ := (key w hw').1 b
      rw [fa, fb] at e
      have h := hre (h₀ e)
      refine Complex.ext h ?_
      rw [ea, eb]
      simp only [htop, h]
    · obtain ⟨-, fa⟩ := (key z hz').1 a
      obtain ⟨-, fb⟩ := (key w hw').2 b
      rw [fa, fb] at e
      obtain ⟨h, h1, h2⟩ := hcross z w hz hw e
      exact Complex.ext (hre h) (h1.trans h2.symm)
    · obtain ⟨-, fa⟩ := (key z hz').2 a
      obtain ⟨-, fb⟩ := (key w hw').1 b
      rw [fa, fb] at e
      obtain ⟨h, h1, h2⟩ := hcross w z hw hz e.symm
      exact Complex.ext (hre h.symm) (h2.trans h1.symm)
    · obtain ⟨ea, fa⟩ := (key z hz').2 a
      obtain ⟨eb, fb⟩ := (key w hw').2 b
      rw [fa, fb] at e
      have h := hre (h₁ e)
      refine Complex.ext h ?_
      rw [ea, eb]
      simp only [htop, h]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := mem_sphere_zero_iff_norm.1 hz
      have hv2 : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.sq_norm z
        rw [hz', Complex.normSq_apply] at this
        linarith
      have htz : top z = |z.im| := by
        rw [htop]
        simp only
        rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      rcases lt_trichotomy z.im 0 with h | h | h
      · refine Or.inr ⟨τ z, ?_⟩
        show _ = H (sel z, τ z)
        rw [show sel z = 1 from ?_, H.apply_one]
        have h1 : (top z - z.im) / (2 * top z) = 1 := by
          rw [htz, abs_of_neg h]
          have := h.ne
          field_simp
          ring
        simp only [hsel, h1]
        exact projIcc_right _
      · refine Or.inl ⟨τ z, ?_⟩
        show _ = H (sel z, τ z)
        rw [show sel z = 0 from ?_, H.apply_zero]
        simp only [hsel, htz, h, abs_zero, mul_zero, div_zero]
        exact projIcc_left _
      · refine Or.inl ⟨τ z, ?_⟩
        show _ = H (sel z, τ z)
        rw [show sel z = 0 from ?_, H.apply_zero]
        simp only [hsel, htz, abs_of_pos h, sub_self, zero_div]
        exact projIcc_left _
    · have hpt : ∀ (u : I) (sgn : ℝ), sgn ^ 2 = 1 →
          ∃ z ∈ sphere (0 : ℂ) 1, τ z = u ∧ z.im = sgn * top z := by
        intro u sgn hs
        have hu := u.2
        set a := 2 * (u : ℝ) - 1 with ha
        have ha2 : a ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        let z : ℂ := ⟨a, sgn * √(1 - a ^ 2)⟩
        have hz : z ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
          simp only [z, mul_pow, hs, one_mul, Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 by linarith)]
          rw [add_sub_cancel, Real.sqrt_one]
        refine ⟨z, hz, Subtype.ext ?_, rfl⟩
        rw [hτval z (sphere_subset_closedBall hz)]
        show (a + 1) / 2 = _
        rw [ha]
        ring
      rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · obtain ⟨z, hz, hu, him⟩ := hpt u 1 (by norm_num)
        refine ⟨z, hz, ?_⟩
        show H (sel z, τ z) = _
        rw [show sel z = 0 from ?_, H.apply_zero, hu]
        simp only [hsel, him, one_mul, sub_self, zero_div]
        exact projIcc_left _
      · obtain ⟨z, hz, hu, him⟩ := hpt u (-1) (by norm_num)
        refine ⟨z, hz, ?_⟩
        show H (sel z, τ z) = _
        by_cases h0 : top z = 0
        · have he : τ z = 0 ∨ τ z = 1 := by
            have him0 : z.im = 0 := by rw [him, h0, mul_zero]
            have h2 := Complex.sq_norm z
            rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply, him0] at h2
            rcases sq_eq_one_iff.1 (show z.re ^ 2 = 1 by linarith) with h | h
            · exact Or.inr (Subtype.ext
                  (by rw [hτval z (sphere_subset_closedBall hz), h]; norm_num))
            · exact Or.inl (Subtype.ext
                  (by rw [hτval z (sphere_subset_closedBall hz), h]; norm_num))
          rw [hfix _ _ he, ← hfix 1 _ he, H.apply_one, hu]
        · rw [show sel z = 1 from ?_, H.apply_one, hu]
          have h1 : (top z - z.im) / (2 * top z) = 1 := by
            rw [him]
            field_simp
            ring
          simp only [hsel, h1]
          exact projIcc_right _

end Skein.MullerBasisProof
