import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension

/-!
# Changes of parameter with a prescribed piece

An increasing function on an interval shorter than a period that gains less than a period there
is a piece of a change of parameter of the circle.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter

namespace Canon.CircleReparam

/-- A smooth function with positive derivative on an interval of length less than one, growing by
less than one, is near that interval a change of parameter. -/
theorem exists_eventuallyEq {h : ℝ → ℝ} {p q : ℝ} (hs : ContDiff ℝ ∞ h) (hpq : p < q)
    (hq : q < p + 1) (hpos : ∀ t ∈ Icc p q, 0 < deriv h t) (hlt : h q < h p + 1) :
    ∃ φ : CircleReparam, ∀ t ∈ Icc p q, φ.toFun =ᶠ[𝓝 t] h := by
  set g₁ : ℝ → ℝ := fun u => h (u - 1) + 1 with hg₁
  have hg₁s : ContDiff ℝ ∞ g₁ := (hs.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hg₁d : ∀ u, deriv g₁ u = deriv h (u - 1) := fun u => by
    rw [hg₁, deriv_add_const, deriv_comp_sub_const (f := h)]
  obtain ⟨k, hk, hkq, hkp, hkd⟩ := exists_increasing_germs (f := h) (g := g₁) hq isOpen_univ
    (mem_univ q) hs.contDiffOn isOpen_univ (mem_univ (p + 1)) hg₁s.contDiffOn
    (hpos q (right_mem_Icc.2 hpq.le))
    (by rw [hg₁d, add_sub_cancel_right]; exact hpos p (left_mem_Icc.2 hpq.le))
    (by simp only [hg₁, add_sub_cancel_right]; linarith)
  set H : ℝ → ℝ := fun u => if u ≤ q then h u else k u with hH
  set φ : ℝ → ℝ := fun s => H (s - ⌊s - p⌋) + ⌊s - p⌋ with hφ
  have hHq : H =ᶠ[𝓝 q] h := by
    filter_upwards [hkq] with u hu
    simp only [hH]; split_ifs
    exacts [rfl, hu]
  have hHp : ∀ᶠ u in 𝓝 (p + 1), H u = g₁ u := by
    filter_upwards [hkp, Ioi_mem_nhds hq] with u hu huq
    simp only [hH, if_neg (not_le.2 (mem_Ioi.1 huq))]; exact hu
  -- near every parameter the map is a shift of one of the two pieces
  have key : ∀ s₀ : ℝ, ∃ (F : ℝ → ℝ), ContDiff ℝ ∞ F ∧ φ =ᶠ[𝓝 s₀] F ∧ 0 < deriv F s₀ := by
    intro s₀
    set n : ℤ := ⌊s₀ - p⌋
    have h₀ : (n : ℝ) ≤ s₀ - p := Int.floor_le _
    have h₁ : s₀ - p < n + 1 := Int.lt_floor_add_one _
    have hd : ∀ (f : ℝ → ℝ), deriv (fun s => f (s - n) + n) s₀ = deriv f (s₀ - n) := fun f => by
      rw [deriv_add_const, deriv_comp_sub_const (f := f)]
    rcases h₀.lt_or_eq with h₀ | h₀
    · have hfl : ∀ᶠ s in 𝓝 s₀, ⌊s - p⌋ = n := by
        filter_upwards [Ioo_mem_nhds (show p + n < s₀ by linarith)
          (show s₀ < p + n + 1 by linarith)] with s hs
        exact Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hH' : ∃ f, ContDiff ℝ ∞ f ∧ H =ᶠ[𝓝 (s₀ - n)] f ∧ 0 < deriv f (s₀ - n) := by
        rcases lt_trichotomy (s₀ - n) q with hu | hu | hu
        · refine ⟨h, hs, ?_, hpos _ ⟨by linarith, hu.le⟩⟩
          filter_upwards [Iio_mem_nhds hu] with u hu'
          simp only [hH, if_pos (mem_Iio.1 hu').le]
        · exact ⟨h, hs, hu ▸ hHq, hpos _ ⟨by linarith, hu.le⟩⟩
        · refine ⟨k, hk, ?_, hkd _ ⟨hu.le, by linarith⟩⟩
          filter_upwards [Ioi_mem_nhds hu] with u hu'
          simp only [hH, if_neg (not_le.2 (mem_Ioi.1 hu'))]
      obtain ⟨f, hf, hHf, hfd⟩ := hH'
      refine ⟨fun s => f (s - n) + n, (hf.comp (contDiff_id.sub contDiff_const)).add
        contDiff_const, ?_, by rwa [hd]⟩
      filter_upwards [hfl, ((continuous_id.sub continuous_const).tendsto s₀).eventually hHf]
        with s hs hs'
      simp only [hφ, hs]
      exact congrArg (· + (n : ℝ)) hs'
    · refine ⟨fun s => h (s - n) + n, (hs.comp (contDiff_id.sub contDiff_const)).add
        contDiff_const, ?_, by rw [hd]; exact hpos _ ⟨by linarith, by linarith⟩⟩
      have e : s₀ - n + 1 = p + 1 := by linarith
      filter_upwards [Ioo_mem_nhds (show s₀ - 1 < s₀ by linarith) (show s₀ < s₀ + 1 by linarith),
        (((continuous_id.sub continuous_const).add continuous_const).tendsto' s₀ _ e).eventually
          hHp,
        ((continuous_id.sub continuous_const).tendsto' s₀ _ (by linarith : s₀ - (n : ℝ) = p)
          ).eventually (Iio_mem_nhds hpq)] with s hs hs' hs''
      rcases lt_or_ge s s₀ with hlt | hge
      · have hf : ⌊s - p⌋ = n - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
        simp only [hφ, hf]
        push_cast
        rw [show s - ((n : ℝ) - 1) = s - n + 1 by ring]
        simp only [Pi.add_apply, Pi.sub_apply, id] at hs'
        rw [hs', hg₁]
        simp only [add_sub_cancel_right]
        ring
      · have hf : ⌊s - p⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hs.2]⟩
        simp only [hφ, hf, hH]
        rw [if_pos (mem_Iio.1 hs'').le]
  refine ⟨⟨φ, contDiff_iff_contDiffAt.2 fun s => ?_, fun s => ?_, fun s => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨F, hF, he, -⟩ := key s
    exact hF.contDiffAt.congr_of_eventuallyEq he
  · obtain ⟨F, -, he, hd⟩ := key s
    rwa [he.deriv_eq]
  · simp only [hφ, show s + 1 - p = s - p + 1 by ring, Int.floor_add_one]
    push_cast
    rw [show s + 1 - (↑⌊s - p⌋ + 1) = s - ↑⌊s - p⌋ by ring]
    ring
  · show φ =ᶠ[𝓝 t] h
    rcases ht.1.eq_or_lt with e | hlt
    · subst e
      have hfl0 : ⌊p - p⌋ = 0 := by simp
      filter_upwards [Ioo_mem_nhds (show p - 1 < p by linarith) hpq,
        ((continuous_id.add continuous_const).tendsto' p _ rfl).eventually hHp] with s hs hs'
      rcases lt_or_ge s p with hs₀ | hs₀
      · have hf : ⌊s - p⌋ = -1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
        simp only [hφ, hf]
        push_cast
        rw [sub_neg_eq_add]
        simp only [Pi.add_apply, id] at hs'
        rw [hs', hg₁]
        simp
      · have hf : ⌊s - p⌋ = 0 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith, by push_cast; linarith [hs.2]⟩
        simp [hφ, hf, hH, if_pos hs.2.le]
    · filter_upwards [Ioo_mem_nhds hlt (show t < p + 1 by linarith [ht.2]),
        (show H =ᶠ[𝓝 t] h by
          rcases ht.2.eq_or_lt with e | hlt'
          · exact e ▸ hHq
          · filter_upwards [Iio_mem_nhds hlt'] with u hu
            simp only [hH, if_pos (mem_Iio.1 hu).le])] with s hs hs'
      have hf : ⌊s - p⌋ = 0 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩
      simp [hφ, hf, hs']

end Canon.CircleReparam

end
