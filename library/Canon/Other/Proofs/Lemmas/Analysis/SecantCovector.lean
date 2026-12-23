import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# A continuous covector positive on the short secants of a periodic curve

If at every time some covector kills a given nonzero periodic vector, is positive on another one
and bounded below by a positive number on the nearby right derivatives of a curve, periodic up to a
translation, then one continuous periodic family of covectors does all of this with uniform bounds
for all short secants.

## Main results

* `Canon.exists_periodic_covector`.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- A function with right derivative at least `c` grows at least at that rate. -/
theorem mul_le_sub_of_deriv_right_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (h : ∀ x ∈ Ico a b, c ≤ f' x) : c * (b - a) ≤ f b - f a := by
  have := image_le_of_deriv_right_le_deriv_boundary (f := fun x => c * (x - a))
    (f' := fun _ => c) (a := a) (b := b) (B := fun x => f x - f a) (B' := f')
    (by fun_prop) (fun x _ => by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul c).hasDerivWithinAt)
    (by simp) (hf.sub continuousOn_const) (fun x hx => (hf' x hx).sub_const _) h
    (right_mem_Icc.2 hab)
  simpa using this

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F D G m : ℝ → V} {B : ℝ}

/-- Covectors that exist pointwise and are positive on the nearby right derivatives can be chosen
as a continuous periodic family that is uniformly positive on the short secants. -/
theorem exists_periodic_covector (hF : Continuous F)
    (hD : ∀ s, HasDerivWithinAt F (D s) (Ici s) s) (hDp : ∀ s, D (s + 1) = D s)
    (hB : ∀ s, ‖D s‖ ≤ B) (hG : Continuous G) (hGp : ∀ t, G (t + 1) = G t)
    (hG0 : ∀ t, G t ≠ 0) (hm : Continuous m) (hmp : ∀ t, m (t + 1) = m t)
    (hloc : ∀ t, ∃ ψ : V →L[ℝ] ℝ, ψ (G t) = 0 ∧ 0 < ψ (m t) ∧
      ∃ c > 0, ∀ᶠ s in 𝓝 t, c ≤ ψ (D s)) :
    ∃ φ : ℝ → V →L[ℝ] ℝ, Continuous φ ∧ (∀ t, φ (t + 1) = φ t) ∧ (∀ t, φ t (G t) = 0) ∧
      (∀ t, 0 < φ t (m t)) ∧ ∃ c > 0, ∃ h₀ > 0, ∀ t, ∀ h ∈ Ioc 0 h₀,
        c * h ≤ φ t (F (t + h) - F t) ∧ ‖F (t + h) - F t‖ ≤ B * h := by
  let P : ℝ → Set (V →L[ℝ] ℝ) := fun t =>
    {φ | φ (G t) = 0 ∧ 0 < φ (m t) ∧ ∃ c > 0, ∀ᶠ s in 𝓝 t, c ≤ φ (D s)}
  have hPp : Function.Periodic P 1 := fun t => by
    have he : ∀ (φ : V →L[ℝ] ℝ) c,
        (∀ᶠ s in 𝓝 (t + 1), c ≤ φ (D s)) ↔ ∀ᶠ s in 𝓝 t, c ≤ φ (D s) := fun φ c => by
      rw [← map_add_right_nhds (G := ℝ) 1 t, eventually_map]
      simp only [hDp]
    simp only [P, hGp, hmp, he]
  let S : AddCircle (1 : ℝ) → Set (V →L[ℝ] ℝ) := hPp.lift
  have hS : ∀ t : ℝ, S (t : AddCircle (1 : ℝ)) = P t := hPp.lift_coe
  have hconv : ∀ q, Convex ℝ (S q) := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H t =>
      rw [show S (t : AddCircle (1 : ℝ)) = P t from hS t]
      rintro φ ⟨hφ, hφ', c, hc, hcs⟩ ψ ⟨hψ, hψ', d, hd, hds⟩ a b ha hb hab
      refine ⟨by simp [hφ, hψ], ?_, a * c + b * d, ?_, ?_⟩
      · exact convex_Ioi (0 : ℝ) hφ' hψ' ha hb hab
      · exact convex_Ioi (0 : ℝ) hc hd ha hb hab
      · filter_upwards [hcs, hds] with s h1 h2
        simpa using add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local hconv fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H t₀ =>
      obtain ⟨ψ, hψG, hψm, c, hc, hev⟩ := hloc t₀
      obtain ⟨ρ, hρ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hG0 t₀)
      let χ : ℝ → V →L[ℝ] ℝ := fun t => ψ - (ψ (G t) / ρ (G t)) • ρ
      have hχ₀ : χ t₀ = ψ := by simp [χ, hψG]
      have hρ' : ∀ᶠ t in 𝓝 t₀, ρ (G t) ≠ 0 :=
        (ρ.continuous.comp hG).continuousAt.eventually_ne (by simp [hρ])
      have hcont : ∀ t, ρ (G t) ≠ 0 → ContinuousAt χ t := fun t ht =>
        continuousAt_const.sub ((((ψ.continuous.comp hG).continuousAt).div
          (ρ.continuous.comp hG).continuousAt ht).smul continuousAt_const)
      have hchi := hcont t₀ (by simp [hρ])
      have hm0 : ∀ᶠ t in 𝓝 t₀, 0 < χ t (m t) :=
        (hchi.clm_apply hm.continuousAt).eventually (Ioi_mem_nhds (by simpa [hχ₀] using hψm))
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
      have hc0 : ∀ᶠ t in 𝓝 t₀, ∀ᶠ s in 𝓝 t, c / 2 ≤ χ t (D s) := by
        have hnorm : ∀ᶠ t in 𝓝 t₀, ‖χ t - ψ‖ * B < c / 2 := by
          have h' : ContinuousAt (fun t => ‖χ t - ψ‖ * B) t₀ :=
            (hchi.sub continuousAt_const).norm.mul continuousAt_const
          have : Tendsto (fun t => ‖χ t - ψ‖ * B) (𝓝 t₀) (𝓝 0) := by
            simpa [hχ₀] using h'.tendsto
          exact this.eventually (Iio_mem_nhds (half_pos hc))
        filter_upwards [hnorm, hev.eventually_nhds] with t ht hs
        filter_upwards [hs] with s hs
        have := ((χ t - ψ).le_opNorm (D s)).trans (mul_le_mul_of_nonneg_left (hB s) (norm_nonneg _))
        rw [Real.norm_eq_abs, sub_apply] at this
        linarith [(abs_le.1 this).1]
      let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t₀ - 1 / 2)
      have ht₀ : t₀ ∈ e.source := show t₀ ∈ Ioo _ _ by constructor <;> linarith
      obtain ⟨U, hU, hUo, hU₀⟩ := eventually_nhds_iff.1 ((hρ'.and (hm0.and hc0)).and
        (e.open_source.eventually_mem ht₀))
      refine ⟨e '' U, (e.isOpen_image_of_subset_source hUo fun t ht => (hU t ht).2).mem_nhds
        ⟨t₀, hU₀, rfl⟩, χ ∘ e.symm, ?_, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        refine ((hcont _ ?_).comp_continuousWithinAt
          (e.continuousAt_symm (e.map_source (hU t ht).2)).continuousWithinAt)
        rw [e.left_inv (hU t ht).2]
        exact (hU t ht).1.1
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hU t ht
        rw [Function.comp_apply, e.left_inv h4, show S (e t) = P t from hS t]
        exact ⟨by simp [χ, h1], h2, c / 2, half_pos hc, h3⟩
  let φ : ℝ → V →L[ℝ] ℝ := fun t => g (t : AddCircle (1 : ℝ))
  have hφc : Continuous φ := g.continuous.comp continuous_quotient_mk'
  have hφP : ∀ t, φ t ∈ P t := fun t => hS t ▸ hg (t : AddCircle (1 : ℝ))
  have hφp : ∀ t, φ (t + 1) = φ t := fun t => by simp [φ]
  refine ⟨φ, hφc, hφp, fun t => (hφP t).1, fun t => (hφP t).2.1, ?_⟩
  -- uniform bounds on one period
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hunif : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t), c ≤ φ p.1 (D p.2) := by
    intro t _
    obtain ⟨-, -, c, hc, hev⟩ := hφP t
    refine ⟨c / 2, half_pos hc, ?_⟩
    have hnorm : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t), ‖φ p.1 - φ t‖ * B < c / 2 := by
      have h' : Continuous fun p : ℝ × ℝ => ‖φ p.1 - φ t‖ * B := by fun_prop
      have : Tendsto (fun p : ℝ × ℝ => ‖φ p.1 - φ t‖ * B) (𝓝 (t, t)) (𝓝 0) := by
        simpa using h'.tendsto (t, t)
      exact this.eventually (Iio_mem_nhds (half_pos hc))
    filter_upwards [hnorm, (continuous_snd.tendsto (t, t)).eventually hev] with p hp hs
    have := ((φ p.1 - φ t).le_opNorm (D p.2)).trans
      (mul_le_mul_of_nonneg_left (hB p.2) (norm_nonneg _))
    rw [Real.norm_eq_abs, sub_apply] at this
    linarith [(abs_le.1 this).1]
  choose! c hc hev using hunif
  have hballs : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∀ a b, |a - t| < r → |b - t| < r →
      c t ≤ φ a (D b) := fun t ht => by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev t ht)
    exact ⟨r, hr, fun a b ha hb => hball (y := (a, b)) (max_lt ha hb)⟩
  choose! r hr hball using hballs
  obtain ⟨W, hW, hcover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun t => Metric.ball t (r t / 2)) fun t ht => Metric.ball_mem_nhds t (half_pos (hr t ht))
  obtain ⟨w₀, hw₀, -⟩ := mem_iUnion₂.1 (hcover (left_mem_Icc.2 zero_le_one))
  set C := W.inf' ⟨w₀, hw₀⟩ c
  set h₀ := W.inf' ⟨w₀, hw₀⟩ fun t => r t / 2
  have hC : 0 < C := (Finset.lt_inf'_iff _).2 fun w hw => hc w (hW w hw)
  have hh₀ : 0 < h₀ := (Finset.lt_inf'_iff _).2 fun w hw => half_pos (hr w (hW w hw))
  refine ⟨C, hC, h₀, hh₀, fun t h hh => ⟨?_, ?_⟩⟩
  · obtain ⟨n, t', ht', rfl⟩ : ∃ n : ℤ, ∃ t' ∈ Icc (0 : ℝ) 1, t = t' + n :=
      ⟨⌊t⌋, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        (Int.fract_add_floor t).symm⟩
    obtain ⟨w, hw, hwt⟩ := mem_iUnion₂.1 (hcover ht')
    rw [Metric.mem_ball, Real.dist_eq] at hwt
    have hDn : ∀ s, D (s + n) = D s := fun s => by
      simpa using (show Function.Periodic D 1 from hDp).int_mul n s
    have hφn : φ (t' + n) = φ t' := by
      simpa using (show Function.Periodic φ 1 from hφp).int_mul n t'
    have key := mul_le_sub_of_deriv_right_ge (f := fun s => φ t' (F s))
      (f' := fun s => φ t' (D s)) (c := C) (le_add_of_nonneg_right hh.1.le)
      ((φ t').continuous.comp hF).continuousOn
      (fun s _ => (φ t').hasFDerivAt.comp_hasDerivWithinAt s (hD s)) (fun s hs => ?_)
      (a := t' + n) (b := t' + n + h)
    · rw [hφn, map_sub]
      simpa using key
    · have hs' : |s - n - w| < r w := by
        have h2 : h₀ ≤ r w / 2 := Finset.inf'_le _ hw
        obtain ⟨ha, hb⟩ := abs_lt.1 hwt
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2, hh.2]
      have := hball w (hW w hw) t' (s - n) (hwt.trans (half_lt_self (hr w (hW w hw)))) hs'
      rw [← hDn (s - n), sub_add_cancel] at this
      exact (Finset.inf'_le _ hw).trans this
  · simpa using norm_image_sub_le_of_norm_deriv_right_le_segment (f := F) (f' := D) (C := B)
      hF.continuousOn (fun s _ => hD s) (fun s _ => hB s) (t + h)
      (right_mem_Icc.2 (le_add_of_nonneg_right hh.1.le))

end Canon

end
