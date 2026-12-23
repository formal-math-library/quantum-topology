/-
A tube changed over an arc of its circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Periodic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem

/-!
# Tubes changed over an arc

A map which agrees with a tube near the ends of an arc replaces the tube over this arc.

## Main results

* `Links5.Cerf.exists_splice`: maps of the period `2π`.
* `Links5.Cerf.exists_isTubeSystem_splice`: tubes.
-/

open Set Filter Function HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- Maps of the period `2π` which agree beyond an arc agree near all points beyond it. -/
theorem eventuallyEq_of_periodic {α : Type*} {P Q : ℝ × ℂ → α}
    (hP : ∀ t w, P (t + 2 * π, w) = P (t, w)) (hQ : ∀ t w, Q (t + 2 * π, w) = Q (t, w)) {b : ℝ}
    (hb : b ≤ π) (h : ∀ t w, b ≤ |t| → |t| ≤ π → P (t, w) = Q (t, w)) {p : ℝ × ℂ}
    (hp : Real.cos p.1 < Real.cos b) : P =ᶠ[𝓝 p] Q := by
  filter_upwards [(Real.continuous_cos.comp continuous_fst).continuousAt.eventually_lt
    continuousAt_const hp] with q hq
  obtain ⟨s, k, hs, e⟩ := exists_eq_add_int q.1
  have hs' : |s| ≤ π := abs_le.2 ⟨hs.1.le, hs.2⟩
  rw [show q = (s + k * (2 * π), q.2) from Prod.ext e rfl, apply_add_int hP, apply_add_int hQ]
  refine h s _ (le_of_not_gt fun h' => ?_) hs'
  rw [comp_apply, e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs s] at hq
  exact hq.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) hb h'.le)

/-- A map which agrees near the ends of an arc with a map of the period `2π` replaces it over the
arc. -/
theorem exists_splice {α : Type*} {P F : ℝ × ℂ → α} (hP : ∀ t w, P (t + 2 * π, w) = P (t, w))
    {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ π)
    (he : ∀ t w, b ≤ |t| → |t| < a → F (t, w) = P (t, w)) :
    ∃ Q : ℝ × ℂ → α, (∀ t w, Q (t + 2 * π, w) = Q (t, w)) ∧
      (∀ t w, |t| < a → Q (t, w) = F (t, w)) ∧
      (∀ t w, b ≤ |t| → |t| ≤ π → Q (t, w) = P (t, w)) ∧
      ∀ p : ℝ × ℂ, (∃ n : ℤ, |p.1 - n * (2 * π)| < a ∧
        Q =ᶠ[𝓝 p] fun q => F (q.1 - n * (2 * π), q.2)) ∨ Q =ᶠ[𝓝 p] P := by
  classical
  set f : ℝ × ℂ → α := fun p => if |p.1| < a then F p else P p
  have hf : ∀ t w, |t| < a → f (t, w) = F (t, w) := fun t w h => if_pos h
  have hf' : ∀ t w, b ≤ |t| → f (t, w) = P (t, w) := fun t w h => by
    by_cases h' : |t| < a
    · rw [hf t w h', he t w h h']
    · exact if_neg h'
  have hrep : ∀ {t : ℝ}, t ∈ Ioc (-π) π → ∀ (n : ℤ) w,
      periodize f (t + n * (2 * π), w) = f (t, w) := fun ht n w => periodize_eq _ n ht w
  have hI : ∀ {t : ℝ}, |t| < a → t ∈ Ioc (-π) π := fun {t} h =>
    ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  have hfP : ∀ t w, b ≤ |t| → |t| ≤ π → periodize f (t, w) = P (t, w) := fun t w ht ht' => by
    obtain ⟨s, n, hs, e⟩ := exists_eq_add_int t
    rw [e, hrep hs, apply_add_int hP]
    refine hf' s w (le_of_not_gt fun h => ?_)
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s) ht' (h.trans_le ht)
    rw [Real.cos_abs, Real.cos_abs, e, Real.cos_add_int_mul_two_pi] at h1
    exact h1.false
  refine ⟨periodize f, periodize_add f, fun t w ht => ?_, hfP, fun p => ?_⟩
  · have h := hrep (hI ht) 0 w
    rw [Int.cast_zero, zero_mul, add_zero] at h
    rw [h, hf t w ht]
  · obtain ⟨t, n, ht, e⟩ := exists_eq_add_int p.1
    by_cases hta : |t| < a
    · have hc : Continuous fun q : ℝ × ℂ => |q.1 - n * (2 * π)| :=
        (continuous_fst.sub continuous_const).abs
      have h0 : |p.1 - n * (2 * π)| < a := by rwa [e, add_sub_cancel_right]
      refine .inl ⟨n, h0, ?_⟩
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with q hq
      have h := hrep (hI hq) n q.2
      rw [sub_add_cancel] at h
      exact h.trans (hf _ _ hq)
    · refine .inr (eventuallyEq_of_periodic (periodize_add f) hP (by linarith) hfP ?_)
      rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs t]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hb (abs_le.2 ⟨ht.1.le, ht.2⟩)
        (hab.trans_le (not_lt.1 hta))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {m : ℕ}
  {S : Set M} {T : Fin m → ℝ × ℂ → M}

/-- **An embedding which agrees with a tube near the ends of an arc of its circle, and is off the
other tubes and the rest of this one, replaces the tube over the arc.** -/
theorem exists_isTubeSystem_splice (hT : IsTubeSystem S T) (i : Fin m) {F : ℝ × ℂ → M} {a b : ℝ}
    (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ π)
    (hF : ∀ t w, |t| < a → ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ F (t, w) ∧
      Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) F (t, w)) ∧ F (t, w) ∈ S)
    (hFi : ∀ t w s z, |t| < a → |s| < a → F (t, w) = F (s, z) → t = s ∧ w = z)
    (he : ∀ t w, b ≤ |t| → |t| < a → F (t, w) = T i (t, w))
    (hoff : ∀ t w s z, |t| < b → a ≤ |s| → |s| ≤ π → F (t, w) ≠ T i (s, z))
    (hne : ∀ k, k ≠ i → ∀ t w p, |t| < b → F (t, w) ≠ T k p) :
    ∃ Q : ℝ × ℂ → M, IsTubeSystem S (update T i Q) ∧ (∀ t w, |t| < a → Q (t, w) = F (t, w)) ∧
      ∀ t w, b ≤ |t| → |t| ≤ π → Q (t, w) = T i (t, w) := by
  obtain ⟨Q, hQp, hQF, hQT, hQ⟩ := exists_splice (hT.periodic i) hb hab ha he
  have hloc : ∀ p, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ Q p ∧
      Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) Q p) ∧ Q p ∈ S := fun p => by
    rcases hQ p with ⟨n, hn, e⟩ | e
    · set Ψ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1 - n * (2 * π), q.2)
      have hΨ : ContDiff ℝ ∞ Ψ := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      have hd : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
        (hasFDerivAt_fst.sub_const _).prodMk hasFDerivAt_snd
      obtain ⟨h1, h2, h3⟩ := hF _ p.2 hn
      have hm := contMDiff_prod_of_contDiff hΨ
      refine ⟨(h1.comp p (hm p)).congr_of_eventuallyEq e, ?_, by rwa [e.self_of_nhds]⟩
      rw [e.mfderiv_eq, show (fun q : ℝ × ℂ => F (q.1 - n * (2 * π), q.2)) = F ∘ Ψ from rfl,
        mfderiv_comp p (h1.mdifferentiableAt (by simp)) (hm.mdifferentiable (by simp) p),
        mfderiv_prod_eq_fderiv, hd.fderiv]
      exact h2
    · exact ⟨(hT.contMDiff i p).congr_of_eventuallyEq e, by
        rw [e.mfderiv_eq]; exact hT.mfderiv_injective i p, by
        rw [e.self_of_nhds]; exact hT.mem i p⟩
  -- the values of the new tube
  have hval : ∀ s w, ∃ (t : ℝ) (n : ℤ), |t| ≤ π ∧ s = t + n * (2 * π) ∧ Q (s, w) = Q (t, w) :=
    fun s w => by
      obtain ⟨t, n, ht, e⟩ := exists_eq_add_int s
      exact ⟨t, n, abs_le.2 ⟨ht.1.le, ht.2⟩, e, by rw [e, apply_add_int hQp]⟩
  have hdis : ∀ k, k ≠ i → ∀ p q, Q p ≠ T k q := fun k hk ⟨s, w⟩ q e => by
    obtain ⟨t, n, ht, -, e'⟩ := hval s w
    rw [e'] at e
    rcases lt_or_ge |t| b with h | h
    · rw [hQF t w (h.trans hab)] at e
      exact hne k hk t w q h e
    · rw [hQT t w h ht] at e
      exact hk (hT.injective i k _ _ _ _ e).1.symm
  have hinj : ∀ s w s' w', Q (s, w) = Q (s', w') → w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * π) := by
    intro s w s' w' e
    obtain ⟨t, n, ht, hs, e₁⟩ := hval s w
    obtain ⟨t', n', ht', hs', e₂⟩ := hval s' w'
    rw [e₁, e₂] at e
    have key : w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
      rcases lt_or_ge |t| a with h | h <;> rcases lt_or_ge |t'| a with h' | h'
      · rw [hQF t w h, hQF t' w' h'] at e
        obtain ⟨rfl, rfl⟩ := hFi t w t' w' h h' e
        exact ⟨rfl, 0, by simp⟩
      · rw [hQT t' w' (hab.le.trans h') ht'] at e
        rcases lt_or_ge |t| b with hb | hb
        · rw [hQF t w h] at e
          exact absurd e (hoff t w t' w' hb h' ht')
        · rw [hQT t w hb ht] at e
          exact (hT.injective i i _ _ _ _ e).2
      · rw [hQT t w (hab.le.trans h) ht] at e
        rcases lt_or_ge |t'| b with hb | hb
        · rw [hQF t' w' h'] at e
          exact absurd e.symm (hoff t' w' t w hb h ht)
        · rw [hQT t' w' hb ht'] at e
          exact (hT.injective i i _ _ _ _ e).2
      · rw [hQT t w (hab.le.trans h) ht, hQT t' w' (hab.le.trans h') ht'] at e
        exact (hT.injective i i _ _ _ _ e).2
    obtain ⟨hw, k, hk⟩ := key
    exact ⟨hw, k + n - n', by rw [hs, hs']; push_cast; linarith⟩
  refine ⟨Q, ⟨fun k => ?_, fun k => ?_, fun k p => ?_, fun k l s t w z e => ?_, fun k p => ?_⟩,
    hQF, hQT⟩
  · rcases eq_or_ne k i with rfl | hk
    · rw [update_self]
      exact fun p => (hloc p).1
    · rw [update_of_ne hk]
      exact hT.contMDiff k
  · rcases eq_or_ne k i with rfl | hk
    · rw [update_self]
      exact hQp
    · rw [update_of_ne hk]
      exact hT.periodic k
  · rcases eq_or_ne k i with rfl | hk
    · rw [update_self]
      exact (hloc p).2.1
    · rw [update_of_ne hk]
      exact hT.mfderiv_injective k p
  · rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
    · rw [update_self] at e
      exact ⟨rfl, hinj _ _ _ _ e⟩
    · rw [update_self, update_of_ne hl] at e
      exact absurd e (hdis l hl _ _)
    · rw [update_of_ne hk] at e
      exact hT.injective _ _ _ _ _ _ e
    · rcases eq_or_ne l i with rfl | hl'
      · rw [update_self, update_of_ne hk] at e
        exact absurd e.symm (hdis k hk _ _)
      · rw [update_of_ne hk, update_of_ne hl'] at e
        exact hT.injective _ _ _ _ _ _ e
  · rcases eq_or_ne k i with rfl | hk
    · rw [update_self]
      exact (hloc p).2.2
    · rw [update_of_ne hk]
      exact hT.mem k p

end Links5.Cerf
