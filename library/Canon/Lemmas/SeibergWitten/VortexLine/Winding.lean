/-
Winding numbers of families of sections on annuli.
-/
import Canon.Lemmas.EulerStructure.Turns
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution
import Canon.Lemmas.Topology.LogPieces

/-!
# Winding numbers in families

A continuous family of functions without zeros on an annulus has one winding number.

## Main results

* `SeibergWitten.VortexLine.exists_hasWinding`: this statement.
* `SeibergWitten.VortexLine.HasWinding.hasTurns`: the number is that of the turns along a circle.
-/

open Complex Set Filter Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- **Sections without zeros** on a family of annuli have one winding number. -/
theorem exists_hasWinding {α : ℝ → ℂ → ℂ} {r r' : ℝ} (hr : 0 < r)
    (hα : ContinuousOn (fun p : ℝ × ℂ => α p.1 p.2) {p | r ≤ ‖p.2‖ ∧ ‖p.2‖ < r'})
    (h0 : ∀ t z, r ≤ ‖z‖ → ‖z‖ < r' → α t z ≠ 0) : ∃ m : ℤ, ∀ t, HasWinding m r r' (α t) := by
  rcases le_or_gt r' r with hrr | hrr
  · exact ⟨0, fun t => ⟨0, continuousOn_const, fun z h1 h2 => absurd (h1.trans_lt h2) hrr.not_gt⟩⟩
  set A : Set (ℝ × ℂ) := univ ×ˢ (re ⁻¹' Ico (Real.log r) (Real.log r'))
  have hA : Convex ℝ A := convex_univ.prod ((convex_Ico _ _).linear_preimage reLm)
  have hmem {p : ℝ × ℂ} : p ∈ A ↔ r ≤ ‖exp p.2‖ ∧ ‖exp p.2‖ < r' := by
    rw [norm_exp, ← Real.log_le_iff_le_exp hr, ← Real.lt_log_iff_exp_lt (hr.trans hrr)]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hA0 : ((0 : ℝ), (Real.log r : ℂ)) ∈ A :=
    ⟨mem_univ _, (ofReal_re _).ge, by simpa using Real.log_lt_log hr hrr⟩
  obtain ⟨l, hl, hle⟩ := exists_continuousOn_log_of_starConvex
    (F := fun p : ℝ × ℂ => α p.1 (exp p.2)) (hA.starConvex hA0) hA0
    (hα.comp (continuous_fst.prodMk (continuous_exp.comp continuous_snd)).continuousOn
      fun p hp => hmem.1 hp) fun p hp => h0 _ _ (hmem.1 hp).1 (hmem.1 hp).2
  have hper {p : ℝ × ℂ} (hp : p ∈ A) : (p.1, p.2 + 2 * Real.pi * I) ∈ A := by
    rw [hmem] at hp ⊢
    rwa [exp_periodic]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ p ∈ A,
      l (p.1, p.2 + 2 * Real.pi * I) = l p + m * (2 * Real.pi * I) := by
    have h1 (p) (hp : p ∈ A) : exp (l (p.1, p.2 + 2 * Real.pi * I)) = exp (l p) := by
      rw [hle _ (hper hp), hle p hp, exp_periodic]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (h1 _ hA0)
    refine ⟨m, fun p hp => ?_⟩
    have := log_sub_log_eq_of_isPreconnected hA.isPreconnected
      (ℓ₁ := fun p : ℝ × ℂ => l (p.1, p.2 + 2 * Real.pi * I)) (ℓ₂ := l)
      (hl.comp (by fun_prop) fun p hp => hper hp) hl h1 hA0 hp
    linear_combination this + hm
  set f : ℝ × ℂ → ℝ := fun p => (l p).im - m * p.2.im
  have hf : ContinuousOn f A := (continuous_im.comp_continuousOn hl).sub (by fun_prop)
  have hf1 {t : ℝ} {w : ℂ} (hw : (t, w) ∈ A) (k : ℤ) :
      f (t, w + k * (2 * Real.pi * I)) = f (t, w) := by
    have hk (k : ℤ) : (t, w + k * (2 * Real.pi * I)) ∈ A := by
      rw [hmem] at hw ⊢
      rwa [exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩]
    have h1 (k : ℤ) : f (t, w + (k + 1 : ℤ) * (2 * Real.pi * I)) =
        f (t, w + k * (2 * Real.pi * I)) := by
      have h2 : w + (k + 1 : ℤ) * (2 * Real.pi * I) =
          w + k * (2 * Real.pi * I) + 2 * Real.pi * I := by
        push_cast
        ring
      have h3 := congrArg im (hm _ (hk k))
      simp only [f]
      rw [h2, h3]
      simp
      ring
    induction k with
    | zero => simp
    | succ k ih => exact (h1 k).trans ih
    | pred k ih => rw [← ih, ← h1, sub_add_cancel]
  refine ⟨m, fun t => ⟨fun z => f (t, log z), fun z hz => ?_, fun z h1 h2 => ?_⟩⟩
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le hz.1)
    have h1 {z' : ℂ} (hz' : z' ≠ 0) : exp (log z + log (z' / z)) = z' := by
      rw [exp_add, exp_log hz0, exp_log (div_ne_zero hz' hz0), mul_div_cancel₀ _ hz0]
    have h2 : ContinuousWithinAt (fun z' => f (t, log z + log (z' / z)))
        {z | r ≤ ‖z‖ ∧ ‖z‖ < r'} z := by
      refine ContinuousWithinAt.comp (t := A) (hf _ (hmem.2 ?_)) ?_ fun z' hz' => hmem.2 ?_
      · rwa [h1 hz0]
      · refine (continuousAt_const.prodMk (continuousAt_const.add
          (ContinuousAt.clog (by fun_prop) ?_))).continuousWithinAt
        rw [div_self hz0]
        exact one_mem_slitPlane
      · rwa [h1 (norm_pos_iff.1 (hr.trans_le hz'.1))]
    refine h2.congr (fun z' hz' => ?_) ?_
    · have hz0' : z' ≠ 0 := norm_pos_iff.1 (hr.trans_le hz'.1)
      obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((exp_log hz0').trans (h1 hz0').symm)
      rw [hk, hf1]
      rw [hmem, h1 hz0']
      exact hz'
    · rw [div_self hz0, log_one, add_zero]
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le h1)
    have hz : (t, log z) ∈ A := by
      rw [hmem, exp_log hz0]
      exact ⟨h1, h2⟩
    have h3 := hle _ hz
    simp only [exp_log hz0] at h3
    have h4 : z / ‖z‖ = exp (I * (log z).im) := by
      rw [div_eq_iff (by simpa using hz0), log_im, mul_comm, mul_comm I, norm_mul_exp_arg_mul_I]
    rw [h4, ← exp_int_mul, mul_assoc, ← exp_add, ← h3, norm_exp, ofReal_exp, ← exp_add]
    congr 1
    conv_lhs => rw [← re_add_im (l _)]
    simp only [f]
    push_cast
    ring

theorem HasWinding.mono {α : ℂ → ℂ} {r r₁ r₂ : ℝ} {m : ℤ} (h : HasWinding m r r₂ α)
    (hr : r₁ ≤ r₂) : HasWinding m r r₁ α := by
  obtain ⟨θ, h1, h2⟩ := h
  exact ⟨θ, h1.mono fun z hz => ⟨hz.1, hz.2.trans_le hr⟩, fun z h3 h4 => h2 z h3 (h4.trans_le hr)⟩

/-- The winding number of a section on an annulus is its number of turns along the circles. -/
theorem HasWinding.hasTurns {α : ℂ → ℂ} {r r' : ℝ} {m : ℤ} (h : HasWinding m r r' α) (hr : 0 < r)
    (hα : ContinuousOn α {z | r ≤ ‖z‖ ∧ ‖z‖ < r'}) (h0 : ∀ z, r ≤ ‖z‖ → ‖z‖ < r' → α z ≠ 0) {s : ℝ}
    (hs : s ∈ Ico r r') : SmoothEulerStructure.HasTurns
      (fun t : ℝ => α (s * exp (2 * Real.pi * t * I))) m := by
  obtain ⟨θ, hθ, h⟩ := h
  have hs0 : 0 < s := hr.trans_le hs.1
  have he (t : ℝ) : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have h1 (t : ℝ) : ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ = s := by
    rw [norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hs0.le]
  have h2 (t : ℝ) : r ≤ ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ ∧
      ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ < r' := by rwa [h1]
  have h3 : Continuous fun t : ℝ => (s * exp (2 * Real.pi * t * I) : ℂ) := by fun_prop
  refine ⟨fun t => Real.log ‖α (s * exp (2 * Real.pi * t * I))‖ + m * (2 * Real.pi * t * I) +
    I * θ (s * exp (2 * Real.pi * t * I)), ?_, fun t => ?_, fun t => ?_⟩
  · have h4 := (hα.comp_continuous h3 h2).norm.log fun t =>
      norm_ne_zero_iff.2 (h0 _ (h2 t).1 (h2 t).2)
    have h5 := hθ.comp_continuous h3 h2
    exact ((continuous_ofReal.comp h4).add (by fun_prop)).add
      (continuous_const.mul (continuous_ofReal.comp h5))
  · refine Eq.trans ?_ (h _ (h2 t).1 (h2 t).2).symm
    rw [exp_add, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 _ (h2 t).1 (h2 t).2)),
      exp_int_mul, h1, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hs0.ne')]
  · have h4 : exp (2 * Real.pi * (t + 1 : ℝ) * I) = exp (2 * Real.pi * t * I) := by
      rw [← exp_periodic (2 * Real.pi * t * I)]
      push_cast
      ring_nf
    simp only [h4]
    push_cast
    ring

end SeibergWitten.VortexLine
