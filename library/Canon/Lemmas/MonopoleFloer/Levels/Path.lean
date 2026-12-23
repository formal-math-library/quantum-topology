/-
Levels of complexes along a path.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Close
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Levels along a path of complexes

Let complexes with levels be given at each time `t` of an interval.  Let those at near times be
close with a small error, and let the levels at the times `s` near `t` lie near few values, up to
about `M t * |s - t|`.  Then the complexes at the ends are close with an error of about the integral
of `M`.

## Main results

* `MonopoleFloer.LevelComplex.exists_isClose_of_slope`: levels along a path of complexes.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MonopoleFloer.LevelComplex

/-- Let `J s t η` say that the points `s` and `t` of an interval are joined with the error `η`, and
let errors add up.  If every point `t` is joined with the points `s` near it with an error of about
`M t * |s - t|`, then the ends are joined with an error of about the integral of `M`. -/
private theorem joined_of_eventually {J : ℝ → ℝ → ℝ → Prop} {M : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ η ≥ 0, ∀ η' ≥ 0, J s t η → J t u η' →
      J s u (η + η'))
    (hmono : ∀ s t, Monotone (J s t)) (hM : ContinuousOn M (Icc a b))
    (hM0 : ∀ t ∈ Icc a b, 0 ≤ M t) (h : ∀ t ∈ Icc a b, ∀ ε > 0, ∀ᶠ s in 𝓝[Icc a b] t,
      J s t ((M t + ε) * |s - t|) ∧ J t s ((M t + ε) * |s - t|)) {η : ℝ}
    (hη : ∫ t in a..b, M t < η) : J a b η := by
  obtain ⟨ε, hε, hεη⟩ : ∃ ε > 0, (∫ t in a..b, M t) + 2 * ε * (b - a) ≤ η := by
    have h1 : 0 < b - a + 1 := by linarith
    refine ⟨(η - ∫ t in a..b, M t) / (2 * (b - a + 1)), div_pos (sub_pos.2 hη) (by positivity), ?_⟩
    have h2 : 2 * ((η - ∫ t in a..b, M t) / (2 * (b - a + 1))) * (b - a) =
        (η - ∫ t in a..b, M t) * ((b - a) / (b - a + 1)) := by
      field_simp
    have h3 : (b - a) / (b - a + 1) ≤ 1 := (div_le_one h1).2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_pos.2 hη).le
    linarith
  let G (t : ℝ) : ℝ := (∫ u in a..t, M u) + 2 * ε * (t - a)
  have hint {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable M volume s t :=
    (hM.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hGG {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      G t - G s = (∫ u in s..t, M u) + 2 * ε * (t - s) := by
    have := intervalIntegral.integral_add_adjacent_intervals (hint ha hs) (hint hs ht)
    simp only [G]
    linarith
  have hG {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) : G s ≤ G t := by
    have h1 : 0 ≤ ∫ u in s..t, M u := intervalIntegral.integral_nonneg hst fun u hu =>
      hM0 u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have h2 := hGG hs ht
    have h3 : 0 ≤ 2 * ε * (t - s) := mul_nonneg (by positivity) (sub_nonneg.2 hst)
    linarith
  -- near points are joined by the differences of `G`
  have hJG : ∀ t ∈ Icc a b, ∃ r > 0, ∀ s ∈ Icc a b, |s - t| < r →
      J s t |G s - G t| ∧ J t s |G s - G t| := by
    intro t ht
    obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((h t ht ε hε).and
      (((hM t ht).sub continuousWithinAt_const).norm.eventually_lt_const
        (by simpa using hε : ‖M t - M t‖ < ε)))
    refine ⟨r, hr, fun s hs hst => ?_⟩
    have h2 := (h1 ⟨hst, hs⟩).1
    suffices (M t + ε) * |s - t| ≤ |G s - G t| from ⟨hmono _ _ this h2.1, hmono _ _ this h2.2⟩
    have h3 : ‖∫ u in t..s, (M u - M t)‖ ≤ ε * |s - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      have hu' := uIoc_subset_uIcc hu
      refine (h1 ⟨?_, uIcc_subset_Icc ht hs hu'⟩).2.le
      exact (abs_sub_left_of_mem_uIcc hu').trans_lt hst
    rw [intervalIntegral.integral_sub (hint ht hs) intervalIntegrable_const,
      intervalIntegral.integral_const, Real.norm_eq_abs, smul_eq_mul] at h3
    have h4 : (M t + 2 * ε) * (s - t) =
        (G s - G t) - ((∫ u in t..s, M u) - (s - t) * M t) := by
      rw [hGG ht hs]
      ring
    have h5 := congrArg abs h4
    rw [abs_mul, abs_of_nonneg (by linarith [hM0 t ht] : 0 ≤ M t + 2 * ε)] at h5
    have h6 := abs_sub (G s - G t) ((∫ u in t..s, M u) - (s - t) * M t)
    linarith
  let T : Set ℝ := {t ∈ Icc a b | J a t (G t)}
  have hT : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  have haT : a ∈ T := by
    obtain ⟨r, hr, h1⟩ := hJG a ha
    refine ⟨ha, ?_⟩
    have := (h1 a ha (by simpa using hr)).1
    simpa [G] using this
  have hstep {s t : ℝ} (hs : s ∈ T) (ht : t ∈ Icc a b) (hst : s ≤ t) (h : J s t |G s - G t|) :
      t ∈ T := by
    have h1 := hG hs.1 ht hst
    have h2 := hG ha hs.1 hs.1.1
    have h3 : G a = 0 := by simp [G]
    have h4 := hJ a ha s hs.1 t ht _ (h3 ▸ h2) _ (abs_nonneg _) hs.2 h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), add_sub_cancel] at h4
    exact ⟨ht, h4⟩
  have hm : sSup T ∈ Icc a b := ⟨le_csSup hT haT, csSup_le ⟨a, haT⟩ fun t ht => ht.1.2⟩
  obtain ⟨r, hr, h1⟩ := hJG _ hm
  obtain ⟨t, ht, h2⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ (sub_lt_self (sSup T) hr)
  have hmT : sSup T ∈ T := hstep ht hm (le_csSup hT ht) (h1 t ht.1 (by
    rw [abs_sub_lt_iff]
    constructor <;> linarith [le_csSup hT ht])).1
  have hmb : sSup T = b := by
    by_contra hne
    have hlt := lt_of_le_of_ne hm.2 hne
    have h3 : sSup T < min b (sSup T + r / 2) := lt_min hlt (by linarith)
    have h4 : min b (sSup T + r / 2) ≤ sSup T + r / 2 := min_le_right _ _
    have h5 : min b (sSup T + r / 2) ∈ Icc a b := ⟨hm.1.trans h3.le, min_le_left _ _⟩
    refine h3.not_ge (le_csSup hT (hstep hmT h5 h3.le ?_))
    rw [abs_sub_comm]
    exact (h1 _ h5 (by rw [abs_of_pos (sub_pos.2 h3)]; linarith)).2
  exact hmono _ _ hεη (hmb ▸ hmT).2

variable {N : ℕ} {R : Type*} [CommRing R] {S : Set ℤ} {c : ℝ}

/-- **Levels along a path of complexes.**  The set `D t δ` consists of complexes at the time `t`,
fewer for smaller `δ`. -/
theorem exists_isClose_of_slope {a b : ℝ} (hab : a ≤ b) {M : ℝ → ℝ} (hM : ContinuousOn M (Icc a b))
    (hM0 : ∀ t ∈ Icc a b, 0 ≤ M t) {D : ℝ → ℝ → Set (LevelComplex N R)}
    (hD : ∀ t ∈ Icc a b, ∀ δ > 0, (D t δ).Nonempty) (hmono : ∀ t ∈ Icc a b, Monotone (D t))
    (hclose : ∀ t ∈ Icc a b, ∀ η > 0, ∃ ρ > 0, ∀ s ∈ Icc a b, |s - t| < ρ →
      ∀ K ∈ D s ρ, ∀ K' ∈ D t ρ, IsClose S (c + 1) η K K')
    (hvalues : ∀ t ∈ Icc a b, ∃ V : Set ℝ, V.Finite ∧
      ∀ ε > 0, ∃ ρ > 0, ∀ s ∈ Icc a b, |s - t| < ρ → ∀ η > 0, ∃ δ > 0, ∀ K ∈ D s δ,
        ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ c + 1 →
          ∃ v ∈ V, |K.level x k - v| ≤ (M t + ε) * |s - t| + η)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ K ∈ D a δ, ∀ K' ∈ D b δ, IsClose S c ((∫ t in a..b, M t) + η) K K' := by
  -- `J s t η`: the complexes at the times `s` and `t` are close up to about `η`
  let J (s t η : ℝ) : Prop := ∀ ζ > 0, ∃ δ > 0, ∀ K ∈ D s δ, ∀ K' ∈ D t δ, IsClose S c (η + ζ) K K'
  have hJ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ η ≥ 0, ∀ η' ≥ 0, J s t η → J t u η' →
      J s u (η + η') := by
    intro s hs t ht u hu η hη η' hη' h h' ζ hζ
    obtain ⟨δ, hδ, h⟩ := h (ζ / 2) (half_pos hζ)
    obtain ⟨δ', hδ', h'⟩ := h' (ζ / 2) (half_pos hζ)
    obtain ⟨K', hK'⟩ := hD t ht (min δ δ') (lt_min hδ hδ')
    refine ⟨min δ δ', lt_min hδ hδ', fun K hK K'' hK'' => ?_⟩
    exact ((h K (hmono s hs (min_le_left _ _) hK) K' (hmono t ht (min_le_left _ _) hK')).trans
      (by linarith) (by linarith) (h' K' (hmono t ht (min_le_right _ _) hK') K''
        (hmono u hu (min_le_right _ _) hK''))).mono subset_rfl le_rfl (by linarith)
  have hJmono (s t : ℝ) : Monotone (J s t) := fun η η' hηη' h ζ hζ => by
    obtain ⟨δ, hδ, h⟩ := h ζ hζ
    exact ⟨δ, hδ, fun K hK K' hK' => (h K hK K' hK').mono subset_rfl le_rfl (by linarith)⟩
  have hsymm {s t η : ℝ} (h : J s t η) : J t s η := fun ζ hζ => by
    obtain ⟨δ, hδ, h⟩ := h ζ hζ
    exact ⟨δ, hδ, fun K hK K' hK' => (h K' hK' K hK).symm⟩
  have hJM : ∀ t ∈ Icc a b, ∀ ε > 0, ∀ᶠ s in 𝓝[Icc a b] t, J s t ((M t + ε) * |s - t|) := by
    intro t ht ε hε
    obtain ⟨V, hVf, hV⟩ := hvalues t ht
    obtain ⟨r, hr, h⟩ := hV ε hε
    -- the gaps of the values
    obtain ⟨g, hg, hVg⟩ := hVf.offDiag.isCompact.exists_forall_le' (a := (0 : ℝ))
      (f := fun p : ℝ × ℝ => |p.1 - p.2|) (by fun_prop)
      fun p hp => abs_pos.2 (sub_ne_zero.2 hp.2.2)
    obtain ⟨ρ, hρ, h₁⟩ := hclose t ht (min (1 / 4) (g / 16)) (by positivity)
    have h1 : ∀ᶠ s in 𝓝 t, |s - t| < min r ρ ∧ (M t + ε) * |s - t| < g / 8 := by
      have h2 (x : ℝ) : Tendsto (fun s => x * |s - t|) (𝓝 t) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h3 := h2 1
      simp only [one_mul] at h3
      exact (h3.eventually_lt_const (lt_min hr hρ)).and ((h2 _).eventually_lt_const (by positivity))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s ⟨hsr, h2⟩ hs ζ hζ
    obtain ⟨ζ', hζ', h3⟩ : ∃ ζ' > 0, ζ' ≤ ζ / 2 ∧ ζ' ≤ g / 16 :=
      ⟨min (ζ / 2) (g / 16), by positivity, by simp⟩
    obtain ⟨δ₂, hδ₂, h₂⟩ := h s hs (hsr.trans_le (min_le_left _ _)) ζ' hζ'
    obtain ⟨δ₃, hδ₃, h₃⟩ := h t ht (by simpa using hr) ζ' hζ'
    have h4 : 0 ≤ (M t + ε) * |s - t| := mul_nonneg (add_nonneg (hM0 t ht) hε.le) (abs_nonneg _)
    have h5 : min (1 / 4) (g / 16) ≤ 1 / 4 := min_le_left _ _
    have h6 : min (1 / 4) (g / 16) ≤ g / 16 := min_le_right _ _
    refine ⟨min ρ (min δ₂ δ₃), by positivity, fun K hK K' hK' => ?_⟩
    have h7 := h₁ s hs (hsr.trans_le (min_le_right _ _)) K (hmono s hs (min_le_left _ _) hK) K'
      (hmono t ht (min_le_left _ _) hK')
    refine ((h7.mono subset_rfl (by linarith) le_rfl).of_values (V := V)
      (ρ := (M t + ε) * |s - t| + ζ') (ρ' := ζ') (by positivity) (by linarith) hζ'.le
      (fun v hv w hw hvw => ?_) (fun k hk x hx hxc => h₂ K
        (hmono s hs ((min_le_right _ _).trans (min_le_left _ _)) hK) k hk x hx (by linarith))
      fun k hk x hx hxc => ?_).mono subset_rfl le_rfl (by linarith)
    · have := hVg (v, w) ⟨hv, hw, hvw⟩
      linarith
    · simpa using h₃ K' (hmono t ht ((min_le_right _ _).trans (min_le_right _ _)) hK') k hk x hx
        (by linarith)
  obtain ⟨δ, hδ, h⟩ := joined_of_eventually (J := J) (η := (∫ t in a..b, M t) + η / 2) hab hJ hJmono
    hM hM0 (fun t ht ε hε => (hJM t ht ε hε).mono fun s h => ⟨h, hsymm h⟩) (by linarith) (η / 2)
    (half_pos hη)
  exact ⟨δ, hδ, fun K hK K' hK' => by simpa [add_assoc] using h K hK K' hK'⟩

end MonopoleFloer.LevelComplex
