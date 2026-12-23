/-
A homotopy of a path to one that turns in discs at its ends as often.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ThreePart

/-!
# Homotopies with turns at the ends

A path begins and ends as a radius of two discs. Its middle part moves, its ends along tracks in
the discs with given logarithms, to the middle of a curve which has in the discs lifts that begin
where those tracks end. Then the path is homotopic to the curve between two points of the radii.

## Main results

* `Manifold3.SeifertIsotopy.homotopicWithin_radial`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {T : ℝ}

/-- A point of a radius has a real logarithm, which is its only one with no angle. -/
theorem IsLevelDisc.eq_log {R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M}
    (hd : IsLevelDisc h T q Q O R) {d : ℝ} {z : ℂ} (hd0 : 0 < d) (hdR : d < R)
    (hz : z.re < Real.log R) (he : q (Complex.exp z) = q (d : ℂ)) (him : z.im = 0) :
    z = (Real.log d : ℂ) := by
  have hexp := hd.injOn (hd.exp_mem hz) (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
    exact hdR) he
  refine Complex.ext ?_ (by simp [him])
  have := congrArg (fun w : ℂ => ‖w‖) hexp
  simp only [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0] at this
  rw [Complex.ofReal_re, ← this, Real.log_exp]

theorem exp_convex_log_mem {ℓ d u : ℝ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d) (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.exp ((1 - u) * Real.log ℓ + u * Real.log d) ∈ Icc ℓ d := by
  have hl := Real.log_le_log hℓ hd
  have hm := convex_Icc (Real.log ℓ) (Real.log d) (left_mem_Icc.2 hl) (right_mem_Icc.2 hl)
    (sub_nonneg.2 hu.2) hu.1 (by ring)
  constructor
  · simpa only [smul_eq_mul, Real.exp_log hℓ] using Real.exp_le_exp.2 hm.1
  · simpa only [smul_eq_mul, Real.exp_log (hℓ.trans_le hd)] using Real.exp_le_exp.2 hm.2

/-- A point of a segment of times. -/
theorem segment_mem_Icc {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * a + u * b ∈ Icc a b :=
  convex_Icc a b (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) (sub_nonneg.2 hu.2) hu.1 (by ring)

/-- **A path moved to a curve with its turns.** -/
theorem homotopicWithin_radial {q₀ q₂ : ℂ → M} {Q₀ Q₂ : M → ℂ} {O₀ O₂ : Set M} {R₀ R₂ : ℝ}
    (hq₀ : IsLevelDisc h T q₀ Q₀ O₀ R₀) (hq₂ : IsLevelDisc h T q₂ Q₂ O₂ R₂) {S : Set M}
    (hS₀ : ∀ z : ℂ, z.re < Real.log R₀ → q₀ (Complex.exp z) ∈ S)
    (hS₂ : ∀ z : ℂ, z.re < Real.log R₂ → q₂ (Complex.exp z) ∈ S)
    {P C : ℝ → M} {c₀ c₂ w₀ w₂ κ e₀ e₂ ℓ : ℝ} {L₀ L₂ Λ₀ Λ₂ : ℝ → ℂ} {g : ℝ × ℝ → M} {χ : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hℓκ : ℓ ≤ κ) (he : e₀ < e₂) (hw : w₀ ≤ w₂) (hℓe₀ : ℓ ≤ e₀ + 1)
    (hℓe₂ : ℓ ≤ 3 - e₂) (he₀ : e₀ + 1 < R₀) (he₂ : 3 - e₂ < R₂) (hℓw₀ : c₀ + ℓ ≤ w₀)
    (hℓw₂ : w₂ ≤ c₂ - ℓ)
    (hP : ContinuousOn P (Icc (-1 + ℓ) (3 - ℓ))) (hPS : MapsTo P (Icc (-1 + ℓ) (3 - ℓ)) S)
    (hP₀ : ∀ r ∈ Icc (-1 + ℓ) e₀, P r = q₀ ((r + 1 : ℝ) : ℂ))
    (hP₂ : ∀ r ∈ Icc e₂ (3 - ℓ), P r = q₂ ((3 - r : ℝ) : ℂ))
    (hC : ContinuousOn C (Icc (c₀ + ℓ) (c₂ - ℓ))) (hCS : MapsTo C (Icc (c₀ + ℓ) (c₂ - ℓ)) S)
    (hL₀ : ContinuousOn L₀ (Icc 0 3)) (hL₀R : ∀ s ∈ Icc (0 : ℝ) 3, (L₀ s).re < Real.log R₀)
    (hL₀0 : L₀ 0 = (Real.log (e₀ + 1) : ℂ)) (hL₀3 : L₀ 3 = Λ₀ w₀)
    (hL₂ : ContinuousOn L₂ (Icc 0 3)) (hL₂R : ∀ s ∈ Icc (0 : ℝ) 3, (L₂ s).re < Real.log R₂)
    (hL₂0 : L₂ 0 = (Real.log (3 - e₂) : ℂ)) (hL₂3 : L₂ 3 = Λ₂ w₂)
    (hΛ₀ : ContinuousOn Λ₀ (Ioc c₀ w₀))
    (hΛ₀v : ∀ u ∈ Ioc c₀ w₀, C u = q₀ (Complex.exp (Λ₀ u)) ∧ (Λ₀ u).re < Real.log R₀)
    (hC₀ : ∀ u ∈ Icc c₀ (c₀ + κ), C u = q₀ ((u - c₀ : ℝ) : ℂ))
    (hΛ₀im : ∀ u ∈ Ioc c₀ (c₀ + κ), (Λ₀ u).im = 0)
    (hΛ₂ : ContinuousOn Λ₂ (Ico w₂ c₂))
    (hΛ₂v : ∀ u ∈ Ico w₂ c₂, C u = q₂ (Complex.exp (Λ₂ u)) ∧ (Λ₂ u).re < Real.log R₂)
    (hC₂ : ∀ u ∈ Icc (c₂ - κ) c₂, C u = q₂ ((c₂ - u : ℝ) : ℂ))
    (hΛ₂im : ∀ u ∈ Ico (c₂ - κ) c₂, (Λ₂ u).im = 0)
    (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1)) (hgS : MapsTo g (Icc 0 1 ×ˢ Icc 0 1) S)
    (hg0 : ∀ u ∈ Icc (0 : ℝ) 1, g (0, u) = P ((1 - u) * e₀ + u * e₂))
    (hg1 : ∀ u ∈ Icc (0 : ℝ) 1, g (1, u) = C ((1 - u) * w₀ + u * w₂))
    (hgl : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 0) = q₀ (Complex.exp (L₀ (3 * min (2 * s) 1))))
    (hgr : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = q₂ (Complex.exp (L₂ (3 * min (2 * s) 1))))
    (hχ : ContinuousOn χ (Icc (-1 + ℓ) (3 - ℓ)))
    (hχm : MapsTo χ (Icc (-1 + ℓ) (3 - ℓ)) (Icc (c₀ + ℓ) (c₂ - ℓ)))
    (hχ₀ : χ (-1 + ℓ) = c₀ + ℓ) (hχ₂ : χ (3 - ℓ) = c₂ - ℓ) :
    HomotopicWithin S (-1 + ℓ) (3 - ℓ) P (C ∘ χ) := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set i₀ := -1 + ℓ
  set i₂ := 3 - ℓ
  have hi : i₀ < i₂ := by
    simp only [i₀, i₂]
    linarith
  set t₀ : ℝ → ℝ := fun u => (1 - u) * (c₀ + ℓ) + u * w₀
  set t₂ : ℝ → ℝ := fun u => (1 - u) * (c₂ - ℓ) + u * w₂
  have ht₀ : ∀ u ∈ Icc (0 : ℝ) 1, t₀ u ∈ Icc (c₀ + ℓ) w₀ := fun u hu => segment_mem_Icc hℓw₀ hu
  have ht₂ : ∀ u ∈ Icc (0 : ℝ) 1, t₂ u ∈ Icc w₂ (c₂ - ℓ) := fun u hu => by
    have := segment_mem_Icc hℓw₂ (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rwa [sub_sub_cancel, add_comm] at this
  have hlogℓ : ∀ {R : ℝ}, ℓ < R → ((Real.log ℓ : ℝ) : ℂ).re < Real.log R := fun hR => by
    rw [Complex.ofReal_re]
    exact Real.log_lt_log hℓ hR
  have hℓR₀ : ℓ < R₀ := by linarith
  have hℓR₂ : ℓ < R₂ := by linarith
  obtain ⟨E₀, hE₀c, hE₀m, hE₀l, hE₀i, hE₀r, hE₀f⟩ := hq₀.exists_end_family hL₀ hL₀R
    (Λ := fun u => Λ₀ (t₀ u)) (e := (Real.log ℓ : ℂ))
    (hΛ₀.comp (by fun_prop) fun u hu => ⟨by linarith [(ht₀ u hu).1], (ht₀ u hu).2⟩)
    (fun u hu => (hΛ₀v _ ⟨by linarith [(ht₀ u hu).1], (ht₀ u hu).2⟩).2) (hlogℓ hℓR₀) (by
      simp only [t₀, sub_zero, one_mul, zero_mul, add_zero]
      have hI : c₀ + ℓ ∈ Ioc c₀ w₀ := ⟨by linarith, hℓw₀⟩
      refine hq₀.eq_log hℓ hℓR₀ (hΛ₀v _ hI).2 ?_ (hΛ₀im _ ⟨by linarith, by linarith⟩)
      rw [← (hΛ₀v _ hI).1, hC₀ _ ⟨by linarith, by linarith⟩, add_sub_cancel_left])
    (by simp [t₀, hL₀3])
  obtain ⟨E₂, hE₂c, hE₂m, hE₂l, hE₂i, hE₂r, hE₂f⟩ := hq₂.exists_end_family hL₂ hL₂R
    (Λ := fun u => Λ₂ (t₂ u)) (e := (Real.log ℓ : ℂ))
    (hΛ₂.comp (by fun_prop) fun u hu => ⟨(ht₂ u hu).1, by linarith [(ht₂ u hu).2]⟩)
    (fun u hu => (hΛ₂v _ ⟨(ht₂ u hu).1, by linarith [(ht₂ u hu).2]⟩).2) (hlogℓ hℓR₂) (by
      simp only [t₂, sub_zero, one_mul, zero_mul, add_zero]
      have hI : c₂ - ℓ ∈ Ico w₂ c₂ := ⟨hℓw₂, by linarith⟩
      refine hq₂.eq_log hℓ hℓR₂ (hΛ₂v _ hI).2 ?_ (hΛ₂im _ ⟨by linarith, by linarith⟩)
      rw [← (hΛ₂v _ hI).1, hC₂ _ ⟨by linarith, by linarith⟩, sub_sub_cancel])
    (by simp [t₂, hL₂3])
  have hrev : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 1 - u ∈ Icc (0 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hmove : HomotopicWithin S i₀ i₂
      (threePart i₀ i₂ (fun u => E₀ (0, u)) (fun u => g (0, u)) fun u => E₂ (0, 1 - u))
      (threePart i₀ i₂ (fun u => E₀ (1, u)) (fun u => g (1, u)) fun u => E₂ (1, 1 - u)) :=
    homotopicWithin_threePart hi hE₀c hg
      (hE₂c.comp (f := fun p : ℝ × ℝ => (p.1, 1 - p.2)) (by fun_prop)
        fun p hp => ⟨hp.1, hrev hp.2⟩)
      (fun p hp => by
        obtain ⟨z, hz, hE⟩ := hE₀m p hp
        exact hE ▸ hS₀ z hz)
      hgS
      (fun p hp => by
        obtain ⟨z, hz, hE⟩ := hE₂m (p.1, 1 - p.2) ⟨hp.1, hrev hp.2⟩
        show E₂ (p.1, 1 - p.2) ∈ S
        exact hE ▸ hS₂ z hz)
      (fun s hs => (hE₀r s hs).trans (hgl s hs).symm)
      (fun s hs => by simpa using (hgr s hs).trans (hE₂r s hs).symm)
      (fun s hs => (hE₀l s hs).trans (hE₀l 0 h0I).symm)
      fun s hs => by simpa using (hE₂l s hs).trans (hE₂l 0 h0I).symm
  have hTP : ∀ {f g k : ℝ → ℝ}, Continuous f → Continuous g → Continuous k → f 1 = g 0 →
      g 1 = k 0 → ContinuousOn (threePart i₀ i₂ f g k) (Icc i₀ i₂) :=
    fun {f g k} hf hg hk h1 h2 => (continuousOn_threePart hi isClosed_univ
      (f := fun p => f p.2) (g := fun p => g p.2) (k := fun p => k p.2)
      (hf.comp continuous_snd).continuousOn (hg.comp continuous_snd).continuousOn
      (hk.comp continuous_snd).continuousOn (fun _ _ => h1) (fun _ _ => h2)).comp
      (f := fun r : ℝ => ((0 : ℝ), r)) (by fun_prop) fun r hr => ⟨mem_univ _, hr⟩
  have hmaps : ∀ {f g k : ℝ → ℝ} {lo up : ℝ}, (∀ u ∈ Icc (0 : ℝ) 1, f u ∈ Icc lo up) →
      (∀ u ∈ Icc (0 : ℝ) 1, g u ∈ Icc lo up) → (∀ u ∈ Icc (0 : ℝ) 1, k u ∈ Icc lo up) →
      MapsTo (threePart i₀ i₂ f g k) (Icc i₀ i₂) (Icc lo up) :=
    fun {f g k lo up} hf hg hk r hr => by
      rcases threePart_cases hi hr f g k with ⟨u, hu, he'⟩ | ⟨u, hu, he'⟩ | ⟨u, hu, he'⟩ <;>
        rw [he']
      exacts [hf u hu, hg u hu, hk u hu]
  set ω₀ : ℝ → ℝ := fun u => -1 + Real.exp ((1 - u) * Real.log ℓ + u * Real.log (e₀ + 1))
  set ω₂ : ℝ → ℝ :=
    fun u => 3 - Real.exp ((1 - (1 - u)) * Real.log ℓ + (1 - u) * Real.log (3 - e₂))
  set e : ℝ → ℝ := fun u => (1 - u) * e₀ + u * e₂
  set tA : ℝ → ℝ := fun u => (1 - u) * w₀ + u * w₂
  have hω₀ : ∀ u ∈ Icc (0 : ℝ) 1, ω₀ u ∈ Icc i₀ e₀ := fun u hu => by
    obtain ⟨h1, h2⟩ := exp_convex_log_mem hℓ hℓe₀ hu
    constructor <;> simp only [ω₀, i₀] <;> linarith
  have hω₂ : ∀ u ∈ Icc (0 : ℝ) 1, ω₂ u ∈ Icc e₂ i₂ := fun u hu => by
    obtain ⟨h1, h2⟩ := exp_convex_log_mem hℓ hℓe₂ (hrev hu)
    constructor <;> simp only [ω₂, i₂] <;> linarith
  have hcast : ∀ a b u : ℝ, (1 - u) • (a : ℂ) + u • (b : ℂ) = (((1 - u) * a + u * b : ℝ) : ℂ) :=
    fun a b u => by simp [Complex.real_smul]
  have hleft : HomotopicWithin S i₀ i₂ P
      (threePart i₀ i₂ (fun u => E₀ (0, u)) (fun u => g (0, u)) fun u => E₂ (0, 1 - u)) := by
    refine (HomotopicWithin.of_reparam (χ := id) (χ' := threePart i₀ i₂ ω₀ e ω₂) hP hPS
      continuousOn_id (hTP (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_) (fun r hr => hr)
      (hmaps (fun u hu => Icc_subset_Icc le_rfl (by linarith) (hω₀ u hu))
        (fun u hu => Icc_subset_Icc (by linarith) (by linarith) (segment_mem_Icc he.le hu))
        fun u hu => Icc_subset_Icc (by linarith) le_rfl (hω₂ u hu)) ?_ ?_).congr_right ?_
    · simp [ω₀, e, Real.exp_log (show 0 < e₀ + 1 by linarith)]
    · simp [ω₂, e, Real.exp_log (show 0 < 3 - e₂ by linarith)]
    · simp [threePart_left, ω₀, i₀, Real.exp_log hℓ]
    · simp [threePart_right hi, ω₂, i₂, Real.exp_log hℓ]
    · rw [threePart_comp]
      refine threePart_congr hi (fun u hu => ?_) (fun u hu => (hg0 u hu).symm) fun u hu => ?_
      · simp only [comp_apply]
        rw [hP₀ _ (hω₀ u hu), hE₀i, hL₀0, hcast, ← Complex.ofReal_exp]
        simp [ω₀]
      · simp only [comp_apply]
        rw [hP₂ _ (hω₂ u hu), hE₂i, hL₂0, hcast, ← Complex.ofReal_exp]
        simp [ω₂]
  have hright : HomotopicWithin S i₀ i₂ (C ∘ threePart i₀ i₂ t₀ tA fun u => t₂ (1 - u))
      (C ∘ χ) := by
    refine HomotopicWithin.of_reparam hC hCS
      (hTP (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_) hχ
      (hmaps (fun u hu => Icc_subset_Icc le_rfl (by linarith) (ht₀ u hu))
        (fun u hu => Icc_subset_Icc hℓw₀ hℓw₂ (segment_mem_Icc hw hu))
        fun u hu => Icc_subset_Icc (by linarith) le_rfl (ht₂ _ (hrev hu))) hχm ?_ ?_
    · simp [t₀, tA]
    · simp [t₂, tA]
    · simp [threePart_left, t₀, hχ₀]
    · simp [threePart_right hi, t₂, hχ₂]
  refine (hleft.trans (hmove.congr_right ?_) hi.le).trans hright hi.le
  rw [threePart_comp]
  refine threePart_congr hi (fun u hu => ?_) (fun u hu => hg1 u hu) fun u hu => ?_
  · simp only [comp_apply]
    rw [hE₀f]
    exact (hΛ₀v _ ⟨by linarith [(ht₀ u hu).1], (ht₀ u hu).2⟩).1.symm
  · simp only [comp_apply]
    rw [hE₂f]
    exact (hΛ₂v _ ⟨(ht₂ _ (hrev hu)).1, by linarith [(ht₂ _ (hrev hu)).2]⟩).1.symm

end Manifold3.SeifertIsotopy
