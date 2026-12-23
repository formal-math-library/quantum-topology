/-
Two phases: a pair of a length and a translation at which both agree.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Two phases

Near long spliced paths of two moving pieces a path is compared with a family by two phases: the
first falls strictly when the path is translated and does not feel the length, the second grows
with the length.  Then some translate of the path has both phases of the member at some length,
which is what uniqueness with two test paths asks.

* `FarTopology.InstantonClosed.exists_zero_pair`: two functions of two variables vanish together.
* `FarTopology.InstantonClosed.eventually_exists_phases_eq`: the translate and the length.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

/-- **A common zero.**  If `Ψ` falls strictly in the second variable through zero and `Φ` changes
sign between the sides of the first, they vanish together. -/
theorem exists_zero_pair {Φ Ψ : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Icc a b ×ˢ Icc c d))
    (hΨ : ContinuousOn (Function.uncurry Ψ) (Icc a b ×ˢ Icc c d))
    (hanti : ∀ r ∈ Icc a b, StrictAntiOn (Ψ r) (Icc c d))
    (hc : ∀ r ∈ Icc a b, 0 ≤ Ψ r c) (hd : ∀ r ∈ Icc a b, Ψ r d ≤ 0)
    (ha : ∀ s ∈ Icc c d, 0 ≤ Φ a s) (hb : ∀ s ∈ Icc c d, Φ b s ≤ 0) :
    ∃ r ∈ Icc a b, ∃ s ∈ Icc c d, Φ r s = 0 ∧ Ψ r s = 0 := by
  have hsec : ∀ r ∈ Icc a b, ∃ s ∈ Icc c d, Ψ r s = 0 := fun r hr =>
    intermediate_value_Icc' hcd (hΨ.comp (Continuous.prodMk_right r).continuousOn
      fun s hs => ⟨hr, hs⟩) ⟨hd r hr, hc r hr⟩
  choose! σ hσ hσ0 using hsec
  have hσc : ContinuousOn σ (Icc a b) := by
    intro r₀ hr₀
    refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rcases lt_or_ge u c with hc' | hc'
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact hc'.trans_le (hσ r hr).1
      have hmem : u ∈ Icc c d := ⟨hc', (hu.trans_le (hσ r₀ hr₀).2).le⟩
      have hpos : 0 < Ψ r₀ u := (hσ0 r₀ hr₀) ▸ hanti r₀ hr₀ hmem (hσ r₀ hr₀) hu
      filter_upwards [self_mem_nhdsWithin, ((hΨ.comp (Continuous.prodMk_left u).continuousOn
        fun r hr => ⟨hr, hmem⟩) r₀ hr₀).eventually (lt_mem_nhds hpos)] with r hr h
      exact ((hanti r hr).lt_iff_gt (hσ r hr) hmem).1 ((hσ0 r hr).trans_lt h)
    · rcases lt_or_ge d u with hd' | hd'
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hσ r hr).2.trans_lt hd'
      have hmem : u ∈ Icc c d := ⟨((hσ r₀ hr₀).1.trans_lt hu).le, hd'⟩
      have hneg : Ψ r₀ u < 0 := (hanti r₀ hr₀ (hσ r₀ hr₀) hmem hu).trans_eq (hσ0 r₀ hr₀)
      filter_upwards [self_mem_nhdsWithin, ((hΨ.comp (Continuous.prodMk_left u).continuousOn
        fun r hr => ⟨hr, hmem⟩) r₀ hr₀).eventually (gt_mem_nhds hneg)] with r hr h
      exact ((hanti r hr).lt_iff_gt hmem (hσ r hr)).1 (h.trans_eq (hσ0 r hr).symm)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hab
    (hΦ.comp (continuousOn_id.prodMk hσc) fun r hr => ⟨hr, hσ r hr⟩)
    ⟨hb _ (hσ b ⟨hab, le_rfl⟩), ha _ (hσ a ⟨le_rfl, hab⟩)⟩
  exact ⟨r, hr, σ r, hσ r hr, hr0, hσ0 r hr⟩

variable {Z V : Type*} [TopologicalSpace Z] [NormedAddCommGroup V]
  {act : ℝ → C(Z, V) → C(Z, V)} {E P : ℝ → C(Z, V)} {ℓ ψ : ℝ → C(Z, V) → ℝ}
  {T₀ ε₀ η₀ η₁ k L : ℝ}

/-- **A translate with both phases.**  Paths near long spliced paths `P`, whose translates move
equicontinuously and let the phase `ψ` fall at the rate `k`, have far out translates near members
of `E` with the same two phases. -/
theorem eventually_exists_phases_eq (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hk : 0 < k)
    (hL : 0 ≤ L)
    (hℓ : ∀ T F G (ε : ℝ), (∀ z, ‖F z - G z‖ ≤ ε) → |ℓ T F - ℓ T G| ≤ L * ε)
    (hψ : ∀ T F G (ε : ℝ), (∀ z, ‖F z - G z‖ ≤ ε) → |ψ T F - ψ T G| ≤ L * ε)
    (hℓE : ContinuousOn (fun T => ℓ T (E T)) (Ici T₀))
    (hψE : ContinuousOn (fun T => ψ T (E T)) (Ici T₀))
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖E T z - P T z‖ ≤ ε)
    (hP : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀, ∀ z, ‖P (T + Δ) z - P T z‖ ≤ L * |Δ|)
    (hmove : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀, k * Δ ^ 2 ≤ Δ * (ℓ T (P (T + Δ)) - ℓ T (P T)))
    (hstill : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀, ψ T (P (T + Δ)) = ψ T (P T))
    (F : ℕ → C(Z, V)) (S : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖F n z - P (S n) z‖ ≤ ε)
    (hzero : ∀ n, act 0 (F n) = F n)
    (hact : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (-δ) δ, ∀ z,
      ‖act s (F n) z - F n z‖ ≤ ε)
    (hℓc : ∀ n, ContinuousOn (fun p : ℝ × ℝ => ℓ p.1 (act p.2 (F n))) (Ici T₀ ×ˢ univ))
    (hψc : ∀ n, ContinuousOn (fun p : ℝ × ℝ => ψ p.1 (act p.2 (F n))) (Ici T₀ ×ˢ univ))
    (hfall : ∀ᶠ n in atTop, ∀ R, |R - S n| ≤ η₀ → ∀ s ∈ Icc (-η₁) η₁, ∀ s' ∈ Icc (-η₁) η₁,
      s ≤ s' → k * (s' - s) ≤ ψ R (act s (F n)) - ψ R (act s' (F n))) :
    ∀ δ > 0, ∀ T, ∀ᶠ n in atTop, ∃ R s, T < R ∧ |R - S n| ≤ η₀ ∧ |s| ≤ δ ∧
      (∀ z, ‖act s (F n) z - E R z‖ ≤ ε₀) ∧
      ℓ R (act s (F n)) = ℓ R (E R) ∧ ψ R (act s (F n)) = ψ R (E R) := by
  intro δ₀ hδ₀ T
  set η := min η₀ (ε₀ / (4 * (L + 1))) with hηdef
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hηη : η ≤ η₀ := min_le_left _ _
  have hLη : L * η ≤ ε₀ / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hL).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ε' := min (ε₀ / 4) (k * η / (4 * (L + 1))) with hε'def
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  have hLε' : 4 * (L * ε') ≤ k * η := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (ε₀ / 4) (k * η / (4 * (L + 1)))) hL
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h
    nlinarith [mul_pos hk hη]
  obtain ⟨δ', hδ', hmoved⟩ := hact ε' hε'
  set δ := min δ' (min δ₀ η₁) with hδdef
  have hδ : 0 < δ := lt_min hδ' (lt_min hδ₀ hη₁)
  set ε := min ε' (k * δ / (2 * (L + 1))) with hεdef
  have hε : 0 < ε := lt_min hε' (by positivity)
  have hLε : 2 * (L * ε) ≤ k * δ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right ε' (k * δ / (2 * (L + 1)))) hL
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h
    nlinarith [mul_pos hk hδ]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hEP ε hε).and (hP.and (hmove.and hstill)))
  filter_upwards [hF ε hε, hS.eventually (eventually_ge_atTop (max (max T₀ T₁) T + η + 1)),
    hmoved, hfall] with n hn hSn hm hf
  have hsδ : ∀ s ∈ Icc (-δ) δ, s ∈ Icc (-δ') δ' ∧ s ∈ Icc (-η₁) η₁ ∧ |s| ≤ δ₀ := fun s hs => by
    have h₁ : δ ≤ δ' := min_le_left _ _
    have h₂ : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
    have h₃ : δ ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      (abs_le.2 hs).trans h₂⟩
  have hbig : ∀ R ∈ Icc (S n - η) (S n + η), T₀ ≤ R ∧ T₁ ≤ R ∧ T < R ∧ |R - S n| ≤ η₀ ∧
      S n - R ∈ Icc (-η₀) η₀ := fun R hR => by
    have := le_max_left (max T₀ T₁) T
    have := le_max_right (max T₀ T₁) T
    have := le_max_left T₀ T₁
    have := le_max_right T₀ T₁
    refine ⟨?_, ?_, ?_, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hR.1, hR.2]
  have hmovedF : ∀ R s, s ∈ Icc (-δ) δ → |ℓ R (act s (F n)) - ℓ R (F n)| ≤ L * ε' := fun R s hs =>
    hℓ R _ _ ε' (hm s (hsδ s hs).1)
  have hFE : ∀ R ∈ Icc (S n - η) (S n + η),
      |ℓ R (F n) - ℓ R (E R) - (ℓ R (P (S n)) - ℓ R (P R))| ≤ 2 * (L * ε) ∧
      |ψ R (F n) - ψ R (E R)| ≤ 2 * (L * ε) := fun R hR => by
    have h1 := hℓ R _ _ ε hn
    have h2 := hℓ R _ _ ε (hT₁ R (hbig R hR).2.1).1
    have h3 := hψ R _ _ ε hn
    have h4 := hψ R _ _ ε (hT₁ R (hbig R hR).2.1).1
    have h5 := (hT₁ R (hbig R hR).2.1).2.2.2 _ (hbig R hR).2.2.2.2
    rw [add_sub_cancel] at h5
    rw [abs_le] at h1 h2 h3 h4
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  have hlo : S n - η ∈ Icc (S n - η) (S n + η) := ⟨le_rfl, by linarith⟩
  have hhi : S n + η ∈ Icc (S n - η) (S n + η) := ⟨by linarith, le_rfl⟩
  have hLεε : L * ε ≤ L * ε' := mul_le_mul_of_nonneg_left (min_le_left _ _) hL
  have hLε0 : 0 ≤ L * ε' := by positivity
  have hsub : Icc (S n - η) (S n + η) ×ˢ Icc (-δ) δ ⊆ Ici T₀ ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨(hbig _ hp.1).1, mem_univ _⟩
  have h0 : (0 : ℝ) ∈ Icc (-η₁) η₁ := ⟨by linarith, hη₁.le⟩
  obtain ⟨R, hR, s, hs, hΦ, hΨ⟩ := exists_zero_pair
    (Φ := fun R s => ℓ R (act s (F n)) - ℓ R (E R))
    (Ψ := fun R s => ψ R (act s (F n)) - ψ R (E R))
    (a := S n - η) (b := S n + η) (c := -δ) (d := δ) (by linarith) (by linarith)
    (((hℓc n).mono hsub).sub (hℓE.comp continuousOn_fst fun p hp => (hbig _ hp.1).1))
    (((hψc n).mono hsub).sub (hψE.comp continuousOn_fst fun p hp => (hbig _ hp.1).1))
    (fun R hR s₁ h₁ s₂ h₂ hlt => by
      have h := hf R (hbig R hR).2.2.2.1 s₁ (hsδ s₁ h₁).2.1 s₂ (hsδ s₂ h₂).2.1 hlt.le
      nlinarith)
    (fun R hR => by
      have h := hf R (hbig R hR).2.2.2.1 (-δ) (hsδ _ ⟨le_rfl, by linarith⟩).2.1 0 h0 (by linarith)
      rw [hzero n] at h
      linarith [(abs_le.1 (hFE R hR).2).1])
    (fun R hR => by
      have h := hf R (hbig R hR).2.2.2.1 0 h0 δ (hsδ _ ⟨by linarith, le_rfl⟩).2.1 hδ.le
      rw [hzero n] at h
      linarith [(abs_le.1 (hFE R hR).2).2])
    (fun s hs => by
      have hm' := (hT₁ _ (hbig _ hlo).2.1).2.2.1 η ⟨by linarith, hηη⟩
      rw [sub_add_cancel] at hm'
      have hg : k * η ≤ ℓ (S n - η) (P (S n)) - ℓ (S n - η) (P (S n - η)) :=
        le_of_mul_le_mul_left (by linarith [sq η]) hη
      linarith [(abs_le.1 (hFE _ hlo).1).1, (abs_le.1 (hmovedF (S n - η) s hs)).1])
    (fun s hs => by
      have hm' := (hT₁ _ (hbig _ hhi).2.1).2.2.1 (-η) ⟨by linarith, by linarith⟩
      rw [add_neg_cancel_right] at hm'
      have hg : k * η ≤ -(ℓ (S n + η) (P (S n)) - ℓ (S n + η) (P (S n + η))) :=
        le_of_mul_le_mul_left (by linarith [sq η]) hη
      linarith [(abs_le.1 (hFE _ hhi).1).2, (abs_le.1 (hmovedF (S n + η) s hs)).2])
  refine ⟨R, s, (hbig R hR).2.2.1, (hbig R hR).2.2.2.1, (hsδ s hs).2.2, fun z => ?_,
    sub_eq_zero.1 hΦ, sub_eq_zero.1 hΨ⟩
  have e1 := hm s (hsδ s hs).1 z
  have e2 := hn z
  have e3 : ‖P (S n) z - P R z‖ ≤ L * η := by
    have h := (hT₁ R (hbig R hR).2.1).2.1 (S n - R) (hbig R hR).2.2.2.2 z
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (abs_le.2 ⟨by linarith [hR.2], by linarith [hR.1]⟩) hL)
  have e4 := (hT₁ R (hbig R hR).2.1).1 z
  rw [norm_sub_rev] at e4
  have := norm_sub_le_norm_sub_add_norm_sub (act s (F n) z) (F n z) (E R z)
  have := norm_sub_le_norm_sub_add_norm_sub (F n z) (P (S n) z) (E R z)
  have := norm_sub_le_norm_sub_add_norm_sub (P (S n) z) (P R z) (E R z)
  linarith [min_le_left ε' (k * δ / (2 * (L + 1))), min_le_left (ε₀ / 4) (k * η / (4 * (L + 1)))]

end FarTopology.InstantonClosed

end
