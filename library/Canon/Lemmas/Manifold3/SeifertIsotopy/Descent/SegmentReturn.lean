/-
A passage back to the same interval of a line lifts to a closed path of the torus of a part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartTorus

/-!
# Passages back to their interval

In a closed strip less the spots, a path with both ends in one interval between two spots of a
side is deformed into that interval by convex combinations. A map of the part to the torus that is
`1` on the dividing disc therefore lifts along it with the same value at both ends.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_closed_lift_of_passage`
-/

open Set Function
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (Φ : LevelFrame L A A' D D' α β)

/-- **A passage back to its interval lifts to a closed path.** -/
theorem exists_closed_lift_of_passage {i : Fin 3} {G : M → Circle × Circle}
    (hG : ContinuousOn G (Φ.part i ∩ L)) (hone : ∀ x ∈ Φ.part i ∩ L, x ∈ D' → G x = 1)
    {k : ℤ} (hk : stripPart k = i) {c : ℝ → ℂ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (hc : ContinuousOn c (Icc t₁ t₂)) (hoff : ∀ t ∈ Icc t₁ t₂, c t ∉ spots)
    (hin : ∀ t ∈ Ioo t₁ t₂, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) {x : ℤ}
    (hx : x = 0 ∨ x = 1) (he₁ : (c t₁).re = (k + x) / 2) (he₂ : (c t₂).re = (k + x) / 2)
    (hfl : ⌊(c t₁).im⌋ = ⌊(c t₂).im⌋) :
    ∃ θ : ℝ → ℂ, ContinuousOn θ (Icc t₁ t₂) ∧ (∀ t ∈ Icc t₁ t₂, G (Φ.chart (c t)) =
      (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) ∧ θ t₁ = θ t₂ := by
  set R : ℝ := (k + x) / 2 with hRdef
  set N : ℤ := ⌊(c t₁).im⌋
  have hR : R ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := by
    rcases hx with rfl | rfl <;> simp [R] <;> linarith
  have h₁ : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 hlt.le
  have h₂ : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 hlt.le
  have hheight : ∀ t ∈ Icc t₁ t₂, (c t).re = R → ⌊(c t).im⌋ = N →
      (c t).im ∈ Ioo (N : ℝ) (N + 1) := fun t ht hr hN =>
    ⟨lt_of_le_of_ne (hN ▸ Int.floor_le _) fun e =>
      hoff t ht ⟨k + x, N, by push_cast; exact hr, e.symm⟩, hN ▸ Int.lt_floor_add_one _⟩
  -- the path on the interval and the deformation
  set q : ℝ → ℂ := fun t => (1 - (t - t₁) / (t₂ - t₁)) • c t₁ + ((t - t₁) / (t₂ - t₁)) • c t₂
  set H : ℝ × ℝ → ℂ := fun p => (1 - p.2) • c p.1 + p.2 • q p.1
  have hd : (0 : ℝ) < t₂ - t₁ := sub_pos.2 hlt
  have hq₁ : q t₁ = c t₁ := by simp [q]
  have hq₂ : q t₂ = c t₂ := by
    simp only [q, div_self hd.ne', sub_self, zero_smul, one_smul, zero_add]
  have hq : ∀ t ∈ Icc t₁ t₂, (q t).re = R ∧ (q t).im ∈ Ioo (N : ℝ) (N + 1) := fun t ht => by
    constructor
    · simp only [q, Complex.add_re, Complex.smul_re, smul_eq_mul, he₁, he₂]
      ring
    · simp only [q, Complex.add_im, Complex.smul_im]
      exact convex_Ioo _ _ (hheight t₁ h₁ he₁ rfl) (hheight t₂ h₂ he₂ hfl.symm)
        (sub_nonneg.2 ((div_le_one hd).2 (by linarith [ht.2])))
        (div_nonneg (by linarith [ht.1]) hd.le) (by ring)
  have hline : ∀ z : ℂ, z.re = R → z.im ∈ Ioo (N : ℝ) (N + 1) → z ∈ spotStrip k \ spots :=
    fun z hz hN => ⟨show z.re ∈ Icc _ _ from hz ▸ hR, fun ⟨a, b, _, hb⟩ => by
      have : N < b ∧ b < N + 1 :=
        ⟨by exact_mod_cast hb ▸ hN.1, by exact_mod_cast hb ▸ hN.2⟩
      omega⟩
  have hH : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1, H p ∈ spotStrip k \ spots := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    obtain ⟨hqr, hqi⟩ := hq t ht
    rcases ht.1.eq_or_lt with rfl | h1
    · have : H (t₁, u) = q t₁ := by
        simp only [H, hq₁, ← add_smul, sub_add_cancel, one_smul]
      rw [this]; exact hline _ hqr hqi
    rcases ht.2.eq_or_lt with rfl | h2
    · have : H (t, u) = q t := by
        simp only [H, hq₂, ← add_smul, sub_add_cancel, one_smul]
      rw [this]; exact hline _ hqr hqi
    rcases hu.2.eq_or_lt with rfl | hu1
    · have : H (t, 1) = q t := by simp [H]
      rw [this]; exact hline _ hqr hqi
    have hi := hin t ⟨h1, h2⟩
    have hre : (H (t, u)).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
      simp only [H, Complex.add_re, Complex.smul_re, smul_eq_mul, hqr]
      have e1 := mul_lt_mul_of_pos_left hi.1 (sub_pos.2 hu1)
      have e2 := mul_lt_mul_of_pos_left hi.2 (sub_pos.2 hu1)
      have e3 := mul_le_mul_of_nonneg_left hR.1 hu.1
      have e4 := mul_le_mul_of_nonneg_left hR.2 hu.1
      constructor <;> linarith
    refine ⟨Ioo_subset_Icc_self hre, fun ⟨a, b, ha, _⟩ => ?_⟩
    rw [ha] at hre
    have : k < a ∧ a < k + 1 := ⟨by exact_mod_cast (show (k : ℝ) < a by linarith [hre.1]),
      by exact_mod_cast (show (a : ℝ) < k + 1 by linarith [hre.2])⟩
    omega
  have hHc : ContinuousOn H (Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1) := by
    have hc' : ContinuousOn (fun p : ℝ × ℝ => c p.1) (Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1) :=
      hc.comp continuous_fst.continuousOn fun p hp => hp.1
    exact ((continuousOn_const.sub continuous_snd.continuousOn).smul hc').add
      (continuous_snd.continuousOn.smul (by fun_prop))
  have hmem : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1, Φ.chart (H p) ∈ Φ.part i ∩ L := fun p hp =>
    ⟨hk ▸ Φ.image_strip k (mem_image_of_mem _ (hH p hp)), (Φ.chart_mem (hH p hp).2).1⟩
  have hGc : ContinuousOn (fun p => G (Φ.chart (H p))) (Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1) :=
    hG.comp (fun p hp =>
      (Φ.continuousAt_chart (hH p hp).2).comp_continuousWithinAt (hHc p hp)) hmem
  have hb : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1, (H p).re = R → G (Φ.chart (H p)) = 1 :=
    fun p hp hr => hone _ (hmem p hp) <| (Φ.chart_mem_dividing _ (hH p hp).2).2
      ⟨k + x, by push_cast; exact hr⟩
  have h₀ : (t₁, (0 : ℝ)) ∈ Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1 := ⟨h₁, left_mem_Icc.2 zero_le_one⟩
  -- one coordinate
  have key : ∀ f : Circle × Circle → Circle, Continuous f → f 1 = 1 → ∃ r : ℝ → ℝ, Continuous r ∧
      (∀ t ∈ Icc t₁ t₂, f (G (Φ.chart (c t))) = Circle.exp (2 * π * r t)) ∧ r t₁ = r t₂ := by
    intro f hf hf1
    obtain ⟨r, hr, -, he⟩ := exists_lift_rectangle hlt.le zero_le_one
      (hf.comp_continuousOn hGc) h₀ (t₀ := 0) (by
        rw [Function.comp_apply, hb _ h₀ (by simp [H, he₁]), hf1]; simp)
    have hint : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1, (H p).re = R → ∃ n : ℤ, r p = n :=
      fun p hp hp' => by
        obtain ⟨n, hn⟩ := exists_int_of_exp_eq (t := 0) ((he p hp).trans (by
          rw [Function.comp_apply, hb p hp hp', hf1]; simp))
        exact ⟨n, by simpa using hn⟩
    have hside : ∀ t ∈ ({t₁, t₂} : Set ℝ), r (t, 0) = r (t, 1) := by
      intro t ht
      refine eq_of_intValued isPreconnected_Icc (f := fun u => r (t, u))
        (hr.comp (by fun_prop)).continuousOn (fun u hu => hint _ ⟨?_, hu⟩ ?_)
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      · rcases ht with rfl | rfl
        exacts [h₁, h₂]
      · rcases ht with rfl | rfl <;> simp [H, hq₁, hq₂, he₁, he₂] <;> ring
    have htop : r (t₁, 1) = r (t₂, 1) := eq_of_intValued isPreconnected_Icc
      (f := fun t => r (t, 1)) (hr.comp (by fun_prop)).continuousOn
      (fun t ht => hint _ ⟨ht, right_mem_Icc.2 zero_le_one⟩ (by simp [H, (hq t ht).1])) h₁ h₂
    refine ⟨fun t => r (t, 0), hr.comp (by fun_prop), fun t ht => ?_, ?_⟩
    · have := (he (t, 0) ⟨ht, left_mem_Icc.2 zero_le_one⟩).symm
      simpa [H] using this
    · change r (t₁, 0) = r (t₂, 0)
      rw [hside t₁ (by simp), hside t₂ (by simp), htop]
  obtain ⟨r, hr, her, hre⟩ := key Prod.fst continuous_fst rfl
  obtain ⟨s, hs, hes, hse⟩ := key Prod.snd continuous_snd rfl
  exact ⟨fun t => ⟨r t, s t⟩, (Complex.equivRealProdCLM.symm.continuous.comp
    (hr.prodMk hs)).continuousOn, fun t ht => Prod.ext (her t ht) (hes t ht),
    Complex.ext hre hse⟩

end LevelFrame

end Manifold3.SeifertIsotopy

end
