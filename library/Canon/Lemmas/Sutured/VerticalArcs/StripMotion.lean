/-
Motions of the plane that are periodic along the strip and keep its two edges.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Port.Analysis.PeriodicWindow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Motions of a strip

The universal cover of a collar of an annulus is the plane, with the angle as real part and the
height as imaginary part: the edges of the annulus are the lines at heights `-1` and `1`.  A strip
motion is a smooth family of diffeomorphisms of the plane that starts at the identity, commutes
with the translation by a full turn, rests far from the axis and keeps both edges.  Such motions
compose and are reversed; compactly supported families in a window narrower than a turn repeat to
strip motions.

## Main definitions

* `Sutured.IsStripMotion G`

## Main results

* `Sutured.IsStripMotion.of_supportedFamily`: periodic repetition.
* `Sutured.IsStripMotion.translate`: change of the base angle.
* `Sutured.IsStripMotion.exists_stretch`: a neighbourhood of the strip is stretched to height
  three.
-/

open Complex Set Filter Function
open scoped Real ContDiff Topology

noncomputable section

namespace Sutured

/-- A smooth family of diffeomorphisms of the plane from the identity, periodic in the real
direction with period `2π`, resting at great height, that keeps the lines at heights `-1`, `1`. -/
structure IsStripMotion (G : ℝ → ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry G)
  exists_inverse : ∃ G' : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (uncurry G') ∧
    ∀ τ z, G' τ (G τ z) = z ∧ G τ (G' τ z) = z
  zero : ∀ z, G 0 z = z
  periodic : ∀ τ z, G τ (z + (2 * π : ℝ)) = G τ z + (2 * π : ℝ)
  bounded : ∃ R : ℝ, ∀ τ z, R ≤ |z.im| → G τ z = z
  edge : ∀ e ∈ ({-1, 1} : Set ℝ), ∀ τ z, (G τ z).im = e ↔ z.im = e

namespace IsStripMotion

variable {G H : ℝ → ℂ → ℂ}

/-- The motion at rest. -/
theorem refl : IsStripMotion fun _ z => z :=
  ⟨contDiff_snd, ⟨fun _ z => z, contDiff_snd, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ => rfl,
    fun _ _ => rfl, ⟨0, fun _ _ _ => rfl⟩, fun _ _ _ _ => Iff.rfl⟩

/-- Strip motions compose stage by stage. -/
theorem comp (hH : IsStripMotion H) (hG : IsStripMotion G) :
    IsStripMotion fun τ z => H τ (G τ z) := by
  obtain ⟨G', hG', hGi⟩ := hG.exists_inverse
  obtain ⟨H', hH', hHi⟩ := hH.exists_inverse
  obtain ⟨R, hR⟩ := hG.bounded
  obtain ⟨R', hR'⟩ := hH.bounded
  refine ⟨hH.contDiff.comp (contDiff_fst.prodMk hG.contDiff),
    ⟨fun τ z => G' τ (H' τ z), hG'.comp (contDiff_fst.prodMk hH'), fun τ z =>
      ⟨by simp only [(hHi τ _).1, (hGi τ z).1], by simp only [(hGi τ _).2, (hHi τ z).2]⟩⟩,
    fun z => by simp only [hG.zero, hH.zero], fun τ z => by simp only [hG.periodic, hH.periodic],
    ⟨max R R', fun τ z hz => ?_⟩, fun e he τ z => (hH.edge e he τ _).trans (hG.edge e he τ z)⟩
  simp only [hR τ z ((le_max_left _ _).trans hz), hR' τ z ((le_max_right _ _).trans hz)]

/-- The inverse of a strip motion is one. -/
theorem exists_symm (hG : IsStripMotion G) :
    ∃ G', IsStripMotion G' ∧ ∀ τ z, G' τ (G τ z) = z ∧ G τ (G' τ z) = z := by
  obtain ⟨G', hG', hi⟩ := hG.exists_inverse
  obtain ⟨R, hR⟩ := hG.bounded
  refine ⟨G', ⟨hG', ⟨G, hG.contDiff, fun τ z => ⟨(hi τ z).2, (hi τ z).1⟩⟩, fun z => ?_,
    fun τ z => ?_, ⟨R, fun τ z hz => ?_⟩, fun e he τ z => ?_⟩, hi⟩
  · simpa [hG.zero] using (hi 0 z).1
  · have h := hG.periodic τ (G' τ z)
    rw [(hi τ z).2] at h
    rw [← h, (hi τ _).1]
  · conv_lhs => rw [← hR τ z hz]
    exact (hi τ z).1
  · rw [← hG.edge e he τ (G' τ z), (hi τ z).2]

/-- The stages are smooth. -/
theorem contDiff_stage (hG : IsStripMotion G) (τ : ℝ) : ContDiff ℝ ∞ (G τ) :=
  hG.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The stages are bijective. -/
theorem bijective (hG : IsStripMotion G) (τ : ℝ) : Bijective (G τ) := by
  obtain ⟨G', -, hi⟩ := hG.exists_inverse
  exact bijective_iff_has_inverse.2 ⟨G' τ, fun z => (hi τ z).1, fun z => (hi τ z).2⟩

/-- The stages have bijective differentials. -/
theorem bijective_fderiv (hG : IsStripMotion G) (τ : ℝ) (z : ℂ) :
    Bijective (fderiv ℝ (G τ) z) := by
  obtain ⟨G', hG', hi⟩ := hG.exists_symm
  have d1 := (hG.contDiff_stage τ).differentiable (by simp)
  have d2 := (hG'.contDiff_stage τ).differentiable (by simp)
  have e : (fderiv ℝ (G' τ) (G τ z)).comp (fderiv ℝ (G τ) z) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp z (d2 _) (d1 z),
      show G' τ ∘ G τ = id from funext fun w => (hi τ w).1, fderiv_id]
  have hinj : Injective (fderiv ℝ (G τ) z) := fun u v h => by
    simpa using (DFunLike.congr_fun e u).symm.trans
      ((congrArg (fderiv ℝ (G' τ) (G τ z)) h).trans (DFunLike.congr_fun e v))
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (G τ) z).toLinearMap) hinj⟩

/-- The stages commute with all turns. -/
theorem periodic_int (hG : IsStripMotion G) (τ : ℝ) (z : ℂ) (k : ℤ) :
    G τ (z + k * (2 * π : ℝ)) = G τ z + k * (2 * π : ℝ) := by
  have h : Periodic (fun w => G τ w - w) ((2 * π : ℝ) : ℂ) := fun w => by
    simp only [hG.periodic]
    ring
  have h' := h.int_mul k z
  linear_combination h'

/-- Every stage keeps the side above an edge. -/
theorem le_im_iff (hG : IsStripMotion G) {e : ℝ} (he : e ∈ ({-1, 1} : Set ℝ)) (τ : ℝ) (z : ℂ) :
    e ≤ (G τ z).im ↔ e ≤ z.im := by
  have hc : Continuous fun s => (G s z).im :=
    continuous_im.comp (hG.contDiff.continuous.comp (continuous_id.prodMk continuous_const))
  rcases eq_or_ne z.im e with h | h
  · simp [(hG.edge e he τ z).2 h, h]
  have hne : ∀ s, (G s z).im ≠ e := fun s hs => h ((hG.edge e he s z).1 hs)
  have key : ∀ s t, e < (G s z).im → e < (G t z).im := fun s t hs => by
    by_contra hn
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 hn⟩ ⟨s, hs.le⟩
    exact hne r hr
  constructor <;> intro h'
  · have := key τ 0 (lt_of_le_of_ne h' (hne τ).symm)
    rw [hG.zero] at this
    exact this.le
  · refine (key 0 τ ?_).le
    rw [hG.zero]
    exact lt_of_le_of_ne h' h.symm

/-- Every stage keeps the side below an edge. -/
theorem im_le_iff (hG : IsStripMotion G) {e : ℝ} (he : e ∈ ({-1, 1} : Set ℝ)) (τ : ℝ) (z : ℂ) :
    (G τ z).im ≤ e ↔ z.im ≤ e := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hG.edge e he τ z]
  simp only [← not_le, hG.le_im_iff he τ z]

/-- Every stage keeps the closed strip. -/
theorem abs_im_le_one_iff (hG : IsStripMotion G) (τ : ℝ) (z : ℂ) :
    |(G τ z).im| ≤ 1 ↔ |z.im| ≤ 1 := by
  rw [abs_le, abs_le, hG.le_im_iff (by simp) τ z, hG.im_le_iff (by simp) τ z]

/-- A family with compact support in a window narrower than a turn, that keeps the edges, repeats
to a strip motion. -/
theorem of_supportedFamily {Θ : ℝ → ℂ → ℂ} {a b : ℝ} (hab : a < b) (hb : b ≤ a + 2 * π)
    (hΘ : Manifold.IsSupportedFamily {z : ℂ | a < z.re ∧ z.re < b} Θ)
    (hedge : ∀ e ∈ ({-1, 1} : Set ℝ), ∀ τ z, (Θ τ z).im = e ↔ z.im = e) :
    ∃ G, IsStripMotion G ∧ (∀ τ z, z.re ∈ Icc a b → G τ z = Θ τ z) ∧
      ∀ τ z, (∀ k : ℤ, z.re + k * (2 * π) ∉ Ioo a b) → G τ z = z := by
  obtain ⟨hΘs, hΘ0, hΘinv, C, hC, hCO, hfix⟩ := id hΘ
  obtain ⟨Θ', hΘ', hΘΘ'⟩ := hΘ.exists_inverse
  obtain ⟨hΘ's, -, -, C', hC', hC'O, hfix'⟩ := id hΘ'
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  -- a shorter window containing both supports
  obtain ⟨s, f, hsf, has, hfb, hCsf⟩ : ∃ s f : ℝ, s < f ∧ a < s ∧ f < b ∧
      ∀ z ∈ C ∪ C', z.re ∈ Ioo s f := by
    rcases (C ∪ C').eq_empty_or_nonempty with he | hne
    · exact ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith, by linarith, by simp [he]⟩
    obtain ⟨z₀, hz₀, hmin⟩ := (hC.union hC').exists_isMinOn hne continuous_re.continuousOn
    obtain ⟨z₁, hz₁, hmax⟩ := (hC.union hC').exists_isMaxOn hne continuous_re.continuousOn
    have h0 : a < z₀.re := (union_subset hCO hC'O hz₀).1
    have h1 : z₁.re < b := (union_subset hCO hC'O hz₁).2
    refine ⟨(a + z₀.re) / 2, (z₁.re + b) / 2, ?_, by linarith, by linarith, fun z hz => ⟨?_, ?_⟩⟩
    · linarith [show z₀.re ≤ z₁.re from hmax hz₀]
    · linarith [show z₀.re ≤ z.re from hmin hz]
    · linarith [show z.re ≤ z₁.re from hmax hz]
  -- the displacement of either family, repeated
  have hrep : ∀ (F : ℝ → ℂ → ℂ), ContDiff ℝ ∞ (uncurry F) →
      (∀ τ z, z.re ∉ Ioo s f → F τ z = z) →
      ∃ P : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (uncurry P) ∧
        (∀ τ z, P τ (z + (2 * π : ℝ)) = P τ z + (2 * π : ℝ)) ∧
        (∀ τ z, z.re ∈ Icc s f → P τ z = F τ z) ∧
        ∀ τ z, (∀ k : ℤ, z.re + k * (2 * π) ∉ Ioo s f) → P τ z = z := by
    intro F hF hFfix
    obtain ⟨w, hw, hwper, hweq, hw0⟩ := Port.exists_periodic_window (X := ℝ × ℝ) (F := ℂ)
      (s := s / (2 * π)) (f := f / (2 * π))
      (by rw [div_add_one hp.ne', div_lt_div_iff_of_pos_right hp]; linarith)
      (g := fun q : (ℝ × ℝ) × ℝ =>
        F q.1.1 ((2 * π * q.2 : ℝ) + q.1.2 * I) - ((2 * π * q.2 : ℝ) + q.1.2 * I))
      (by
        have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => ((2 * π * q.2 : ℝ) + q.1.2 * I : ℂ) :=
          (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).add
            ((ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul contDiff_const)
        exact (hF.comp ((contDiff_fst.comp contDiff_fst).prodMk h1)).sub h1)
      (fun q t ht => by
        refine sub_eq_zero.2 (hFfix _ _ ?_)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero]
        contrapose! ht
        exact ⟨by rw [div_lt_iff₀ hp]; linarith [ht.1], by rw [lt_div_iff₀ hp]; linarith [ht.2]⟩)
    refine ⟨fun τ z => z + w ((τ, z.im), z.re / (2 * π)), ?_, fun τ z => ?_, fun τ z hz => ?_,
      fun τ z hz => ?_⟩
    · exact contDiff_snd.add (hw.comp ((contDiff_fst.prodMk (imCLM.contDiff.comp contDiff_snd)
        ).prodMk ((reCLM.contDiff.comp contDiff_snd).div_const _)))
    · have h : (z + (2 * π : ℝ)).re / (2 * π) = z.re / (2 * π) + ((1 : ℤ) : ℝ) := by
        rw [add_re, ofReal_re, add_div, div_self hp.ne', Int.cast_one]
      simp only [h, hwper, add_im, ofReal_im, add_zero]
      ring
    · simp only
      rw [hweq _ _ ⟨div_le_div_of_nonneg_right hz.1 hp.le, div_le_div_of_nonneg_right hz.2 hp.le⟩,
        mul_div_cancel₀ _ hp.ne', re_add_im, add_sub_cancel]
    · simp only
      rw [hw0 _ _ fun m hm => hz m ?_, add_zero]
      obtain ⟨h1, h2⟩ := hm
      rw [div_add' _ _ _ hp.ne', div_lt_div_iff_of_pos_right hp] at h1 h2
      exact ⟨h1, h2⟩
  have hout : ∀ (F : ℝ → ℂ → ℂ) (K : Set ℂ), K ⊆ C ∪ C' → (∀ τ, ∀ z ∉ K, F τ z = z) →
      ∀ τ z, z.re ∉ Ioo s f → F τ z = z := fun F K hK hF τ z hz =>
    hF τ z fun h => hz (hCsf z (hK h))
  obtain ⟨P, hPs, hPp, hPe, hP0⟩ := hrep Θ hΘs (hout Θ C subset_union_left hfix)
  obtain ⟨Q, hQs, hQp, hQe, hQ0⟩ := hrep Θ' hΘ's (hout Θ' C' subset_union_right hfix')
  -- every point is a translate of one in a window about the support
  have hcell : ∀ z : ℂ, ∃ (k : ℤ), (z - k * (2 * π : ℝ)).re ∈ Ioo s f ∨
      ∀ m : ℤ, z.re + m * (2 * π) ∉ Ioo s f := fun z => by
    by_cases h : ∃ m : ℤ, z.re + m * (2 * π) ∈ Ioo s f
    · obtain ⟨m, hm⟩ := h
      refine ⟨-m, .inl ?_⟩
      simpa [sub_re, mul_re] using hm
    · exact ⟨0, .inr fun m hm => h ⟨m, hm⟩⟩
  have hPk : ∀ τ z (k : ℤ), P τ (z + k * (2 * π : ℝ)) = P τ z + k * (2 * π : ℝ) := fun τ z k => by
    have h : Periodic (fun w => P τ w - w) ((2 * π : ℝ) : ℂ) := fun w => by
      simp only [hPp]
      ring
    have h' := h.int_mul k z
    linear_combination h'
  have hQk : ∀ τ z (k : ℤ), Q τ (z + k * (2 * π : ℝ)) = Q τ z + k * (2 * π : ℝ) := fun τ z k => by
    have h : Periodic (fun w => Q τ w - w) ((2 * π : ℝ) : ℂ) := fun w => by
      simp only [hQp]
      ring
    have h' := h.int_mul k z
    linear_combination h'
  have hinto : ∀ (F F' : ℝ → ℂ → ℂ), (∀ τ z, F' τ (F τ z) = z) →
      (∀ τ z, z.re ∉ Ioo s f → F' τ z = z) → ∀ τ z, z.re ∈ Ioo s f → (F τ z).re ∈ Ioo s f :=
    fun F F' hi hF' τ z hz => by
      by_contra hn
      exact hn (by rwa [← hi τ z, hF' τ _ hn] at hz)
  have hPQ : ∀ τ z, Q τ (P τ z) = z ∧ P τ (Q τ z) = z := fun τ z => by
    obtain ⟨k, hk | hk⟩ := hcell z
    · have hz : z = (z - k * (2 * π : ℝ)) + k * (2 * π : ℝ) := by ring
      refine ⟨?_, ?_⟩
      · rw [hz, hPk, hQk, hPe τ _ (Ioo_subset_Icc_self hk), hQe τ _ (Ioo_subset_Icc_self
          (hinto Θ Θ' (fun τ w => (hΘΘ' τ w).1) (hout Θ' C' subset_union_right hfix') τ _ hk)),
          (hΘΘ' τ _).1]
      · rw [hz, hQk, hPk, hQe τ _ (Ioo_subset_Icc_self hk), hPe τ _ (Ioo_subset_Icc_self
          (hinto Θ' Θ (fun τ w => (hΘΘ' τ w).2) (hout Θ C subset_union_left hfix) τ _ hk)),
          (hΘΘ' τ _).2]
    · rw [hP0 τ z hk, hQ0 τ z hk]
      exact ⟨hP0 τ z hk ▸ rfl, hP0 τ z hk⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ C, |z.im| < R := by
    obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn continuous_im.continuousOn
    exact ⟨R + 1, fun z hz => lt_add_of_le_of_pos (hR z hz) one_pos⟩
  refine ⟨P, ⟨hPs, ⟨Q, hQs, hPQ⟩, fun z => ?_, hPp, ⟨R, fun τ z hz => ?_⟩,
    fun e he τ z => ?_⟩, fun τ z hz => ?_, fun τ z hz => hP0 τ z fun k hk =>
      hz k ⟨has.trans hk.1, hk.2.trans hfb⟩⟩
  · obtain ⟨k, hk | hk⟩ := hcell z
    · rw [show z = (z - k * (2 * π : ℝ)) + k * (2 * π : ℝ) by ring, hPk,
        hPe 0 _ (Ioo_subset_Icc_self hk), hΘ0]
    · exact hP0 0 z hk
  · obtain ⟨k, hk | hk⟩ := hcell z
    · rw [show z = (z - k * (2 * π : ℝ)) + k * (2 * π : ℝ) by ring, hPk,
        hPe τ _ (Ioo_subset_Icc_self hk), hfix τ _ fun h => ?_]
      have := hR _ h
      simp only [sub_im, mul_im, intCast_im, ofReal_im, mul_zero, zero_mul, add_zero,
        sub_zero] at this
      linarith
    · exact hP0 τ z hk
  · obtain ⟨k, hk | hk⟩ := hcell z
    · rw [show z = (z - k * (2 * π : ℝ)) + k * (2 * π : ℝ) by ring, hPk,
        hPe τ _ (Ioo_subset_Icc_self hk)]
      simpa using hedge e he τ (z - k * (2 * π : ℝ))
    · rw [hP0 τ z hk]
  · by_cases h : z.re ∈ Icc s f
    · exact hPe τ z h
    rw [hout Θ C subset_union_left hfix τ z fun h' => h (Ioo_subset_Icc_self h')]
    refine hP0 τ z fun k hk => h ?_
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) * (2 * π) < 2 * π := by linarith [hz.1, hk.2]
      have h2 : -(2 * π) < (k : ℝ) * (2 * π) := by linarith [hz.2, hk.1]
      have h1' : k < 1 := by exact_mod_cast (mul_lt_iff_lt_one_left hp).1 h1
      have h2' : -1 < k := by
        have : ((-1 : ℤ) : ℝ) * (2 * π) < k * (2 * π) := by push_cast; linarith
        exact_mod_cast lt_of_mul_lt_mul_right this hp.le
      omega
    subst hk0
    simpa using Ioo_subset_Icc_self hk

/-- A strip motion seen from a base angle `b`. -/
theorem translate (hG : IsStripMotion G) (b : ℝ) : IsStripMotion fun τ z => G τ (z - b) + b := by
  obtain ⟨G', hG', hi⟩ := hG.exists_inverse
  obtain ⟨R, hR⟩ := hG.bounded
  refine ⟨(hG.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add
      contDiff_const,
    ⟨fun τ z => G' τ (z - b) + b, (hG'.comp (contDiff_fst.prodMk
      (contDiff_snd.sub contDiff_const))).add contDiff_const, fun τ z =>
        ⟨by simp [(hi τ _).1], by simp [(hi τ _).2]⟩⟩,
    fun z => by simp [hG.zero], fun τ z => ?_,
    ⟨R, fun τ z hz => by
      simp [hR τ _ (show R ≤ |(z - (b : ℂ)).im| by rwa [sub_im, ofReal_im, sub_zero])]⟩,
    fun e he τ z => by simpa using hG.edge e he τ (z - b)⟩
  show G τ (z + (2 * π : ℝ) - b) + b = _
  rw [add_sub_right_comm, hG.periodic]
  ring

/-- A motion in the height alone that carries the strip of half width `1 + η` onto that of half
width `3`. -/
theorem exists_stretch {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ G, IsStripMotion G ∧ ∀ x t : ℝ, |(G 1 (x + t * I)).im| ≤ 3 → |t| ≤ 1 + η ∧
      (G 1 (x + t * I)).re = x := by
  -- the speed: one on `1 + η ≤ |t| ≤ 3`, outwards, and zero at the edges
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (t - 1) / η - 1) *
    Real.smoothTransition (4 - t) with hφdef
  have hφs : ContDiff ℝ ∞ φ := (Real.smoothTransition.contDiff.comp
      ((((contDiff_id.sub contDiff_const)).const_smul (2 : ℝ) |>.div_const η).sub
        contDiff_const)).mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hφ1 : ∀ t ∈ Icc (1 + η) 3, φ t = 1 := fun t ht => by
    have h : 1 ≤ 2 * (t - 1) / η - 1 := by
      have : 2 ≤ 2 * (t - 1) / η := by rw [le_div_iff₀ hη]; linarith [ht.1]
      linarith
    simp [hφdef, Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 - t by linarith [ht.2])]
  have hφ0 : ∀ t, t ≤ 1 ∨ 4 ≤ t → φ t = 0 := fun t ht => by
    rcases ht with ht | ht
    · have : 2 * (t - 1) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      simp [hφdef, Real.smoothTransition.zero_of_nonpos (show 2 * (t - 1) / η - 1 ≤ 0 by linarith)]
    · simp [hφdef, Real.smoothTransition.zero_of_nonpos (show 4 - t ≤ 0 by linarith)]
  set v : ℝ → ℝ := fun t => φ t - φ (-t) with hvdef
  have hv : ContDiff ℝ ∞ v := hφs.sub (hφs.comp contDiff_neg)
  have hsupp : HasCompactSupport v :=
    HasCompactSupport.intro (isCompact_Icc (a := (-4 : ℝ)) (b := 4)) fun t ht => by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · simp [hvdef, hφ0 t (.inl (by linarith)), hφ0 (-t) (.inr (by linarith))]
      · simp [hvdef, hφ0 t (.inr (by linarith)), hφ0 (-t) (.inl (by linarith))]
  obtain ⟨θ, hθs, hθ0, hθd, hθadd, hθfix⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  have hfix1 : ∀ e ∈ ({-1, 1} : Set ℝ), v e = 0 := by
    rintro e (rfl | rfl) <;> simp [hvdef, hφ0]
  have hinv : ∀ u t, θ (-u) (θ u t) = t := fun u t => by rw [← hθadd, neg_add_cancel, hθ0]
  have hinj : ∀ u, Injective (θ u) := fun u => LeftInverse.injective (g := θ (-u)) (hinv u)
  have hmono : StrictMono (θ (2 - η)) := by
    refine Continuous.strictMono_of_inj ?_ (hinj _) |>.resolve_right fun ha => ?_
    · exact hθs.continuous.comp (continuous_const.prodMk continuous_id)
    · have := ha (show (-1 : ℝ) < 1 by norm_num)
      rw [hθfix _ _ (hfix1 1 (by simp)), hθfix _ _ (hfix1 (-1) (by simp))] at this
      linarith
  -- the flow carries `±(1 + η)` to `±3`
  have hend : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → θ (2 - η) (σ * (1 + η)) = σ * 3 := fun σ hσ => by
    have hline : ∀ u ∈ Icc (0 : ℝ) (2 - η), HasDerivWithinAt
        (fun u => σ * (1 + η + u)) (v (σ * (1 + η + u))) (Icc 0 (2 - η)) u := fun u hu => by
      have hval : v (σ * (1 + η + u)) = σ := by
        have h1 := hφ1 (1 + η + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h0 := hφ0 (-(1 + η + u)) (.inl (by linarith [hu.1]))
        show φ (σ * (1 + η + u)) - φ (-(σ * (1 + η + u))) = σ
        rcases hσ with rfl | rfl
        · rw [one_mul, h1, h0, sub_zero]
        · rw [neg_one_mul, neg_neg, h1, h0, zero_sub]
      rw [hval]
      simpa using (((hasDerivAt_id u).const_add (1 + η)).const_mul σ).hasDerivWithinAt
    obtain ⟨K, C, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hv.of_le (by simp)) hsupp
    have := ODE_solution_unique (v := fun _ => v) (K := K) (fun _ => hK)
      (f := fun u => θ u (σ * (1 + η))) (g := fun u => σ * (1 + η + u)) (a := 0) (b := 2 - η)
      ((hθs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
      (fun u _ => (hθd u _).hasDerivWithinAt) (by fun_prop)
      (fun u hu =>
        ((hline u (Ico_subset_Icc_self hu)).mono Ico_subset_Icc_self).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Iio (2 - η), isOpen_Iio, hu.2, fun w hw => ⟨le_trans hu.1 hw.2, hw.1⟩⟩))
      (by simp [hθ0]) (right_mem_Icc.2 (by linarith))
    simpa [show 1 + η + (2 - η) = (3 : ℝ) by ring] using this
  refine ⟨fun τ z => z.re + θ ((2 - η) * τ) z.im * I, ⟨?_, ⟨fun τ z =>
      z.re + θ (-((2 - η) * τ)) z.im * I, ?_, fun τ z => ?_⟩, fun z => ?_, fun τ z => ?_,
      ⟨4, fun τ z hz => ?_⟩, fun e he τ z => ?_⟩, fun x t hxt => ?_⟩
  · exact (ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).add
      ((ofRealCLM.contDiff.comp (hθs.comp ((contDiff_const.mul contDiff_fst).prodMk
        (imCLM.contDiff.comp contDiff_snd)))).mul contDiff_const)
  · exact (ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).add
      ((ofRealCLM.contDiff.comp (hθs.comp ((contDiff_const.mul contDiff_fst).neg.prodMk
        (imCLM.contDiff.comp contDiff_snd)))).mul contDiff_const)
  · have h1 := hinv ((2 - η) * τ) z.im
    have h2 := hinv (-((2 - η) * τ)) z.im
    rw [neg_neg] at h2
    constructor <;> apply Complex.ext <;> simp [h1, h2]
  · apply Complex.ext <;> simp [hθ0]
  · apply Complex.ext <;> simp
  · have hvz : v z.im = 0 := by
      rcases le_abs.1 hz with h | h
      · simp [hvdef, hφ0 z.im (.inr h), hφ0 (-z.im) (.inl (by linarith))]
      · simp [hvdef, hφ0 z.im (.inl (by linarith)), hφ0 (-z.im) (.inr h)]
    apply Complex.ext <;> simp [hθfix _ _ hvz]
  · simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero, zero_add,
      add_zero]
    refine ⟨fun h => hinj ((2 - η) * τ) (h.trans (hθfix _ _ (hfix1 e he)).symm), fun h => ?_⟩
    rw [h, hθfix _ _ (hfix1 e he)]
  · simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, zero_add, add_zero, sub_zero] at hxt ⊢
    rw [abs_le] at hxt ⊢
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · refine hmono.le_iff_le.1 ?_
      rw [show -(1 + η) = (-1 : ℝ) * (1 + η) by ring, hend _ (.inr rfl)]
      linarith [hxt.1]
    · refine hmono.le_iff_le.1 ?_
      have := hend 1 (.inl rfl)
      rw [one_mul, one_mul] at this
      rw [this]
      exact hxt.2

end IsStripMotion

end Sutured
