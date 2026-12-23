/-
The two sides of the middle level as standard sides.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.OvalArc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.SideSet
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageRound
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageSlab
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageWide

/-!
# The sides of the middle level

The wide, the slab and the round stage, one after the other, carry the lower side of the middle
level to the collar of the bottom core with one half of the fibre over the middle of the pants,
and the upper side to the other two collars with the other half. They keep the real axis of the
pants with its three intervals, and the part of the level over the outer oval goes to the wall
of the outer collar with the fibre coordinate doubled.

## Main results

* `Manifold3.SeifertBlocks.exists_stage_track`, `Manifold3.SeifertBlocks.exists_stage_sides`
-/

open Set Function
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The axis and the intervals, kept by a push along a ray of `1 - s²`. -/
theorem real_iff_of_ray {s s' : ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hv : 1 - s' ^ 2 = (μ : ℂ) * (1 - s ^ 2)) (hpos : s ≠ 0 → 0 < (s' * conj s).re)
    (hzero : s = 0 → s' = 0) :
    (s.im = 0 ↔ s'.im = 0) ∧
      (s.im = 0 → (s.re < -1 ↔ s'.re < -1) ∧ (1 < s.re ↔ 1 < s'.re)) := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [hzero rfl]
  have hd := hpos h0
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hd
  have him := congrArg Complex.im hv
  have hre := congrArg Complex.re hv
  simp only [sq, Complex.sub_im, Complex.sub_re, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, zero_mul, add_zero,
    sub_zero] at him hre
  have hiff : s.im = 0 ↔ s'.im = 0 := by
    constructor
    · intro h
      rw [h] at hd him
      have hne : s'.re ≠ 0 := fun h' => by rw [h'] at hd; linarith
      exact (mul_eq_zero.1 (show s'.re * s'.im = 0 by nlinarith)).resolve_left hne
    · intro h
      rw [h] at hd him
      have hne : s.re ≠ 0 := fun h' => by rw [h'] at hd; linarith
      exact (mul_eq_zero.1 (show s.re * s.im = 0 by nlinarith)).resolve_left hne
  refine ⟨hiff, fun h => ?_⟩
  rw [h, hiff.1 h] at hd hre
  have hpp : 0 < s'.re * s.re := by linarith
  have h2 : 1 - s'.re * s'.re = μ * (1 - s.re * s.re) := by linarith
  rcases lt_or_gt_of_ne (fun h' : s.re = 0 => by rw [h'] at hpp; linarith) with hs | hs
  · have hs' : s'.re < 0 := by nlinarith
    refine ⟨⟨fun h' => ?_, fun h' => ?_⟩,
      iff_of_false (fun h' => by linarith) (fun h' => by linarith)⟩
    · by_contra hc
      nlinarith [mul_lt_mul_of_pos_left (show 1 - s.re * s.re < 0 by nlinarith) hμ]
    · by_contra hc
      nlinarith [mul_nonneg hμ.le (show 0 ≤ 1 - s.re * s.re by nlinarith)]
  · have hs' : 0 < s'.re := by nlinarith
    refine ⟨iff_of_false (fun h' => by linarith) (fun h' => by linarith),
      fun h' => ?_, fun h' => ?_⟩
    · by_contra hc
      nlinarith [mul_lt_mul_of_pos_left (show 1 - s.re * s.re < 0 by nlinarith) hμ]
    · by_contra hc
      nlinarith [mul_nonneg hμ.le (show 0 ≤ 1 - s.re * s.re by nlinarith)]

/-- A point pushed along its ray of `1 - s²` keeps the signs of `s.im`, and of `s.re` on the
real axis. -/
theorem signs_of_ray {s s' : ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hv : 1 - s' ^ 2 = (μ : ℂ) * (1 - s ^ 2)) (hpos : s ≠ 0 → 0 < (s' * conj s).re)
    (hzero : s = 0 → s' = 0) :
    ((0 ≤ s.im ↔ 0 ≤ s'.im) ∧ (s.im ≤ 0 ↔ s'.im ≤ 0)) ∧
      (s.im = 0 → (s.re ≤ 0 ↔ s'.re ≤ 0)) := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [hzero rfl]
  have hd := hpos h0
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hd
  have him := congrArg Complex.im hv
  simp only [sq, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_sub, zero_mul, add_zero] at him
  have h := mul_comm s'.re s'.im
  have hiff := (real_iff_of_ray hμ hv hpos hzero).1
  have hps : 0 < s.im → 0 < s'.im := fun hs => by
    refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) fun he => hs.ne' (hiff.2 he.symm)
    have h1 : s'.re * s'.im = μ * (s.re * s.im) := by linarith
    rcases le_or_gt 0 s.re with hr | hr
    · have : 0 ≤ s'.re * s'.im := h1 ▸ mul_nonneg hμ.le (mul_nonneg hr hs.le)
      have : s'.re ≤ 0 := by nlinarith
      nlinarith
    · have : s'.re * s'.im < 0 := h1 ▸ mul_neg_of_pos_of_neg hμ (mul_neg_of_neg_of_pos hr hs)
      have : 0 < s'.re := by nlinarith
      nlinarith
  have hns : s.im < 0 → s'.im < 0 := fun hs => by
    refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) fun he => hs.ne (hiff.2 he)
    have h1 : s'.re * s'.im = μ * (s.re * s.im) := by linarith
    rcases le_or_gt 0 s.re with hr | hr
    · have : s'.re * s'.im ≤ 0 := h1 ▸ mul_nonpos_of_nonneg_of_nonpos hμ.le
        (mul_nonpos_of_nonneg_of_nonpos hr hs.le)
      have : s'.re ≤ 0 := by nlinarith
      nlinarith
    · have : 0 < s'.re * s'.im := h1 ▸ mul_pos hμ (mul_pos_of_neg_of_neg hr hs)
      have : 0 < s'.re := by nlinarith
      nlinarith
  refine ⟨?_, fun hs => ?_⟩
  · rcases lt_trichotomy s.im 0 with hs | hs | hs
    · exact ⟨iff_of_false hs.not_ge (hns hs).not_ge, iff_of_true hs.le (hns hs).le⟩
    · rw [hs, hiff.1 hs]; exact ⟨Iff.rfl, Iff.rfl⟩
    · exact ⟨iff_of_true hs.le (hps hs).le, iff_of_false hs.not_ge (hps hs).not_ge⟩
  · rw [hs, hiff.1 hs] at hd
    constructor <;> intro hr <;> nlinarith

/-- **The sides of the middle level, tracked.** An isotopy that fixes the cores carries the two
sides of the middle level to the standard sides of the bottom end and of the other two ends. On
the level it keeps the real axis with its intervals, and it doubles the fibre coordinate over the
outer oval. -/
theorem exists_stage_track (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {u : ℝ} (hu : u ≤ -4) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ i t, k (B.torus i (t, 0)) = B.torus i (t, 0)) ∧
      k '' (B.height ε ⁻¹' Iic midValue) = B.stdSide u {0} 1 ∧
      k '' (B.height ε ⁻¹' Ici midValue) = B.stdSide u {1, 2} (-1) ∧
      (∀ φ, ∀ z ∈ domain, B.height ε (B.pants (φ, z)) = midValue → ∃ φ', ∃ z' ∈ domain,
        k (B.pants (φ, z)) = B.pants (φ', z') ∧ (z.im = 0 ↔ z'.im = 0) ∧
        (z.im = 0 → (z.re < 0 ↔ z'.re < 0) ∧ (3 / 4 < z.re ↔ 3 / 4 < z'.re)) ∧
        (Real.cos φ' ≤ 0 ↔ √2 * Real.cos φ ≤ 1) ∧
        ((0 ≤ Real.sin φ ↔ 0 ≤ Real.sin φ') ∧ (Real.sin φ ≤ 0 ↔ Real.sin φ' ≤ 0)) ∧
        ((0 ≤ z.im ↔ 0 ≤ z'.im) ∧ (z.im ≤ 0 ↔ z'.im ≤ 0)) ∧
        (z.im = 0 → (z.re ≤ 3 / 8 ↔ z'.re ≤ 3 / 8))) ∧
      ∃ X : ℝ → ℝ, Continuous X ∧ (∀ χ, ∀ k : ℤ, X (χ + k * (2 * π)) = X χ + k) ∧
        X 0 = -(1 / 4) ∧ X π = 1 / 4 ∧ ∀ χ φ, |φ| ≤ π / 4 →
          k (B.middlePoint (φ / (2 * π)) (hg.fullSheet (X χ, φ / (2 * π)))) =
            B.pants (2 * φ, ring 0 u χ) := by
  obtain ⟨k₁, hk₁, hf₁, hs₁⟩ := B.exists_stage_wide hε hε' hg
  obtain ⟨k₂, hk₂, hf₂, hs₂⟩ := B.exists_stage_slab
  obtain ⟨k₃, hk₃, hf₃, hs₃⟩ := B.exists_stage_round hu
  set k : M ≃ₜ M := k₃ * k₂ * k₁ with hk
  have hcore : ∀ i t, k (B.torus i (t, 0)) = B.torus i (t, 0) := fun i t => by
    show k₃ (k₂ (k₁ _)) = _
    rw [hf₁, hf₂, hf₃]
  have hmid : (-6 : ℝ) < midValue ∧ midValue < 6 := by
    obtain ⟨h1, h2⟩ := Sweep.potential_saddle_mem
    constructor <;> simp only [midValue] <;> linarith
  have key : ∀ x, (k x ∈ B.stdSide u {0} 1 ↔ B.height ε x ≤ midValue) ∧
      (k x ∈ B.stdSide u {1, 2} (-1) ↔ midValue ≤ B.height ε x) := by
    intro x
    rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    swap
    · rw [hcore, B.core_mem_stdSide_iff, B.core_mem_stdSide_iff, B.height_core]
      fin_cases i <;> simp [coreValue] <;> constructor <;> linarith [hmid.1, hmid.2]
    obtain ⟨s, rfl⟩ : ∃ s, Sweep.saddlePoint s = z :=
      ⟨(z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ), by
        rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]⟩
    obtain ⟨s', hs', e₁, -, -, hlo, hhi⟩ := hs₁ φ s hz
    obtain ⟨φ', e₂, hlo', hhi', -⟩ := hs₂ φ _ hs'
    obtain ⟨z', hz', e₃, hout, houteq, hin, hineq, -⟩ := hs₃ φ' _ hs'
    have hx : k (B.pants (φ, Sweep.saddlePoint s)) = B.pants (φ', z') := by
      show k₃ (k₂ (k₁ _)) = _
      rw [e₁, e₂, e₃]
    set l := ovalLog (Sweep.saddlePoint s') with hl
    rw [hx, B.pants_mem_stdSide_iff hz', B.pants_mem_stdSide_iff hz', hlo, hhi,
      ← ovalLog_saddlePoint, ← hl, hlo', hhi']
    obtain ⟨hr, hR⟩ := radii_of_le (show u ≤ -2 by linarith)
    have htri := Sweep.three_quarters_le z'
    have hmiddle : z' ∈ middleRegion u ↔ -(5 / 2) ≤ l ∧ l ≤ 5 / 2 := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
        · rcases hin.1 hlt.le with h | h
          · exact hlt.ne (hineq.2 (Or.inl (le_antisymm h h2)))
          · exact hlt.ne (hineq.2 (Or.inr (le_antisymm h h3)))
        · exact hlt.ne' (houteq.2 (le_antisymm h1 (hout.1 hlt.le)))
      · rintro ⟨h1, h2⟩
        refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
        · have := houteq.1 (le_antisymm h2 (hout.2 hlt.le))
          linarith
        · rcases hineq.1 (le_antisymm (hin.2 (Or.inl hlt.le)) h1) with h | h <;> linarith
        · rcases hineq.1 (le_antisymm (hin.2 (Or.inr hlt.le)) h1) with h | h <;> linarith
    constructor
    · simp only [mem_singleton_iff, exists_eq_left, collarEnd_zero, one_mul, ← hout, hmiddle]
      refine ⟨Or.imp id fun h => ⟨h.1.1, h.2⟩, fun h => ?_⟩
      rcases le_total (5 / 2) l with h' | h'
      · exact Or.inl h'
      · exact h.imp id fun h => ⟨⟨h.1, h'⟩, h.2⟩
    · simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, collarEnd_one,
        collarEnd_two, ← hin, hmiddle, neg_mul, one_mul, neg_nonpos]
      refine ⟨Or.imp id fun h => ⟨h.1.2, h.2⟩, fun h => ?_⟩
      rcases le_total l (-(5 / 2)) with h' | h'
      · exact Or.inl h'
      · exact h.imp id fun h => ⟨⟨h', h.1⟩, h.2⟩
  obtain ⟨X, hXc, hXs, hX0, hXπ, harc⟩ := hg.exists_ovalArc
  refine ⟨k, (hk₃.mul_one hk₂).mul_one hk₁, hcore, ?_, ?_, fun φ z hz hlev => ?_,
    X, hXc, hXs, hX0, hXπ, fun χ φ hφ => ?_⟩
  · refine Subset.antisymm (image_subset_iff.2 fun x hx => (key x).1.2 hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := k.surjective y
    exact mem_image_of_mem k ((key x).1.1 hy)
  · refine Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2.2 hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := k.surjective y
    exact mem_image_of_mem k ((key x).2.1 hy)
  · obtain ⟨ψ, s, hψs, rfl, rfl⟩ := B.exists_middlePoint (φ := φ) z
    obtain ⟨s', hs', e₁, ⟨μ, hμ, hv⟩, hpos, hlo, hhi⟩ := hs₁ (2 * π * ψ) s hz
    obtain ⟨φ', e₂, -, -, hgraph, -, hsin⟩ := hs₂ (2 * π * ψ) _ hs'
    obtain ⟨z', hz', e₃, -, -, -, -, -, himz, hsides⟩ := hs₃ φ' _ hs'
    have hl : Real.log ‖1 - s' ^ 2‖ = wideRadius (2 * π * ψ) :=
      le_antisymm (hhi.1 hlev.ge) (hlo.1 hlev.le)
    have hzero : s = 0 → s' = 0 := by
      rintro rfl
      have hb := B.height_bottom_iff hε hε' hg (ψ := ψ) (show |(0 : ℝ)| < 1 by norm_num)
      rw [Complex.ofReal_zero, hψs, zero_pow two_ne_zero, sub_zero] at hb
      obtain ⟨h1, h2, h3, h4⟩ := radius_zero_sign hg ψ
      have e1 := hb.1.1 hlev.le
      have e2 := hb.2.1 hlev.ge
      have hc : Real.cos (2 * π * ψ) = 0 := by
        rcases lt_trichotomy (Real.cos (2 * π * ψ)) 0 with h | h | h
        · linarith [Real.exp_lt_one_iff.2 (h4 h)]
        · exact h
        · linarith [Real.one_lt_exp_iff.2 (h3 h)]
      rw [show wideRadius (2 * π * ψ) = 0 by simp [wideRadius, hc]] at hl
      have hv' : 1 - s' ^ 2 = (μ : ℂ) := by rw [hv]; simp
      rw [hv', Complex.norm_real, Real.norm_of_nonneg hμ.le] at hl
      rw [Real.eq_one_of_pos_of_log_eq_zero hμ hl, Complex.ofReal_one, sub_eq_self] at hv'
      exact pow_eq_zero_iff two_ne_zero |>.1 hv'
    obtain ⟨haxis, hint⟩ := real_iff_of_ray hμ hv hpos hzero
    have him : ∀ w, (Sweep.saddlePoint w).im = 0 ↔ w.im = 0 := fun w => by
      simp [Sweep.saddlePoint, Sweep.saddle]
    have hreal : (Sweep.saddlePoint s').im = 0 ↔ z'.im = 0 := by
      rw [le_antisymm_iff, le_antisymm_iff, himz.1, himz.2]
    obtain ⟨hsigns, hside⟩ := signs_of_ray hμ hv hpos hzero
    have him' : ∀ w, (Sweep.saddlePoint w).im = 3 / 8 * w.im := fun w => by
      simp [Sweep.saddlePoint, Sweep.saddle]
    refine ⟨φ', z', hz', ?_, (him s).trans (haxis.trans ((him s').symm.trans hreal)),
      fun h => ?_, hgraph (by rw [ovalLog_saddlePoint, hl]), hsin,
      ⟨?_, ?_⟩, fun h => ?_⟩
    · show k₃ (k₂ (k₁ _)) = _
      rw [e₁, e₂, e₃]
    · obtain ⟨i1, i2⟩ := hint ((him s).1 h)
      obtain ⟨j1, j2, -⟩ := hsides ((him s').2 (haxis.1 ((him s).1 h)))
      rw [← j1, ← j2, saddlePoint_re, saddlePoint_re]
      constructor <;> constructor <;> intro hh
      · linarith [i1.1 (show s.re < -1 by linarith)]
      · linarith [i1.2 (show s'.re < -1 by linarith)]
      · linarith [i2.1 (show 1 < s.re by linarith)]
      · linarith [i2.2 (show 1 < s'.re by linarith)]
    · rw [← himz.1, him', him', mul_nonneg_iff_of_pos_left (by norm_num),
        mul_nonneg_iff_of_pos_left (by norm_num), hsigns.1]
    · rw [← himz.2, him', him']
      constructor <;> intro hh
      · linarith [hsigns.2.1 (by linarith)]
      · linarith [hsigns.2.2 (by linarith)]
    · have hs := (him s).1 h
      rw [← (hsides ((him s').2 (haxis.1 hs))).2.2, saddlePoint_re, saddlePoint_re]
      constructor <;> intro hh
      · linarith [(hside hs).1 (by linarith)]
      · linarith [(hside hs).2 (by linarith)]
  · set ψ := φ / (2 * π) with hψ
    have hφψ : 2 * π * ψ = φ := by rw [hψ]; field_simp
    obtain ⟨hlo', hhi'⟩ := abs_le.1 hφ
    have hcos : 0 < Real.cos (2 * π * ψ) := by
      rw [hφψ]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hq : (X χ, ψ) ∉ Blowup.slits := fun h => h.2.not_gt hcos
    have hmem := hg.fullSheet_mem hq
    have hd := inPants_of_mem_surface hε hε' hmem
    have hlev : B.height ε (B.middlePoint ψ (hg.fullSheet (X χ, ψ))) = midValue :=
      (B.height_middlePoint_eq_iff hε hε' hd).2 hmem
    rw [middlePoint, hφψ] at hlev ⊢
    set s := hg.fullSheet (X χ, ψ) with hs
    obtain ⟨s', hs', e₁, hv, hpos, hlo, hhi⟩ := hs₁ φ s hd
    obtain ⟨φ', e₂, -, -, -, hdouble, -⟩ := hs₂ φ _ hs'
    obtain ⟨z', hz', e₃, -, houteq, -, -, hray, -⟩ := hs₃ φ' _ hs'
    have hwide : wideRadius φ = 5 / 2 := by
      have h1 : 1 ≤ √2 * Real.cos φ := by
        have h2 : Real.cos (π / 4) ≤ Real.cos φ := by
          rw [← Real.cos_abs φ]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [Real.pi_pos]) hφ
        rw [Real.cos_pi_div_four] at h2
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
      rw [wideRadius, min_eq_left h1, max_eq_right (by norm_num), mul_one]
    have hl : Real.log ‖1 - s' ^ 2‖ = 5 / 2 :=
      hwide ▸ le_antisymm (hhi.1 hlev.ge) (hlo.1 hlev.le)
    have hs0 : s ≠ 0 := fun h0 => by
      have := hg.fullSheet_turn_re_pos (X χ) hcos
      rw [← hs, h0] at this
      simp at this
    obtain ⟨r, hr, hsp⟩ := harc χ ψ s' hcos hv (hpos hs0) hl
    rw [← ovalLog_saddlePoint] at hl
    obtain ⟨μ, hμ, hz'e⟩ := hray hl.ge
    have hz'eq : z' = ring 0 u χ := by
      have hn := houteq.1 hl
      rw [hz'e, hsp, ← mul_assoc, ← Complex.ofReal_mul, norm_mul_exp (mul_pos hμ hr).le] at hn
      rw [hz'e, hsp, ← mul_assoc, ← Complex.ofReal_mul, hn]
      simp [ring]
    show k₃ (k₂ (k₁ _)) = _
    rw [e₁, e₂, e₃, hdouble hl hφ, hz'eq]

/-- **The sides of the middle level.** An isotopy that fixes the cores carries the two sides of the
middle level to the standard sides of the bottom end and of the other two ends. -/
theorem exists_stage_sides (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {u : ℝ} (hu : u ≤ -4) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ i t, k (B.torus i (t, 0)) = B.torus i (t, 0)) ∧
      k '' (B.height ε ⁻¹' Iic midValue) = B.stdSide u {0} 1 ∧
      k '' (B.height ε ⁻¹' Ici midValue) = B.stdSide u {1, 2} (-1) := by
  obtain ⟨k, hk, hcore, hlo, hhi, -⟩ := B.exists_stage_track hε hε' hg hu
  exact ⟨k, hk, hcore, hlo, hhi⟩

end Manifold3.SeifertBlocks

end
