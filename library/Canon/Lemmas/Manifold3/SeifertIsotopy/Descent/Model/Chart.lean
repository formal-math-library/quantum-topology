/-
The chart and the banks of the middle level of the height on Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Sides

/-!
# The chart of the middle level

The plane less the spots, lifted to the plane less the slits and put on the sheets of the saddle
surface, covers the middle level less the circle of the bottom disc with the periods of the
integers. Towards a spot it tends to a point of that circle that depends on the direction alone.

## Main definitions

* `Manifold3.SeifertBlocks.levelChart`, `Manifold3.SeifertBlocks.levelBank`

## Main results

* `Manifold3.SeifertBlocks.image_levelChart`, `Manifold3.SeifertBlocks.map_levelChart_nhds`
* `Manifold3.SeifertBlocks.tendsto_levelChart`, `Manifold3.SeifertBlocks.range_levelBank`
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
  (hg : IsSaddleProfile (Sweep.profile ε))

include hε hε' in
/-- The points of the saddle surface lie in the pants. -/
theorem inPants_of_mem_surface {c : Circle} {s : ℂ}
    (h : (c, s) ∈ saddleSurface (Sweep.profile ε)) : InPants s :=
  Sweep.mem_domain_of_middle (middle_of_mem_saddleSurface hε.le hε' (p := (c, s)) h)

include hε hε' in
/-- **The middle level in the pants is the saddle surface.** -/
theorem height_middlePoint_eq_iff {ψ : ℝ} {s : ℂ} (hd : InPants s) :
    B.height ε (B.middlePoint ψ s) = midValue ↔
      (Circle.exp (2 * π * ψ), s) ∈ saddleSurface (Sweep.profile ε) := by
  obtain ⟨hA, hB⟩ := B.height_middlePoint_le_log_iff hε hε' (ψ := ψ) hd
  have hpos := norm_pos_iff.2 (one_sub_sq_ne_zero hd)
  show _ ↔ ‖1 - s ^ 2‖ = exp (Sweep.profile ε (s ^ 2) * (Circle.exp (2 * π * ψ) : ℂ).re)
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, le_antisymm_iff, hA, hB, ← le_antisymm_iff]
  exact ⟨fun h => by rw [h, exp_log hpos], fun h => by rw [h, log_exp]⟩

include hε hε' in
/-- Every point of the middle level lies in the pants. -/
theorem exists_middlePoint_of_mem_level {x : M} (hx : x ∈ B.height ε ⁻¹' {midValue}) :
    ∃ ψ s, (Circle.exp (2 * π * ψ), s) ∈ saddleSurface (Sweep.profile ε) ∧
      B.middlePoint ψ s = x := by
  revert hx
  refine B.forall_middlePoint_core (P := fun x => x ∈ B.height ε ⁻¹' {midValue} →
    ∃ ψ s, (Circle.exp (2 * π * ψ), s) ∈ saddleSurface (Sweep.profile ε) ∧ B.middlePoint ψ s = x)
    (fun ψ s hd hx => ⟨ψ, s, (B.height_middlePoint_eq_iff hε hε' hd).1 hx, rfl⟩)
    (fun i t hx => ?_) x
  rw [mem_preimage, B.height_core, mem_singleton_iff] at hx
  obtain ⟨h1, h5⟩ := Sweep.potential_saddle_mem
  revert hx
  fin_cases i <;> simp [coreValue] <;> intro hx <;> linarith

/-- The point of the level over `q` on the sheet `σ`. -/
def sheetPoint (σ : ℝ) (q : ℝ × ℝ) : M :=
  B.middlePoint q.2 (hg.sheet σ q)

/-- The chart of the middle level less the circle of the bottom disc. -/
def levelChart (z : ℂ) : M :=
  B.middlePoint (liftPoint z).2 (hg.fullSheet (liftPoint z))

include hε hε' in
theorem sheetPoint_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ}
    (h : 0 ≤ σ * sin (2 * π * q.1)) :
    InPants (hg.sheet σ q) ∧ B.sheetPoint hg σ q ∈ B.height ε ⁻¹' {midValue} := by
  have hm := hg.sheet_mem hσ h
  have hd := inPants_of_mem_surface hε hε' hm
  exact ⟨hd, (B.height_middlePoint_eq_iff hε hε' hd).2 hm⟩

include hε hε' in
theorem sheetPoint_mem_bottomDisc_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ}
    (h : 0 ≤ σ * sin (2 * π * q.1)) : B.sheetPoint hg σ q ∈ B.bottomDisc hg ↔ q ∈ slits := by
  obtain ⟨hd, hL⟩ := B.sheetPoint_mem hε hε' hg hσ h
  rw [sheetPoint, B.mem_bottomDisc_iff hε hε' hg hd, ← hg.mem_slits_iff hσ h]
  exact ⟨fun hh => ⟨hh.1, hh.2.1⟩, fun hh => ⟨hh.1, hh.2, le_of_eq hL⟩⟩

include hε hε' in
/-- Every point of the level is on a sheet over the fundamental domain. -/
theorem exists_sheetPoint_eq {x : M} (hx : x ∈ B.height ε ⁻¹' {midValue}) :
    ∃ (σ : ℝ) (q : ℝ × ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * sin (2 * π * q.1) ∧
      q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ B.sheetPoint hg σ q = x := by
  obtain ⟨ψ, s, hp, rfl⟩ := B.exists_middlePoint_of_mem_level hε hε' hx
  obtain ⟨σ, q, hσ, h, h1, h2, hc, hs⟩ := hg.exists_sheet_eq hp
  have hd := inPants_of_mem_surface hε hε' hp
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hc
  refine ⟨σ, q, hσ, h, Ico_subset_Icc_self h1, Ico_subset_Icc_self h2, ?_⟩
  rw [sheetPoint, hs]
  exact (B.middlePoint_eq_iff hd hd).2 ⟨rfl, k, by nlinarith [pi_pos]⟩

theorem sheetPoint_eq_levelChart {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ}
    (h : 0 ≤ σ * sin (2 * π * q.1)) (hq : q ∉ slits) :
    B.sheetPoint hg σ q = B.levelChart hg ⟨q.1, collapse q.1 q.2⟩ := by
  rw [levelChart, liftPoint_collapse hq, sheetPoint, hg.sheet_eq_fullSheet hσ h hq]

include hε hε' in
theorem inPants_fullSheet {z : ℂ} (hz : z ∉ spots) : InPants (hg.fullSheet (liftPoint z)) :=
  inPants_of_mem_surface hε hε' (hg.fullSheet_mem (liftPoint_notMem hz))

include hε hε' in
theorem levelChart_mem {z : ℂ} (hz : z ∉ spots) :
    B.levelChart hg z ∈ (B.height ε ⁻¹' {midValue}) \ B.bottomDisc hg := by
  have hq := liftPoint_notMem hz
  obtain ⟨σ, hσ, h⟩ := IsSaddleProfile.exists_sign (liftPoint z)
  have he : B.sheetPoint hg σ (liftPoint z) = B.levelChart hg z := by
    rw [sheetPoint, levelChart, hg.sheet_eq_fullSheet hσ h hq]
  rw [← he]
  exact ⟨(B.sheetPoint_mem hε hε' hg hσ h).2,
    fun hD => hq ((B.sheetPoint_mem_bottomDisc_iff hε hε' hg hσ h).1 hD)⟩

include hε hε' in
/-- **The chart covers the level less the circle of the bottom disc.** -/
theorem image_levelChart :
    B.levelChart hg '' spotsᶜ = (B.height ε ⁻¹' {midValue}) \ B.bottomDisc hg := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => B.levelChart_mem hε hε' hg hz) ?_
  rintro x ⟨hx, hD⟩
  obtain ⟨σ, q, hσ, h, -, -, rfl⟩ := B.exists_sheetPoint_eq hε hε' hg hx
  have hq : q ∉ slits := fun hq => hD ((B.sheetPoint_mem_bottomDisc_iff hε hε' hg hσ h).2 hq)
  exact ⟨_, fun hs => hq ((collapse_mem_spots_iff _ _).1 hs),
    (B.sheetPoint_eq_levelChart hg hσ h hq).symm⟩

include hε hε' in
/-- The periods of the chart are the integers. -/
theorem levelChart_eq_iff {z w : ℂ} (hz : z ∉ spots) (hw : w ∉ spots) :
    B.levelChart hg z = B.levelChart hg w ↔ ∃ m n : ℤ, w = z + (m + n * Complex.I) := by
  rw [levelChart, levelChart,
    B.middlePoint_eq_iff (inPants_fullSheet hε hε' hg hz) (inPants_fullSheet hε hε' hg hw)]
  have hq := liftPoint_notMem hz
  constructor
  · rintro ⟨hs, k, hk⟩
    obtain ⟨m, n, he⟩ := (hg.fullSheet_eq_iff hq).1
      ⟨Circle.exp_eq_exp.2 ⟨k, by linear_combination 2 * π * hk⟩, hs, liftPoint_notMem hw⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simpa [liftPoint] using h1
    · simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      rw [← collapse_liftPoint w, h2, collapse_add_int, ← collapse_liftPoint z]
      congr 1
      rw [show w.re = z.re + ((2 * m : ℤ) : ℝ) / 2 by
        rw [show w.re = _ from h1]; simp [liftPoint], collapse_add_half]
  · rintro ⟨m, n, rfl⟩
    have he := liftPoint_add_int hz m n
    refine ⟨by rw [he, hg.fullSheet_add_int], -n, ?_⟩
    rw [he]
    push_cast
    ring

include hε hε' in
theorem continuousAt_levelChart {z : ℂ} (hz : z ∉ spots) : ContinuousAt (B.levelChart hg) z :=
  ContinuousAt.comp (g := B.pants)
    (B.continuousAt_pants (x := (2 * π * (liftPoint z).2, _)) (inPants_fullSheet hε hε' hg hz))
    ((continuousAt_const.mul (continuousAt_liftPoint hz).snd).prodMk
      (continuousAt_const.add (continuousAt_const.mul ((hg.continuousAt_fullSheet
        (liftPoint_notMem hz)).comp (continuousAt_liftPoint hz)))))

include hε hε' in
theorem continuousOn_sheetPoint {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (B.sheetPoint hg σ) {q | 0 ≤ σ * sin (2 * π * q.1)} := fun q hq =>
  (ContinuousAt.comp (g := B.pants) (f := fun q : ℝ × ℝ =>
      (2 * π * q.2, Sweep.saddlePoint (hg.sheet σ q)))
    (B.continuousAt_pants (x := (2 * π * q.2, _)) (B.sheetPoint_mem hε hε' hg hσ hq).1)
    ((continuous_const.mul continuous_snd).prodMk
      (continuous_const.add (continuous_const.mul (hg.continuous_sheet σ)))).continuousAt)
    |>.continuousWithinAt

include hε hε' in
/-- **The chart is a local homeomorphism onto the level less the circle.** -/
theorem map_levelChart_nhds [T2Space M] {z : ℂ} (hz : z ∉ spots) :
    Filter.map (B.levelChart hg) (𝓝 z) =
      𝓝[B.height ε ⁻¹' {midValue}] (B.levelChart hg z) := by
  have hsp : IsOpen spotsᶜ := by
    have : spots = (fun z : ℂ => (2 * z.re, z.im)) ⁻¹'
        (range ((↑) : ℤ → ℝ) ×ˢ range ((↑) : ℤ → ℝ)) := by
      ext w
      constructor
      · rintro ⟨m, n, hm, hn⟩
        exact ⟨⟨m, by show (m : ℝ) = 2 * w.re; rw [hm]; ring⟩, n, hn.symm⟩
      · rintro ⟨⟨m, hm⟩, n, hn⟩
        simp only at hm hn
        exact ⟨m, n, by linarith, hn.symm⟩
    rw [this]
    exact ((Int.isClosedEmbedding_coe_real.isClosed_range.prod
      Int.isClosedEmbedding_coe_real.isClosed_range).preimage (by fun_prop)).isOpen_compl
  refine le_antisymm ?_ fun S hS => ?_
  · refine tendsto_nhdsWithin_iff.2 ⟨B.continuousAt_levelChart hε hε' hg hz, ?_⟩
    filter_upwards [hsp.mem_nhds hz] with w hw
    exact (B.levelChart_mem hε hε' hg hw).1
  obtain ⟨U, hUS, hUo, hzU⟩ := _root_.mem_nhds_iff.1 (inter_mem (mem_map.1 hS) (hsp.mem_nhds hz))
  -- all translates
  set V : Set ℂ := ⋃ (m : ℤ) (n : ℤ), (fun w => w + (m + n * Complex.I)) ⁻¹' U
  have hVo : IsOpen V := isOpen_iUnion fun m => isOpen_iUnion fun n => hUo.preimage (by fun_prop)
  set K : ℝ → Set (ℝ × ℝ) := fun σ => (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    ({q | 0 ≤ σ * sin (2 * π * q.1)} ∩ (fun q => (⟨q.1, collapse q.1 q.2⟩ : ℂ)) ⁻¹' Vᶜ)
  have hK : ∀ σ, σ = 1 ∨ σ = -1 → IsCompact (B.sheetPoint hg σ '' K σ) := fun σ hσ => by
    refine ((isCompact_Icc.prod isCompact_Icc).inter_right ?_).image_of_continuousOn
      ((B.continuousOn_sheetPoint hε hε' hg hσ).mono fun q hq => hq.2.1)
    exact (isClosed_le continuous_const (by fun_prop)).inter (hVo.isClosed_compl.preimage
      (Complex.equivRealProdCLM.symm.continuous.comp (f := fun q : ℝ × ℝ => (q.1, collapse q.1 q.2))
        (continuous_fst.prodMk continuous_collapse)))
  refine mem_nhdsWithin.2 ⟨(B.sheetPoint hg 1 '' K 1 ∪ B.sheetPoint hg (-1) '' K (-1))ᶜ,
    ((hK 1 (Or.inl rfl)).union (hK (-1) (Or.inr rfl))).isClosed.isOpen_compl, ?_, ?_⟩
  · suffices key : ∀ σ, σ = 1 ∨ σ = -1 → B.levelChart hg z ∉ B.sheetPoint hg σ '' K σ from
      fun h => h.elim (key 1 (Or.inl rfl)) (key (-1) (Or.inr rfl))
    rintro σ hσ ⟨q, ⟨-, hq, hqV⟩, he⟩
    have hqs : q ∉ slits := fun hs => (B.levelChart_mem hε hε' hg hz).2
      (he ▸ (B.sheetPoint_mem_bottomDisc_iff hε hε' hg hσ hq).2 hs)
    rw [B.sheetPoint_eq_levelChart hg hσ hq hqs] at he
    obtain ⟨m, n, hmn⟩ := (B.levelChart_eq_iff hε hε' hg
      (fun hs => hqs ((collapse_mem_spots_iff _ _).1 hs)) hz).1 he
    exact hqV (mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨n, by rwa [mem_preimage, ← hmn]⟩⟩)
  · rintro x ⟨hxC, hxL⟩
    obtain ⟨σ, q, hσ, hq, h1, h2, rfl⟩ := B.exists_sheetPoint_eq hε hε' hg hxL
    have hV : (⟨q.1, collapse q.1 q.2⟩ : ℂ) ∈ V := by
      by_contra hV
      refine hxC ?_
      rcases hσ with rfl | rfl
      · exact Or.inl ⟨q, ⟨⟨h1, h2⟩, hq, hV⟩, rfl⟩
      · exact Or.inr ⟨q, ⟨⟨h1, h2⟩, hq, hV⟩, rfl⟩
    obtain ⟨m, hV⟩ := mem_iUnion.1 hV
    obtain ⟨n, hV⟩ := mem_iUnion.1 hV
    obtain ⟨hwS, hw⟩ := hUS hV
    have hqsp : (⟨q.1, collapse q.1 q.2⟩ : ℂ) ∉ spots := fun ⟨m', n', hm', hn'⟩ =>
      hw ⟨m' + 2 * m, n' + n, by simp only [Complex.add_re]; simp at hm' ⊢; linarith,
        by simp only [Complex.add_im]; simp at hn' ⊢; linarith⟩
    rw [B.sheetPoint_eq_levelChart hg hσ hq fun hs => hqsp ((collapse_mem_spots_iff _ _).2 hs),
      (B.levelChart_eq_iff hε hε' hg hqsp hw).2 ⟨m, n, rfl⟩]
    exact hwS

include hε hε' in
/-- The lines `re = k/2` go to the top disc. -/
theorem levelChart_mem_topDisc_iff {z : ℂ} (hz : z ∉ spots) :
    B.levelChart hg z ∈ B.topDisc hg ↔ ∃ k : ℤ, z.re = k / 2 := by
  rw [levelChart, B.mem_topDisc_iff hε hε' hg (inPants_fullSheet hε hε' hg hz),
    hg.re_fullSheet_eq_zero_iff, ← width_eq_zero_iff, width, abs_eq_zero]
  exact and_iff_left (le_of_eq (B.levelChart_mem hε hε' hg hz).1.symm)

/-- The side of a bank: the sign of `cos (2π re)` at the spot times that of the direction. -/
def bankSide (p : ℂ) (u : Circle) : ℝ :=
  Real.sign (u : ℂ).re * cos (2 * π * p.re)

/-- The bank of the circle of the bottom disc at a spot. -/
def levelBankFun (p : ℂ) (u : Circle) : M :=
  B.middlePoint (p.im + 1 / 2 + bankHeight u)
    ((-bankSide p u * bottomWidth hg (p.im + 1 / 2 + bankHeight u) : ℝ) : ℂ)

theorem cos_two_pi_of_mem_spots {p : ℂ} (hp : p ∈ spots) :
    (∃ k : ℤ, p.re = k / 2 ∧ cos (2 * π * p.re) = (-1) ^ k) ∧
      ∀ v, cos (2 * π * (p.im + 1 / 2 + v)) = -cos (2 * π * v) := by
  obtain ⟨m, n, hm, hn⟩ := hp
  refine ⟨⟨m, hm, ?_⟩, fun v => ?_⟩
  · rw [hm, show 2 * π * (m / 2) = 0 + m * π by ring, cos_add_int_mul_pi, cos_zero, mul_one]
  · rw [hn, show 2 * π * (n + 1 / 2 + v) = (2 * π * v + π) + n * (2 * π) by ring,
      cos_add_int_mul_two_pi, cos_add_pi]

theorem cos_bankHeight_nonneg (u : Circle) :
    0 ≤ cos (2 * π * bankHeight u) ∧ (cos (2 * π * bankHeight u) = 0 ↔ (u : ℂ).re = 0) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_bankHeight_le u)
  refine ⟨cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩, fun h => ?_,
    fun h => ?_⟩
  · by_contra hne
    have hlt : |bankHeight u| < 1 / 4 := by
      have := bank_denom_pos u
      have hre : 0 < 2 * π * |(u : ℂ).re| := by positivity
      have h4 : 0 < 4 * (2 * π * |(u : ℂ).re| + |(u : ℂ).im|) := by linarith
      rw [bankHeight, abs_div, abs_of_pos h4, div_lt_iff₀ h4]
      linarith
    obtain ⟨h3, h4⟩ := abs_lt.1 hlt
    linarith [cos_pos_of_mem_Ioo (x := 2 * π * bankHeight u)
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩]
  · have him : (u : ℂ).im ≠ 0 := fun h0 => by
      have := Circle.normSq_coe u
      simp [Complex.normSq_apply, h, h0] at this
    have : |bankHeight u| = 1 / 4 := by
      rw [bankHeight, h, abs_zero, mul_zero, zero_add, abs_div,
        abs_of_pos (show 0 < 4 * |(u : ℂ).im| by positivity)]
      field_simp
    rw [← cos_abs, abs_mul, this, abs_of_pos two_pi_pos,
      show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]

/-- The width vanishes at the two branch directions only. -/
theorem bottomWidth_bank {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    0 ≤ bottomWidth hg (p.im + 1 / 2 + bankHeight u) ∧
      (bottomWidth hg (p.im + 1 / 2 + bankHeight u) = 0 ↔ (u : ℂ).re = 0) := by
  obtain ⟨h0, hz⟩ := cos_bankHeight_nonneg u
  have hc := (cos_two_pi_of_mem_spots hp).2 (bankHeight u)
  obtain ⟨r1, r2, -, r4⟩ := radius_zero_sign hg (p.im + 1 / 2 + bankHeight u)
  refine ⟨sqrt_nonneg _, fun h => ?_, fun h => ?_⟩
  · by_contra hne
    have hneg : cos (2 * π * (p.im + 1 / 2 + bankHeight u)) < 0 := by
      rw [hc, neg_lt_zero]
      exact lt_of_le_of_ne h0 fun h' => hne (hz.1 h'.symm)
    rw [bottomWidth, sqrt_eq_zero', sub_nonpos, one_le_exp_iff] at h
    linarith [r4 hneg]
  · rw [hz.2 h, neg_zero] at hc
    rw [bottomWidth, le_antisymm (r2 hc.le) (r1 hc.ge)]
    simp

theorem bankSide_eq {p : ℂ} (hp : p ∈ spots) {u : Circle} (hu : (u : ℂ).re ≠ 0) :
    bankSide p u = 1 ∨ bankSide p u = -1 := by
  obtain ⟨⟨k, -, hk⟩, -⟩ := cos_two_pi_of_mem_spots hp
  rw [bankSide, hk]
  rcases Real.sign_apply_eq_of_ne_zero _ hu with h | h <;>
    rcases Int.even_or_odd k with h' | h' <;> simp [h, h'.neg_one_zpow]

theorem abs_bankSide_mul {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    |-bankSide p u * bottomWidth hg (p.im + 1 / 2 + bankHeight u)| =
      bottomWidth hg (p.im + 1 / 2 + bankHeight u) := by
  obtain ⟨h0, hz⟩ := bottomWidth_bank hg hp u
  by_cases hu : (u : ℂ).re = 0
  · rw [hz.2 hu, mul_zero, abs_zero]
  · rcases bankSide_eq hp hu with h | h <;>
      simp only [h, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg h0]

theorem inPants_bank {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    InPants ((-bankSide p u * bottomWidth hg (p.im + 1 / 2 + bankHeight u) : ℝ) : ℂ) :=
  inPants_real ((abs_bankSide_mul hg hp u).trans_lt (bottomWidth_lt_one hg _))

theorem continuous_levelBankFun {p : ℂ} (hp : p ∈ spots) : Continuous (B.levelBankFun hg p) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hψ : Continuous fun v : Circle => p.im + 1 / 2 + bankHeight v :=
    continuous_const.add continuous_bankHeight
  have hw : Continuous fun v : Circle => bottomWidth hg (p.im + 1 / 2 + bankHeight v) :=
    (continuous_bottomWidth hg).comp hψ
  have hσ : ContinuousAt (fun v : Circle => -bankSide p v *
      bottomWidth hg (p.im + 1 / 2 + bankHeight v)) u := by
    have := (continuousAt_sign_mul hw.continuousAt
      (h := fun v : Circle => (v : ℂ).re) (by fun_prop) (bottomWidth_bank hg hp u).2.2).const_mul
      (-cos (2 * π * p.re))
    exact this.congr (Eventually.of_forall fun v => by simp only [bankSide]; ring)
  exact ContinuousAt.comp (g := B.pants) (f := fun v => (2 * π * (p.im + 1 / 2 + bankHeight v),
      Sweep.saddlePoint _))
    (B.continuousAt_pants (x := (_, _)) (inPants_bank hg hp u))
    ((continuousAt_const.mul hψ.continuousAt).prodMk (continuousAt_const.add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hσ))))

open Classical in
/-- The banks as continuous maps; away from the spots they are constant. -/
def levelBank (p : ℂ) : C(Circle, M) :=
  if hp : p ∈ spots then ⟨_, B.continuous_levelBankFun hg hp⟩
  else ContinuousMap.const _ (B.middlePoint 0 0)

theorem levelBank_apply {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    B.levelBank hg p u = B.levelBankFun hg p u := by
  rw [levelBank, dif_pos hp]
  rfl

theorem injective_levelBank {p : ℂ} (hp : p ∈ spots) : Injective (B.levelBank hg p) := by
  intro u v he
  rw [B.levelBank_apply hg hp, B.levelBank_apply hg hp, levelBankFun, levelBankFun,
    B.middlePoint_eq_iff (inPants_bank hg hp u) (inPants_bank hg hp v), Complex.ofReal_inj] at he
  obtain ⟨hs, k, hk⟩ := he
  obtain ⟨u1, u2⟩ := abs_le.1 (abs_bankHeight_le u)
  obtain ⟨v1, v2⟩ := abs_le.1 (abs_bankHeight_le v)
  have hk0 : k = 0 := by
    have hlt : (k : ℝ) < 1 ∧ -1 < (k : ℝ) := ⟨by linarith, by linarith⟩
    have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
    omega
  subst hk0
  have hh : bankHeight u = bankHeight v := by push_cast at hk; linarith
  refine eq_of_bankHeight_eq hh ?_
  rw [hh] at hs
  obtain ⟨h0, hz⟩ := bottomWidth_bank hg hp v
  by_cases hv : (v : ℂ).re = 0
  · simp [hv]
  have hsg : Real.sign (u : ℂ).re = Real.sign (v : ℂ).re := by
    have := mul_right_cancel₀ (fun h => hv (hz.1 h)) hs
    rw [neg_inj, bankSide, bankSide] at this
    refine mul_right_cancel₀ ?_ this
    obtain ⟨⟨k, -, hk⟩, -⟩ := cos_two_pi_of_mem_spots hp
    rw [hk]
    positivity
  rcases lt_trichotomy (u : ℂ).re 0 with hu | hu | hu <;>
    rcases lt_trichotomy (v : ℂ).re 0 with hv' | hv' | hv' <;>
    simp_all [Real.sign_of_neg, Real.sign_of_pos] <;> nlinarith

/-- A direction with a given place on a given side. -/
theorem exists_bankHeight_eq {h σ : ℝ} (hh : |h| ≤ 1 / 4) (hσ : σ = 1 ∨ σ = -1) :
    ∃ u : Circle, bankHeight u = h ∧ (|h| < 1 / 4 → Real.sign (u : ℂ).re = σ) := by
  set w : ℂ := ⟨σ * (1 / 4 - |h|), 2 * π * h⟩ with hw
  have hw0 : w ≠ 0 := fun h0 => by
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp [hw, pi_ne_zero] at h1
    rcases hσ with rfl | rfl <;> simp [hw, h1] at h2
  have hN := norm_pos_iff.2 hw0
  refine ⟨⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hN.ne'])⟩, ?_, fun hlt => ?_⟩
  · simp only [bankHeight, Complex.div_ofReal_re, Complex.div_ofReal_im,
      show w.re = σ * (1 / 4 - |h|) from rfl, show w.im = 2 * π * h from rfl]
    rw [abs_div, abs_div, abs_of_pos hN, abs_mul,
      show |σ| = 1 by rcases hσ with rfl | rfl <;> simp,
      abs_of_nonneg (show 0 ≤ 1 / 4 - |h| by linarith), abs_mul (2 * π), abs_of_pos two_pi_pos]
    field_simp
    ring
  · have : 0 < (1 / 4 - |h|) / ‖w‖ := div_pos (by linarith) hN
    simp only [Complex.div_ofReal_re, show w.re = σ * (1 / 4 - |h|) from rfl]
    rcases hσ with rfl | rfl
    · exact Real.sign_of_pos (by simpa using this)
    · exact Real.sign_of_neg (by rw [neg_one_mul, neg_div]; linarith)

include hε hε' in
/-- **The banks are the circle of the bottom disc.** -/
theorem range_levelBank {p : ℂ} (hp : p ∈ spots) :
    range (B.levelBank hg p) = B.bottomDisc hg ∩ B.height ε ⁻¹' {midValue} := by
  have hmem : ∀ ψ a, cos (2 * π * ψ) ≤ 0 → |a| = bottomWidth hg ψ →
      B.middlePoint ψ (a : ℂ) ∈ B.bottomDisc hg ∩ B.height ε ⁻¹' {midValue} := by
    intro ψ a hψ ha
    have ha1 : |a| < 1 := ha.trans_lt (bottomWidth_lt_one hg _)
    obtain ⟨hA, hB⟩ := B.height_bottom_iff hε hε' hg (ψ := ψ) ha1
    have hsq : 1 - a ^ 2 = exp (hg.radius (Circle.exp (2 * π * ψ)) 0) := by
      rw [← sq_abs, ha, bottomWidth, sq_sqrt, sub_sub_cancel]
      rw [sub_nonneg, exp_le_one_iff]
      exact (radius_zero_sign hg ψ).2.1 hψ
    refine ⟨(B.mem_bottomDisc_iff hε hε' hg (inPants_real ha1)).2
      ⟨by simp, by simpa using ha1, hA.2 hsq.ge⟩, le_antisymm (hA.2 hsq.ge) (hB.2 hsq.le)⟩
  refine Subset.antisymm (range_subset_iff.2 fun u => ?_) ?_
  · rw [B.levelBank_apply hg hp]
    refine hmem _ _ ?_ (abs_bankSide_mul hg hp u)
    rw [(cos_two_pi_of_mem_spots hp).2]
    linarith [(cos_bankHeight_nonneg u).1]
  · rintro _ ⟨⟨⟨ψ, a⟩, ⟨hψ, ha⟩, rfl⟩, hL⟩
    simp only at hψ ha hL ⊢
    have ha1 : |a| < 1 := ha.trans_lt (bottomWidth_lt_one hg _)
    have haw : |a| = bottomWidth hg ψ := by
      obtain ⟨hA, hB⟩ := B.height_bottom_iff hε hε' hg (ψ := ψ) ha1
      rw [← sqrt_sq_eq_abs, bottomWidth]
      rw [mem_preimage, mem_singleton_iff] at hL
      congr 1
      linarith [hA.1 hL.le, hB.1 hL.ge]
    obtain ⟨⟨k, -, hk⟩, -⟩ := cos_two_pi_of_mem_spots hp
    set σ : ℝ := (if 0 ≤ a then -1 else 1) * (-1 : ℝ) ^ k
    have hσ : σ = 1 ∨ σ = -1 := by
      rcases Int.even_or_odd k with h' | h' <;> by_cases h0 : 0 ≤ a <;>
        simp [σ, h0, h'.neg_one_zpow]
    obtain ⟨u, hu, hus⟩ := exists_bankHeight_eq (h := ψ - 1 / 2)
      (abs_le.2 ⟨by linarith [hψ.1], by linarith [hψ.2]⟩) hσ
    obtain ⟨m, n, -, hn⟩ := id hp
    have hw : bottomWidth hg (p.im + 1 / 2 + bankHeight u) = bottomWidth hg ψ := by
      rw [bottomWidth, bottomWidth, hn, hu, show Circle.exp (2 * π * (n + 1 / 2 + (ψ - 1 / 2))) =
        Circle.exp (2 * π * ψ) from Circle.exp_eq_exp.2 ⟨n, by ring⟩]
    refine ⟨u, ?_⟩
    rw [B.levelBank_apply hg hp, levelBankFun, hw]
    refine (B.middlePoint_eq_iff ?_ (inPants_real ha1)).2 ⟨?_, n, by rw [hn, hu]; ring⟩
    · have := inPants_bank hg hp u
      rwa [hw] at this
    · rw [Complex.ofReal_inj]
      by_cases hlt : |ψ - 1 / 2| < 1 / 4
      · rw [bankSide, hus hlt, hk, ← haw]
        rcases Int.even_or_odd k with h' | h' <;> by_cases h0 : 0 ≤ a <;>
          simp [σ, h0, h'.neg_one_zpow, abs_of_nonneg, abs_of_neg (not_le.1 h0)]
      · have hre : (u : ℂ).re = 0 := by
          by_contra hne
          refine hlt ?_
          rw [← hu]
          refine lt_of_le_of_ne (abs_bankHeight_le u) fun he =>
            hne ((cos_bankHeight_nonneg u).2.1 ?_)
          rw [← cos_abs, abs_mul, he, abs_of_pos two_pi_pos,
            show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
        have h0 := (bottomWidth_bank hg hp u).2.2 hre
        rw [hw] at h0
        rw [h0] at haw
        rw [h0, mul_zero, abs_eq_zero.1 haw]

/-- The banks are periodic. -/
theorem levelBank_add {p : ℂ} (hp : p ∈ spots) (m n : ℤ) :
    B.levelBank hg (p + (m + n * Complex.I)) = B.levelBank hg p := by
  obtain ⟨k, l, hk, hl⟩ := hp
  have hp' : p + (m + n * Complex.I) ∈ spots :=
    ⟨k + 2 * m, l + n, by simp [hk]; ring, by simp [hl]⟩
  ext u
  rw [B.levelBank_apply hg hp', B.levelBank_apply hg ⟨k, l, hk, hl⟩, levelBankFun, levelBankFun]
  have hs : bankSide (p + (m + n * Complex.I)) u = bankSide p u := by
    rw [bankSide, bankSide,
      show 2 * π * (p + (m + n * Complex.I)).re = 2 * π * p.re + m * (2 * π) by simp; ring,
      cos_add_int_mul_two_pi]
  have hw : bottomWidth hg ((p + (m + n * Complex.I)).im + 1 / 2 + bankHeight u) =
      bottomWidth hg (p.im + 1 / 2 + bankHeight u) := by
    rw [bottomWidth, bottomWidth]
    congr 4
    exact Circle.exp_eq_exp.2 ⟨n, by simp; ring⟩
  rw [hs, hw]
  exact (B.middlePoint_eq_iff (inPants_bank hg ⟨k, l, hk, hl⟩ u)
    (inPants_bank hg ⟨k, l, hk, hl⟩ u)).2 ⟨rfl, n, by simp⟩

/-- Half a period on, the banks agree with the sides exchanged. -/
theorem levelBank_half {p : ℂ} (hp : p ∈ spots) {u v : Circle}
    (hr : (v : ℂ).re = -(u : ℂ).re) (hi : (v : ℂ).im = (u : ℂ).im) :
    B.levelBank hg (p + (1 / 2 : ℝ)) v = B.levelBank hg p u := by
  obtain ⟨k, l, hk, hl⟩ := hp
  have hp' : p + (1 / 2 : ℝ) ∈ spots := ⟨k + 1, l, by simp [hk]; ring, by simp [hl]⟩
  have hb : bankHeight v = bankHeight u := by rw [bankHeight, bankHeight, hr, hi, abs_neg]
  have hs : bankSide (p + (1 / 2 : ℝ)) v = bankSide p u := by
    rw [bankSide, bankSide, hr, Real.sign_neg, show 2 * π * (p + (1 / 2 : ℝ)).re =
      2 * π * p.re + π by simp; ring, cos_add_pi]
    ring
  rw [B.levelBank_apply hg hp', B.levelBank_apply hg ⟨k, l, hk, hl⟩, levelBankFun, levelBankFun,
    hs, hb, show (p + (1 / 2 : ℝ)).im = p.im by simp]

include hε hε' in
/-- A bank is in the top disc at the two branch directions only. -/
theorem levelBank_mem_topDisc_iff {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    B.levelBank hg p u ∈ B.topDisc hg ↔ (u : ℂ).re = 0 := by
  rw [B.levelBank_apply hg hp, levelBankFun, B.mem_topDisc_iff hε hε' hg (inPants_bank hg hp u),
    Complex.ofReal_re]
  obtain ⟨-, hz⟩ := bottomWidth_bank hg hp u
  constructor
  · rintro ⟨h, -⟩
    by_contra hne
    rcases bankSide_eq hp hne with hh | hh <;>
      simp only [hh, neg_mul, one_mul, neg_eq_zero, neg_neg] at h <;> exact hne (hz.1 h)
  · intro h
    have h0 := hz.2 h
    refine ⟨by rw [h0, mul_zero], ?_⟩
    rw [h0, mul_zero]
    refine (B.height_bottom_iff hε hε' hg (by norm_num : |(0 : ℝ)| < 1)).2.2 ?_
    rw [bottomWidth, sqrt_eq_zero', sub_nonpos] at h0
    linarith

/-- The sheets on a slit in terms of the width of the disc. -/
theorem sheet_spot {p : ℂ} (hp : p ∈ spots) (σ : ℝ) {ψ : ℝ} (hψ : cos (2 * π * ψ) ≤ 0) :
    hg.sheet σ (p.re, ψ) = ((-σ * bottomWidth hg ψ : ℝ) : ℂ) := by
  obtain ⟨m, n, hm, -⟩ := hp
  have h : hg.radicand (p.re, ψ) = ((1 - exp (hg.radius (Circle.exp (2 * π * ψ)) 0) : ℝ) : ℂ) := by
    rw [IsSaddleProfile.radicand, show 4 * π * p.re = 0 + m * (2 * π) by rw [hm]; ring,
      hg.value_add_int, IsSaddleProfile.value]
    simp
  have hnn : (0 : ℝ) ≤ 1 - exp (hg.radius (Circle.exp (2 * π * ψ)) 0) := by
    rw [sub_nonneg, exp_le_one_iff]
    exact (radius_zero_sign hg ψ).2.1 hψ
  apply Complex.ext
  · simp only [IsSaddleProfile.sheet, IsSaddleProfile.rootRe, h, bottomWidth, Complex.norm_real,
      Real.norm_of_nonneg hnn, Complex.ofReal_re]
    ring_nf
  · simp only [IsSaddleProfile.sheet, IsSaddleProfile.rootIm, h, Complex.norm_real,
      Real.norm_of_nonneg hnn, Complex.ofReal_re, Complex.ofReal_im]
    simp

/-- Near a spot the sign of `sin (2π re)` is the side of the direction. -/
theorem eventually_sign_sin {p : ℂ} (hp : p ∈ spots) {u : Circle} (hu : (u : ℂ).re ≠ 0) :
    ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u,
      Real.sign (sin (2 * π * (liftPoint (p + q.1 * q.2)).1)) = bankSide p u := by
  obtain ⟨⟨k, hk, hc⟩, -⟩ := cos_two_pi_of_mem_spots hp
  have hpos : ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u, 0 < q.1 ∧ q.1 < 1 / 4 :=
    tendsto_fst.eventually (Ioo_mem_nhdsGT (by norm_num))
  have hside : ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u, 0 < (q.2 : ℂ).re * (u : ℂ).re :=
    tendsto_snd.eventually (continuousAt_const.eventually_lt
      (g := fun v : Circle => (v : ℂ).re * (u : ℂ).re) (by fun_prop) (mul_self_pos.2 hu))
  filter_upwards [hpos, hside] with q ⟨hq0, hq4⟩ hqs
  set δ := q.1 * (q.2 : ℂ).re with hδ
  have hδ4 : |δ| < 1 / 4 := by
    rw [hδ, abs_mul, abs_of_pos hq0]
    exact (mul_le_of_le_one_right hq0.le
      ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)).trans_lt hq4
  obtain ⟨d1, d2⟩ := abs_lt.1 hδ4
  have hsin : sin (2 * π * (liftPoint (p + q.1 * q.2)).1) = (-1) ^ k * sin (2 * π * δ) := by
    rw [show (liftPoint (p + q.1 * q.2)).1 = δ + k / 2 by simp [liftPoint, hk, hδ]; ring]
    exact (IsSaddleProfile.trig_add_half δ k).1
  rw [hsin, bankSide, hc]
  rcases lt_or_gt_of_ne hu with h | h
  · have hv : δ < 0 := mul_neg_of_pos_of_neg hq0 (by nlinarith)
    have : sin (2 * π * δ) < 0 := sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
    rcases Int.even_or_odd k with h' | h' <;>
      simp [h'.neg_one_zpow, Real.sign_of_neg, Real.sign_neg, this, h]
  · have hv : 0 < δ := mul_pos hq0 (by nlinarith)
    have : 0 < sin (2 * π * δ) := sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
    rcases Int.even_or_odd k with h' | h' <;>
      simp [h'.neg_one_zpow, Real.sign_of_pos, Real.sign_neg, this, h]

/-- **Towards a spot the chart tends to the bank.** -/
theorem tendsto_levelChart {p : ℂ} (hp : p ∈ spots) (u : Circle) :
    Tendsto (fun q : ℝ × Circle => B.levelChart hg (p + q.1 * q.2)) (𝓝[>] 0 ×ˢ 𝓝 u)
      (𝓝 (B.levelBank hg p u)) := by
  set l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 u
  set ψ₀ := p.im + 1 / 2 + bankHeight u with hψ₀
  have hlift := tendsto_liftPoint_bank hp u
  have hcos : cos (2 * π * ψ₀) ≤ 0 := by
    rw [(cos_two_pi_of_mem_spots hp).2]
    linarith [(cos_bankHeight_nonneg u).1]
  have hsheet : ∀ σ : ℝ, (∀ᶠ q in l, Real.sign (sin (2 * π * (liftPoint (p + q.1 * q.2)).1)) = σ) →
      Tendsto (fun q : ℝ × Circle => hg.fullSheet (liftPoint (p + q.1 * q.2))) l
        (𝓝 ((-σ * bottomWidth hg ψ₀ : ℝ) : ℂ)) := by
    intro σ hev
    rw [← sheet_spot hg hp σ hcos]
    refine (((hg.continuous_sheet σ).tendsto _).comp hlift).congr' ?_
    filter_upwards [hev] with q hq
    simp only [IsSaddleProfile.fullSheet, hq, comp_apply]
  have hs : Tendsto (fun q : ℝ × Circle => hg.fullSheet (liftPoint (p + q.1 * q.2))) l
      (𝓝 ((-bankSide p u * bottomWidth hg ψ₀ : ℝ) : ℂ)) := by
    by_cases hu : (u : ℂ).re = 0
    · have h0 : bottomWidth hg ψ₀ = 0 := (bottomWidth_bank hg hp u).2.2 hu
      rw [h0, mul_zero, Complex.ofReal_zero]
      refine fun V hV => mem_map.2 ?_
      have : ∀ σ : ℝ, ∀ᶠ q in l, hg.sheet σ (liftPoint (p + q.1 * q.2)) ∈ V := fun σ => by
        refine ((hg.continuous_sheet σ).tendsto _).comp hlift ?_
        rwa [sheet_spot hg hp σ hcos, h0, mul_zero, Complex.ofReal_zero]
      filter_upwards [this 1, this (-1), this 0] with q h1 h2 h3
      simp only [mem_preimage, IsSaddleProfile.fullSheet]
      rcases Real.sign_apply_eq (sin (2 * π * (liftPoint (p + q.1 * q.2)).1)) with h | h | h <;>
        rw [h] <;> assumption
    · refine hsheet _ (eventually_sign_sin hp hu)
  have hd := inPants_bank hg hp u
  rw [B.levelBank_apply hg hp]
  exact ((B.continuousAt_pants (x := (2 * π * ψ₀, Sweep.saddlePoint _)) hd).tendsto).comp
    ((((continuous_const.mul continuous_id).tendsto ψ₀).comp hlift.snd_nhds).prodMk_nhds
      (((continuous_const.add (continuous_const.mul continuous_id)).tendsto _).comp hs))

/-- Off the slits the imaginary part on the sheets has the sign of `cos (2π x)`. -/
theorem cos_mul_im_fullSheet_pos {q : ℝ × ℝ} (hq : q ∉ slits) (hc : cos (2 * π * q.1) ≠ 0) :
    0 < cos (2 * π * q.1) * (hg.fullSheet q).im := by
  set C := cos (2 * π * q.1)
  have him : (hg.fullSheet q).im = Real.sign C * hg.rootIm q := rfl
  have hQ : 0 < hg.rootIm q := by
    refine lt_of_le_of_ne (sqrt_nonneg _) fun h0 => hq ?_
    have h0' : (hg.fullSheet q).im = 0 := by
      rw [him]
      exact mul_eq_zero_of_right _ h0.symm
    obtain ⟨l, -, hi, -⟩ := hg.radicand_re_im q
    obtain ⟨σ, hσ, hs⟩ := IsSaddleProfile.exists_sign q
    rw [← hg.mem_slits_iff hσ hs, hg.sheet_eq_fullSheet hσ hs hq]
    refine ⟨h0', ?_⟩
    have hsq := hg.sheet_sq hσ hs
    rw [hg.sheet_eq_fullSheet hσ hs hq] at hsq
    rw [← hsq, (IsSaddleProfile.four_pi q.1).1] at hi
    have hsin : sin (2 * π * q.1) = 0 := by
      simpa [sq, h0', hc, (exp_pos l).ne', C] using hi.symm
    rw [hg.re_fullSheet_eq_zero_iff.2 hsin, abs_zero]
    exact one_pos
  rw [him, ← mul_assoc]
  exact mul_pos (by
    rcases lt_or_gt_of_ne hc with h | h <;> simp [h, Real.sign_of_neg, Real.sign_of_pos]) hQ

end Manifold3.SeifertBlocks
