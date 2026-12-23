/-
Homeomorphisms of a product of a disc and an interval that spread a small set over the bottom.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing a set off a product disc

In a space with an embedded product of a closed disc and an interval that is open but for the top,
a homeomorphism fixed off the product spreads any open set meeting the bottom over the lower half.
So whatever avoids such an open set is moved off the lower half.

## Main results

* `LowDimensionalTopology.CylinderPush.exists_homeomorph_cover`: the homeomorphism of the product.
* `LowDimensionalTopology.exists_homeomorph_push`: that of the space.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Filter Function

noncomputable section

namespace LowDimensionalTopology

namespace CylinderPush

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

/-- The product of the disc and the unit interval. -/
abbrev Cylinder : Type := closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1

/-- The lens over the unit disc, of height one in the middle and zero at the rim. -/
def lens : Set (ℂ × ℝ) := {p | 0 ≤ p.2 ∧ ‖p.1‖ + p.2 ≤ 1}

/-- The stretching of the unit interval by `c`, which keeps both ends. -/
def stretch (c r : ℝ) : ℝ := c * r / (1 + (c - 1) * r)

/-- Stretching keeps the interval and is continuous on it, and stretching by `c⁻¹` undoes it. -/
theorem stretch_facts {c r : ℝ} (hc : 0 < c) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < 1 + (c - 1) * r ∧ stretch c r ∈ Icc (0 : ℝ) 1 ∧ stretch c⁻¹ (stretch c r) = r ∧
      1 + (c⁻¹ - 1) * stretch c r = (1 + (c - 1) * r)⁻¹ := by
  obtain ⟨h0, h1⟩ := hr
  have hd : 0 < 1 + (c - 1) * r := by nlinarith [mul_nonneg hc.le h0]
  have hne := hd.ne'
  have hinv : 1 + (c⁻¹ - 1) * stretch c r = (1 + (c - 1) * r)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [stretch, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hne]
    field_simp
    ring
  refine ⟨hd, ⟨div_nonneg (by positivity) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_, hinv⟩
  rw [stretch, hinv, div_inv_eq_mul, stretch, mul_assoc, div_mul_cancel₀ _ hne,
    inv_mul_cancel_left₀ hc.ne']

/-- The stretching of the disc by `c` along its radii. -/
theorem exists_discStretch {c : ℝ} (hc : 0 < c) :
    ∃ R : Disc ≃ₜ Disc, (∀ z : Disc, ‖(z : ℂ)‖ = 1 → R z = z) ∧
      ∀ z : Disc, ‖(R z : ℂ)‖ = stretch c ‖(z : ℂ)‖ := by
  have hmem : ∀ z : Disc, ‖(z : ℂ)‖ ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩
  have hnorm : ∀ {c : ℝ}, 0 < c → ∀ z : Disc,
      ‖(c / (1 + (c - 1) * ‖(z : ℂ)‖)) • (z : ℂ)‖ = stretch c ‖(z : ℂ)‖ := fun {c} hc z => by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc.le (stretch_facts hc (hmem z)).1.le),
      stretch, div_mul_eq_mul_div]
  let f : ∀ c : ℝ, 0 < c → Disc → Disc := fun c hc z =>
    ⟨(c / (1 + (c - 1) * ‖(z : ℂ)‖)) • (z : ℂ), mem_closedBall_zero_iff.2
      ((hnorm hc z).trans_le (stretch_facts hc (hmem z)).2.1.2)⟩
  have hinv : ∀ {c : ℝ} (hc : 0 < c) (z : Disc), f c⁻¹ (inv_pos.2 hc) (f c hc z) = z := by
    intro c hc z
    obtain ⟨hd, -, -, hd'⟩ := stretch_facts hc (hmem z)
    refine Subtype.ext ?_
    show (c⁻¹ / (1 + (c⁻¹ - 1) * ‖(c / (1 + (c - 1) * ‖(z : ℂ)‖)) • (z : ℂ)‖)) •
      ((c / (1 + (c - 1) * ‖(z : ℂ)‖)) • (z : ℂ)) = z
    rw [hnorm hc, smul_smul, hd']
    convert one_smul ℝ (z : ℂ)
    field_simp
  have hcont : ∀ (c : ℝ) (hc : 0 < c), Continuous (f c hc) := fun c hc =>
    Continuous.subtype_mk ((continuous_const.div (by fun_prop)
      fun z => (stretch_facts hc (hmem z)).1.ne').smul continuous_subtype_val) _
  have hinv' : ∀ z, f c hc (f c⁻¹ (inv_pos.2 hc) z) = z := fun z => by
    simpa using hinv (inv_pos.2 hc) z
  let R : Disc ≃ₜ Disc := ⟨⟨f c hc, f c⁻¹ (inv_pos.2 hc), hinv hc, hinv'⟩, hcont c hc,
    hcont c⁻¹ (inv_pos.2 hc)⟩
  refine ⟨R, fun z hz => Subtype.ext ?_, hnorm hc⟩
  show (c / (1 + (c - 1) * ‖(z : ℂ)‖)) • (z : ℂ) = z
  rw [hz, mul_one, add_sub_cancel, div_self hc.ne', one_smul]

/-- The centre of the disc is moved to a given point of the half disc, the rim staying. -/
theorem exists_discShift {w₀ : ℂ} (hw : ‖w₀‖ ≤ 1 / 2) :
    ∃ S : Disc ≃ₜ Disc, (∀ z : Disc, ‖(z : ℂ)‖ = 1 → S z = z) ∧
      (S ⟨0, mem_closedBall_self zero_le_one⟩ : ℂ) = w₀ := by
  have hlip : ∀ x y : ℂ, |max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)| ≤ ‖x - y‖ := fun x y => by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - ‖x‖ - (1 - ‖y‖) = ‖y‖ - ‖x‖ by ring, norm_sub_rev x y]
    exact abs_norm_sub_norm_le y x
  let f : ℂ → ℂ := fun x => x + max 0 (1 - ‖x‖) • w₀
  have hanti : ∀ x y, ‖x - y‖ ≤ 2 * ‖f x - f y‖ := fun x y => by
    have h1 : ‖(max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)) • w₀‖ ≤ ‖x - y‖ * (1 / 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hlip x y) hw (norm_nonneg _) (norm_nonneg _)
    have h2 : x - y = (f x - f y) - (max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)) • w₀ := by
      simp only [f, sub_smul]
      abel
    have h3 := norm_sub_le (f x - f y) ((max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)) • w₀)
    rw [← h2] at h3
    linarith
  have hsurj : ∀ y, ∃ x, f x = y := fun y => by
    have hK : ContractingWith (1 / 2) fun x : ℂ => y - max 0 (1 - ‖x‖) • w₀ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul, norm_smul,
        Real.norm_eq_abs, abs_sub_comm]
      refine (mul_le_mul (hlip x z) hw (norm_nonneg _) (norm_nonneg _)).trans (le_of_eq ?_)
      push_cast
      ring
    exact ⟨hK.fixedPoint _, eq_sub_iff_add_eq.1 (hK.fixedPoint_isFixedPt).symm⟩
  have hout : ∀ x : ℂ, 1 ≤ ‖x‖ → f x = x := fun x hx => by
    simp [f, max_eq_left (sub_nonpos.2 hx)]
  have hmaps : ∀ x : Disc, f x ∈ closedBall (0 : ℂ) 1 := fun x => by
    have hx : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    refine mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _), max_eq_right (sub_nonneg.2 hx)]
    nlinarith [norm_nonneg w₀]
  let g : Disc → Disc := fun x => ⟨f x, hmaps x⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hbij : Bijective g := by
    refine ⟨fun x y h => Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)), fun y => ?_⟩
    · refine (hanti x y).trans (le_of_eq ?_)
      rw [show f x = f y from congrArg Subtype.val h, sub_self, norm_zero, mul_zero]
    · obtain ⟨x, hx⟩ := hsurj y
      refine ⟨⟨x, mem_closedBall_zero_iff.2 (le_of_not_gt fun h => ?_)⟩, Subtype.ext hx⟩
      rw [hout x h.le] at hx
      exact (hx ▸ h).not_ge (mem_closedBall_zero_iff.1 y.2)
  refine ⟨hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij),
    fun z hz => Subtype.ext (hout z hz.ge), ?_⟩
  show f 0 = w₀
  simp [f]

/-- An open set that meets the half disc is spread over the half disc, the rim staying. -/
theorem exists_disc_cover {U : Set Disc} (hU : IsOpen U) {w : Disc} (hw : ‖(w : ℂ)‖ ≤ 1 / 2)
    (hwU : w ∈ U) : ∃ G : Disc ≃ₜ Disc, (∀ z : Disc, ‖(z : ℂ)‖ = 1 → G z = z) ∧
      ∀ z : Disc, ‖(z : ℂ)‖ ≤ 1 / 2 → G.symm z ∈ U := by
  obtain ⟨S, hS, hS0⟩ := exists_discShift hw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage S.continuous)
    ⟨0, mem_closedBall_self zero_le_one⟩ (by
      show S _ ∈ U
      rwa [show S ⟨0, mem_closedBall_self zero_le_one⟩ = w from Subtype.ext hS0])
  have hc : (0 : ℝ) < 2 / δ + 1 := by positivity
  obtain ⟨R, hR, hnorm⟩ := exists_discStretch hc
  refine ⟨S.symm.trans R, fun z hz => ?_, fun z hz => hball ?_⟩
  · show R (S.symm z) = z
    rw [S.symm_apply_eq.2 (hS z hz).symm, hR z hz]
  · show dist (R.symm z) _ < δ
    rw [Subtype.dist_eq, dist_eq_norm, sub_zero]
    set r := ‖(R.symm z : ℂ)‖
    have h := hnorm (R.symm z)
    rw [R.apply_symm_apply] at h
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, mem_closedBall_zero_iff.1 (R.symm z).2⟩
    obtain ⟨hd, -, -, -⟩ := stretch_facts hc hr
    rw [h, stretch, div_le_iff₀ hd] at hz
    have h' : (2 / δ + 1) * r ≤ 1 - r + 0 := by nlinarith
    have : 2 / δ * r < 2 := by nlinarith [hr.1, mul_nonneg hc.le hr.1]
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hδ, mul_lt_mul_iff_of_pos_left two_pos] at this

/-- The product onto the lens: the top goes to the roof, the bottom to the half disc and the
sides to the rest of the floor. -/
theorem exists_lensMap :
    ∃ Λ : Cylinder ≃ₜ lens, ∀ p : Cylinder,
      (Λ p : ℂ × ℝ) = (((1 + (p.2 : ℝ)) / 2) • (p.1 : ℂ), (p.2 : ℝ) * (1 - ‖(p.1 : ℂ)‖)) := by
  have hmem : ∀ p : Cylinder,
      (((1 + (p.2 : ℝ)) / 2) • (p.1 : ℂ), (p.2 : ℝ) * (1 - ‖(p.1 : ℂ)‖)) ∈ lens := fun p => by
    obtain ⟨⟨z, hz⟩, u, hu0, hu1⟩ := p
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨mul_nonneg hu0 (sub_nonneg.2 hz), ?_⟩
    simp only [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ (1 + u) / 2)]
    nlinarith [norm_nonneg z]
  let f : Cylinder → lens := fun p => ⟨_, hmem p⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hinj : Injective f := by
    rintro ⟨⟨z, hz⟩, u, hu⟩ ⟨⟨z', hz'⟩, u', hu'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ congrArg Subtype.val h
    simp only [mem_closedBall_zero_iff] at hz hz'
    have hn : (1 + u) / 2 * ‖z‖ = (1 + u') / 2 * ‖z'‖ := by
      have := congrArg norm h1
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hu.1]),
        Real.norm_of_nonneg (by linarith [hu'.1])] at this
    have hu2 : u * (1 - ‖z‖) = u' * (1 - ‖z'‖) := h2
    obtain rfl : u = u' := by
      rcases lt_trichotomy u u' with hlt | he | hlt
      · nlinarith [norm_nonneg z, norm_nonneg z', hu.1, hu'.1]
      · exact he
      · nlinarith [norm_nonneg z, norm_nonneg z', hu.1, hu'.1]
    obtain rfl : z = z' := by
      have : ((1 + u) / 2) ≠ 0 := by linarith [hu.1]
      exact smul_right_injective ℂ this h1
    rfl
  have hsurj : Surjective f := by
    rintro ⟨⟨w, v⟩, hv, hwv⟩
    simp only at hv hwv
    set r := 2 * ‖w‖ with hr
    have hr0 : 0 ≤ r := by positivity
    have hf0 : max 0 (r - 1) ≤ 1 := max_le zero_le_one (by linarith)
    obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := intermediate_value_Icc hf0
      (f := fun u : ℝ => u * (1 + u - r) - v * (1 + u)) (by fun_prop : Continuous _).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ by
        refine ⟨?_, by nlinarith⟩
        rcases le_total r 1 with h | h
        · rw [max_eq_left (by linarith)]
          nlinarith
        · rw [max_eq_right (by linarith)]
          nlinarith)
    have hu' : 0 ≤ u := le_trans (le_max_left _ _) hu0
    have hu'' : r - 1 ≤ u := le_trans (le_max_right _ _) hu0
    have hz : ‖(2 / (1 + u)) • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_one (by positivity)]
      linarith
    refine ⟨(⟨(2 / (1 + u)) • w, mem_closedBall_zero_iff.2 hz⟩, ⟨u, hu', hu1⟩),
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · show ((1 + u) / 2) • (2 / (1 + u)) • w = w
      rw [smul_smul]
      convert one_smul ℝ w
      field_simp
    · show u * (1 - ‖(2 / (1 + u)) • w‖) = v
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      linarith [hu]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun p => rfl⟩

/-- A homeomorphism of the disc that keeps the rim extends over the lens, keeping the roof. -/
theorem exists_lens_extension (G : Disc ≃ₜ Disc) (hG : ∀ z : Disc, ‖(z : ℂ)‖ = 1 → G z = z) :
    ∃ Ψ : lens ≃ₜ lens, (∀ p : lens, ‖p.1.1‖ + p.1.2 = 1 → Ψ p = p) ∧
      ∀ p : lens, p.1.2 = 0 → ∀ hz, ((Ψ p : ℂ × ℝ)) = ((G ⟨p.1.1, hz⟩ : ℂ), 0) := by
  classical
  have hdisc : ∀ p : lens, ((1 - p.1.2)⁻¹ : ℝ) • p.1.1 ∈ closedBall (0 : ℂ) 1 := fun p => by
    obtain ⟨⟨w, v⟩, hv, hwv⟩ := p
    simp only at hv hwv ⊢
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 (by linarith [norm_nonneg w])), inv_mul_eq_div]
    exact div_le_one_of_le₀ (by linarith) (by linarith [norm_nonneg w])
  let f : (Disc ≃ₜ Disc) → lens → ℂ × ℝ := fun G p =>
    ((1 - p.1.2) • (G ⟨_, hdisc p⟩ : ℂ), p.1.2)
  have hle : ∀ G p, ‖(f G p).1‖ ≤ 1 - p.1.2 := fun G p => by
    have h1 : 0 ≤ 1 - p.1.2 := by linarith [p.2.2, norm_nonneg p.1.1]
    simp only [f, norm_smul, Real.norm_of_nonneg h1]
    exact mul_le_of_le_one_right h1 (mem_closedBall_zero_iff.1 (G _).2)
  let F : (Disc ≃ₜ Disc) → lens → lens := fun G p =>
    ⟨f G p, p.2.1, by linarith [hle G p, show (f G p).2 = p.1.2 from rfl]⟩
  have hone : ∀ p : lens, p.1.2 = 1 → p.1.1 = 0 := fun p hp =>
    norm_le_zero_iff.1 (by linarith [p.2.2])
  have hcont : ∀ G, Continuous (F G) := fun G => by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine continuous_iff_continuousAt.2 fun p => ?_
    rcases eq_or_ne p.1.2 1 with hp | hp
    · show Tendsto _ _ _
      show Tendsto (fun q => (f G q).1) _ (𝓝 (f G p).1)
      rw [show (f G p).1 = 0 by simp [f, hp]]
      refine squeeze_zero_norm (fun q => hle G q) ?_
      have : Tendsto (fun q : lens => 1 - q.1.2) (𝓝 p) (𝓝 (1 - p.1.2)) :=
        (Continuous.tendsto (by fun_prop) p)
      simpa [hp] using this
    · refine ((by fun_prop : Continuous fun q : lens => 1 - q.1.2).continuousAt).smul ?_
      refine continuous_subtype_val.continuousAt.comp (G.continuous.continuousAt.comp ?_)
      refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
      exact (((by fun_prop : Continuous fun q : lens => 1 - q.1.2).continuousAt).inv₀
        (sub_ne_zero.2 hp.symm)).smul (by fun_prop : Continuous fun q : lens => q.1.1).continuousAt
  have hinv : ∀ (G : Disc ≃ₜ Disc) p, F G.symm (F G p) = p := fun G p => Subtype.ext <| by
    rcases eq_or_ne p.1.2 1 with hp | hp
    · exact Prod.ext (by simp [F, f, hp, hone p hp]) rfl
    · have h1 : 1 - p.1.2 ≠ 0 := sub_ne_zero.2 hp.symm
      have hG' : (⟨((1 - (F G p).1.2)⁻¹ : ℝ) • (F G p).1.1, hdisc _⟩ : Disc) =
          G ⟨_, hdisc p⟩ := Subtype.ext (by
            show ((1 - p.1.2)⁻¹ : ℝ) • (1 - p.1.2) • (G ⟨_, hdisc p⟩ : ℂ) = _
            rw [smul_smul, inv_mul_cancel₀ h1, one_smul])
      refine Prod.ext ?_ rfl
      show (1 - p.1.2) • (G.symm ⟨_, hdisc (F G p)⟩ : ℂ) = _
      rw [hG', G.symm_apply_apply, smul_smul, mul_inv_cancel₀ h1, one_smul]
  refine ⟨⟨⟨F G, F G.symm, hinv G, fun p => by simpa using hinv G.symm p⟩, hcont _, hcont _⟩,
    fun p hp => Subtype.ext (Prod.ext ?_ rfl), fun p hp hz => Prod.ext ?_ hp⟩
  · show (1 - p.1.2) • (G ⟨_, hdisc p⟩ : ℂ) = _
    rcases eq_or_ne p.1.2 1 with h | h
    · simp [h, hone p h]
    · have h1 : 0 < 1 - p.1.2 := by
        rcases (norm_nonneg p.1.1).lt_or_eq with hh | hh
        · linarith
        · exact absurd (by linarith) h
      have hn : ‖((1 - p.1.2)⁻¹ : ℝ) • p.1.1‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_mul_eq_one₀ h1.ne']
        linarith
      rw [hG _ hn, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  · show (1 - p.1.2) • (G ⟨_, hdisc p⟩ : ℂ) = _
    simp [hp]

/-- **An open set meeting the bottom is spread over the lower half**, the top staying. -/
theorem exists_homeomorph_cover {U : Set Cylinder} (hU : IsOpen U) {z₀ : Disc}
    (h₀ : (z₀, ⟨0, left_mem_Icc.2 zero_le_one⟩) ∈ U) :
    ∃ ψ : Cylinder ≃ₜ Cylinder, (∀ p : Cylinder, (p.2 : ℝ) = 1 → ψ p = p) ∧
      ∀ p : Cylinder, (p.2 : ℝ) ≤ 1 / 2 → ψ.symm p ∈ U := by
  obtain ⟨Λ, hΛ⟩ := exists_lensMap
  -- the floor of the lens
  have hfl : ∀ z : Disc, ((z : ℂ), (0 : ℝ)) ∈ lens := fun z =>
    ⟨le_rfl, by simpa using mem_closedBall_zero_iff.1 z.2⟩
  let U₀ : Set Disc := (fun z : Disc => Λ.symm ⟨_, hfl z⟩) ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage (Λ.symm.continuous.comp (by fun_prop))
  have hhalf : ∀ z : Disc, ‖((1 / 2 : ℝ) • (z : ℂ))‖ ≤ 1 / 2 := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [mem_closedBall_zero_iff.1 z.2]
  let bot : Disc → Disc := fun z =>
    ⟨(1 / 2 : ℝ) • (z : ℂ), mem_closedBall_zero_iff.2 ((hhalf z).trans (by norm_num))⟩
  have hbot : ∀ z : Disc, Λ.symm ⟨_, hfl (bot z)⟩ = (z, ⟨0, left_mem_Icc.2 zero_le_one⟩) :=
    fun z => Λ.symm_apply_eq.2 (Subtype.ext (by simp [hΛ, bot]))
  obtain ⟨G, hG, hGU⟩ := exists_disc_cover hU₀ (hhalf z₀) (w := bot z₀)
    (show Λ.symm _ ∈ U by rwa [hbot])
  obtain ⟨Ψ, hΨ, hΨ0⟩ := exists_lens_extension G hG
  let ψ₁ : Cylinder ≃ₜ Cylinder := (Λ.trans Ψ).trans Λ.symm
  have hψ₁ : ∀ p : Cylinder, (p.2 : ℝ) = 1 → ψ₁ p = p := fun p hp => by
    show Λ.symm (Ψ (Λ p)) = p
    rw [hΨ, Λ.symm_apply_apply]
    rw [hΛ, norm_smul, Real.norm_of_nonneg (by norm_num [hp])]
    simp only [hp]
    ring
  have hcov : ∀ z : Disc, ψ₁.symm (z, ⟨0, left_mem_Icc.2 zero_le_one⟩) ∈ U := fun z => by
    have hzU := hGU (bot z) (hhalf z)
    have : ψ₁ (Λ.symm ⟨_, hfl (G.symm (bot z))⟩) = (z, ⟨0, left_mem_Icc.2 zero_le_one⟩) := by
      show Λ.symm (Ψ (Λ (Λ.symm _))) = _
      rw [Λ.apply_symm_apply, ← hbot z]
      refine congrArg Λ.symm (Subtype.ext ?_)
      rw [hΨ0 _ rfl (G.symm (bot z)).2]
      simp
    rwa [← this, ψ₁.symm_apply_apply]
  obtain ⟨u, v, -, hv, hu1, hv0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)))
    (hU.preimage ψ₁.symm.continuous) (by
      rintro ⟨z, t⟩ ⟨-, rfl : t = _⟩
      exact hcov z)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
  have hc : (0 : ℝ) < 1 / ε + 1 := by positivity
  let st : ∀ c : ℝ, 0 < c → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun c hc t =>
    ⟨stretch c t, (stretch_facts hc t.2).2.1⟩
  have hst : ∀ (c : ℝ) (hc : 0 < c), Continuous (st c hc) := fun c hc =>
    Continuous.subtype_mk ((Continuous.div (by fun_prop) (by fun_prop))
      fun t => (stretch_facts hc t.2).1.ne') _
  let g : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 :=
    ⟨⟨st _ hc, st _ (inv_pos.2 hc), fun t => Subtype.ext (stretch_facts hc t.2).2.2.1,
      fun t => Subtype.ext (by simpa [st] using (stretch_facts (inv_pos.2 hc) t.2).2.2.1)⟩,
      hst _ hc, hst _ (inv_pos.2 hc)⟩
  refine ⟨ψ₁.trans ((Homeomorph.refl _).prodCongr g), fun p hp => ?_, fun p hp => ?_⟩
  · show ((ψ₁ p).1, g (ψ₁ p).2) = p
    rw [hψ₁ p hp]
    refine Prod.ext rfl (Subtype.ext ?_)
    show stretch _ (p.2 : ℝ) = p.2
    rw [stretch, hp]
    rw [mul_one, mul_one, add_sub_cancel, div_self hc.ne']
  · show ψ₁.symm (p.1, g.symm p.2) ∈ U
    refine huv ⟨hu1 trivial, hball ?_⟩
    show dist (g.symm p.2) _ < ε
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (g.symm p.2).2.1]
    set t : ℝ := ((g.symm p.2 : Icc (0 : ℝ) 1) : ℝ)
    have h : stretch (1 / ε + 1) t = p.2 := congrArg Subtype.val (g.apply_symm_apply p.2)
    obtain ⟨hd, -, -, -⟩ := stretch_facts hc (g.symm p.2).2
    rw [← h, stretch, div_le_iff₀ hd] at hp
    have ht0 : 0 ≤ t := (g.symm p.2).2.1
    have : 1 / ε * t < 1 := by nlinarith [mul_nonneg hc.le ht0]
    rwa [div_mul_eq_mul_div, one_mul, div_lt_one hε] at this

end CylinderPush

open CylinderPush

/-- **A push off a product disc.**  For an embedded product of a disc and an interval that is open
but for its top, and an open set that meets its bottom, a homeomorphism of the space fixed off the
product carries the open set over the lower half. -/
theorem exists_homeomorph_push {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : Cylinder → X} (he : IsEmbedding e) (ho : IsOpen (e '' {p | (p.2 : ℝ) < 1}))
    {U : Set X} (hU : IsOpen U) {z₀ : Disc}
    (h₀ : e (z₀, ⟨0, left_mem_Icc.2 zero_le_one⟩) ∈ U) :
    ∃ φ : X ≃ₜ X, (∀ x, x ∉ e '' {p | (p.2 : ℝ) < 1} → φ x = x) ∧
      e '' {p | (p.2 : ℝ) ≤ 1 / 2} ⊆ φ '' U := by
  classical
  obtain ⟨ψ, hψ, hcov⟩ := exists_homeomorph_cover (hU.preimage he.continuous) h₀
  have hψs : ∀ p : Cylinder, (p.2 : ℝ) = 1 → ψ.symm p = p := fun p hp =>
    ψ.symm_apply_eq.2 (hψ p hp).symm
  have hcl : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  let f : (Cylinder ≃ₜ Cylinder) → X → X := fun ψ x =>
    if h : x ∈ range e then e (ψ (he.toHomeomorph.symm ⟨x, h⟩)) else x
  have hon : ∀ ψ p, f ψ (e p) = e (ψ p) := fun ψ p => by
    simp only [f, mem_range_self, dif_pos]
    rw [show (⟨e p, mem_range_self p⟩ : range e) = he.toHomeomorph p from rfl,
      Homeomorph.symm_apply_apply]
  have hoff : ∀ ψ : Cylinder ≃ₜ Cylinder, (∀ p : Cylinder, (p.2 : ℝ) = 1 → ψ p = p) →
      ∀ x, x ∉ e '' {p | (p.2 : ℝ) < 1} → f ψ x = x := fun ψ hψ x hx => by
    by_cases h : x ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hon, hψ p (le_antisymm p.2.2.2 (not_lt.1 fun h => hx ⟨p, h, rfl⟩))]
    · simp only [f, dif_neg h]
  have hcont : ∀ ψ : Cylinder ≃ₜ Cylinder, (∀ p : Cylinder, (p.2 : ℝ) = 1 → ψ p = p) →
      Continuous (f ψ) := fun ψ hψ => by
    rw [← continuousOn_univ, show (univ : Set X) = range e ∪ (e '' {p | (p.2 : ℝ) < 1})ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ range e)).imp id fun h h' =>
        h (image_subset_range _ _ h')).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr (hoff ψ hψ)) hcl
      ho.isClosed_compl
    rw [continuousOn_iff_continuous_domRestrict]
    refine (he.continuous.comp (ψ.continuous.comp he.toHomeomorph.symm.continuous)).congr ?_
    rintro ⟨_, p, rfl⟩
    simp only [comp_apply, domRestrict_apply]
    rw [hon]
    exact congrArg (fun q => e (ψ q)) (he.toHomeomorph.symm_apply_apply p)
  have hinv : ∀ ψ : Cylinder ≃ₜ Cylinder, ∀ x, f ψ.symm (f ψ x) = x := fun ψ x => by
    by_cases h : x ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hon, hon, ψ.symm_apply_apply]
    · simp only [f, dif_neg h]
  refine ⟨⟨⟨f ψ, f ψ.symm, hinv ψ, fun x => by simpa using hinv ψ.symm x⟩, hcont ψ hψ,
    hcont ψ.symm hψs⟩, hoff ψ hψ, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨e (ψ.symm p), hcov p hp, (hon ψ _).trans (congrArg e (ψ.apply_symm_apply p))⟩

end LowDimensionalTopology

end
