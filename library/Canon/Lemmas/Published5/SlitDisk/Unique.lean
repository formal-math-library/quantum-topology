/-
The holomorphic triangles between a diameter and the circle.
-/
import Canon.Lemmas.Published5.SlitDisk.Triangle

/-!
# Uniqueness of the disk with a slit

The maps onto the disk with a slit are the only holomorphic triangles with one edge on the real line
and the other two on the unit circle, around which they run once: two of them differ by a Möbius
transformation of the disk that fixes the ends of the strip.

## Main result

* `Published5.SlitDisk.exists_eq_slitMap`.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology ComplexConjugate Real

noncomputable section

namespace Published5

namespace SlitDisk

/-- The coordinates of the points of the circle. -/
theorem circlePoint_re_im (y : ℝ) : (circlePoint y).re = (y ^ 2 - 1) / (y ^ 2 + 1) ∧
    (circlePoint y).im = 2 * y / (y ^ 2 + 1) ∧ ‖circlePoint y‖ = 1 := by
  have h0 : (y - I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h1 : circlePoint y = ((y ^ 2 - 1 : ℝ) + (2 * y : ℝ) * I) / (y ^ 2 + 1 : ℝ) := by
    have h2 : ((y ^ 2 + 1 : ℝ) : ℂ) = (y + I) * (y - I) := by
      push_cast
      linear_combination I_sq
    have h3 : (y + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    rw [h2, circlePoint]
    field_simp
    push_cast
    linear_combination I_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, div_ofReal_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  · rw [h1, div_ofReal_im, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  · rw [circlePoint, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0), ← norm_conj]
    simp [sub_eq_add_neg]

/-- The arcs contain these points. -/
theorem circlePoint_mem (y y' : ℝ) : (circlePoint y' ∈ lowerArc y ↔ y' ≤ y) ∧
    (circlePoint y' ∈ upperArc y ↔ y ≤ y') ∧ circlePoint y' ≠ 1 := by
  obtain ⟨h1, h2, h3⟩ := circlePoint_re_im y'
  have h0 : 0 < y' ^ 2 + 1 := by positivity
  have h4 : 1 - (circlePoint y').re = 2 / (y' ^ 2 + 1) := by
    rw [h1]
    field_simp
    ring
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [lowerArc, mem_ofPred_eq, and_iff_right h3, h2, h4, mul_div_assoc',
      div_le_div_iff_of_pos_right h0]
    constructor <;> intro h <;> linarith
  · rw [upperArc, mem_ofPred_eq, and_iff_right h3, h2, h4, mul_div_assoc',
      div_le_div_iff_of_pos_right h0]
    constructor <;> intro h <;> linarith
  · rw [h, one_re, sub_self] at h4
    exact (by positivity : 2 / (y' ^ 2 + 1) ≠ 0) h4.symm

/-- The point `1` is on all edges. -/
theorem one_mem (y : ℝ) : 1 ∈ diameter ∧ 1 ∈ lowerArc y ∧ 1 ∈ upperArc y := by
  simp [diameter, lowerArc, upperArc]

/-- The disk with a slit is a Whitney triangle. -/
theorem isWhitneyTriangle_slitMap (α β : ℝ) : IsWhitneyTriangle diameter
    (lowerArc (Real.exp α - Real.exp β)) (upperArc (Real.exp α - Real.exp β)) 1
      (circlePoint (Real.exp α - Real.exp β)) 1 (slitMap α β) := by
  obtain ⟨h1, h2, h3⟩ := one_mem (Real.exp α - Real.exp β)
  refine isWhitneyTriangle_iff_stripArc.2 ⟨⟨(slitMap_ends α β).1, ?_, (slitMap_ends α β).2⟩,
    ⟨⟨h1, h2⟩, h1, h3⟩, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [stripArc_slitMap_zero]
    simp
  · rw [stripArc_slitMap_one]
    have h0 : 0 < Real.exp (α + π * t / 2) + Real.exp (β - π * t / 2) := by positivity
    refine ⟨ofReal_im _, ?_⟩
    rw [norm_real, Real.norm_eq_abs, abs_le, le_div_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    constructor <;> linarith
  · rw [stripArc_slitMap_zero, (circlePoint_mem _ _).1]
    have h0 : π * t / 2 ≤ 0 := by nlinarith [Real.pi_pos]
    exact sub_le_sub (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
  · rw [stripArc_slitMap_zero, (circlePoint_mem _ _).2.1]
    have h0 : 0 ≤ π * t / 2 := by have : 0 ≤ t := ht; positivity
    exact sub_le_sub (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))

/-- It is holomorphic. -/
theorem diffContOnCl_slitMap (α β : ℝ) : DiffContOnCl ℂ (diskExtension (slitMap α β)) (ball 0 1) :=
  SlitSector.diffContOnCl_iff.2
    ((diffContOnCl_slitFun (Real.exp_pos α) (Real.exp_pos β)).differentiableOn.congr fun _ hz =>
      StripDisc.diskExtension_apply (ball_subset_closedBall hz))

/-- Only the ends of the strip are sent to `1`. -/
theorem eq_of_slitMap_eq_one {α β : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : diskExtension (slitMap α β) z = 1) : z = I ∨ z = -I := by
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  rw [StripDisc.diskExtension_apply hz'] at h
  rcases eq_or_mem_range ⟨z, hz'⟩ with h1 | h1 | ⟨⟨t, s⟩, h1⟩
  · exact Or.inr (congrArg Subtype.val h1)
  · exact Or.inl (congrArg Subtype.val h1)
  · exfalso
    rw [← h1] at h
    rcases edge_of_norm_eq_one (p := (t, s)) (by rw [h1]; exact hz) with ⟨hs, -⟩ | ⟨hs, -⟩
    · obtain rfl : s = 0 := hs
      exact (circlePoint_mem 0 _).2.2 ((stripArc_slitMap_zero α β t).symm.trans h)
    · obtain rfl : s = 1 := hs
      have h2 := (stripArc_slitMap_one α β t).symm.trans h
      have h0 : 0 < Real.exp (α + π * t / 2) + Real.exp (β - π * t / 2) := by positivity
      norm_cast at h2
      rw [div_eq_one_iff_eq (by positivity)] at h2
      linarith

variable {y : ℝ} {u : C(closedBall (0 : ℂ) 1, ℂ)}

/-- **The classification**: the holomorphic triangles between the diameter and the circle are these
disks with a slit. -/
theorem exists_eq_slitMap
    (h : IsWhitneyTriangle diameter (lowerArc y) (upperArc y) 1 (circlePoint y) 1 u)
    (hu : DiffContOnCl ℂ (diskExtension u) (ball 0 1)) : ∃ α β, u = slitMap α β := by
  obtain ⟨m, hm, hb, himg⟩ := exists_bijOn h hu
  have hm0 : 0 < (1 + m) / (2 * (1 - m)) := div_pos (by linarith [hm.1]) (by linarith [hm.2])
  set γ := Real.log ((1 + m) / (2 * (1 - m)))
  have hγ : Real.exp γ = (1 + m) / (2 * (1 - m)) := Real.exp_log hm0
  set U := slitMap γ γ
  obtain ⟨m', hm', hb', himg'⟩ :=
    exists_bijOn (isWhitneyTriangle_slitMap γ γ) (diffContOnCl_slitMap γ γ)
  have hm1 : 0 < 1 - m := by linarith [hm.2]
  obtain rfl : m' = m := by
    refine le_antisymm ?_ ?_
    · have h1 : (m : ℂ) ∈ diskExtension U '' {z | ‖z‖ = 1 ∧ 0 ≤ z.re} := by
        refine ⟨stripPoint (0, 1), ⟨(norm_stripPoint_edge 0).2.1, (norm_stripPoint_edge 0).2.2.le⟩,
          (StripDisc.diskExtension_apply (stripPoint (0, 1)).2).trans
            ((stripArc_slitMap_one γ γ 0).trans ?_)⟩
        rw [mul_zero, zero_div, add_zero, sub_zero, hγ]
        norm_cast
        field_simp
        ring
      rw [himg'] at h1
      obtain ⟨x, hx, hxm⟩ := h1
      exact hx.1.trans (ofReal_injective hxm).le
    · obtain ⟨z, ⟨hz, hr⟩, hzm⟩ : (m' : ℂ) ∈ diskExtension U '' {z | ‖z‖ = 1 ∧ 0 ≤ z.re} :=
        himg' ▸ ⟨m', left_mem_Icc.2 hm'.2.le, rfl⟩
      have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      rw [StripDisc.diskExtension_apply hz'] at hzm
      have h1 : (m' : ℂ) ≠ 1 := by exact_mod_cast hm'.2.ne
      rcases eq_or_mem_range ⟨z, hz'⟩ with h1' | h1' | ⟨⟨t, s⟩, h1'⟩
      · exact absurd (hzm.symm.trans (h1' ▸ (slitMap_ends γ γ).1)) h1
      · exact absurd (hzm.symm.trans (h1' ▸ (slitMap_ends γ γ).2)) h1
      · rw [← h1'] at hzm
        rcases edge_of_norm_eq_one (p := (t, s)) (by rw [h1']; exact hz) with ⟨-, hs⟩ | ⟨hs, -⟩
        · rw [h1'] at hs
          exact absurd hs hr.not_gt
        · obtain rfl : s = 1 := hs
          have h2 := ofReal_injective (hzm.symm.trans (stripArc_slitMap_one γ γ t))
          have h3 : 2 * Real.exp γ ≤ Real.exp (γ + π * t / 2) + Real.exp (γ - π * t / 2) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
            nlinarith [Real.add_one_le_exp (π * t / 2), Real.add_one_le_exp (-(π * t / 2)),
              Real.exp_pos γ]
          rw [h2, le_div_iff₀ (by positivity)]
          have h4 : 2 * Real.exp γ * (1 - m) = 1 + m := by
            rw [hγ]
            field_simp
          nlinarith
  -- the two maps differ by a Möbius transformation of the disk
  set f := diskExtension u
  set F := diskExtension U
  have hfc : ContinuousOn f (closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hFc : ContinuousOn F (closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hFd := Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball
    (diffContOnCl_slitMap γ γ).differentiableOn hb'.injOn
  rw [hb'.image_eq] at hFd
  obtain ⟨a, c, ha, hc, hφ⟩ := exists_eq_blaschke_of_bijOn (hFd.comp hu.differentiableOn hb.mapsTo)
    ((hb'.symm hb'.invOn_invFunOn.symm).comp hb)
  set B : ℂ → ℂ := fun z => c * ModelDisk.blaschke a z with hB
  have hBc : ContinuousOn B (closedBall 0 1) :=
    continuousOn_const.mul (diffContOnCl_blaschke ha).continuousOn_ball
  have hB1 : ∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1 := fun z hz => by
    rw [hB, norm_mul, hc, one_mul, ModelDisk.norm_blaschke_of_norm_eq_one ha hz]
  have hBm : MapsTo B (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rcases hz.eq_or_lt with h1 | h1
    · exact (hB1 z h1).le
    · rw [hB, norm_mul, hc, one_mul]
      exact (mem_ball_zero_iff.1 (blaschke_ball ha (mem_ball_zero_iff.2 h1)).1).le
  have hfB : EqOn f (F ∘ B) (closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := ball 0 1) (fun z hz => ?_) hfc (hFc.comp hBc hBm)
      ball_subset_closedBall hcl.ge
    rw [Function.comp_apply, ← hφ hz]
    exact (hb'.invOn_invFunOn.2 (hb.mapsTo hz)).symm
  have hBi : InjOn B (closedBall 0 1) := fun z hz w hw h => injOn_blaschke ha hz hw
    (mul_left_cancel₀ (norm_ne_zero_iff.1 (hc ▸ one_ne_zero)) h)
  have m1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have m2 : I ∈ closedBall (0 : ℂ) 1 := by simp
  have m3 : -I ∈ closedBall (0 : ℂ) 1 := by simp
  have hI : f I = 1 ∧ f (-I) = 1 := ⟨(StripDisc.diskExtension_apply m2).trans (h.2.2.1 _ rfl),
    (StripDisc.diskExtension_apply m3).trans (h.1 _ rfl)⟩
  have hne : B I ≠ B (-I) := fun h => by
    have := congrArg Complex.im (hBi m2 m3 h)
    norm_num at this
  rcases eq_of_slitMap_eq_one (hB1 I (by simp)) ((hfB m2).symm.trans hI.1) with h1 | h1 <;>
    rcases eq_of_slitMap_eq_one (hB1 (-I) (by simp)) ((hfB m3).symm.trans hI.2) with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · obtain ⟨t, ht, hBt⟩ := ModelDisk.exists_eq_diskTranslationFun ha h1 h2
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, -Real.tanh (π * τ / 2) = t := by
      refine ⟨-(2 * Real.artanh t / π), ?_⟩
      rw [show π * -(2 * Real.artanh t / π) / 2 = -Real.artanh t by field_simp, Real.tanh_neg,
        neg_neg, Real.tanh_artanh (abs_lt.1 ht)]
    refine ⟨γ + π * τ / 2, γ - π * τ / 2, ?_⟩
    rw [← translate_slitMap]
    refine ContinuousMap.ext fun z => ?_
    have h3 := hfB z.2
    rw [Function.comp_apply, show B z = diskTranslationFun t z from hBt z, ← hτ] at h3
    exact (StripDisc.diskExtension_apply z.2).symm.trans (h3.trans (StripDisc.diskExtension_apply
      (diskTranslation _ (by rw [hτ]; exact ht) z).2))
  · exfalso
    obtain ⟨t, ht, hBt⟩ := ModelDisk.exists_eq_diskTranslationFun (c := -c) ha
      (by rw [neg_mul]; exact neg_eq_iff_eq_neg.2 h1) (by rw [neg_mul]; exact congrArg Neg.neg h2)
    have h3 : (B 1).re ≤ 0 := by
      have h4 : B 1 = -diskTranslationFun t 1 := by rw [← hBt, neg_mul, neg_neg]
      have h5 : (diskTranslationFun t 1).re = (1 - t ^ 2) / normSq (1 + I * t) := by
        rw [diskTranslationFun, mul_one, div_re]
        simp
        ring
      rw [h4, neg_re, h5, neg_nonpos]
      exact div_nonneg (by nlinarith [abs_lt.1 ht]) (normSq_nonneg _)
    have h4 : ‖F (B 1)‖ = 1 := by
      have h5 : B 1 ∈ closedBall (0 : ℂ) 1 := hBm m1
      have h6 := (isWhitneyTriangle_slitMap γ γ).2.2.2.2
      rw [show F (B 1) = U ⟨B 1, h5⟩ from StripDisc.diskExtension_apply h5]
      exact (le_total (B 1).im 0).elim (fun h => (h6.1 ⟨B 1, h5⟩ (hB1 1 (by simp)) h3 h).1)
        fun h => (h6.2 ⟨B 1, h5⟩ (hB1 1 (by simp)) h3 h).1
    have h5 : F (B 1) = 1 := by
      have h5 : f 1 ∈ f '' {z | ‖z‖ = 1 ∧ 0 ≤ z.re} := ⟨1, by simp, rfl⟩
      rw [himg] at h5
      obtain ⟨x, hx, hx1⟩ := h5
      have h6 : (x : ℂ) = F (B 1) := hx1.trans (hfB m1)
      rw [← h6, norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h4
      rw [← h6, h4.resolve_right (by linarith [hx.1, hm.1]), ofReal_one]
    rcases eq_of_slitMap_eq_one (hB1 1 (by simp)) h5 with h6 | h6
    · have := congrArg Complex.re (hBi m1 m3 (h6.trans h2.symm))
      norm_num at this
    · have := congrArg Complex.re (hBi m1 m2 (h6.trans h1.symm))
      norm_num at this
  · exact absurd (h1.trans h2.symm) hne

end SlitDisk

end Published5
