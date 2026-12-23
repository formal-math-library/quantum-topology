/-
A smooth increasing map of the line onto the negative half-line which is the identity far to the
left.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# A profile squeezing the line into the negative half-line

For `b > 0` there is a smooth function `h` on the line with positive derivative which is the
identity on `(-∞, -2b]` and maps the line onto the open half-line `(-∞, 0)`.  It is used to push
a half-open cylinder `[0, ∞) × C` at an end of a surface into a collar `(-3b, 0) × C`, fixing the
collar near its far side.

## Main results

* `MonotoneInterpolation.exists_contDiff_deriv_pos_range_eq_Iio`: the profile.
* `MonotoneInterpolation.image_Ioi_of_range_eq_Iio`: such a profile maps `(-a, ∞)` onto `(-a, 0)`
  when it is the identity up to `-a`.
-/

open Set Filter
open scoped ContDiff Topology

namespace MonotoneInterpolation

/-- **A profile squeezing the line into the negative half-line.**  For `b > 0` there is a smooth
function on the line with positive derivative which is the identity on `(-∞, -2b]` and whose
range is the open half-line `(-∞, 0)`. -/
theorem exists_contDiff_deriv_pos_range_eq_Iio {b : ℝ} (hb : 0 < b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t, t ≤ -(2 * b) → h t = t) ∧
      range h = Iio 0 := by
  -- the germ at the right: `κ t = -b² / (t + 3b)` on `(-3b, ∞)`
  set κ : ℝ → ℝ := fun t => -(b ^ 2) * (t + 3 * b)⁻¹ with hκ
  have hden : ∀ t ∈ Ioi (-(3 * b)), t + 3 * b ≠ 0 := fun t ht => by
    have : -(3 * b) < t := ht
    intro h0
    linarith
  have hκd : ∀ t ∈ Ioi (-(3 * b)), HasDerivAt κ (b ^ 2 / (t + 3 * b) ^ 2) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => s + 3 * b) 1 t := (hasDerivAt_id t).add_const _
    have h2 := (h1.inv (hden t ht)).const_mul (-(b ^ 2))
    have e : b ^ 2 / (t + 3 * b) ^ 2 = -(b ^ 2) * (-1 / (t + 3 * b) ^ 2) := by ring
    rw [e]
    exact h2
  have hκc : ContDiffOn ℝ ∞ κ (Ioi (-(3 * b))) := by
    refine contDiffOn_const.mul (ContDiffOn.inv ?_ hden)
    exact (contDiff_id.add contDiff_const).contDiffOn
  obtain ⟨h, hh, hd, hleft, hright⟩ := exists_contDiff_deriv_pos_of_le
    (a := -(2 * b)) (b := -b) (f₀ := fun t => t) (f₁ := κ) (by linarith) isOpen_univ
    (isOpen_Ioi (a := -(3 * b))) (subset_univ _) (fun t ht => by
      have : -(2 * b) ≤ t := ht
      show -(3 * b) < t
      linarith) contDiff_id.contDiffOn hκc
    (fun t _ => by simp)
    (fun t ht => by
      rw [(hκd t ht).deriv]
      have := hden t ht
      positivity)
    (fun t ht => by
      have h1 : 0 < t + 3 * b := by linarith [ht.1]
      have h2 : b ≤ t + 3 * b := by linarith [ht.1]
      have h3 : b ^ 2 * (t + 3 * b)⁻¹ ≤ b := by
        rw [← div_eq_mul_inv, div_le_iff₀ h1]
        nlinarith
      show t ≤ -(b ^ 2) * (t + 3 * b)⁻¹
      have := ht.2
      linarith)
  have hmono : StrictMono h := strictMono_of_deriv_pos hd
  have hκneg : ∀ t, -b ≤ t → h t < 0 := fun t ht => by
    rw [hright t ht]
    have h1 : 0 < t + 3 * b := by linarith
    have : 0 < b ^ 2 * (t + 3 * b)⁻¹ := by positivity
    show -(b ^ 2) * (t + 3 * b)⁻¹ < 0
    linarith
  have hκb : h (-b) = -(b / 2) := by
    rw [hright (-b) le_rfl]
    show -(b ^ 2) * (-b + 3 * b)⁻¹ = -(b / 2)
    field_simp
    ring
  refine ⟨h, hh, hd, hleft, ?_⟩
  ext s
  simp only [mem_range, mem_Iio]
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_or_gt (-b) t with ht | ht
    · exact hκneg t ht
    · exact (hmono ht).trans (hκneg (-b) le_rfl)
  · intro hs
    rcases le_or_gt s (-(2 * b)) with h1 | h1
    · exact ⟨s, hleft s h1⟩
    rcases lt_or_ge s (-(b / 2)) with h2 | h2
    · have hcont : ContinuousOn h (Icc (-(2 * b)) (-b)) := hh.continuous.continuousOn
      have hmem : s ∈ Icc (h (-(2 * b))) (h (-b)) := by
        rw [hleft _ le_rfl, hκb]
        exact ⟨h1.le, h2.le⟩
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith) hcont hmem
      exact ⟨t, ht⟩
    · have hs0 : s ≠ 0 := hs.ne
      refine ⟨-(b ^ 2) / s - 3 * b, ?_⟩
      have hT : -b ≤ -(b ^ 2) / s - 3 * b := by
        have h3 : 2 * b ≤ -(b ^ 2) / s := by
          rw [neg_div, ← div_neg, le_div_iff₀ (by linarith)]
          nlinarith
        linarith
      rw [hright _ hT]
      show -(b ^ 2) * (-(b ^ 2) / s - 3 * b + 3 * b)⁻¹ = s
      have hb0 : b ≠ 0 := hb.ne'
      rw [show -(b ^ 2) / s - 3 * b + 3 * b = -(b ^ 2) / s by ring]
      field_simp

/-- A strictly increasing function which is the identity on `(-∞, -a]` and whose range is the
negative half-line maps `(-a, ∞)` onto `(-a, 0)`. -/
theorem image_Ioi_of_range_eq_Iio {h : ℝ → ℝ} {a : ℝ} (hmono : StrictMono h)
    (hleft : ∀ t, t ≤ -a → h t = t) (hrange : range h = Iio 0) :
    h '' Ioi (-a) = Ioo (-a) 0 := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have := hmono (show -a < t from ht)
      rwa [hleft (-a) le_rfl] at this
    · have : h t ∈ range h := mem_range_self t
      rwa [hrange] at this
  · rintro ⟨h1, h2⟩
    have : s ∈ range h := by rw [hrange]; exact h2
    obtain ⟨t, rfl⟩ := this
    refine ⟨t, ?_, rfl⟩
    by_contra hcon
    have ht : t ≤ -a := not_lt.1 hcon
    rw [hleft t ht] at h1
    exact hcon h1

end MonotoneInterpolation
