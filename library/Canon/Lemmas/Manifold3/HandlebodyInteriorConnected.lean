/-
The interior of the standard handlebody is connected.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The interior of the standard handlebody is connected

Four convex open pieces of the open disc with holes, above, left of, below and right of the
holes, overlap in a ring, and every other point is joined to the piece above or below by a
vertical segment.

## Main results

* `Manifold3.isPreconnected_interior_discWithHoles`: the open disc with holes is preconnected.
* `Manifold3.isPreconnected_interior_handlebody`: so is the interior of the standard handlebody.
-/

open Set Metric

namespace Manifold3

/-- The open disc with holes is preconnected. -/
theorem isPreconnected_interior_discWithHoles (g : ℕ) :
    IsPreconnected (interior (discWithHoles g)) := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hball : ∀ z : ℂ, z ∈ ball (0 : ℂ) (g + 1) ↔ z.re ^ 2 + z.im ^ 2 < ((g : ℝ) + 1) ^ 2 :=
    fun z => by
      rw [mem_ball_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by positivity)]
  have hin : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 < ((g : ℝ) + 1) ^ 2 →
      (∀ k : ℕ, k < g → (1 / 4 : ℝ) ^ 2 < (z.re - k) ^ 2 + z.im ^ 2) →
      z ∈ interior (discWithHoles g) := by
    intro z h1 h2
    rw [interior_discWithHoles]
    refine ⟨mem_ball_zero_iff.1 ((hball z).2 h1), fun k hk => ?_⟩
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    refine Real.lt_sqrt_of_sq_lt ?_
    simpa using h2 k hk
  let A : Set ℂ := ball 0 (g + 1) ∩ {z | 1 / 4 < z.im}
  let B : Set ℂ := ball 0 (g + 1) ∩ {z | z.re < -(1 / 4)}
  let C : Set ℂ := ball 0 (g + 1) ∩ {z | z.im < -(1 / 4)}
  let D : Set ℂ := ball 0 (g + 1) ∩ {z | (g : ℝ) - 3 / 4 < z.re}
  have hA : A ⊆ interior (discWithHoles g) := fun z ⟨h, h'⟩ =>
    hin z ((hball z).1 h) fun k _ => by
      have h1 : (1 / 4 : ℝ) < z.im := h'
      nlinarith [sq_nonneg (z.re - k)]
  have hB : B ⊆ interior (discWithHoles g) := fun z ⟨h, h'⟩ =>
    hin z ((hball z).1 h) fun k _ => by
      have h1 : z.re < -(1 / 4 : ℝ) := h'
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg z.im]
  have hC : C ⊆ interior (discWithHoles g) := fun z ⟨h, h'⟩ =>
    hin z ((hball z).1 h) fun k _ => by
      have h1 : z.im < -(1 / 4 : ℝ) := h'
      nlinarith [sq_nonneg (z.re - k)]
  have hD : D ⊆ interior (discWithHoles g) := fun z ⟨h, h'⟩ =>
    hin z ((hball z).1 h) fun k hk => by
      have h1 : (g : ℝ) - 3 / 4 < z.re := h'
      have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      nlinarith [sq_nonneg z.im]
  have cA : IsPreconnected A :=
    ((convex_ball 0 _).inter (convex_halfSpace_im_gt _)).isPreconnected
  have cB : IsPreconnected B :=
    ((convex_ball 0 _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have cC : IsPreconnected C :=
    ((convex_ball 0 _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have cD : IsPreconnected D :=
    ((convex_ball 0 _).inter (convex_halfSpace_re_gt _)).isPreconnected
  have p₁ : (⟨-(1 / 3), 1 / 3⟩ : ℂ) ∈ A ∧ (⟨-(1 / 3), 1 / 3⟩ : ℂ) ∈ B :=
    ⟨⟨(hball _).2 (by nlinarith), show (1 / 4 : ℝ) < 1 / 3 by norm_num⟩,
      ⟨(hball _).2 (by nlinarith), show (-(1 / 3) : ℝ) < -(1 / 4) by norm_num⟩⟩
  have p₂ : (⟨-(1 / 3), -(1 / 3)⟩ : ℂ) ∈ B ∧ (⟨-(1 / 3), -(1 / 3)⟩ : ℂ) ∈ C :=
    ⟨⟨(hball _).2 (by nlinarith), show (-(1 / 3) : ℝ) < -(1 / 4) by norm_num⟩,
      ⟨(hball _).2 (by nlinarith), show (-(1 / 3) : ℝ) < -(1 / 4) by norm_num⟩⟩
  have p₃ : (⟨(g : ℝ) - 1 / 2, -(1 / 3)⟩ : ℂ) ∈ C ∧ (⟨(g : ℝ) - 1 / 2, -(1 / 3)⟩ : ℂ) ∈ D :=
    ⟨⟨(hball _).2 (by nlinarith), show (-(1 / 3) : ℝ) < -(1 / 4) by norm_num⟩,
      ⟨(hball _).2 (by nlinarith), show (g : ℝ) - 3 / 4 < (g : ℝ) - 1 / 2 by linarith⟩⟩
  have cR : IsPreconnected (A ∪ B ∪ C ∪ D) :=
    IsPreconnected.union _ (Or.inr p₃.1) p₃.2
      (IsPreconnected.union _ (Or.inr p₂.1) p₂.2
        (IsPreconnected.union _ p₁.1 p₁.2 cA cB) cC) cD
  have hR : A ∪ B ∪ C ∪ D ⊆ interior (discWithHoles g) :=
    union_subset (union_subset (union_subset hA hB) hC) hD
  refine isPreconnected_of_forall (⟨-(1 / 3), 1 / 3⟩ : ℂ) fun z hz => ?_
  by_cases hzR : z ∈ A ∪ B ∪ C ∪ D
  · exact ⟨_, hR, Or.inl (Or.inl (Or.inl p₁.1)), hzR, cR⟩
  have hz' := hz
  rw [interior_discWithHoles] at hz'
  obtain ⟨hn, hh⟩ := hz'
  have hzb : z ∈ ball (0 : ℂ) (g + 1) := mem_ball_zero_iff.2 hn
  have hre₁ : -(1 / 4) ≤ z.re := not_lt.1 fun h => hzR (Or.inl (Or.inl (Or.inr ⟨hzb, h⟩)))
  have hre₂ : z.re ≤ (g : ℝ) - 3 / 4 := not_lt.1 fun h => hzR (Or.inr ⟨hzb, h⟩)
  obtain ⟨s, hs, hw⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ s * z.im := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1, abs_one, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  have him₁ : z.im ≤ 1 / 4 := not_lt.1 fun h => hzR (Or.inl (Or.inl (Or.inl ⟨hzb, h⟩)))
  have him₂ : -(1 / 4) ≤ z.im := not_lt.1 fun h => hzR (Or.inl (Or.inr ⟨hzb, h⟩))
  set w : ℂ := ⟨z.re, s * (1 / 3)⟩ with hwdef
  have hseg : segment ℝ z w ⊆ interior (discWithHoles g) := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    have hur : (a • z + b • w).re = z.re := by
      simp [hwdef, ← add_mul, hab]
    have hui : (a • z + b • w).im = a * z.im + b * (s * (1 / 3)) := by simp [hwdef]
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    -- the height along the segment, measured away from the axis
    have hv : (a * z.im + b * (s * (1 / 3))) ^ 2 = (a * (s * z.im) + b * (1 / 3)) ^ 2 := by
      linear_combination (b ^ 2 / 9 - a ^ 2 * z.im ^ 2) * hs2
    have hy : z.im ^ 2 = (s * z.im) ^ 2 := by linear_combination (-(z.im ^ 2)) * hs2
    have hsy : s * z.im ≤ 1 / 4 := by
      rcases (abs_eq (zero_le_one' ℝ)).1 hs with rfl | rfl <;> linarith
    have hb₁ : s * z.im ≤ a * (s * z.im) + b * (1 / 3) := by
      have : 0 ≤ b * (1 / 3 - s * z.im) := mul_nonneg hb (by linarith)
      have e : a * (s * z.im) + b * (s * z.im) = s * z.im := by rw [← add_mul, hab, one_mul]
      linarith
    have hb₂ : a * (s * z.im) + b * (1 / 3) ≤ 1 / 3 := by
      have : a * (s * z.im) ≤ a * (1 / 3) := mul_le_mul_of_nonneg_left (by linarith) ha
      linarith
    refine hin _ ?_ fun k hk => ?_
    · rw [hur, hui, hv]
      have h3 := pow_le_pow_left₀ (hw.trans hb₁) hb₂ 2
      nlinarith
    · rw [hur, hui, hv]
      have h4 := hh k hk
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.lt_sqrt (by norm_num)] at h4
      simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
        sub_zero] at h4
      have h5 := pow_le_pow_left₀ hw hb₁ 2
      linarith
  have hwR : w ∈ A ∪ B ∪ C ∪ D := by
    have hwb : w ∈ ball (0 : ℂ) (g + 1) := (hball _).2 (by
      simp only [hwdef]
      rcases (abs_eq (zero_le_one' ℝ)).1 hs with rfl | rfl <;> nlinarith)
    rcases (abs_eq (zero_le_one' ℝ)).1 hs with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨hwb, show (1 / 4 : ℝ) < 1 * (1 / 3) by norm_num⟩))
    · exact Or.inl (Or.inr ⟨hwb, show (-1 : ℝ) * (1 / 3) < -(1 / 4) by norm_num⟩)
  exact ⟨_, union_subset hR hseg, Or.inl (Or.inl (Or.inl (Or.inl p₁.1))),
    Or.inr (left_mem_segment ℝ z w),
    IsPreconnected.union w hwR (right_mem_segment ℝ z w) cR
      (convex_segment z w).isPreconnected⟩

/-- The interior of the standard handlebody is preconnected. -/
theorem isPreconnected_interior_handlebody (g : ℕ) :
    IsPreconnected (interior (handlebody g)) := by
  rw [interior_handlebody]
  exact (isPreconnected_interior_discWithHoles g).prod isPreconnected_Ioo

end Manifold3
