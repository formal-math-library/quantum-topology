/-
Three stated tangles of the thickened half-plane related by an exchange of states at the
boundary.
-/
import Canon.Lemmas.Skein.CapProfile
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalTangle

/-!
# A triple of tangles for the exchange of states

In the thickened half-plane `{x₀ ≥ 0} × ℝ`:

* the *exchange arc* is the vertical ribbon of half-width `1/4` over the curve
  `x₁² = Q (4 - x₀)`, with `Q` the profile of the standard cap (`Skein.capProfile`): two
  half-lines `x₁ = -1` and `x₁ = 1` leaving the boundary, joined by a cap that turns back at the
  point `(4, 0)`.  Over the half-line `x₁ = -1` its middle line is at height
  `smoothTransition (1 - x₀)`, which is `1` at the boundary; elsewhere it is at height `0`;
* the *exchange loop* is the vertical ribbon `|h| ≤ 1/4` over the closed curve
  `x₁² = Q (x₀ - 3/2) * Q (4 - x₀)`, which has the cap of the arc on one side and the standard
  cap, turning back at the point `(3/2, 0)`, on the other.

Inside the box `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3` the arc is the pair of standard strands and the
loop is the standard cap of the state exchange relation of stated skein modules, and outside the
box the two coincide.  The sets are written out, so that the statements can be read against the
standard pictures of that relation without importing them.

## Main definitions and statements

* `Skein.scaledArch s g`: the curve `t ↦ (s t (1 - t), g t)` of the half-plane.
* `Skein.exchangeArc μ ν`: the arc as a stated tangle, with the label `μ` on its higher end, over
  `(0, -1)`, and the label `ν` on its lower end, over `(0, 1)`.
* `Skein.exchangeLoop L`: the loop as a stated tangle without ends.
* `Skein.mem_exchangeArc_bands`, `Skein.mem_exchangeArc_ends`, `Skein.mem_exchangeLoop_bands`:
  the points of the two tangles.
* `Skein.exchangeArc_bands_inter`, `Skein.exchangeLoop_bands_inter`,
  `Skein.exchangeArc_bands_diff`: the two tangles inside and outside the box.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Scaled arches -/

/-- The curve `t ↦ (s t (1 - t), g t)` of the half-plane, which for `s > 0` and `t ∈ [0, 1]` runs
from the boundary point `(0, g 0)` to the boundary point `(0, g 1)` through the open half-plane.
Where the first coordinate would be negative it is replaced by `0`. -/
def scaledArch (s : ℝ) (g : ℝ → ℝ) (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max (s * (t * (1 - t))) 0, g t], by simp⟩

section ScaledArch

variable {s : ℝ} {g : ℝ → ℝ}

theorem scaledArch_val_zero (s : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    (scaledArch s g t).val 0 = max (s * (t * (1 - t))) 0 := rfl

theorem scaledArch_val_one (s : ℝ) (g : ℝ → ℝ) (t : ℝ) : (scaledArch s g t).val 1 = g t := rfl

theorem scaledArch_nonneg (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ s * (t * (1 - t)) :=
  mul_nonneg hs (mul_nonneg ht.1 (by linarith [ht.2]))

/-- The first coordinate of a point of a scaled arch with parameter in `[0, 1]`. -/
theorem scaledArch_val_zero_of_mem (hs : 0 ≤ s) (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (scaledArch s g t).val 0 = s * (t * (1 - t)) := by
  rw [scaledArch_val_zero, max_eq_left (scaledArch_nonneg hs ht)]

/-- A point of the half-plane is determined by its two coordinates. -/
theorem halfPlane_ext {x y : EuclideanHalfSpace 2} (h0 : x.val 0 = y.val 0)
    (h1 : x.val 1 = y.val 1) : x = y := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The curve `Skein.scaledArch s g` is smooth on `[0, 1]` when `g` is smooth. -/
theorem contMDiffOn_scaledArch (hs : 0 ≤ s) (hg : ContDiff ℝ ∞ g) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (scaledArch s g) (Icc 0 1) := by
  apply Manifold.contMDiffOn_of_model_comp
  rw [contMDiffOn_iff_contDiffOn]
  have h : ContDiff ℝ ∞
      (fun t : ℝ => (!₂[s * (t * (1 - t)), g t] : EuclideanSpace ℝ (Fin 2))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simp; fun_prop
    · simpa using hg
  refine h.contDiffOn.congr fun t ht => ?_
  simp [scaledArch, max_eq_left (scaledArch_nonneg hs ht)]

/-- The curve `Skein.scaledArch s g`, `s > 0`, has nonzero velocity at a point `t ∈ [0, 1]`
where `t ≠ 1 / 2` or the derivative of `g` does not vanish. -/
theorem mfderivWithin_scaledArch_ne_zero (hs : 0 < s) (hg : ContDiff ℝ ∞ g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : t ≠ 1 / 2 ∨ deriv g t ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (scaledArch s g) (Icc 0 1) t ≠ 0 := by
  have hd := (contMDiffOn_scaledArch hs.le hg).mdifferentiableOn (by simp) t ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  rcases h with h | h
  · refine Manifold.mfderivWithin_ne_zero_of_comp (c := s * (1 - 2 * t))
      (π := fun y : EuclideanHalfSpace 2 => y.val 0)
      (Manifold.mdifferentiableAt_halfSpace_coord 0 _) hd hu ?_ ?_
    · have a1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id' t
      have a2 : HasDerivAt (fun u : ℝ => s * (u * (1 - u))) (s * (1 * (1 - t) + t * -1)) t :=
        (a1.mul (a1.const_sub 1)).const_mul s
      have e : s * ((1 : ℝ) * (1 - t) + t * -1) = s * (1 - 2 * t) := by ring
      rw [e] at a2
      refine a2.hasDerivWithinAt.congr (fun u hu => ?_) ?_
      · simp [scaledArch_val_zero, max_eq_left (scaledArch_nonneg hs.le hu)]
      · simp [scaledArch_val_zero, max_eq_left (scaledArch_nonneg hs.le ht)]
    · intro e
      rcases mul_eq_zero.1 e with e | e
      · exact hs.ne' e
      · exact h (by linarith)
  · refine Manifold.mfderivWithin_ne_zero_of_comp (c := deriv g t)
      (π := fun y : EuclideanHalfSpace 2 => y.val 1)
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _) hd hu ?_ h
    exact ((hg.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt

/-- The curve `Skein.scaledArch s g`, `s > 0`, meets the boundary of the half-plane exactly at
`t = 0` and `t = 1`. -/
theorem scaledArch_mem_boundary_iff (hs : 0 < s) (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    scaledArch s g t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := by
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff, scaledArch_val_zero_of_mem hs.le g ht,
    mul_eq_zero, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h | h)
    · exact absurd h hs.ne'
    · exact Or.inl h
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)

end ScaledArch

/-! ### The exchange arc -/

/-- The second coordinate of the curve of the exchange arc, with the parameter `p = 4 t - 2`. -/
def exchangeCoord (t : ℝ) : ℝ :=
  capCoord (4 * t - 2)

/-- The height of the middle line of the exchange arc, with the parameter `p = 4 t - 2`:
`smoothTransition (p² - 3) * smoothTransition (-p)`. -/
def exchangeHeight (t : ℝ) : ℝ :=
  Real.smoothTransition ((4 * t - 2) ^ 2 - 3) * Real.smoothTransition (-(4 * t - 2))

theorem contDiff_exchangeCoord : ContDiff ℝ ∞ exchangeCoord :=
  contDiff_capCoord.comp (by fun_prop)

theorem contDiff_exchangeHeight : ContDiff ℝ ∞ exchangeHeight :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem deriv_exchangeCoord_half : deriv exchangeCoord (1 / 2) = 8 := by
  have h1 : HasDerivAt (fun t : ℝ => 4 * t - 2) (4 * 1) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).sub_const 2
  have h0 : (4 : ℝ) * (1 / 2) - 2 = 0 := by norm_num
  have h2 : HasDerivAt capCoord (deriv capCoord 0) (4 * (1 / 2) - 2) := by
    rw [h0]
    exact ((contDiff_capCoord.differentiable (by simp)) 0).hasDerivAt
  have h3 := h2.comp (1 / 2 : ℝ) h1
  rw [deriv_capCoord_zero] at h3
  have h4 : HasDerivAt exchangeCoord (2 * (4 * 1)) (1 / 2) := h3
  rw [h4.deriv]
  norm_num

theorem exchangeHeight_zero : exchangeHeight 0 = 1 := by
  rw [exchangeHeight, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

theorem exchangeHeight_one : exchangeHeight 1 = 0 := by
  rw [exchangeHeight, Real.smoothTransition.zero_of_nonpos (by norm_num : -(4 * (1 : ℝ) - 2) ≤ 0),
    mul_zero]

/-- The curve of the exchange arc does not cross itself. -/
theorem injOn_scaledArch_exchangeCoord : InjOn (scaledArch 16 exchangeCoord) (Icc 0 1) := by
  intro t ht t' ht' e
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [scaledArch_val_zero_of_mem (by norm_num : (0 : ℝ) ≤ 16) _ ht,
    scaledArch_val_zero_of_mem (by norm_num : (0 : ℝ) ≤ 16) _ ht', scaledArch_val_one] at e0 e1
  have h1 : (t - t') * (1 - t - t') = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · linarith
  · have h2 : 4 * t' - 2 = -(4 * t - 2) := by linarith
    rw [exchangeCoord, exchangeCoord, h2, capCoord_neg] at e1
    have h3 : capCoord (4 * t - 2) = 0 := by linarith
    have h4 := capCoord_eq_zero_iff.1 h3
    linarith

/-- The vertical band of the exchange arc is a boundary tangle of the thickened half-plane. -/
theorem isTangleParam_exchangeArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4)) := by
  have h16 : (0 : ℝ) < 16 := by norm_num
  refine isTangleParam_verticalArc _ (contMDiffOn_scaledArch h16.le contDiff_exchangeCoord)
    (fun t ht => mfderivWithin_scaledArch_ne_zero h16 contDiff_exchangeCoord ht ?_)
    contDiff_exchangeHeight.contDiffOn (by norm_num) injOn_scaledArch_exchangeCoord
    (fun t ht => scaledArch_mem_boundary_iff h16 _ ht)
    ((scaledArch_mem_boundary_iff h16 _ (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((scaledArch_mem_boundary_iff h16 _ (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) ?_
  · by_cases e : t = 1 / 2
    · right
      rw [e, deriv_exchangeCoord_half]
      norm_num
    · exact Or.inl e
  · intro _
    rw [exchangeHeight_zero, exchangeHeight_one]
    norm_num

variable {L : Type*}

/-- The exchange arc of the thickened half-plane as a stated tangle, with the label `μ` on its
end over the boundary point `(0, -1)`, at height `1`, and the label `ν` on its end over the
boundary point `(0, 1)`, at height `0`. -/
def exchangeArc (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_exchangeArc μ ν

/-- The height of the middle line of the exchange arc at the parameter `p` of its curve. -/
theorem smoothTransition_mul_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    Real.smoothTransition (p ^ 2 - 3) * Real.smoothTransition (-p) = 0 := by
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : -p ≤ 0), mul_zero]

/-- The height of the middle line of the exchange arc at a parameter `p ≤ 0` of its curve. -/
theorem smoothTransition_mul_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    Real.smoothTransition (p ^ 2 - 3) * Real.smoothTransition (-p) =
      Real.smoothTransition (p ^ 2 - 3) := by
  rcases le_or_gt p (-1) with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -p), mul_one]
  · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith : p ^ 2 - 3 ≤ 0), zero_mul]

/-- The points of the exchange arc, by the parameter `p ∈ [-2, 2]` of its curve
`p ↦ (4 - p², capCoord p)`. -/
theorem mem_exchangeArc_bands_param (μ ν : L) (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ (exchangeArc μ ν).1.1 ↔ ∃ p ∈ Icc (-2 : ℝ) 2, q.1.1 0 = 4 - p ^ 2 ∧
      q.1.1 1 = capCoord p ∧
      |q.2 - Real.smoothTransition (p ^ 2 - 3) * Real.smoothTransition (-p)| ≤ 1 / 4 := by
  rw [exchangeArc, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  have h16 : (0 : ℝ) ≤ 16 := by norm_num
  constructor
  · rintro ⟨t, ht, e, hq⟩
    refine ⟨4 * t - 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_, hq⟩
    · rw [e, scaledArch_val_zero_of_mem h16 _ ht]
      ring
    · rw [e, scaledArch_val_one]
      rfl
  · rintro ⟨p, hp, h0, h1, hq⟩
    have ht : (p + 2) / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have e : 4 * ((p + 2) / 4) - 2 = p := by ring
    refine ⟨(p + 2) / 4, ht, halfPlane_ext ?_ ?_, ?_⟩
    · rw [scaledArch_val_zero_of_mem h16 _ ht, h0]
      ring
    · rw [scaledArch_val_one, exchangeCoord, e, h1]
    · rw [exchangeHeight, e]
      exact hq

/-- **The points of the exchange arc.**  They lie over the curve `x₁² = Q (4 - x₀)`; over the
part of the curve with `x₁ < 0` their height differs from `smoothTransition (1 - x₀)` by at most
`1/4`, and over the part with `x₁ ≥ 0` their height is at most `1/4` in absolute value. -/
theorem mem_exchangeArc_bands (μ ν : L) (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ (exchangeArc μ ν).1.1 ↔ q.1.1 1 ^ 2 = capProfile (4 - q.1.1 0) ∧
      ((q.1.1 1 < 0 ∧ |q.2 - Real.smoothTransition (1 - q.1.1 0)| ≤ 1 / 4) ∨
        (0 ≤ q.1.1 1 ∧ |q.2| ≤ 1 / 4)) := by
  rw [mem_exchangeArc_bands_param]
  constructor
  · rintro ⟨p, hp, h0, h1, hq⟩
    have e : 4 - q.1.1 0 = p ^ 2 := by linarith
    refine ⟨by rw [h1, capCoord_sq, e], ?_⟩
    rcases lt_or_ge p 0 with hneg | hpos
    · left
      refine ⟨by rw [h1]; exact capCoord_neg_of_neg hneg, ?_⟩
      have e2 : 1 - q.1.1 0 = p ^ 2 - 3 := by linarith
      rw [e2, ← smoothTransition_mul_of_nonpos hneg.le]
      exact hq
    · right
      refine ⟨?_, ?_⟩
      · rw [h1]
        rcases hpos.eq_or_lt with rfl | h
        · rw [capCoord_zero]
        · exact (capCoord_pos h).le
      · rwa [smoothTransition_mul_of_nonneg hpos, sub_zero] at hq
  · rintro ⟨hsq, hh⟩
    have hδ : 0 ≤ 4 - q.1.1 0 := by
      by_contra hneg
      have h1 := capProfile_neg (not_le.1 hneg)
      have h2 := sq_nonneg (q.1.1 1)
      linarith
    have hx0 : 0 ≤ q.1.1 0 := by
      have := q.1.2
      simpa using this
    set c := Real.sqrt (4 - q.1.1 0) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hc2 : c ^ 2 = 4 - q.1.1 0 := Real.sq_sqrt hδ
    have hcle : c ≤ 2 := by nlinarith
    have hcap : capCoord c ^ 2 = q.1.1 1 ^ 2 := by rw [capCoord_sq, hc2, hsq]
    have hcap0 : 0 ≤ capCoord c := by
      rcases hc0.eq_or_lt with h | h
      · rw [← h, capCoord_zero]
      · exact (capCoord_pos h).le
    have hfac : (q.1.1 1 - capCoord c) * (q.1.1 1 + capCoord c) = 0 := by
      have : (q.1.1 1 - capCoord c) * (q.1.1 1 + capCoord c) =
          q.1.1 1 ^ 2 - capCoord c ^ 2 := by ring
      rw [this, hcap, sub_self]
    rcases hh with ⟨hneg, hq⟩ | ⟨hpos, hq⟩
    · have hx1 : q.1.1 1 = capCoord (-c) := by
        rw [capCoord_neg]
        rcases mul_eq_zero.1 hfac with h | h
        · linarith
        · linarith
      refine ⟨-c, ⟨by linarith, by linarith⟩, by rw [neg_sq, hc2]; ring, hx1, ?_⟩
      have e2 : (-c) ^ 2 - 3 = 1 - q.1.1 0 := by rw [neg_sq, hc2]; ring
      rw [smoothTransition_mul_of_nonpos (by linarith : -c ≤ 0), e2]
      exact hq
    · have hx1 : q.1.1 1 = capCoord c := by
        rcases mul_eq_zero.1 hfac with h | h
        · linarith
        · linarith
      refine ⟨c, ⟨by linarith, hcle⟩, by rw [hc2]; ring, hx1, ?_⟩
      rw [smoothTransition_mul_of_nonneg hc0, sub_zero]
      exact hq

/-- The ends of the exchange arc with a given label: the vertical segment of heights
`[3/4, 5/4]` over the boundary point `(0, -1)` if the label is `μ`, and the vertical segment of
heights `[-1/4, 1/4]` over the boundary point `(0, 1)` if the label is `ν`. -/
theorem mem_exchangeArc_ends (μ ν l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (exchangeArc μ ν).1.2 l ↔
      (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l := by
  rw [exchangeArc, mem_arcTangle_ends]
  have h16 : (0 : ℝ) ≤ 16 := by norm_num
  have a0 : (scaledArch 16 exchangeCoord 0).val 0 = 0 := by
    rw [scaledArch_val_zero]
    norm_num
  have a1 : (scaledArch 16 exchangeCoord 0).val 1 = -1 := by
    rw [scaledArch_val_one, exchangeCoord]
    exact capCoord_eq_neg_one (by norm_num) (by norm_num)
  have b0 : (scaledArch 16 exchangeCoord 1).val 0 = 0 := by
    rw [scaledArch_val_zero]
    norm_num
  have b1 : (scaledArch 16 exchangeCoord 1).val 1 = 1 := by
    rw [scaledArch_val_one, exchangeCoord]
    exact capCoord_eq_one (by norm_num) (by norm_num)
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨a0, a1, ?_⟩, hl⟩
      simp only [verticalBand_apply, exchangeHeight_zero]
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · refine Or.inr ⟨⟨b0, b1, ?_⟩, hl⟩
      simp only [verticalBand_apply, exchangeHeight_one]
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
  · rintro (⟨⟨h0, h1, h2⟩, hl⟩ | ⟨⟨h0, h1, h2⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨4 * (p.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      refine Prod.ext (halfPlane_ext (a0.trans h0.symm) (a1.trans h1.symm)) ?_
      simp only [verticalBand_apply, exchangeHeight_zero]
      ring
    · rw [abs_le] at h2
      refine ⟨4 * p.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      refine Prod.ext (halfPlane_ext (b0.trans h0.symm) (b1.trans h1.symm)) ?_
      simp only [verticalBand_apply, exchangeHeight_one]
      ring

/-! ### The exchange loop -/

/-- The positive smooth function `θ ↦ √(R (5/4 (1 - cos θ)) * R (5/4 (1 + cos θ)))`, with `R`
the slope of the profile of the cap. -/
def loopWeight (θ : ℝ) : ℝ :=
  Real.sqrt (capSlope (5 / 4 * (1 - Real.cos θ)) * capSlope (5 / 4 * (1 + Real.cos θ)))

theorem loopWeight_pos (θ : ℝ) : 0 < loopWeight θ :=
  Real.sqrt_pos.2 (mul_pos (capSlope_pos _) (capSlope_pos _))

theorem contDiff_loopWeight : ContDiff ℝ ∞ loopWeight :=
  ((contDiff_capSlope.comp (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))).mul
    (contDiff_capSlope.comp (contDiff_const.mul (contDiff_const.add Real.contDiff_cos)))).sqrt
    fun _ => (mul_pos (capSlope_pos _) (capSlope_pos _)).ne'

theorem loopWeight_eq_of_cos_eq {θ θ' : ℝ} (h : Real.cos θ = Real.cos θ') :
    loopWeight θ = loopWeight θ' := by
  rw [loopWeight, loopWeight, h]

/-- The point `(11/4 - 5/4 cos θ, 5/4 sin θ * loopWeight θ)` lies on the curve
`x₁² = Q (x₀ - 3/2) * Q (4 - x₀)`. -/
theorem loop_sq (θ : ℝ) :
    (5 / 4 * Real.sin θ * loopWeight θ) ^ 2 =
      capProfile (5 / 4 * (1 - Real.cos θ)) * capProfile (5 / 4 * (1 + Real.cos θ)) := by
  have h2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    linarith
  rw [← mul_capSlope, ← mul_capSlope, mul_pow, mul_pow, loopWeight,
    Real.sq_sqrt (mul_pos (capSlope_pos _) (capSlope_pos _)).le, h2]
  ring

/-- The curve of the exchange loop, run through once for `t ∈ [0, 1)`:
`t ↦ (11/4 - 5/4 cos 2πt, 5/4 sin 2πt * loopWeight 2πt)`. -/
def loopCurve (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[11 / 4 - 5 / 4 * Real.cos (2 * Real.pi * t),
    5 / 4 * Real.sin (2 * Real.pi * t) * loopWeight (2 * Real.pi * t)], by
    have := Real.cos_le_one (2 * Real.pi * t)
    simp
    linarith⟩

theorem loopCurve_val_zero (t : ℝ) :
    (loopCurve t).val 0 = 11 / 4 - 5 / 4 * Real.cos (2 * Real.pi * t) := rfl

theorem loopCurve_val_one (t : ℝ) :
    (loopCurve t).val 1 = 5 / 4 * Real.sin (2 * Real.pi * t) * loopWeight (2 * Real.pi * t) := rfl

theorem contMDiff_loopCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ loopCurve := by
  have c0 : ContDiff ℝ ∞ (fun t : ℝ => 11 / 4 - 5 / 4 * Real.cos (2 * Real.pi * t)) :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have c1 : ContDiff ℝ ∞
      (fun t : ℝ => 5 / 4 * Real.sin (2 * Real.pi * t) * loopWeight (2 * Real.pi * t)) :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul
      (contDiff_loopWeight.comp (contDiff_const.mul contDiff_id))
  rw [← contMDiffOn_univ]
  apply Manifold.contMDiffOn_of_model_comp
  rw [contMDiffOn_univ, contMDiff_iff_contDiff]
  have h : ContDiff ℝ ∞ (fun t : ℝ => (!₂[11 / 4 - 5 / 4 * Real.cos (2 * Real.pi * t),
      5 / 4 * Real.sin (2 * Real.pi * t) * loopWeight (2 * Real.pi * t)] :
      EuclideanSpace ℝ (Fin 2))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using c0
    · simpa using c1
  exact h

theorem periodic_loopCurve : Function.Periodic loopCurve 1 := by
  intro t
  have e : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  have hc : Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := by
    rw [e, Real.cos_add_two_pi]
  have hs : Real.sin (2 * Real.pi * (t + 1)) = Real.sin (2 * Real.pi * t) := by
    rw [e, Real.sin_add_two_pi]
  refine halfPlane_ext ?_ ?_
  · rw [loopCurve_val_zero, loopCurve_val_zero, hc]
  · rw [loopCurve_val_one, loopCurve_val_one, hs, loopWeight_eq_of_cos_eq hc]

theorem mfderiv_loopCurve_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) loopCurve t ≠ 0 := by
  rw [← mfderivWithin_univ]
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) loopCurve univ t :=
    ((contMDiff_loopCurve.mdifferentiable (by simp)) t).mdifferentiableWithinAt
  have hu : UniqueDiffWithinAt ℝ (univ : Set ℝ) t := uniqueDiffWithinAt_univ
  have hθ : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  by_cases hs : Real.sin (2 * Real.pi * t) = 0
  · have hw : DifferentiableAt ℝ (fun u : ℝ => loopWeight (2 * Real.pi * u)) t :=
      ((contDiff_loopWeight.comp (contDiff_const.mul contDiff_id)).differentiable (by simp)) t
    have h1 : HasDerivAt (fun u : ℝ => 5 / 4 * Real.sin (2 * Real.pi * u))
        (5 / 4 * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t :=
      hθ.sin.const_mul (5 / 4)
    have h2 := h1.mul hw.hasDerivAt
    refine Manifold.mfderivWithin_ne_zero_of_comp
      (π := fun y : EuclideanHalfSpace 2 => y.val 1)
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _) hd hu h2.hasDerivWithinAt ?_
    have hc : Real.cos (2 * Real.pi * t) ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hs, hc] at this
      norm_num at this
    rw [hs, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hc hpi)) (loopWeight_pos _).ne'
  · have h1 : HasDerivAt (fun u : ℝ => 11 / 4 - 5 / 4 * Real.cos (2 * Real.pi * u))
        (-(5 / 4 * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)))) t :=
      (hθ.cos.const_mul (5 / 4)).const_sub (11 / 4)
    refine Manifold.mfderivWithin_ne_zero_of_comp
      (π := fun y : EuclideanHalfSpace 2 => y.val 0)
      (Manifold.mdifferentiableAt_halfSpace_coord 0 _) hd hu h1.hasDerivWithinAt ?_
    exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (mul_ne_zero (neg_ne_zero.2 hs) hpi))

/-- The curve of the exchange loop is run through once in each period. -/
theorem exists_int_of_loopCurve_eq {t t' : ℝ} (e : loopCurve t = loopCurve t') :
    ∃ k : ℤ, t' = t + k := by
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [loopCurve_val_zero, loopCurve_val_one] at e0 e1
  have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') := by linarith
  rw [loopWeight_eq_of_cos_eq hc] at e1
  have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := by
    have h1 := mul_right_cancel₀ (loopWeight_pos (2 * Real.pi * t')).ne' e1
    linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-k, ?_⟩
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have h2 : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
  have h3 := mul_left_cancel₀ hpi h2
  push_cast
  linarith

theorem isInteriorPoint_loopCurve (t : ℝ) : (𝓡∂ 2).IsInteriorPoint (loopCurve t) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have h0 := (Manifold.mem_boundary_euclideanHalfSpace_iff (loopCurve t)).1 hb
  rw [loopCurve_val_zero] at h0
  have := Real.cos_le_one (2 * Real.pi * t)
  linarith

/-- The vertical band of the exchange loop is a family of one closed band. -/
theorem isBandFamily_exchangeLoop :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4)) :=
  isBandFamily_verticalBand_fin_one (by norm_num) contMDiff_loopCurve contDiff_const
    periodic_loopCurve (fun _ => rfl) mfderiv_loopCurve_ne_zero
    (fun _ _ e => Or.inl (exists_int_of_loopCurve_eq e)) isInteriorPoint_loopCurve

variable (L) in
/-- The exchange loop of the thickened half-plane as a stated tangle without ends. -/
def exchangeLoop : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L isBandFamily_exchangeLoop

/-- The exchange loop has no ends. -/
theorem exchangeLoop_ends : (exchangeLoop L).1.2 = fun _ => ∅ := rfl

/-- The points of the exchange loop, by the angle `θ` of its curve. -/
theorem mem_exchangeLoop_bands_param (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ (exchangeLoop L).1.1 ↔ ∃ θ : ℝ, q.1.1 0 = 11 / 4 - 5 / 4 * Real.cos θ ∧
      q.1.1 1 = 5 / 4 * Real.sin θ * loopWeight θ ∧ |q.2| ≤ 1 / 4 := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  change q ∈ bandSet (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4)) ↔ _
  rw [bandSet_verticalBand_fin_one]
  have h4 : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
  constructor
  · rintro ⟨t, e, hq⟩
    rw [sub_zero, h4] at hq
    exact ⟨2 * Real.pi * t, by rw [e, loopCurve_val_zero], by rw [e, loopCurve_val_one], hq⟩
  · rintro ⟨θ, h0, h1, hq⟩
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    refine ⟨θ / (2 * Real.pi), halfPlane_ext ?_ ?_, ?_⟩
    · rw [loopCurve_val_zero, e, h0]
    · rw [loopCurve_val_one, e, h1]
    · rw [sub_zero, h4]
      exact hq

/-- **The points of the exchange loop.**  They lie over the closed curve
`x₁² = Q (x₀ - 3/2) * Q (4 - x₀)`, at a height of at most `1/4` in absolute value. -/
theorem mem_exchangeLoop_bands (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ (exchangeLoop L).1.1 ↔
      q.1.1 1 ^ 2 = capProfile (q.1.1 0 - 3 / 2) * capProfile (4 - q.1.1 0) ∧ |q.2| ≤ 1 / 4 := by
  rw [mem_exchangeLoop_bands_param]
  constructor
  · rintro ⟨θ, h0, h1, hq⟩
    refine ⟨?_, hq⟩
    have e1 : q.1.1 0 - 3 / 2 = 5 / 4 * (1 - Real.cos θ) := by rw [h0]; ring
    have e2 : 4 - q.1.1 0 = 5 / 4 * (1 + Real.cos θ) := by rw [h0]; ring
    rw [h1, e1, e2, loop_sq]
  · rintro ⟨hsq, hq⟩
    have hprod : 0 ≤ capProfile (q.1.1 0 - 3 / 2) * capProfile (4 - q.1.1 0) := by
      rw [← hsq]
      exact sq_nonneg _
    have h1 : 3 / 2 ≤ q.1.1 0 := by
      by_contra hneg
      have a := capProfile_neg (by linarith : q.1.1 0 - 3 / 2 < 0)
      have b := capProfile_pos (by linarith : 0 < 4 - q.1.1 0)
      linarith [mul_neg_of_neg_of_pos a b]
    have h2 : q.1.1 0 ≤ 4 := by
      by_contra hneg
      have a := capProfile_pos (by linarith : 0 < q.1.1 0 - 3 / 2)
      have b := capProfile_neg (by linarith : 4 - q.1.1 0 < 0)
      linarith [mul_neg_of_pos_of_neg a b]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (11 / 4 - q.1.1 0) * (4 / 5) := ⟨_, rfl⟩
    have hc1 : -1 ≤ c := by rw [hc]; linarith
    have hc2 : c ≤ 1 := by rw [hc]; linarith
    have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1 hc2
    have hx0 : q.1.1 0 = 11 / 4 - 5 / 4 * c := by rw [hc]; ring
    obtain ⟨w, hw⟩ : ∃ w : ℝ,
        w = 5 / 4 * Real.sin (Real.arccos c) * loopWeight (Real.arccos c) := ⟨_, rfl⟩
    have hwsq : w ^ 2 = q.1.1 1 ^ 2 := by
      have e1 : 5 / 4 * (1 - c) = q.1.1 0 - 3 / 2 := by rw [hc]; ring
      have e2 : 5 / 4 * (1 + c) = 4 - q.1.1 0 := by rw [hc]; ring
      rw [hw, loop_sq, hcos, hsq, e1, e2]
    have hfac : (q.1.1 1 - w) * (q.1.1 1 + w) = 0 := by
      have : (q.1.1 1 - w) * (q.1.1 1 + w) = q.1.1 1 ^ 2 - w ^ 2 := by ring
      rw [this, hwsq, sub_self]
    rcases mul_eq_zero.1 hfac with h | h
    · exact ⟨Real.arccos c, by rw [hcos, hx0], by rw [← hw]; linarith, hq⟩
    · refine ⟨-Real.arccos c, by rw [Real.cos_neg, hcos, hx0], ?_, hq⟩
      rw [Real.sin_neg, loopWeight_eq_of_cos_eq (Real.cos_neg (Real.arccos c)), mul_neg, neg_mul,
        ← hw]
      linarith

/-! ### The two tangles inside and outside the box -/

theorem abs_le_three_of_sq_le_one {a : ℝ} (h : a ^ 2 ≤ 1) : |a| ≤ 3 :=
  abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem eq_neg_one_of_sq_eq_one {a : ℝ} (h : a ^ 2 = 1) (ha : a < 0) : a = -1 := by
  have h1 : (a - 1) * (a + 1) = 0 := by
    have : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
    rw [this, h, sub_self]
  rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith

theorem eq_one_of_sq_eq_one {a : ℝ} (h : a ^ 2 = 1) (ha : 0 ≤ a) : a = 1 := by
  have h1 : (a - 1) * (a + 1) = 0 := by
    have : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
    rw [this, h, sub_self]
  rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith

/-- **The exchange arc inside the box.**  Inside the box `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3` the
exchange arc consists of the vertical ribbons of half-width `1/4` over the half-lines `x₁ = -1`
and `x₁ = 1`, with middle lines at the heights `smoothTransition (1 - x₀)` and `0`. -/
theorem exchangeArc_bands_inter (μ ν : L) :
    (exchangeArc μ ν).1.1 ∩ ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) =
      ({p : EuclideanHalfSpace 2 × ℝ |
          p.1.1 1 = -1 ∧ |p.2 - Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4} ∪
        {p | p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4}) ∩
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) := by
  ext q
  simp only [mem_inter_iff, mem_exchangeArc_bands, mem_union, mem_ofPred_eq, mem_prod]
  refine and_congr_left fun hbox => ?_
  have h3 : q.1.1 0 ≤ 3 := (abs_le.1 (hbox.1 0)).2
  rw [capProfile_of_le (by linarith : 1 / 2 ≤ 4 - q.1.1 0)]
  constructor
  · rintro ⟨hsq, ⟨hneg, hq⟩ | ⟨hpos, hq⟩⟩
    · exact Or.inl ⟨eq_neg_one_of_sq_eq_one hsq hneg, hq⟩
    · exact Or.inr ⟨eq_one_of_sq_eq_one hsq hpos, hq⟩
  · rintro (⟨h1, hq⟩ | ⟨h1, hq⟩)
    · exact ⟨by rw [h1]; norm_num, Or.inl ⟨by rw [h1]; norm_num, hq⟩⟩
    · exact ⟨by rw [h1]; norm_num, Or.inr ⟨by rw [h1]; norm_num, hq⟩⟩

/-- **The exchange loop inside the box.**  Inside the box `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3` the
exchange loop is the vertical ribbon `|h| ≤ 1/4` over the curve
`x₁² + 2 * smoothTransition (2 - x₀) = 1`. -/
theorem exchangeLoop_bands_inter :
    (exchangeLoop L).1.1 ∩ ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) =
      {p : EuclideanHalfSpace 2 × ℝ |
          p.1.1 1 * p.1.1 1 + 2 * Real.smoothTransition (2 - p.1.1 0) = 1 ∧ |p.2| ≤ 1 / 4} ∩
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) := by
  ext q
  simp only [mem_inter_iff, mem_exchangeLoop_bands, mem_ofPred_eq, mem_prod]
  refine and_congr_left fun hbox => and_congr_left fun _ => ?_
  have h3 : q.1.1 0 ≤ 3 := (abs_le.1 (hbox.1 0)).2
  have e : 1 / 2 - (q.1.1 0 - 3 / 2) = 2 - q.1.1 0 := by ring
  rw [capProfile_of_le (by linarith : 1 / 2 ≤ 4 - q.1.1 0), mul_one, capProfile, e, sq]
  constructor <;> intro h <;> linarith

/-- **Outside the box** `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3` the exchange arc and the exchange loop
coincide. -/
theorem exchangeArc_bands_diff (μ ν : L) :
    (exchangeArc μ ν).1.1 \ ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) =
      (exchangeLoop L).1.1 \
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) := by
  ext q
  simp only [mem_sdiff, mem_exchangeArc_bands, mem_exchangeLoop_bands, mem_prod, mem_ofPred_eq,
    mem_Icc]
  have hx0 : 0 ≤ q.1.1 0 := by
    have := q.1.2
    simpa using this
  have hσ0 := Real.smoothTransition.nonneg (1 - q.1.1 0)
  have hσ1 := Real.smoothTransition.le_one (1 - q.1.1 0)
  have hbox : ∀ {a : ℝ}, q.1.1 1 ^ 2 = a → a ≤ 1 → -3 ≤ q.2 → q.2 ≤ 3 →
      ¬((∀ k, |q.1.1 k| ≤ 3) ∧ -3 ≤ q.2 ∧ q.2 ≤ 3) → 3 < q.1.1 0 := by
    intro a hsq ha hl hu hn
    by_contra hle
    refine hn ⟨fun k => ?_, hl, hu⟩
    fin_cases k
    · exact abs_le.2 ⟨by simpa using (by linarith : (-3 : ℝ) ≤ q.1.1 0),
        by simpa using not_lt.1 hle⟩
    · exact abs_le_three_of_sq_le_one (by simpa [hsq] using ha)
  have hfar : 3 < q.1.1 0 → (q.1.1 1 ^ 2 = capProfile (4 - q.1.1 0) ∧
      (q.1.1 1 < 0 ∧ |q.2 - Real.smoothTransition (1 - q.1.1 0)| ≤ 1 / 4 ∨
        0 ≤ q.1.1 1 ∧ |q.2| ≤ 1 / 4) ↔
      q.1.1 1 ^ 2 = capProfile (q.1.1 0 - 3 / 2) * capProfile (4 - q.1.1 0) ∧
        |q.2| ≤ 1 / 4) := by
    intro h3
    rw [capProfile_of_le (by linarith : 1 / 2 ≤ q.1.1 0 - 3 / 2), one_mul,
      Real.smoothTransition.zero_of_nonpos (by linarith : 1 - q.1.1 0 ≤ 0), sub_zero]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      rcases lt_or_ge (q.1.1 1) 0 with h1 | h1
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
  constructor
  · rintro ⟨⟨hsq, hh⟩, hn⟩
    have h3 : 3 < q.1.1 0 := by
      refine hbox hsq (capProfile_le_one _) ?_ ?_ hn
      · rcases hh with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [(abs_le.1 h).1]
      · rcases hh with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [(abs_le.1 h).2]
    exact ⟨(hfar h3).1 ⟨hsq, hh⟩, hn⟩
  · rintro ⟨⟨hsq, hh⟩, hn⟩
    have h3 : 3 < q.1.1 0 := by
      refine hbox hsq ?_ (by linarith [(abs_le.1 hh).1]) (by linarith [(abs_le.1 hh).2]) hn
      have a1 := capProfile_le_one (q.1.1 0 - 3 / 2)
      have a2 := neg_one_le_capProfile (q.1.1 0 - 3 / 2)
      have b1 := capProfile_le_one (4 - q.1.1 0)
      have b2 := neg_one_le_capProfile (4 - q.1.1 0)
      nlinarith
    exact ⟨(hfar h3).2 ⟨hsq, hh⟩, hn⟩

end Skein
