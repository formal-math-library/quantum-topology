/-
Curvature control from the derivative bounds of canonical neighbourhoods.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curvature control near a point from derivative bounds at high curvature

At points with a canonical neighbourhood the scalar curvature obeys `|∂R/∂t| ≤ C R²` and
`|∇R| ≤ C R^{3/2}`. These bounds hold only where `R` is large, yet they confine `R` near a point
where it is at most `Q`: it can grow only by a bounded factor over times `1 / (C Q)` and
distances `1 / (C √Q)`.

* `Riemannian.Surgery.sub_mul_le_comp`: the comparison for a decreasing change of variable.
* `Riemannian.Surgery.le_div_of_abs_deriv_le_sq`: the bound in time, forwards or backwards.
* `Riemannian.Surgery.inv_sqrt_sub_le_of_abs_deriv_le`: the bound along a unit speed path.
-/

open Set

namespace Riemannian.Surgery

/-- If `h' (f t) f'(t) ≥ -L` wherever `f t > Q`, and `f a ≤ Q`, then `f b ≤ Q` or
`h Q - L (b - a) ≤ h (f b)`. -/
theorem sub_mul_le_comp {f f' h h' : ℝ → ℝ} {a b L Q : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc a b)) (hh : ContinuousOn h (Ici Q))
    (hh' : ∀ x, Q < x → HasDerivAt h (h' x) x)
    (hd : ∀ t ∈ Ioo a b, Q < f t → HasDerivAt f (f' t) t ∧ -L ≤ h' (f t) * f' t)
    (ha : f a ≤ Q) : f b ≤ Q ∨ h Q - L * (b - a) ≤ h (f b) := by
  rcases le_or_gt (f b) Q with hb | hb
  · exact Or.inl hb
  refine Or.inr ?_
  obtain ⟨u, hu, huS⟩ := continuousOn_iff_isClosed.1 hf (Iic Q) isClosed_Iic
  have hS : IsCompact (u ∩ Icc a b) := isCompact_Icc.inter_left hu
  obtain ⟨s, hs, hmax⟩ := hS.exists_isGreatest
    ⟨a, huS ▸ ⟨ha, left_mem_Icc.2 hab⟩⟩
  have hsf : f s ≤ Q := (huS.symm ▸ hs : s ∈ f ⁻¹' Iic Q ∩ Icc a b).1
  have hgt : ∀ t ∈ Ioc s b, Q < f t := fun t ht => lt_of_not_ge fun hle =>
    ht.1.not_ge (hmax (huS ▸ ⟨hle, hs.2.1.trans ht.1.le, ht.2⟩))
  have hsb : s < b := lt_of_le_of_ne hs.2.2 fun h => hb.not_ge (h ▸ hsf)
  have hcs : ContinuousOn f (Icc s b) := hf.mono (Icc_subset_Icc_left hs.2.1)
  have hsQ : f s = Q := by
    refine le_antisymm hsf (le_of_not_gt fun hlt => ?_)
    obtain ⟨t, ht, htQ⟩ := intermediate_value_Ioo hsb.le hcs ⟨hlt, hb⟩
    exact (hgt t ⟨ht.1, ht.2.le⟩).ne' htQ
  have hmaps : MapsTo f (Icc s b) (Ici Q) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact (hsQ.symm.trans (congrArg f h)).le
    · exact (hgt t ⟨h, ht.2⟩).le
  have hmono : MonotoneOn (fun t => h (f t) + L * t) (Icc s b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s b)
      ((hh.comp hcs hmaps).add (by fun_prop)) (f' := fun t => h' (f t) * f' t + L) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨h1, -⟩ := hd t ⟨hs.2.1.trans_lt ht.1, ht.2⟩ (hgt t ⟨ht.1, ht.2.le⟩)
      have h2 := ((hh' _ (hgt t ⟨ht.1, ht.2.le⟩)).comp t h1).add ((hasDerivAt_id t).const_mul L)
      exact (h2.congr_deriv (by simp)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      linarith [(hd t ⟨hs.2.1.trans_lt ht.1, ht.2⟩ (hgt t ⟨ht.1, ht.2.le⟩)).2]
  have := hmono (left_mem_Icc.2 hsb.le) (right_mem_Icc.2 hsb.le) hsb.le
  simp only [hsQ] at this
  nlinarith [mul_le_mul_of_nonneg_left hs.2.1 hL]

/-- **Bound in time.** If `|f'| ≤ C f²` where `f > Q > 0`, then from `f s ≤ Q` it follows that
`f t ≤ Q / (1 - C Q |t - s|)` as long as `C Q |t - s| < 1`. -/
theorem le_div_of_abs_deriv_le_sq {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) {C Q s t : ℝ}
    (hC : 0 ≤ C) (hQ : 0 < Q) (hf : ContinuousOn f I)
    (hd : ∀ u ∈ interior I, Q < f u → HasDerivAt f (f' u) u ∧ |f' u| ≤ C * f u ^ 2)
    (hs : s ∈ I) (ht : t ∈ I) (hfs : f s ≤ Q) (hsmall : C * Q * |t - s| < 1) :
    f t ≤ Q / (1 - C * Q * |t - s|) := by
  suffices h : f t ≤ Q ∨ Q⁻¹ - C * |t - s| ≤ (f t)⁻¹ by
    have hpos : 0 < 1 - C * Q * |t - s| := by linarith
    rcases h with h | h
    · refine h.trans ((le_div_iff₀ hpos).2 ?_)
      nlinarith [mul_nonneg (mul_nonneg hC hQ.le) (abs_nonneg (t - s))]
    · have h1 : (1 - C * Q * |t - s|) / Q ≤ (f t)⁻¹ := by
        refine le_trans (le_of_eq ?_) h
        field_simp
      have h2 : 0 < (f t)⁻¹ := (div_pos hpos hQ).trans_le h1
      have h3 := inv_anti₀ (div_pos hpos hQ) h1
      rwa [inv_inv, inv_div] at h3
  have hh : ContinuousOn (fun x : ℝ => x⁻¹) (Ici Q) :=
    continuousOn_inv₀.mono fun x hx => (hQ.trans_le hx).ne'
  have hh' : ∀ x, Q < x → HasDerivAt (fun x : ℝ => x⁻¹) (-(x ^ 2)⁻¹) x :=
    fun x hx => hasDerivAt_inv (hQ.trans hx).ne'
  have key : ∀ {y d : ℝ}, Q < y → |d| ≤ C * y ^ 2 → -C ≤ -(y ^ 2)⁻¹ * d := fun {y d} hy hd' => by
    have hy2 : 0 < y ^ 2 := pow_pos (hQ.trans hy) 2
    have h1 : (y ^ 2)⁻¹ * d ≤ (y ^ 2)⁻¹ * (C * y ^ 2) :=
      mul_le_mul_of_nonneg_left ((le_abs_self d).trans hd') (inv_pos.2 hy2).le
    have h2 : (y ^ 2)⁻¹ * (C * y ^ 2) = C := by rw [mul_comm C, inv_mul_cancel_left₀ hy2.ne']
    linarith
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    refine sub_mul_le_comp h hC (hf.mono (hI.out hs ht)) hh hh' (f' := f') (fun u hu hQu => ?_) hfs
    obtain ⟨h1, h2⟩ := hd u (interior_mono (hI.out hs ht) (by rwa [interior_Icc])) hQu
    exact ⟨h1, key hQu h2⟩
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    have hmaps : MapsTo (fun u => -u) (Icc (-s) (-t)) I := fun u hu =>
      hI.out ht hs ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have := sub_mul_le_comp (f := fun u => f (-u)) (f' := fun u => -f' (-u)) (h' := fun x =>
      -(x ^ 2)⁻¹) (h := fun x => x⁻¹) (neg_le_neg h) hC
      (hf.comp continuousOn_neg hmaps) hh hh'
      (fun u hu hQu => by
        obtain ⟨h1, h2⟩ := hd (-u) (interior_mono (hI.out ht hs)
          (by rw [interior_Icc]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)) hQu
        refine ⟨?_, key hQu (by rwa [abs_neg])⟩
        exact (h1.comp u (hasDerivAt_neg u)).congr_deriv (by simp))
      (by simpa using hfs)
    simpa [sub_eq_add_neg, add_comm] using this

/-- **Bound along a path.** If `|f'| ≤ C f^{3/2}` where `f > Q > 0`, then from `f a ≤ Q` it
follows that `f b ≤ Q` or `1 / √Q - C (b - a) / 2 ≤ 1 / √(f b)`. -/
theorem inv_sqrt_sub_le_of_abs_deriv_le {f f' : ℝ → ℝ} {a b C Q : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hQ : 0 < Q) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ u ∈ Ioo a b, Q < f u → HasDerivAt f (f' u) u ∧ |f' u| ≤ C * (f u * √(f u)))
    (ha : f a ≤ Q) : f b ≤ Q ∨ (√Q)⁻¹ - C / 2 * (b - a) ≤ (√(f b))⁻¹ := by
  refine sub_mul_le_comp hab (by linarith) hf (h := fun x => (√x)⁻¹)
    (h' := fun x => -(1 / (2 * √x)) / √x ^ 2) (f' := f')
    (Real.continuous_sqrt.continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 (hQ.trans_le hx)).ne')
    (fun x hx => (Real.hasDerivAt_sqrt (hQ.trans hx).ne').inv (Real.sqrt_pos.2 (hQ.trans hx)).ne')
    (fun u hu hQu => ?_) ha
  obtain ⟨h1, h2⟩ := hd u hu hQu
  refine ⟨h1, ?_⟩
  have hy : 0 < f u := hQ.trans hQu
  have hs : 0 < √(f u) := Real.sqrt_pos.2 hy
  have hk : 0 < 1 / (2 * √(f u)) / √(f u) ^ 2 := by positivity
  have h3 : 1 / (2 * √(f u)) / √(f u) ^ 2 * f' u ≤
      1 / (2 * √(f u)) / √(f u) ^ 2 * (C * (f u * √(f u))) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hk.le
  have h4 : 1 / (2 * √(f u)) / √(f u) ^ 2 * (C * (f u * √(f u))) = C / 2 := by
    rw [Real.sq_sqrt hy.le]
    field_simp
  rw [neg_div]
  linarith

end Riemannian.Surgery
