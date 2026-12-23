/-
Pointwise decay at the edge of homogeneous functions from square integrable derivatives.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise decay at the edge

In three coordinates let `v` have `|v|² / y²` and `|∂_y v|²` integrable near a point of the edge
`y = 0`, and the same for its derivative along one axis of the edge.  Averaged over the other axis
`|v|² ≤ C y`, so a homogeneous function of the same norm is `O(√y)` near the point.

## Main results

* `KapustinWitten.KnotEstimate.ofReal_sq_le_mul_lintegral`: the bound on a segment from the edge.
* `KapustinWitten.KnotEstimate.sobolev_interval`: the bound on an interval.
* `KapustinWitten.KnotEstimate.exists_sqrt_bound`: the decay.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The oscillation on an interval by the square mean of the derivative. -/
theorem norm_sub_le_of_integral_sq {f f' : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc a b)) {θ : ℝ}
    (hθ : 0 < θ) :
    ‖f b - f a‖ ≤ θ / 2 * (∫ x in a..b, ‖f' x‖ ^ 2) + (b - a) / (2 * θ) := by
  have hi : IntervalIntegrable f' volume a b := hc.intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun x => ‖f' x‖ ^ 2) volume a b :=
    (hc.norm.pow 2).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hf x (by rwa [uIcc_of_le hab] at hx)) hi]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  refine (intervalIntegral.integral_mono_on hab hi.norm
    ((i2.const_mul (θ / 2)).add intervalIntegrable_const)
    (g := fun x => θ / 2 * ‖f' x‖ ^ 2 + 1 / (2 * θ)) fun x _ => ?_).trans_eq ?_
  · have h : θ / 2 * ‖f' x‖ ^ 2 + 1 / (2 * θ) - ‖f' x‖ = (θ * ‖f' x‖ - 1) ^ 2 / (2 * θ) := by
      field_simp
      ring
    nlinarith [div_nonneg (sq_nonneg (θ * ‖f' x‖ - 1)) (by positivity : (0 : ℝ) ≤ 2 * θ)]
  · rw [intervalIntegral.integral_add (i2.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- On a segment from the edge, a function with `|f|² / t²` integrable is bounded by the square
mean of its derivative. -/
theorem ofReal_sq_le_mul_lintegral {f f' : ℝ → F} {y : ℝ} (hy : 0 < y)
    (hf : ∀ x ∈ Ioc 0 y, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Ioc 0 y))
    (hfin : ∫⁻ x in Ioo 0 y, ENNReal.ofReal ((x ^ 2)⁻¹ * ‖f x‖ ^ 2) ≠ ⊤) :
    ENNReal.ofReal (‖f y‖ ^ 2) ≤
      ENNReal.ofReal y * ∫⁻ x in Ioo 0 y, ENNReal.ofReal (‖f' x‖ ^ 2) := by
  set I := ∫⁻ x in Ioo 0 y, ENNReal.ofReal (‖f' x‖ ^ 2)
  by_cases hI : I = ⊤
  · rw [hI, ENNReal.mul_top (by simpa using hy)]
    exact le_top
  set B := I.toReal
  rw [← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_mul hy.le]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη => ?_)
  -- there are points near zero where the function is small
  have hsmall : ∀ μ > (0 : ℝ), ∀ d > (0 : ℝ), ∃ x ∈ Ioo (0 : ℝ) (min d y), ‖f x‖ < μ := by
    intro μ hμ d hd
    by_contra hne
    push Not at hne
    set d' := min d y
    have hd' : 0 < d' := lt_min hd hy
    have hlow : ∀ ε ∈ Ioo (0 : ℝ) d', ENNReal.ofReal (μ ^ 2 * (ε⁻¹ - d'⁻¹)) ≤
        ∫⁻ x in Ioo 0 y, ENNReal.ofReal ((x ^ 2)⁻¹ * ‖f x‖ ^ 2) := by
      intro ε hε
      have hsub : Ioo ε d' ⊆ Ioo 0 y := fun x hx =>
        ⟨hε.1.trans hx.1, hx.2.trans_le (min_le_right _ _)⟩
      refine le_trans ?_ (lintegral_mono_set hsub)
      have hcont : ContinuousOn (fun x : ℝ => μ ^ 2 * (x ^ 2)⁻¹) (Icc ε d') :=
        continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun x hx =>
          pow_ne_zero 2 (hε.1.trans_le hx.1).ne')
      have e : ∫ x in ε..d', μ ^ 2 * (x ^ 2)⁻¹ = μ ^ 2 * (ε⁻¹ - d'⁻¹) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(μ ^ 2 * x⁻¹))
          (fun x hx => ?_) (hcont.intervalIntegrable_of_Icc hε.2.le)]
        · ring
        · rw [uIcc_of_le hε.2.le] at hx
          simpa using ((hasDerivAt_inv (hε.1.trans_le hx.1).ne').const_mul (μ ^ 2)).fun_neg
      rw [← e, intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by positivity)]
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ.le
        (hne x ⟨hε.1.trans hx.1, hx.2⟩) 2) (by positivity)
    obtain ⟨T, hT⟩ : ∃ T : ℝ, ∫⁻ x in Ioo 0 y, ENNReal.ofReal ((x ^ 2)⁻¹ * ‖f x‖ ^ 2) ≤
        ENNReal.ofReal T := ⟨_, (ENNReal.ofReal_toReal hfin).ge⟩
    set ε := min (d' / 2) ((|T| + 1) / μ ^ 2 + d'⁻¹)⁻¹
    have hε0 : 0 < ε := by positivity
    have h := (hlow ε ⟨hε0, (min_le_left _ _).trans_lt (half_lt_self hd')⟩).trans hT
    have h1 : (|T| + 1) / μ ^ 2 + d'⁻¹ ≤ ε⁻¹ :=
      (le_inv_comm₀ (by positivity) hε0).2 (min_le_right _ _)
    have h2 : |T| + 1 ≤ μ ^ 2 * (ε⁻¹ - d'⁻¹) := by
      have : (|T| + 1) / μ ^ 2 ≤ ε⁻¹ - d'⁻¹ := by linarith
      rw [div_le_iff₀ (pow_pos hμ 2)] at this
      linarith
    rcases le_or_gt T 0 with hT0 | hT0
    · rw [ENNReal.ofReal_eq_zero.2 hT0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
      linarith [abs_nonneg T]
    · rw [ENNReal.ofReal_le_ofReal_iff hT0.le] at h
      linarith [le_abs_self T]
  have hkey : ∀ θ > (0 : ℝ), ‖f y‖ ≤ θ / 2 * B + y / (2 * θ) := by
    intro θ hθ
    refine le_of_forall_pos_le_add fun μ hμ => ?_
    obtain ⟨x, hx, hfx⟩ := hsmall μ hμ y hy
    rw [min_self] at hx
    have hsub : Icc x y ⊆ Ioc 0 y := fun z hz => ⟨hx.1.trans_le hz.1, hz.2⟩
    have h := norm_sub_le_of_integral_sq hx.2.le (fun z hz => hf z (hsub hz)) (hc.mono hsub) hθ
    have hB : ∫ z in x..y, ‖f' z‖ ^ 2 ≤ B := by
      rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _)
          ((((hc.mono hsub).norm.pow 2).mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo)]
      exact ENNReal.toReal_mono hI (lintegral_mono_set fun z hz => ⟨hx.1.trans hz.1, hz.2⟩)
    have h2 : ‖f y‖ ≤ ‖f x‖ + ‖f y - f x‖ := norm_le_norm_add_norm_sub' _ _
    have h3 : θ / 2 * (∫ z in x..y, ‖f' z‖ ^ 2) ≤ θ / 2 * B :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h4 : (y - x) / (2 * θ) ≤ y / (2 * θ) := by gcongr; linarith [hx.1]
    linarith
  have hBη : 0 < B + η / y := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
  have h := hkey (Real.sqrt (y / (B + η / y))) (Real.sqrt_pos.2 (by positivity))
  set θ := Real.sqrt (y / (B + η / y))
  have hθ : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ2 : θ ^ 2 = y / (B + η / y) := Real.sq_sqrt (by positivity)
  have h' : ‖f y‖ ≤ θ * (B + η / y) := by
    refine h.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ η / y)) (by positivity)) le_rfl) ?_)
    have e : y / (2 * θ) = θ / 2 * (B + η / y) := by
      rw [eq_div_iff hBη.ne'] at hθ2
      field_simp at hθ2 ⊢
      linear_combination -hθ2
    rw [e]
    exact le_of_eq (by ring)
  calc ‖f y‖ ^ 2 ≤ (θ * (B + η / y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
    _ = y * B + η := by rw [mul_pow, hθ2]; field_simp

/-- The value on an interval by the square means of the function and of its derivative. -/
theorem sobolev_interval {f f' : ℝ → F} {p q : ℝ} (hpq : p < q)
    (hf : ∀ x ∈ Icc p q, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc p q)) {s : ℝ}
    (hs : s ∈ Icc p q) :
    ‖f s‖ ^ 2 ≤ 2 / (q - p) * (∫ x in p..q, ‖f x‖ ^ 2) +
      2 * (q - p) * ∫ x in p..q, ‖f' x‖ ^ 2 := by
  set L := q - p
  have hL : 0 < L := sub_pos.2 hpq
  set D := ∫ x in p..q, ‖f' x‖ ^ 2
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg hpq.le fun x _ => sq_nonneg _
  have hfc : ContinuousOn f (Icc p q) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume p q :=
    (hfc.norm.pow 2).intervalIntegrable_of_Icc hpq.le
  have step : ∀ x ∈ Icc p q, ‖f s‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * (L * D) := by
    intro x hx
    have hθ : ∀ θ > (0 : ℝ), ‖f s - f x‖ ≤ θ / 2 * D + L / (2 * θ) := by
      intro θ hθ
      rcases le_total x s with h | h
      · have hsub : Icc x s ⊆ Icc p q := Icc_subset_Icc hx.1 hs.2
        refine (norm_sub_le_of_integral_sq h (fun z hz => hf z (hsub hz)) (hc.mono hsub) hθ).trans
          (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by gcongr; linarith [hx.1, hs.2]))
        exact intervalIntegral.integral_mono_interval hx.1 h hs.2
          (ae_of_all _ fun z => sq_nonneg _) ((hc.norm.pow 2).intervalIntegrable_of_Icc hpq.le)
      · have hsub : Icc s x ⊆ Icc p q := Icc_subset_Icc hs.1 hx.2
        rw [norm_sub_rev]
        refine (norm_sub_le_of_integral_sq h (fun z hz => hf z (hsub hz)) (hc.mono hsub) hθ).trans
          (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by gcongr; linarith [hx.2, hs.1]))
        exact intervalIntegral.integral_mono_interval hs.1 h hx.2
          (ae_of_all _ fun z => sq_nonneg _) ((hc.norm.pow 2).intervalIntegrable_of_Icc hpq.le)
    have hsq : ‖f s - f x‖ ^ 2 ≤ L * D := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      set θ := Real.sqrt (L / (D + η / L))
      have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
      have hθ2 : θ ^ 2 = L / (D + η / L) := Real.sq_sqrt (by positivity)
      have h' : ‖f s - f x‖ ≤ θ * (D + η / L) := by
        refine (hθ θ hθ0).trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ η / L)) (by positivity)) le_rfl) ?_)
        have e : L / (2 * θ) = θ / 2 * (D + η / L) := by
          rw [eq_div_iff (by positivity : (D + η / L) ≠ 0)] at hθ2
          field_simp at hθ2 ⊢
          linear_combination -hθ2
        rw [e]
        exact le_of_eq (by ring)
      calc ‖f s - f x‖ ^ 2 ≤ (θ * (D + η / L)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
        _ = L * D + η := by rw [mul_pow, hθ2]; field_simp
    calc ‖f s‖ ^ 2 ≤ (‖f x‖ + ‖f s - f x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub' _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖f s - f x‖ ^ 2) := add_sq_le
      _ ≤ _ := by linarith
  have h := intervalIntegral.integral_mono_on hpq.le intervalIntegrable_const
    ((i1.const_mul 2).add intervalIntegrable_const)
    (g := fun x => 2 * ‖f x‖ ^ 2 + 2 * (L * D)) step
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (i1.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) hL
  rw [mul_add, ← mul_assoc L (2 / L), mul_div_cancel₀ _ hL.ne']
  ring

/-- The coordinates with the axis `a` first. -/
def axisPoint (a : Fin 3) : ℝ × ℝ × ℝ ≃ᵐ (Fin 3 → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo fun _ => ℝ).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) a).symm

/-- These coordinates keep the measure. -/
theorem measurePreserving_axisPoint (a : Fin 3) :
    MeasurePreserving (axisPoint a) (volume.prod (volume.prod volume)) volume :=
  ((MeasurePreserving.id volume).prod ((volume_preserving_piFinTwo fun _ => ℝ).symm _)).trans
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) a).symm _)

omit [CompleteSpace F] in
/-- The derivatives of a function along a segment in these coordinates. -/
theorem hasDerivAt_axisPoint {a : Fin 3} {v : (Fin 3 → ℝ) → F} {c s t : ℝ}
    (hv : DifferentiableAt ℝ v (axisPoint a (c, s, t))) :
    HasDerivAt (fun s' => v (axisPoint a (c, s', t)))
        (fderiv ℝ v (axisPoint a (c, s, t)) (Pi.single (a.succAbove 0) 1)) s ∧
      HasDerivAt (fun t' => v (axisPoint a (c, s, t')))
        (fderiv ℝ v (axisPoint a (c, s, t)) (Pi.single (a.succAbove 1) 1)) t := by
  have e : ∀ c s t, axisPoint a (c, s, t) = a.insertNth c ![s, t] := fun _ _ _ => rfl
  constructor
  · refine hv.hasFDerivAt.comp_hasDerivAt_of_eq s ?_ rfl
    refine hasDerivAt_pi.2 fun i => ?_
    simp only [e]
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · simpa [Fin.succAbove_ne] using hasDerivAt_const s c
    · fin_cases j <;> simp [hasDerivAt_id', hasDerivAt_const]
  · refine hv.hasFDerivAt.comp_hasDerivAt_of_eq t ?_ rfl
    refine hasDerivAt_pi.2 fun i => ?_
    simp only [e]
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · simpa [Fin.succAbove_ne] using hasDerivAt_const t c
    · fin_cases j <;> simp [hasDerivAt_id', hasDerivAt_const]

/-- The values of the point in these coordinates. -/
theorem axisPoint_apply (a : Fin 3) (c s t : ℝ) :
    axisPoint a (c, s, t) a = c ∧ axisPoint a (c, s, t) (a.succAbove 0) = s ∧
      axisPoint a (c, s, t) (a.succAbove 1) = t := by
  rw [show axisPoint a (c, s, t) = a.insertNth c ![s, t] from rfl]
  simp

/-- **Decay at a point of the edge.**  Let `u` be homogeneous on `y > 0` and near a point of the
edge off the origin let `v` of the same norm have, with its derivative along an axis of the edge,
`|·|² / y²` and `|∂_y ·|²` integrable.  Then `|u| ≤ C √y` near the point. -/
theorem exists_sqrt_bound {u v : (Fin 3 → ℝ) → F} {d : ℝ}
    (hhom : ∀ k : ℝ, 0 < k → ∀ x, 0 < x 2 → u (k • x) = k ^ d • u x) {O : Set (Fin 3 → ℝ)}
    (hO : IsOpen O) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ O) (h2 : x₀ 2 = 0) {a : Fin 3}
    (ha : a.succAbove 1 = 2) (hne : x₀ a ≠ 0)
    (hv : ContDiffOn ℝ ∞ v (O ∩ {x | 0 < x 2})) (hnorm : ∀ x ∈ O, ‖v x‖ = ‖u x‖)
    (i1 : IntegrableOn (fun x => (x 2 ^ 2)⁻¹ * ‖v x‖ ^ 2) (O ∩ {x | 0 < x 2}))
    (i2 : IntegrableOn (fun x => ‖fderiv ℝ v x (Pi.single 2 1)‖ ^ 2) (O ∩ {x | 0 < x 2}))
    (i3 : IntegrableOn (fun x => (x 2 ^ 2)⁻¹ * ‖fderiv ℝ v x (Pi.single (a.succAbove 0) 1)‖ ^ 2)
      (O ∩ {x | 0 < x 2}))
    (i4 : IntegrableOn (fun x => ‖fderiv ℝ (fun y => fderiv ℝ v y (Pi.single (a.succAbove 0) 1)) x
      (Pi.single 2 1)‖ ^ 2) (O ∩ {x | 0 < x 2})) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ ∃ C, ∀ x ∈ V, 0 < x 2 → ‖u x‖ ≤ C * Real.sqrt (x 2) := by
  classical
  set b := a.succAbove 0
  set S : Set (Fin 3 → ℝ) := {x | 0 < x 2}
  have hSo : IsOpen S := isOpen_lt continuous_const (continuous_apply 2)
  set c₀ := x₀ a
  set s₀ := x₀ b
  set P : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun c s t => axisPoint a (c, s, t)
  have hPe : ∀ c s t, P c s t = a.insertNth c ![s, t] := fun _ _ _ => rfl
  have hP2 : ∀ c s t, P c s t 2 = t := fun c s t => by
    conv_lhs => rw [← ha]
    exact (axisPoint_apply a c s t).2.2
  have hPc : Continuous fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2 := by
    refine continuous_pi fun i => ?_
    simp only [hPe]
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · simpa using continuous_fst
    · fin_cases j <;> simp <;> fun_prop
  have hPx : ∀ x : Fin 3 → ℝ, P (x a) (x b) (x 2) = x := fun x => by
    rw [hPe]
    funext i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · simp
    · fin_cases j <;> simp [b]
      rw [ha]
  obtain ⟨ε, hε, hbox⟩ : ∃ ε > (0 : ℝ), ∀ c s t, |c - c₀| < 2 * ε → |s - s₀| ≤ 2 * ε → |t| < 2 * ε →
      P c s t ∈ O := by
    have h0 : P c₀ s₀ 0 = x₀ := by
      rw [← h2]; exact hPx x₀
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((hPc.continuousAt (x := (c₀, s₀, 0))).preimage_mem_nhds (t := O)
        (show O ∈ 𝓝 (P c₀ s₀ 0) by rw [h0]; exact hO.mem_nhds hx₀))
    refine ⟨r / 4, by positivity, fun c s t hc hs ht =>
      show (c, s, t) ∈ (fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2) ⁻¹' O from hball ?_⟩
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  -- scaling keeps a small box in the larger one
  obtain ⟨δ, hδ, hscale⟩ : ∃ δ > (0 : ℝ), ∀ c c' s t, |c - c₀| < δ → |c' - c₀| < δ → |s - s₀| < δ →
      |t| < δ → 1 / 2 < c' / c ∧ c' / c < 2 ∧ |c' / c * s - s₀| < 2 * ε ∧
        |c' / c * t| < 2 * ε ∧ c ≠ 0 ∧ |c' - c₀| < 2 * ε := by
    have hev : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ in 𝓝 (c₀, c₀, s₀, 0),
        1 / 2 < q.2.1 / q.1 ∧ q.2.1 / q.1 < 2 ∧ |q.2.1 / q.1 * q.2.2.1 - s₀| < 2 * ε ∧
          |q.2.1 / q.1 * q.2.2.2| < 2 * ε ∧ q.1 ≠ 0 ∧ |q.2.1 - c₀| < 2 * ε := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 / q.1) (c₀, c₀, s₀, 0) :=
        (continuous_fst.comp continuous_snd).continuousAt.div continuous_fst.continuousAt hne
      have hv : c₀ / c₀ = 1 := div_self hne
      refine (h1.eventually_const_lt (by norm_num [hv])).and ((h1.eventually_lt_const
        (by norm_num [hv])).and ((((h1.mul (by fun_prop)).sub
          continuousAt_const).abs.eventually_lt_const ?_).and
          (((h1.mul (by fun_prop)).abs.eventually_lt_const
          ?_).and
        ((continuous_fst.continuousAt.eventually_ne hne).and
          ((((continuous_fst.comp continuous_snd).sub continuous_const).abs
            ).continuousAt.eventually_lt_const ?_)))))
      all_goals simp [hv, hε, c₀, s₀]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun c c' s t hc hc' hs ht => hball (y := (c, c', s, t)) ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero]
    exact ⟨hc, hc', hs, ht⟩
  set w : (Fin 3 → ℝ) → F := fun y => fderiv ℝ v y (Pi.single b 1)
  set n₁ : (Fin 3 → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal ((x 2 ^ 2)⁻¹ * ‖v x‖ ^ 2)
  set n₂ : (Fin 3 → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal ((x 2 ^ 2)⁻¹ * ‖w x‖ ^ 2)
  set I := Ioo (c₀ - δ) (c₀ + δ)
  set J := Icc (s₀ - 2 * ε) (s₀ + 2 * ε)
  set T := Ioo (0 : ℝ) (2 * ε)
  have hI : ∀ c ∈ I, |c - c₀| < 2 * ε := fun c hc => by
    have hc' : |c - c₀| < δ := abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact (hscale c₀ c s₀ 0 (by simpa using hδ) hc' (by simpa using hδ)
      (by simpa using hδ)).2.2.2.2.2
  have hin : ∀ c ∈ I, ∀ s ∈ J, ∀ t ∈ T, P c s t ∈ O ∩ S := fun c hc s hs t ht =>
    ⟨hbox c s t (hI c hc) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by rw [abs_of_pos ht.1]; exact ht.2), show 0 < P c s t 2 by rw [hP2]; exact ht.1⟩
  have hwd : ContDiffOn ℝ ∞ w (O ∩ S) :=
    (hv.fderiv_of_isOpen (hO.inter hSo) le_rfl).clm_apply contDiffOn_const
  have hm : ∀ g : (Fin 3 → ℝ) → ℝ, ContinuousOn g (O ∩ S) →
      Measurable ((O ∩ S).indicator fun x => ENNReal.ofReal (g x)) := fun g hg => by
    have := (hg.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
      (hO.inter hSo).measurableSet).ennreal_ofReal
    refine (congrArg Measurable (funext fun x => ?_)).mp this
    by_cases hx : x ∈ O ∩ S <;> simp [hx]
  -- iterated integrals over the box
  have hiter : ∀ g : (Fin 3 → ℝ) → ℝ, ContinuousOn g (O ∩ S) → IntegrableOn g (O ∩ S) →
      Measurable (fun q : ℝ × ℝ =>
        ∫⁻ t in T, (O ∩ S).indicator (fun x => ENNReal.ofReal (g x)) (P q.1 q.2 t)) ∧
      ∫⁻ c in I, ∫⁻ s in J, ∫⁻ t in T,
        (O ∩ S).indicator (fun x => ENNReal.ofReal (g x)) (P c s t) < ⊤ := by
    intro g hg hgi
    set h := (O ∩ S).indicator fun x => ENNReal.ofReal (g x)
    have hmP : Measurable fun q : ℝ × ℝ × ℝ => h (P q.1 q.2.1 q.2.2) :=
      (hm g hg).comp (axisPoint a).measurable
    have hm2 : Measurable fun q : ℝ × ℝ => ∫⁻ t in T, h (P q.1 q.2 t) :=
      Measurable.lintegral_prod_right'
        (f := fun q : (ℝ × ℝ) × ℝ => h (P q.1.1 q.1.2 q.2))
        (hmP.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    refine ⟨hm2, lt_of_le_of_lt ?_ (lt_of_le_of_ne le_top
      (show ∫⁻ x, h x ≠ ⊤ from ?_))⟩
    · calc ∫⁻ c in I, ∫⁻ s in J, ∫⁻ t in T, h (P c s t)
          ≤ ∫⁻ c, ∫⁻ s, ∫⁻ t, h (P c s t) :=
            (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun c =>
              (setLIntegral_le_lintegral _ _).trans
                (lintegral_mono fun s => setLIntegral_le_lintegral _ _))
        _ = ∫⁻ c, ∫⁻ q : ℝ × ℝ, h (P c q.1 q.2) := by
            refine lintegral_congr fun c => ?_
            exact (lintegral_prod (fun q : ℝ × ℝ => h (P c q.1 q.2))
              (hmP.comp measurable_prodMk_left).aemeasurable).symm
        _ = ∫⁻ q, h (axisPoint a q) ∂(volume.prod (volume.prod volume)) :=
            (lintegral_prod (fun q : ℝ × ℝ × ℝ => h (axisPoint a q)) hmP.aemeasurable).symm
        _ = ∫⁻ x, h x := (measurePreserving_axisPoint a).lintegral_comp (hm g hg)
    · rw [lintegral_indicator (hO.inter hSo).measurableSet]
      exact (lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm (g x))
        hgi.2).ne
  have c2 : ContinuousOn (fun x : Fin 3 → ℝ => (x 2 ^ 2)⁻¹) (O ∩ S) :=
    ((continuous_apply 2).pow 2).continuousOn.inv₀ fun x hx => (pow_pos hx.2 2).ne'
  have cd : ∀ {g : (Fin 3 → ℝ) → F}, ContDiffOn ℝ ∞ g (O ∩ S) → ∀ z,
      ContinuousOn (fun x => fderiv ℝ g x z) (O ∩ S) := fun hg z =>
    (hg.continuousOn_fderiv_of_isOpen (hO.inter hSo) (by simp)).clm_apply continuousOn_const
  obtain ⟨m1, f1⟩ := hiter (fun x => (x 2 ^ 2)⁻¹ * ‖v x‖ ^ 2)
    (c2.mul (hv.continuousOn.norm.pow 2)) i1
  obtain ⟨m2, f2⟩ := hiter (fun x => (x 2 ^ 2)⁻¹ * ‖w x‖ ^ 2)
    (c2.mul (hwd.continuousOn.norm.pow 2)) i3
  obtain ⟨m3, f3⟩ := hiter (fun x => ‖fderiv ℝ v x (Pi.single 2 1)‖ ^ 2 +
    ‖fderiv ℝ w x (Pi.single 2 1)‖ ^ 2)
    (((cd hv _).norm.pow 2).add ((cd hwd _).norm.pow 2)) (i2.add i4)
  set N₁ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ t in T, (O ∩ S).indicator n₁ (P q.1 q.2 t)
  set N₂ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ t in T, (O ∩ S).indicator n₂ (P q.1 q.2 t)
  set H : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ t in T, (O ∩ S).indicator
    (fun x => ENNReal.ofReal (‖fderiv ℝ v x (Pi.single 2 1)‖ ^ 2 +
      ‖fderiv ℝ w x (Pi.single 2 1)‖ ^ 2)) (P q.1 q.2 t)
  set K : ℝ := (2 : ℝ) ^ (2 * |d|) * (2 / (4 * ε) + 2 * (4 * ε)) * 4
  have hK : 0 ≤ K := by positivity
  set Hc : ℝ → ℝ≥0∞ := fun c => ∫⁻ s in J, H (c, s)
  have hfinH : ∫⁻ c in I, Hc c < ⊤ := f3
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∫⁻ c in I, Hc c = ENNReal.ofReal R ∧ 0 ≤ R :=
    ⟨_, (ENNReal.ofReal_toReal hfinH.ne).symm, ENNReal.toReal_nonneg⟩
  have hgood : ∀ᵐ c ∂volume.restrict I, ∀ᵐ s ∂volume.restrict J, N₁ (c, s) ≠ ⊤ ∧ N₂ (c, s) ≠ ⊤ := by
    filter_upwards [ae_lt_top (Measurable.lintegral_prod_right' (f := N₁) m1) f1.ne,
      ae_lt_top (Measurable.lintegral_prod_right' (f := N₂) m2) f2.ne] with c h1 h2
    filter_upwards [ae_lt_top (m1.comp measurable_prodMk_left) h1.ne,
      ae_lt_top (m2.comp measurable_prodMk_left) h2.ne] with s g1 g2
    exact ⟨g1.ne, g2.ne⟩
  refine ⟨{x | |x a - c₀| < δ ∧ |x b - s₀| < δ ∧ |x 2| < δ},
    (isOpen_lt ((continuous_apply a).sub continuous_const).abs continuous_const).inter
      ((isOpen_lt ((continuous_apply b).sub continuous_const).abs continuous_const).inter
        (isOpen_lt (continuous_apply 2).abs continuous_const)),
    ⟨by simpa [c₀] using hδ, by simpa [s₀] using hδ, by simpa [h2] using hδ⟩,
    Real.sqrt (K * R / (2 * δ)), fun x ⟨hxa, hxb, hxy⟩ hx2 => ?_⟩
  have key : ∀ᵐ c ∂volume.restrict I,
      ENNReal.ofReal (‖u x‖ ^ 2) ≤ ENNReal.ofReal (K * x 2) * Hc c := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Ioo] with c hc hcI
    set k := c / x a
    obtain ⟨hk1, hk2, hks, hkt, hxa0, -⟩ :=
      hscale (x a) c (x b) (x 2) hxa (abs_lt.2 ⟨by linarith [hcI.1], by linarith [hcI.2]⟩) hxb hxy
    have hk : 0 < k := lt_trans (by norm_num) hk1
    set t := k * x 2
    have ht : t ∈ T := ⟨mul_pos hk hx2, (le_abs_self _).trans_lt hkt⟩
    have hks' : k * x b ∈ J := ⟨by linarith [(abs_lt.1 hks).1], by linarith [(abs_lt.1 hks).2]⟩
    have hkx : k • x = P c (k * x b) t := by
      rw [← hPx (k • x)]
      simp [t, k, div_mul_cancel₀ _ hxa0]
    have hu : ‖u x‖ ≤ (2 : ℝ) ^ |d| * ‖v (P c (k * x b) t)‖ := by
      rw [hnorm _ (hin c hcI _ hks' t ht).1, ← hkx, hhom k hk x hx2, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hk.le _), ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rcases le_total 0 d with hd | hd
      · rw [abs_of_nonneg hd, ← Real.mul_rpow two_pos.le hk.le]
        exact Real.one_le_rpow (by linarith) hd
      · rw [abs_of_nonpos hd, Real.rpow_neg two_pos.le, inv_mul_eq_div,
          one_le_div (Real.rpow_pos_of_pos two_pos _)]
        exact Real.rpow_le_rpow_of_nonpos hk hk2.le hd
    have hline : ∀ s ∈ J, DifferentiableAt ℝ v (P c s t) ∧ DifferentiableAt ℝ w (P c s t) :=
      fun s hs => ⟨(hv.contDiffAt ((hO.inter hSo).mem_nhds (hin c hcI s hs t ht))).differentiableAt
        (by simp), (hwd.contDiffAt ((hO.inter hSo).mem_nhds (hin c hcI s hs t ht))).differentiableAt
        (by simp)⟩
    have cs : ∀ {g : (Fin 3 → ℝ) → F}, ContinuousOn g (O ∩ S) →
        ContinuousOn (fun s => g (P c s t)) J := fun hg =>
      hg.comp (hPc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        ).continuousOn fun s hs => hin c hcI s hs t ht
    have hsob := sobolev_interval (f := fun s => v (P c s t)) (f' := fun s => w (P c s t))
      (show s₀ - 2 * ε < s₀ + 2 * ε by linarith)
      (fun s hs => (hasDerivAt_axisPoint (hline s hs).1).1) (cs hwd.continuousOn) hks'
    set A := ∫ s in (s₀ - 2 * ε)..(s₀ + 2 * ε), ‖v (P c s t)‖ ^ 2
    set B := ∫ s in (s₀ - 2 * ε)..(s₀ + 2 * ε), ‖w (P c s t)‖ ^ 2
    have hJle : s₀ - 2 * ε ≤ s₀ + 2 * ε := by linarith
    -- each square mean along the line grows linearly from the edge
    have hcol : ∀ {g : (Fin 3 → ℝ) → F}, ContDiffOn ℝ ∞ g (O ∩ S) →
        (∀ x, ‖fderiv ℝ g x (Pi.single 2 1)‖ ^ 2 ≤ ‖fderiv ℝ v x (Pi.single 2 1)‖ ^ 2 +
          ‖fderiv ℝ w x (Pi.single 2 1)‖ ^ 2) →
        (∀ᵐ s ∂volume.restrict J, ∫⁻ τ in T, (O ∩ S).indicator
          (fun x => ENNReal.ofReal ((x 2 ^ 2)⁻¹ * ‖g x‖ ^ 2)) (P c s τ) ≠ ⊤) →
        ENNReal.ofReal (∫ s in (s₀ - 2 * ε)..(s₀ + 2 * ε), ‖g (P c s t)‖ ^ 2) ≤
          ENNReal.ofReal t * Hc c := by
      intro g hg hle hfin
      rw [intervalIntegral.integral_of_le hJle, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal
          (show Integrable (fun s => ‖g (P c s t)‖ ^ 2)
              (volume.restrict (Icc (s₀ - 2 * ε) (s₀ + 2 * ε))) from
            ((cs hg.continuousOn).norm.pow 2).integrableOn_Icc (μ := volume))
          (ae_of_all _ fun s => sq_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hfin, ae_restrict_mem measurableSet_Icc] with s hs hsJ
      have hsub : Ioo 0 t ⊆ T := fun τ hτ => ⟨hτ.1, hτ.2.trans ht.2⟩
      have hcol' : ∀ τ ∈ Ioc 0 t, P c s τ ∈ O ∩ S := fun τ hτ =>
        hin c hcI s hsJ τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
      refine (ofReal_sq_le_mul_lintegral (f := fun τ => g (P c s τ))
        (f' := fun τ => fderiv ℝ g (P c s τ) (Pi.single 2 1)) ht.1
        (fun τ hτ => by
          have := (hasDerivAt_axisPoint ((hg.contDiffAt ((hO.inter hSo).mem_nhds
            (hcol' τ hτ))).differentiableAt (by simp))).2
          rwa [ha] at this)
        ((cd hg _).comp (hPc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          ).continuousOn hcol') ?_).trans (mul_le_mul_right ?_ _)
      · refine ne_top_of_le_ne_top hs ((setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_).trans
          (lintegral_mono_set hsub))
        rw [indicator_of_mem (hcol' τ (Ioo_subset_Ioc_self hτ)), hP2]
      · refine (setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_).trans (lintegral_mono_set hsub)
        rw [indicator_of_mem (hcol' τ (Ioo_subset_Ioc_self hτ))]
        exact ENNReal.ofReal_le_ofReal (hle _)
    have hA := hcol hv (fun x => le_add_of_nonneg_right (sq_nonneg _)) (hc.mono fun s hs => hs.1)
    have hB := hcol hwd (fun x => le_add_of_nonneg_left (sq_nonneg _)) (hc.mono fun s hs => hs.2)
    have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hJle fun x _ => sq_nonneg _
    have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hJle fun x _ => sq_nonneg _
    set M : ℝ := (2 : ℝ) ^ (2 * |d|) * (2 / (4 * ε) + 2 * (4 * ε))
    have hM : 0 ≤ M := by positivity
    have h1 : ‖u x‖ ^ 2 ≤ M * (A + B) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
      rw [mul_pow, mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ |d|), ← Real.rpow_mul two_pos.le,
        show |d| * ((2 : ℕ) : ℝ) = 2 * |d| by push_cast; ring]
      refine mul_le_mul_of_nonneg_left (hsob.trans ?_) (by positivity)
      rw [show s₀ + 2 * ε - (s₀ - 2 * ε) = 4 * ε by ring, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB0) (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA0) (by positivity))
    calc ENNReal.ofReal (‖u x‖ ^ 2) ≤ ENNReal.ofReal (M * (A + B)) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal M * (ENNReal.ofReal A + ENNReal.ofReal B) := by
          rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_add hA0 hB0]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal t * Hc c + ENNReal.ofReal t * Hc c) :=
          mul_le_mul_right (add_le_add hA hB) _
      _ = ENNReal.ofReal (M * (t + t)) * Hc c := by
          rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_add ht.1.le ht.1.le]
          ring
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          show M * (k * x 2 + k * x 2) ≤ M * 4 * x 2
          nlinarith [mul_nonneg hM (mul_nonneg hx2.le (sub_nonneg.2 hk2.le))]
  have h := lintegral_mono_ae key
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hR.1, ← ENNReal.ofReal_mul (by positivity),
    setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hK hx2.le) hR.2)] at h
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hK hR.2) (by positivity)), div_mul_eq_mul_div]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

end KapustinWitten.KnotEstimate

end
