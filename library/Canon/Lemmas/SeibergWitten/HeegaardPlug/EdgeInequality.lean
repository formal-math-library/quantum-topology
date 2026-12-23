/-
A current near the edges of the pages is near the surface of the disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageCurrent
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentStokes
import Canon.Lemmas.SeibergWitten.MovingPath.PositiveForm

/-!
# The edge inequality

A moving field follows a holomorphic disc. Near the edges of the pages a positive current consists
of surfaces. At some time shortly before the edges their distance from the surface of the disc is
small, compared with the distance in the pages. We apply Stokes' theorem to a one-form that vanishes
on the surface of the disc.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_sum_integral_le`: the edge inequality.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A time at which the integrals are at most the mean. -/
private theorem exists_sum_integral_le_div {ι : Type*} [Fintype ι] {f h : ι → ℝ × ℝ → ℝ}
    {a b E : ℝ} (hab : a < b) (hf : ∀ i, IntegrableOn (f i) (univ ×ˢ Icc a b))
    (hE : ∑ i, ∫ x in univ ×ˢ Icc a b, f i x ≤ E)
    (hh : ∀ i s, ∀ t ∈ Icc a b, 0 ≤ h i (s, t) ∧ h i (s, t) ≤ f i (s, t)) :
    ∃ t ∈ Icc a b, ∑ i, ∫ s, h i (s, t) ≤ E / (b - a) := by
  set ν : Measure ℝ := volume.restrict (Icc a b)
  have h0 : volume.restrict ((univ : Set ℝ) ×ˢ Icc a b) = volume.prod ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  simp only [IntegrableOn, h0] at hf hE
  have h1 : ∀ᵐ t ∂ν, t ∈ Icc a b ∧ ∀ i, Integrable fun s => f i (s, t) :=
    (ae_restrict_mem measurableSet_Icc).and (ae_all_iff.2 fun i => (hf i).prod_left_ae)
  have hν : ν.real univ = b - a := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab.le]
  have hν0 : ν ≠ 0 := fun h => by simp [h] at hν; linarith
  obtain ⟨t, ht, h2⟩ := exists_notMem_null_le_average hν0
    (integrable_finsetSum Finset.univ fun i _ => (hf i).integral_prod_right) h1
  obtain ⟨ht, h3⟩ := of_not_not ht
  refine ⟨t, ht, (Finset.sum_le_sum fun i _ => integral_mono_of_nonneg
    (.of_forall fun s => (hh i s t ht).1) (h3 i) (.of_forall fun s => (hh i s t ht).2)).trans
      (h2.trans ?_)⟩
  rw [average_eq, hν, smul_eq_mul, inv_mul_eq_div,
    integral_finsetSum _ fun i _ => (hf i).integral_prod_right]
  refine div_le_div_of_nonneg_right (le_trans (Finset.sum_le_sum fun i _ => ?_) hE) (by linarith)
  exact (integral_prod_symm _ (hf i)).ge

/-- Functions with bounded integrals over large intervals are integrable. -/
private theorem integrableOn_univ_prod {ι : Type*} [Fintype ι] {f : ι → ℝ × ℝ → ℝ} {J : Set ℝ}
    {E : ℝ} (hJ : MeasurableSet J) (h0 : ∀ i s, ∀ t ∈ J, 0 ≤ f i (s, t))
    (hf : ∀ i (R : ℝ), IntegrableOn (f i) (Icc (-R) R ×ˢ J))
    (hE : ∀ R : ℝ, ∑ i, ∫ x in Icc (-R) R ×ˢ J, f i x ≤ E) :
    (∀ i, IntegrableOn (f i) (univ ×ˢ J)) ∧ ∑ i, ∫ x in univ ×ˢ J, f i x ≤ E := by
  have hm (R : ℝ) : MeasurableSet (Icc (-R) R ×ˢ (univ : Set ℝ)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have h1 : AECover (volume.restrict ((univ : Set ℝ) ×ˢ J)) atTop
      fun R : ℝ => Icc (-R) R ×ˢ (univ : Set ℝ) := by
    refine ⟨.of_forall fun x => ?_, hm⟩
    filter_upwards [eventually_ge_atTop |x.1|] with R hR using ⟨abs_le.1 hR, trivial⟩
  have h2 (R : ℝ) : (volume.restrict ((univ : Set ℝ) ×ˢ J)).restrict (Icc (-R) R ×ˢ univ) =
      volume.restrict (Icc (-R) R ×ˢ J) := by
    rw [Measure.restrict_restrict (hm R), prod_inter_prod, inter_univ, univ_inter]
  have h3 (i : ι) : ∀ᵐ x ∂volume.restrict ((univ : Set ℝ) ×ˢ J), 0 ≤ f i x :=
    (ae_restrict_mem (MeasurableSet.univ.prod hJ)).mono fun x hx => h0 i x.1 x.2 hx.2
  have h4 (i : ι) (R : ℝ) : 0 ≤ ∫ x in Icc (-R) R ×ˢ J, f i x :=
    setIntegral_nonneg (measurableSet_Icc.prod hJ) fun x hx => h0 i x.1 x.2 hx.2
  have h5 (i : ι) : IntegrableOn (f i) (univ ×ˢ J) :=
    h1.integrable_of_integral_bounded_of_nonneg_ae E
      (fun R => by rw [IntegrableOn, h2]; exact hf i R) (h3 i) (.of_forall fun R => by
        rw [h2]
        exact (Finset.single_le_sum (fun i _ => h4 i R) (Finset.mem_univ i)).trans (hE R))
  refine ⟨h5, le_of_tendsto' (tendsto_finsetSum _ fun i _ =>
    h1.integral_tendsto_of_countably_generated (h5 i)) fun R => ?_⟩
  simp only [h2]
  exact hE R

/-- The sum of two positive two-forms is positive. -/
private theorem isPositiveAt_add {w η ζ η' ζ' : Fin 3 → ℝ} (h : IsPositiveAt w η ζ)
    (h' : IsPositiveAt w η' ζ') : IsPositiveAt w (η + η') (ζ + ζ') :=
  isPositiveAt_iff.2 fun a => by
    have h1 := isPositiveAt_iff.1 h a
    have h2 := isPositiveAt_iff.1 h' a
    simp only [add_sub_add_comm, add_dotProduct]
    linarith

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {G : ℝ → ExactField o} {Λ : PathForm M →ₗ[ℝ] ℝ}
  (hΛ : IsPositiveCurrent N.frame (fun s => (G s).field) Λ) {V O : Set M} {X : Set (ℝ × M)}
  {δ₀ ℓ C γ : ℝ} {ξ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {φ : ℝ → M → ℝ}
  {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  (h : N.IsSurfaceForm G V X δ₀ ℓ C γ ξ φ α) (hG : ∃ D, ∀ s x, (G s).field x ⬝ᵥ (G s).field x ≤ D)
  (hY : N.IsPageCurrent δ₀ ℓ O Y Λ) {ψ : ℝ → ℝ} {k : M → ℝ} (hk : N.IsPageCutoff V O δ₀ ℓ ψ k)

include h hY hk in
/-- In the pages the one-form is small near the surface of the disc. -/
private theorem neg_le_apply_gradientWedge (hℓ0 : 0 < ℓ) {K r : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψK : ∀ t, |deriv ψ t| ≤ K) (hψ0 : ∀ t ∉ Icc (-ℓ / 2) (-ℓ / 3), deriv ψ t = 0)
    (hi : ∀ j, IntegrableOn (fun x : ℝ × ℝ => (‖Y j x - ξ j x‖ ^ 2 +
      ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2)
        (univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : HasCompactSupport χ) (hχ1 : ∀ t, χ t ∈ Icc 0 1) :
    -(C * K * ∑ j, ∫ x in univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3), (‖Y j x - ξ j x‖ ^ 2 +
        ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2) ≤
      Λ ((fun (t : ℝ) (_ : M) => χ t / Real.cosh (r * t) ^ 2) •
        PathForm.gradientWedge N.frame k φ α) := by
  have hb (t : ℝ) : Real.cosh (r * t) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
  have h0 : ContDiff ℝ ∞ fun t => χ t / Real.cosh (r * t) ^ 2 :=
    hχ.div ((Real.contDiff_cosh.comp (by fun_prop)).pow 2) hb
  have h1 : HasCompactSupport fun t => χ t / Real.cosh (r * t) ^ 2 := by
    simp only [div_eq_mul_inv]
    exact hχ0.mul_right
  rw [hY.apply_gradientWedge hk (hψ.differentiable (by simp)) h.smooth_function
    h.smooth_form h0 h1, Finset.mul_sum]
  refine neg_le_of_abs_le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  have h2 : univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3) ⊆ (univ : Set ℝ) ×ˢ Ioo (-ℓ) 0 :=
    prod_mono_right fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (MeasurableSet.univ.prod measurableSet_Ioo) h2 fun x hx => ?_, ← integral_const_mul,
    ← Real.norm_eq_abs]
  · refine norm_integral_le_of_norm_le ((hi j).const_mul (C * K)) ((ae_restrict_mem
      (MeasurableSet.univ.prod measurableSet_Icc)).mono fun x hx => ?_)
    have h3 := h.abs_le j x.1 x.2 ⟨hx.2.1, by linarith [hx.2.2]⟩ (Y j x)
      (fderiv ℝ (Y j) x (1, 0)) (hY.abs_im_lt j x.1 x.2 (h2 hx).2)
    have h4 : |zeroSign j| = 1 := by cases j <;> simp [zeroSign]
    have h5 : |χ x.1| ≤ 1 := (abs_of_nonneg (hχ1 x.1).1).trans_le (hχ1 x.1).2
    rw [Real.norm_eq_abs, abs_mul, h4, one_mul, abs_mul, abs_mul, abs_div,
      abs_of_nonneg (sq_nonneg (Real.cosh (r * x.1))), div_mul_eq_mul_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    refine (mul_le_of_le_one_left (by positivity) h5).trans ((mul_le_mul (hψK x.2) h3
      (abs_nonneg _) ((abs_nonneg _).trans (hψK 0))).trans_eq ?_)
    ring
  · rw [hψ0 x.2 fun h3 => hx.2 ⟨trivial, h3⟩, zero_mul, mul_zero, mul_zero]

include h hk in
/-- The one-form with weights stays positive if we take away a part of its derivative. -/
private theorem isPositiveAt_sub {k₁ : M → ℝ} (hk0 : ∀ x, 0 ≤ k₁ x) (hk1 : ∀ x, k₁ x ≤ k x) {r : ℝ}
    (hr : 0 < r) (hrγ : 4 * r ≤ γ) {χ : ℝ → ℝ} (hχ1 : ∀ t, χ t ∈ Icc 0 1) (t : ℝ) (y : M) :
    let η := (fun (t : ℝ) (y : M) => k y / Real.cosh (r * t) ^ 2) •
      PathForm.ofSlowForm N.frame (fun t => -2 * r * Real.tanh (r * t)) φ α -
        (fun (t : ℝ) (y : M) => χ t * k₁ y / (2 * Real.cosh (r * t) ^ 2)) •
          PathForm.ofOneForm N.frame φ α
    IsPositiveAt ((G t).field y) (η.1 t y) (η.2 t y) := by
  set c := -2 * r * Real.tanh (r * t) with hc
  have hc1 : |c| ≤ 2 * r := by
    simp only [hc, abs_mul, abs_neg, abs_two, abs_of_pos hr]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one _).le
  have h0 : 0 ≤ χ t * k₁ y := mul_nonneg (hχ1 t).1 (hk0 y)
  have h1 : χ t * k₁ y ≤ k y := (mul_le_of_le_one_left (hk0 y) (hχ1 t).2).trans (hk1 y)
  change IsPositiveAt _ ((k y / Real.cosh (r * t) ^ 2) • ((PathForm.ofOneForm N.frame φ α).1 t y +
      c • formField N.frame (α t) y) - (χ t * k₁ y / (2 * Real.cosh (r * t) ^ 2)) •
        (PathForm.ofOneForm N.frame φ α).1 t y)
    ((k y / Real.cosh (r * t) ^ 2) • ((PathForm.ofOneForm N.frame φ α).2 t y + 0) -
      (χ t * k₁ y / (2 * Real.cosh (r * t) ^ 2)) • (PathForm.ofOneForm N.frame φ α).2 t y)
  by_cases hy : k y = 0
  · have h2 : χ t * k₁ y = 0 := le_antisymm (h1.trans_eq hy) h0
    simp [IsPositiveAt, hy, h2]
  · have hyV : y ∈ V := by_contra fun h2 => hy (hk.eq_zero y h2)
    have h2 := (h.isPositiveAt c (hc1.trans (by linarith)) t y hyV).1
    have h3 := (h.isPositiveAt (2 * c) (by rw [abs_mul, abs_two]; linarith) t y hyV).1
    have h4 := isPositiveAt_add
      (h2.smul (c := (k y - χ t * k₁ y) / Real.cosh (r * t) ^ 2)
        (div_nonneg (by linarith) (sq_nonneg _)))
      (h3.smul (c := χ t * k₁ y / (2 * Real.cosh (r * t) ^ 2)) (div_nonneg h0 (by positivity)))
    have h5 (u v : Fin 3 → ℝ) : (k y / Real.cosh (r * t) ^ 2) • (u + c • v) -
        (χ t * k₁ y / (2 * Real.cosh (r * t) ^ 2)) • u =
          ((k y - χ t * k₁ y) / Real.cosh (r * t) ^ 2) • (u + c • v) +
            (χ t * k₁ y / (2 * Real.cosh (r * t) ^ 2)) • (u + (2 * c) • v) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h6 := h5 ((PathForm.ofOneForm N.frame φ α).2 t y) 0
    rw [smul_zero, smul_zero] at h6
    rw [h5, h6]
    exact h4

include h hY in
/-- Near the edges of the pages the derivative of the one-form is large on the surfaces. -/
private theorem sq_im_le (hμℓ : μ ≤ ℓ) (j : Fin g ⊕ Fin g) {x : ℝ × ℝ} (hx : x.2 ∈ Ioo (-μ) 0) :
    (Y j x - ξ j x).im ^ 2 ≤ C * μ ^ 2 * (zeroSign j *
      (PathForm.ofOneForm N.frame φ α).apply N.isFrame (x.1, N.pageLine j (Y j x, x.2))
        (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
          (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0))) := by
  have hx' : x.2 ∈ Ioo (-ℓ) 0 := ⟨by linarith [hx.1], hx.2⟩
  refine (h.sq_le_apply j x.1 x.2 hx (Y j x) (fderiv ℝ (Y j) x (0, 1))
    (hY.abs_im_lt j x.1 x.2 hx')).trans_eq (congrArg (C * μ ^ 2 * ·) ?_)
  have h1 : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  let L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (Y j x, x.2)
  set J := quarterTurn (ν j (Y j x, 0)) (fderiv ℝ (Y j) x (0, 1)) with hJ
  have h2 : N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0) = zeroSign j • L (J, 0) := by
    rw [← map_smul]
    refine congrArg L (Prod.ext ((hY.fderiv_apply j x.1 x.2 hx').trans ?_) (by simp))
    simp [hJ]
  have h3 (θ : PathForm M) (p : ℝ × M) (u v : ℝ × EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
      θ.apply N.isFrame p u (c • v) = c * θ.apply N.isFrame p u v := by
    have h4 : N.coord p.2 (c • v).2 = c • N.coord p.2 v.2 := map_smul (N.coord p.2) c v.2
    change u.1 * (θ.1 p.1 p.2 ⬝ᵥ N.coord p.2 (c • v).2) -
      c * v.1 * (θ.1 p.1 p.2 ⬝ᵥ N.coord p.2 u.2) +
        θ.2 p.1 p.2 ⬝ᵥ (N.coord p.2 u.2 ⨯₃ N.coord p.2 (c • v).2) = c * (u.1 * (θ.1 p.1 p.2 ⬝ᵥ
          N.coord p.2 v.2) - v.1 * (θ.1 p.1 p.2 ⬝ᵥ N.coord p.2 u.2) +
            θ.2 p.1 p.2 ⬝ᵥ (N.coord p.2 u.2 ⨯₃ N.coord p.2 v.2))
    rw [h4, map_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h4 : ((1 : ℝ), zeroSign j • L (J, 0)) = zeroSign j • (zeroSign j, L (J, 0)) :=
    Prod.ext h1.symm rfl
  rw [h2, h4, h3, ← mul_assoc, h1, one_mul]
  rfl

include hΛ h hG hY hk in
/-- **The edge inequality**: at some time near the edges of the pages the distance of the current
from the surface is small compared with that in the pages. -/
theorem exists_sum_integral_le [CompactSpace M] (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (hC : 0 ≤ C) {K : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψK : ∀ t, |deriv ψ t| ≤ K)
    (hψ0 : ∀ t ∉ Icc (-ℓ / 2) (-ℓ / 3), deriv ψ t = 0) {ρ : ℝ → ℝ} {k₁ : M → ℝ}
    (hk₁ : N.IsPageCutoff V O δ₀ ℓ ρ k₁) (hk1 : ∀ x, k₁ x ≤ k x) (hkO : ∀ x ∉ O, k₁ x = 0)
    (hρ0 : tsupport ρ ⊆ Ioo (-μ) 0) (hρ1 : ∀ t ∈ Icc (-3 / 4 * μ) (-μ / 4), ρ t = 1) {r : ℝ}
    (hr : 0 < r) (hrγ : 4 * r ≤ γ) (hi : ∀ j, IntegrableOn (fun x : ℝ × ℝ => (‖Y j x - ξ j x‖ ^ 2 +
      ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2)
        (univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3))) :
    ∃ t ∈ Ioo (-μ) 0, ∑ j, ∫ s, ((Y j (s, t) - ξ j (s, t)).im / Real.cosh (r * s)) ^ 2 ≤
      8 * C ^ 2 * K * μ * ∑ j, ∫ x in univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3), (‖Y j x - ξ j x‖ ^ 2 +
        ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2 := by
  have hℓ0 : 0 < ℓ := hμ.trans_le hμℓ
  set E := ∑ j, ∫ x in univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3), (‖Y j x - ξ j x‖ ^ 2 +
    ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun j _ => integral_nonneg fun x => by positivity
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψK 0)
  let u (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) : ℝ :=
    zeroSign j * (PathForm.ofOneForm N.frame φ α).apply N.isFrame (x.1, N.pageLine j (Y j x, x.2))
      (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
        (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0))
  have hu (j : Fin g ⊕ Fin g) {x : ℝ × ℝ} (hx : x.2 ∈ Ioo (-μ) 0) :
      (Y j x - ξ j x).im ^ 2 ≤ C * μ ^ 2 * u j x := sq_im_le h hY hμℓ j hx
  let f (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) : ℝ := C * μ ^ 2 * u j x / Real.cosh (r * x.1) ^ 2
  -- large intervals of time
  have h1 (R : ℝ) : (∀ j, IntegrableOn (f j) (Icc (-R) R ×ˢ Icc (-3 / 4 * μ) (-μ / 4))) ∧
      ∑ j, ∫ x in Icc (-R) R ×ˢ Icc (-3 / 4 * μ) (-μ / 4), f j x ≤
        2 * C * μ ^ 2 * (C * K * E) := by
    let χ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
    let v (t : ℝ) (y : M) : ℝ := χ t * k₁ y / (2 * Real.cosh (r * t) ^ 2)
    have hχ1 (t : ℝ) : χ t ∈ Icc 0 1 := ⟨χ.nonneg, χ.le_one⟩
    have hχ0 (t : ℝ) (ht : |R| + 2 ≤ |t|) : χ t = 0 :=
      χ.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])
    have hc (t : ℝ) : 1 ≤ Real.cosh (r * t) ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
    have hv : IsSmoothFunctionFamily v := by
      have h2 : ContDiff ℝ ∞ fun t => χ t / (2 * Real.cosh (r * t) ^ 2) := χ.contDiff.div
        (contDiff_const.mul ((Real.contDiff_cosh.comp (by fun_prop)).pow 2)) fun t => by
          have := hc t
          positivity
      have h3 : v = fun t y => χ t / (2 * Real.cosh (r * t) ^ 2) * k₁ y :=
        funext₂ fun t y => mul_div_right_comm _ _ _
      rw [h3]
      exact (h2.contMDiff.comp contMDiff_fst).mul (hk₁.contMDiff.comp contMDiff_snd)
    have hv1 (t : ℝ) (y : M) : |v t y| ≤ 1 := by
      have h2 := hk₁.mem_Icc y
      have h3 : 0 ≤ χ t * k₁ y := mul_nonneg (hχ1 t).1 h2.1
      rw [abs_of_nonneg (div_nonneg h3 (by positivity)), div_le_one₀ (by linarith [hc t])]
      exact (mul_le_one₀ (hχ1 t).2 h2.1 h2.2).trans (by linarith [hc t])
    obtain ⟨hs1, hs2⟩ := isSmoothFunctionFamily_ofOneForm N.isFrame h.smooth_function h.smooth_form
    let θ := v • PathForm.ofOneForm N.frame φ α
    have hθ : θ.IsTest := by
      refine ⟨hv.smul hs1, hv.smul hs2, |R| + 2, fun t ht => ?_⟩
      have h2 : v t = 0 := funext fun y => by simp only [v, hχ0 t ht, zero_mul, zero_div]; rfl
      exact ⟨(congrArg (· • (PathForm.ofOneForm N.frame φ α).1 t) h2).trans (zero_smul _ _),
        (congrArg (· • (PathForm.ofOneForm N.frame φ α).2 t) h2).trans (zero_smul _ _)⟩
    obtain ⟨Q, hQ⟩ := h.exists_isBoundedBy
    have h2 : Λ θ ≤ C * K * E := hΛ.apply_le N.isFrame hG h.smooth_function h.smooth_form
      h.exists_abs_le ⟨Q, hQ⟩ hk.contMDiff (fun y => (hk.mem_Icc y).1) hr
      (fun c hc t y hy => (h.isPositiveAt c (hc.trans (by linarith)) t y (by_contra fun h2 =>
        hy (hk.eq_zero y h2))).1)
      (fun χ hχ hχ0 hχ1 => neg_le_apply_gradientWedge h hY hk hℓ0 hψ hψK hψ0 hi hχ hχ0
        hχ1) hθ ⟨Q, hQ.cutOff hv1⟩
      (isPositiveAt_sub h hk (fun y => (hk₁.mem_Icc y).1) hk1 hr hrγ hχ1)
    have hθO : θ.closedSupport ⊆ univ ×ˢ O := fun p hp => ⟨trivial, by_contra fun h3 => by
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
      filter_upwards [continuousAt_snd.eventually (hk₁.eventually_eq _ h3)] with q hq
      have h4 : v q.1 q.2 = 0 := by simp only [v, hq, hkO _ h3, mul_zero, zero_div]
      exact Prod.ext ((congrArg (· • (PathForm.ofOneForm N.frame φ α).1 q.1 q.2) h4).trans
        (zero_smul _ _)) ((congrArg (· • (PathForm.ofOneForm N.frame φ α).2 q.1 q.2) h4).trans
          (zero_smul _ _))⟩
    rw [hY.apply_eq θ hθ hθO] at h2
    let J : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-3 / 4 * μ) (-μ / 4)
    let D : Set (ℝ × ℝ) := univ ×ˢ Ioo (-ℓ) 0
    let W (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) : ℝ := zeroSign j * θ.apply N.isFrame
      (x.1, N.pageLine j (Y j x, x.2)) (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
        (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0))
    have h3 (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) (hx : x ∈ D) :
        W j x = χ x.1 * ρ x.2 / (2 * Real.cosh (r * x.1) ^ 2) * u j x := by
      have h4 := hk₁.pageLine_eq j (Y j x) x.2 (hY.abs_im_lt j x.1 x.2 hx.2) hx.2
      simp only [W, θ, u, PathForm.apply_smul, v, h4]
      ring
    have hJD : J ⊆ D := prod_mono (subset_univ _) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 (j : Fin g ⊕ Fin g) : IntegrableOn (W j) D := by
      have h5 : ContinuousOn (W j) D := continuousOn_const.mul
        (hY.continuousOn_apply j hθ (0, 1) (1, 0))
      have h6 : Icc (-(|R| + 2)) (|R| + 2) ×ˢ tsupport ρ ⊆ D := prod_mono (subset_univ _)
        (hρ0.trans (Ioo_subset_Ioo_left (by linarith)))
      have h7 : IsCompact (tsupport ρ) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport ρ)
        (hρ0.trans Ioo_subset_Icc_self)
      refine ((h5.mono h6).integrableOn_compact (isCompact_Icc.prod h7)).of_forall_sdiff_eq_zero
        (MeasurableSet.univ.prod measurableSet_Ioo) fun x hx => ?_
      rw [h3 j x hx.1]
      by_cases h8 : x.2 ∈ tsupport ρ
      · rw [hχ0 x.1 (not_lt.1 fun h9 => hx.2 ⟨abs_le.1 h9.le, h8⟩), zero_mul, zero_div, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport h8, mul_zero, zero_div, zero_mul]
    have h5 (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) (hx : x ∈ D) : 0 ≤ 2 * C * μ ^ 2 * W j x := by
      have h6 := hk₁.mem_Icc (N.pageLine j (Y j x, x.2))
      rw [hk₁.pageLine_eq j (Y j x) x.2 (hY.abs_im_lt j x.1 x.2 hx.2) hx.2] at h6
      rw [h3 j x hx]
      by_cases h7 : x.2 ∈ tsupport ρ
      · have h8 := mul_nonneg (div_nonneg (mul_nonneg (hχ1 x.1).1 h6.1)
          (sq_nonneg (Real.cosh (r * x.1)))) ((sq_nonneg _).trans (hu j (hρ0 h7)))
        refine h8.trans_eq ?_
        ring
      · rw [image_eq_zero_of_notMem_tsupport h7, mul_zero, zero_div, zero_mul, mul_zero]
    have h6 (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) (hx : x ∈ J) : 2 * C * μ ^ 2 * W j x = f j x := by
      have h7 : χ x.1 = 1 := χ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        exact (abs_le.2 hx.1).trans ((le_abs_self R).trans (by simp [χ])))
      rw [h3 j x (hJD hx), h7, hρ1 x.2 hx.2]
      simp only [f]
      ring
    refine ⟨fun j => IntegrableOn.congr_fun (f := fun x => 2 * C * μ ^ 2 * W j x)
      (((h4 j).mono_set hJD).const_mul _) (h6 j) (measurableSet_Icc.prod measurableSet_Icc), ?_⟩
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (((Finset.mul_sum _ _ _).symm.le).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity)))
    rw [← setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (h6 j),
      ← integral_const_mul]
    exact setIntegral_mono_set ((h4 j).const_mul _) ((ae_restrict_mem
      (MeasurableSet.univ.prod measurableSet_Ioo)).mono (h5 j)) hJD.eventuallyLE
  obtain ⟨h2, h3⟩ := integrableOn_univ_prod measurableSet_Icc (fun j s t ht => div_nonneg
    ((sq_nonneg _).trans (hu j (x := (s, t)) ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (sq_nonneg _)) (fun j R => (h1 R).1 j) fun R => (h1 R).2
  obtain ⟨t, ht, h4⟩ := exists_sum_integral_le_div (by linarith) h2 h3
    (h := fun j x => ((Y j x - ξ j x).im / Real.cosh (r * x.1)) ^ 2) fun j s t ht =>
      ⟨sq_nonneg _, by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (hu j (x := (s, t)) ⟨by linarith [ht.1], by
          linarith [ht.2]⟩) (sq_nonneg _)⟩
  refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h4.trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have h5 : 0 ≤ C ^ 2 * K * μ ^ 2 * E := by positivity
  linarith

end AlignedField

end SeibergWitten.HeegaardPlug
