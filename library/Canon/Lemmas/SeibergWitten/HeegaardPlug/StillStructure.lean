/-
The almost complex structure in the neck of a handle, along lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip

/-!
# Lines that do not move

The product of the neck of a handle and the line has an almost complex structure, the left
multiplication by a unit vector. The lines of a slide that do not move are holomorphic. We find the
equation of the holomorphic curves near them.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.neckMul_still`: **the equation.**
-/

open Complex Filter Manifold Matrix Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The change of the density along a line with the slope of the slide. -/
private def densityRate (E : Slide) (s x t : ℝ) : ℝ :=
  deriv (fun t => E.density s x t) t + E.slope s t * deriv (fun x => E.density s x t) x

namespace Slide.IsFlat

variable {E : Slide} (hE : E.IsFlat w d) (s : ℝ)

include hE

private theorem width_pos (x t : ℝ) : 0 < E.width (x, t) := by
  linarith [(abs_le.1 (hE.abs_width_sub_le x t)).1]

private theorem density_pos (x t : ℝ) : 0 < E.density s x t := by
  have := hE.width_pos x t
  unfold Slide.density
  positivity

private theorem contDiff_line : ContDiff ℝ ∞ fun t => E.curve (s, t) :=
  hE.contDiff_curve.comp (contDiff_const.prodMk contDiff_id)

private theorem contDiff_density : ContDiff ℝ ∞ fun p : ℝ × ℝ => E.density s p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ (E.slope s) := (contDiff_infty_iff_deriv.1 (hE.contDiff_line s)).2
  have h2 (p : ℝ × ℝ) : (E.slope s p.2 + E.shear (p.1, p.2)) ^ 2 + E.width (p.1, p.2) ^ 2 ≠ 0 := by
    have := hE.width_pos p.1 p.2
    positivity
  exact ((((h1.comp contDiff_snd).add hE.contDiff_shear).pow 2).add
    (hE.contDiff_width.pow 2)).sqrt h2 |>.inv fun p => (Real.sqrt_pos.2 ((by positivity :
      (0 : ℝ) ≤ _).lt_of_ne' (h2 p))).ne'

private theorem densityRate_eq (x t : ℝ) : densityRate E s x t =
    fderiv ℝ (fun p : ℝ × ℝ => E.density s p.1 p.2) (x, t) (E.slope s t, 1) := by
  have h1 := ((hE.contDiff_density s).differentiable (by simp) (x, t)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have h3 := h1.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  rw [densityRate, show deriv (fun t => E.density s x t) t = _ from h2.deriv,
    show deriv (fun x => E.density s x t) x = _ from h3.deriv, ← smul_eq_mul, ← map_smul, ← map_add]
  simp

private theorem continuous_densityRate (t : ℝ) : Continuous fun x => densityRate E s x t := by
  simp only [hE.densityRate_eq]
  exact (((hE.contDiff_density s).continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
    continuous_const

private theorem hasDerivAt_density (t : ℝ) : HasDerivAt
    (fun t => E.density s (E.curve (s, t)) t) (densityRate E s (E.curve (s, t)) t) t := by
  rw [hE.densityRate_eq]
  exact ((hE.contDiff_density s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (((hE.contDiff_line s).differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_id t))

end Slide.IsFlat

namespace AlignedField.IsSlide

variable {E : Slide} {k : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Kf : ℝ → ExactField o}

/-- The frame and the field of a slide near its line. -/
private theorem exists_rotation (h : N.IsSlide k E Θ Kf) (hμ : 0 < μ)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {s t : ℝ}
    (ht : t ∈ Ioo 0 d) : ∀ᶠ y in 𝓝 (E.curve (s, t) : ℂ), ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R * Rᵀ = 1 ∧ R.det = 1 ∧ (∀ q, (Kf 0).coordDeriv (N.neck k) (y, t) q =
        μ • R *ᵥ ![(q.1.re + E.shear (y.re, t) * q.2) / E.width (y.re, t), q.1.im, q.2]) ∧
      (Kf s).field (N.neck k (y, t)) = R *ᵥ (zeroSign k •
        ![E.density s y.re t * (E.slope s t + E.shear (y.re, t)),
          -(E.width (y.re, t) * y.im * densityRate E s y.re t),
          E.width (y.re, t) * E.density s y.re t]) := by
  obtain ⟨r, hr, h1, h2⟩ := h.exists_pos
  have h3 : ∀ᶠ y in 𝓝 (E.curve (s, t) : ℂ), |y.im| < min r 1 :=
    (Continuous.tendsto' (f := fun y : ℂ => |y.im|) (by fun_prop) _ 0 (by simp)).eventually
      (gt_mem_nhds (by positivity))
  have h4 : ∀ᶠ y in 𝓝 (E.curve (s, t) : ℂ), |y.re - E.curve (s, t)| < r :=
    (Continuous.tendsto' (f := fun y : ℂ => |y.re - E.curve (s, t)|) (by fun_prop) _ 0
      (by simp)).eventually (gt_mem_nhds hr)
  filter_upwards [h3, h4] with y h3 h4
  obtain ⟨h3, h5⟩ := lt_min_iff.1 h3
  have hk := h.isFlat.width_pos y.re t
  obtain ⟨R, hR, hR', h6⟩ := h1.exists_coordDeriv_eq hμ (p := (y, t)) ht h3 h5.le
    (mem_ball_zero_iff.2 (hB _ h5.le ⟨ht.1.le, ht.2.le⟩)) hk
  refine ⟨R, hR, hR', h6, ?_⟩
  have h7 := (h2 s y t ht h3).2 h4
  have h8 : (Kf s).field (N.neck k (y, t)) =
      (zeroSign k / μ) • (Kf 0).coordDeriv (N.neck k) (y, t) (E.vector s (y, t)) := by
    rw [ExactField.coordDeriv_apply, ← map_smul, ← h7, ExactField.vector, h.frame_eq s]
    exact ((Kf 0).coord_vector _ _).symm
  rw [h8, h6, smul_smul, div_mul_cancel₀ _ hμ.ne', mulVec_smul]
  congr 2
  ext i
  fin_cases i
  · simp [Slide.vector]
    field_simp
  · simp [Slide.vector, densityRate]
    ring
  · simp [Slide.vector]

/-- The almost complex structure near the line, along it and across it. -/
private theorem eventually_neckMul (h : N.IsSlide k E Θ Kf) (hμ : 0 < μ)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {c₁ s t : ℝ}
    (hc₁ : 0 < c₁) (ht : t ∈ Ioo 0 d) : ∀ᶠ y in 𝓝 (E.curve (s, t) : ℂ), ∀ u : Fin 3 → ℝ,
      u ⬝ᵥ u = 1 → (∃ l : ℝ, 0 < l ∧ (Kf s).field (N.neck k (y, t)) = l • u) →
      let m := -(zeroSign k * c₁ / μ)
      let C' := E.slope s t * m
      let π (a : ℂ × ℂ) : ℂ := a.2 - a.1.re * C'
      let j := neckMul c₁ m u ((Kf 0).coordDeriv (N.neck k) (y, t))
      let f := E.density s y.re t
      let g := densityRate E s y.re t
      π (j (1, C')) = (c₁ / μ * g / f ^ 2 * (√(1 + (E.width (y.re, t) * y.im * g) ^ 2))⁻¹ * y.im :
        ℝ) ∧ (y.im = 0 →
        j (1, C') = (√(((E.slope s t + E.shear (y.re, t)) / E.width (y.re, t)) ^ 2 + 1) * I, 0) ∧
        ∀ e : ℂ, π (j (0, e)) = ⟨-(zeroSign k * e.im / f), zeroSign k * f * e.re⟩) := by
  have hσ : zeroSign k ^ 2 = 1 := by cases k <;> simp [zeroSign]
  filter_upwards [h.exists_rotation hμ hB ht] with y hy u hu ⟨l, hl, hlu⟩
  obtain ⟨R, hR, hR', h1, h2⟩ := hy
  intro m C' π j f g
  have hk := h.isFlat.width_pos y.re t
  have hn : 0 < (E.slope s t + E.shear (y.re, t)) ^ 2 + E.width (y.re, t) ^ 2 := by positivity
  have hf0 : 0 < f := inv_pos.2 (Real.sqrt_pos.2 hn)
  have hf : f ^ 2 * ((E.slope s t + E.shear (y.re, t)) ^ 2 + E.width (y.re, t) ^ 2) = 1 := by
    change (√((E.slope s t + E.shear (y.re, t)) ^ 2 + E.width (y.re, t) ^ 2))⁻¹ ^ 2 * _ = 1
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  have h3 : u = R *ᵥ ((zeroSign k * l⁻¹) • ![f * (E.slope s t + E.shear (y.re, t)),
      -(E.width (y.re, t) * y.im * g), E.width (y.re, t) * f]) := by
    rw [mul_comm, mul_smul, mulVec_smul, ← h2, hlu, inv_smul_smul₀ hl.ne']
  have h4 : l⁻¹ = (√(1 + (E.width (y.re, t) * y.im * g) ^ 2))⁻¹ := by
    have h5 : l⁻¹ ^ 2 * (1 + (E.width (y.re, t) * y.im * g) ^ 2) = 1 := by
      rw [h3, dotProduct_mulVec_mulVec (mul_eq_one_comm.1 hR)] at hu
      simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, cons_val_zero,
        cons_val_one, cons_val] at hu
      linear_combination hu - l⁻¹ ^ 2 * zeroSign k ^ 2 * hf -
        l⁻¹ ^ 2 * (1 + (E.width (y.re, t) * y.im * g) ^ 2) * hσ
    rw [← Real.sqrt_inv, ← eq_inv_of_mul_eq_one_left h5, Real.sqrt_sq (inv_nonneg.2 hl.le)]
  have h5 : j (1, C') = _ := neckMul_line hc₁ hμ hσ rfl hk hf0 hf hR hR' h1 h3
  refine ⟨?_, fun hy => ⟨?_, fun e => ?_⟩⟩
  · simp only [π, h5]
    rw [← ofReal_mul, ← ofReal_sub, ← h4]
    congr 1
    simp only [C', m, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hf]
    linear_combination (c₁ * μ⁻¹ * g * l⁻¹ * y.im * ((E.slope s t + E.shear (y.re, t)) ^ 2 +
      E.width (y.re, t) ^ 2)) * hσ
  · have h6 : l⁻¹ = 1 := by simpa [hy] using h4
    have h7 : ((E.slope s t + E.shear (y.re, t)) / E.width (y.re, t)) ^ 2 + 1 =
        (1 / (E.width (y.re, t) * f)) ^ 2 := by
      field_simp
      linear_combination hf
    rw [h5, h7, Real.sqrt_sq (by positivity), hy, h6]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  · have h6 : l⁻¹ = 1 := by simpa [hy] using h4
    have h7 : u = R *ᵥ (zeroSign k • ![f * (E.slope s t + E.shear (y.re, t)), 0,
        E.width (y.re, t) * f]) := by
      rw [h3, hy, h6]
      simp
    simp only [π, j]
    rw [neckMul_across (m := m) hc₁ hμ hσ rfl hk hR hR' h1 h7 e]
    have hm : m ≠ 0 := neg_ne_zero.2 (div_ne_zero (mul_ne_zero (fun h => by simp [h] at hσ) hc₁.ne')
      hμ.ne')
    rw [← ofReal_mul]
    apply Complex.ext
    · rw [sub_re, ofReal_re]
      simp only [C']
      clear_value m
      field_simp
      linear_combination -e.im * zeroSign k * hf
    · rw [sub_im, ofReal_im, sub_zero]

end AlignedField.IsSlide

/-- **The equation of holomorphic curves near a line that does not move**, in the neck of a handle.
At the point `x` of the strip and the point `y` of the neck the almost complex structure is
`J ((s, 0, x), y)`. -/
theorem AlignedField.IsSlide.neckMul_still {E : Slide} {k : Fin g ⊕ Fin g}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Kf : ℝ → ExactField o} (h : N.IsSlide k E Θ Kf) (hμ : 0 < μ)
    (hε : ε ≤ 1 / 4)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    {J : (ℝ × ℝ × ℝ) × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {s x : ℝ} (hx : N.neckTime k x ∈ Ioo 0 d) :
    let c₁ : ℝ := 1 - 2 * ε
    let C (s x : ℝ) : ℝ := E.curve (s, N.neckTime k x)
    let t := N.neckTime k x
    DifferentiableAt ℝ J ((s, 0, x), (C s x : ℂ)) →
    (∀ᶠ y in 𝓝 (C s x : ℂ), ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧
      (∃ l : ℝ, 0 < l ∧ (Kf s).field (N.neck k (y, t)) = l • u) ∧ J ((s, 0, x), y) =
        neckMul c₁ (-(zeroSign k * c₁ / μ)) u ((Kf 0).coordDeriv (N.neck k) (y, t))) →
    let f (t : ℝ) : ℝ := E.density s (E.curve (s, t)) t
    let b : ℝ := (E.slope s t + E.shear (C s x, t)) / E.width (C s x, t)
    let C' : ℝ := deriv (C s) x
    let j := J ((s, 0, x), C s x)
    let π (a : ℂ × ℂ) : ℂ := a.2 - a.1.re * C'
    let e (t : ℝ) (y : ℂ) : ℂ := y.re / (μ * f t) + zeroSign k * y.im / μ * I
    j (1, C') = (√(b ^ 2 + 1) * I, 0) ∧ ∀ y : ℂ, π (j (0, e t y)) = e t (I * y) ∧
      π (fderiv ℝ J ((s, 0, x), C s x) (0, e t y) (1, C') +
        j (0, deriv (fun x : ℝ => e (N.neckTime k x) y) x)) =
          e t (zeroSign k * (c₁ / μ * (deriv f t / f t)) * I * conj y) := by
  intro c₁ C t hJ hJ' f b C' j π e
  have hc₁ : 0 < c₁ := by simp only [c₁]; linarith
  have hσ : zeroSign k ^ 2 = 1 := by cases k <;> simp [zeroSign]
  obtain ⟨m, hm⟩ : ∃ m, m = -(zeroSign k * c₁ / μ) := ⟨_, rfl⟩
  have hT : HasDerivAt (fun x : ℝ => N.neckTime k x) m x := by
    refine (((((((hasDerivAt_id' x).const_sub (1 / 2)).const_mul (zeroSign k)).const_add
      (1 / 2)).const_mul c₁).const_add (N.delay k)).div_const μ).congr_deriv ?_
    rw [hm]
    ring
  have hC' : C' = E.slope s t * m := (HasDerivAt.comp x (h₂ := fun t => E.curve (s, t))
    ((h.isFlat.contDiff_line s).differentiable (by simp) t).hasDerivAt hT).deriv
  have hf : HasDerivAt f (densityRate E s (C s x) t) t := h.isFlat.hasDerivAt_density s t
  have h1 : ∀ᶠ y in 𝓝 (C s x : ℂ), π (J ((s, 0, x), y) (1, C')) =
      (c₁ / μ * densityRate E s y.re t / E.density s y.re t ^ 2 *
        (√(1 + (E.width (y.re, t) * y.im * densityRate E s y.re t) ^ 2))⁻¹ * y.im : ℝ) ∧
      (y.im = 0 → J ((s, 0, x), y) (1, C') =
        (√(((E.slope s t + E.shear (y.re, t)) / E.width (y.re, t)) ^ 2 + 1) * I, 0) ∧
        ∀ e : ℂ, π (J ((s, 0, x), y) (0, e)) =
          ⟨-(zeroSign k * e.im / E.density s y.re t), zeroSign k * E.density s y.re t * e.re⟩) := by
    filter_upwards [h.eventually_neckMul hμ hB hc₁ hx, hJ'] with y h1 ⟨u, hu, hl, h2⟩
    simp only [π]
    rw [h2, hC', hm]
    exact h1 u hu hl
  obtain ⟨h2, h3⟩ := h1.self_of_nhds.2 (ofReal_im _)
  rw [ofReal_re] at h2 h3
  have hf0 : 0 < f t := h.isFlat.density_pos s _ t
  have he (t : ℝ) (y : ℂ) : e t y = ⟨y.re / (μ * f t), zeroSign k * y.im / μ⟩ := by
    rw [mk_eq_add_mul_I]
    push_cast
    rfl
  have h4 (a : ℂ) : π (fderiv ℝ J ((s, 0, x), C s x) (0, a) (1, C')) =
      (c₁ / μ * densityRate E s (C s x) t / f t ^ 2 * a.im : ℝ) := by
    have h6 : HasDerivAt (fun r : ℝ => J ((s, 0, x), C s x + r • a))
        (fderiv ℝ J ((s, 0, x), C s x) (0, a)) 0 :=
      HasDerivAt.congr_of_eventuallyEq (hJ.hasFDerivAt.hasLineDerivAt (0, a))
        (.of_forall fun r => by simp)
    have h7 := h6.clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℂ), (C' : ℂ)))
    have h8 := (hasFDerivAt_snd.comp_hasDerivAt 0 h7).sub ((reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasFDerivAt_fst.comp_hasDerivAt 0 h7)).ofReal_comp.mul_const (C' : ℂ))
    let φ (y : ℂ) : ℝ := c₁ / μ * densityRate E s y.re t / E.density s y.re t ^ 2 *
      (√(1 + (E.width (y.re, t) * y.im * densityRate E s y.re t) ^ 2))⁻¹
    have hφ : Continuous φ := by
      have k1 := (h.isFlat.continuous_densityRate s t).comp continuous_re
      have k2 := (h.isFlat.contDiff_density s).continuous.comp
        (continuous_re.prodMk (continuous_const (y := t)))
      have k3 := h.isFlat.contDiff_width.continuous.comp
        (continuous_re.prodMk (continuous_const (y := t)))
      exact ((continuous_const.mul k1).div (k2.pow 2) fun y =>
        pow_ne_zero 2 (h.isFlat.density_pos s y.re t).ne').mul
          ((continuous_const.add (((k3.mul continuous_im).mul k1).pow 2)).sqrt.inv₀ fun y =>
            (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne')
    have h9 : Tendsto (fun r : ℝ => (C s x : ℂ) + r • a) (𝓝 0) (𝓝 (C s x)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h10 : HasDerivAt (fun r : ℝ => φ (C s x + r • a) * (r * a.im)) (φ (C s x) * a.im) 0 := by
      refine hasDerivAt_iff_tendsto_slope_zero.2 ?_
      refine ((((hφ.tendsto _).comp h9).mono_left nhdsWithin_le_nhds).mul_const a.im).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : r ≠ 0 := hr
      simp
      field_simp
    have h11 : φ (C s x) = c₁ / μ * densityRate E s (C s x) t / f t ^ 2 := by simp [φ, f, C, t]
    rw [← h11]
    refine HasDerivAt.unique ?_ (h10.ofReal_comp.congr_of_eventuallyEq
      (f₁ := fun r : ℝ => π (J ((s, 0, x), C s x + r • a) (1, C'))) ?_)
    · exact h8.congr_deriv (by simp [π])
    · filter_upwards [h9.eventually h1] with r hr
      refine hr.1.trans ?_
      simp [φ]
  have h5 (y : ℂ) : deriv (fun x : ℝ => e (N.neckTime k x) y) x =
      (-(y.re / μ * (densityRate E s (C s x) t / f t ^ 2) * m) : ℝ) := by
    have h6 : HasDerivAt (fun x : ℝ => f (N.neckTime k x)) (densityRate E s (C s x) t * m) x :=
      HasDerivAt.comp x (h₂ := f) hf hT
    have h7 := (((hasDerivAt_const x y.re).div (h6.const_mul μ)
      (mul_pos hμ hf0).ne').ofReal_comp.add_const (zeroSign k * y.im / μ * I : ℂ)).deriv
    refine Eq.trans (congrArg (deriv · x) (funext fun x => ?_)) (h7.trans (congrArg _ ?_))
    · simp [e]
    · change (0 * (μ * f t) - y.re * _) / (μ * f t) ^ 2 = _
      field_simp
      ring
  refine ⟨h2, fun y => ⟨(h3 _).trans ?_, ?_⟩⟩
  · rw [he, he]
    change (⟨-(zeroSign k * (zeroSign k * y.im / μ) / f t), zeroSign k * f t * (y.re / (μ * f t))⟩ :
      ℂ) = _
    congr 1
    · simp
      field_simp
      linear_combination -y.im * hσ
    · simp
      field_simp
  · have h6 (a b : ℂ × ℂ) : π (a + b) = π a + π b := by simp [π]; ring
    have h7 : (zeroSign k * (c₁ / μ * (densityRate E s (C s x) t / f t)) * I * conj y : ℂ) =
        (zeroSign k * (c₁ / μ * (densityRate E s (C s x) t / f t)) : ℝ) * (I * conj y) := by
      push_cast
      ring
    rw [h6, h4, h5, hf.deriv, h7, he, he]
    refine (congrArg _ (h3 _)).trans ?_
    change _ + (⟨_, zeroSign k * f t * _⟩ : ℂ) = _
    apply Complex.ext
    · rw [add_re, ofReal_re, re_ofReal_mul]
      simp only [ofReal_im, mul_re, I_re, I_im, conj_re, conj_im]
      field_simp
      ring
    · rw [add_im, ofReal_im, im_ofReal_mul]
      simp only [ofReal_re, mul_im, I_re, I_im, conj_re, conj_im, hm]
      field_simp
      ring

end SeibergWitten.HeegaardPlug
