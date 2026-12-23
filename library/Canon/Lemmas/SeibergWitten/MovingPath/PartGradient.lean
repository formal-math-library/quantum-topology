/-
The Laplacian of the derivative of the part of the spinor across the vacuum for a moving field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.GradientLaplacian
import Canon.Lemmas.SeibergWitten.MovingPath.PartLaplacian

/-!
# The Laplacian of the derivative of `β` for a moving field

Let `φ = α + β` be the spinor of a solution with the perturbation `r l v`, where the unit field `v`
and the length `l` change in time. If the solution has the expected size, then the formula of
Bochner bounds the Laplacian of `|∇ β|²` from below by `|∇ ∇ β|²`, up to `|∇ ∇ φ|² / r` and a
multiple of `r (|∇ β|² + 1)`.

## Main results

* `SeibergWitten.MovingPath.exists_norm_covariantPath_laplacian_betaField_le`: the derivative of the
  Laplacian of `β`.
* `SeibergWitten.MovingPath.exists_le_metricLaplacian_gradient_betaField`: the bound.
-/

open Filter Manifold Quaternion FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The inequality behind the bound of the Laplacian of `|∇ β|²`: `g` and `h` are the lengths of the
derivatives of `β`, and `H` is that of the second derivative of the spinor. -/
theorem le_of_bochner_part {K r g h H x : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r) (hg : 0 ≤ g)
    (hx : 2 * h ^ 2 - K * g * (r * (1 + g) + H + h) ≤ x) :
    h ^ 2 - H ^ 2 / r - (K ^ 2 + 2 * K) * r * (g ^ 2 + 1) ≤ x := by
  have hr0 : 0 < r := by linarith
  have h1 : K * (r * (g * (1 + g))) ≤ K * (r * (2 * (g ^ 2 + 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) hr0.le) hK
  have h2 : K * g * H ≤ H ^ 2 / r + K ^ 2 * (r * g ^ 2) / 4 := by
    have h3 : H ^ 2 / r + K ^ 2 * (r * g ^ 2) / 4 - K * g * H = (H - K * r * g / 2) ^ 2 / r := by
      field_simp
      ring
    linarith [div_nonneg (sq_nonneg (H - K * r * g / 2)) hr0.le]
  have h3 : K ^ 2 * g ^ 2 ≤ K ^ 2 * (r * g ^ 2) := by
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg g) hr
  have h4 : 0 ≤ K ^ 2 * r := by positivity
  have h5 : 0 ≤ K ^ 2 * (r * g ^ 2) := by positivity
  linarith [sq_nonneg (h - K * g / 2)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The third derivatives of the direction of a field, as a Clifford element. -/
theorem exists_norm_unitPath_unitPath_unitPath_imQ_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (D : ℝ) : ∃ Q, 0 ≤ Q ∧
    ∀ l v t y, IsFieldAt e D l v t y → ∀ i j k,
      ‖unitPath he i (unitPath he j (unitPath he k fun t y => imQ (v t y))) t y‖ ≤ Q := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_derivSize_unitPath_le he 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_derivSize_unitPath_le he 1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_derivSize_unitPath_le he 2
  refine ⟨C₀ * (C₁ * (C₂ * (‖imQCLM‖ * |D|))), by positivity, fun l v t y hv i j k => ?_⟩
  have h := isSmoothFunctionFamily_imQ hv.smooth_direction
  have h' := isSmoothFunctionFamily_unitPath (he := he) h k
  refine (h₀ _ (isSmoothFunctionFamily_unitPath h' j) i t y).trans ?_
  gcongr
  refine (h₁ _ h' j t y).trans ?_
  gcongr
  refine (h₂ _ h k t y).trans ?_
  gcongr
  refine (derivSize_clm_le he imQCLM 3 hv.smooth_direction t y).trans ?_
  gcongr
  exact hv.derivSize_direction_le.trans (le_abs_self D)

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir in
theorem isSmoothFunctionFamily_mul_mul {q f : ℝ → Y → ℍ[ℝ]} (hq : IsSmoothFunctionFamily q)
    (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily fun t y => q t y * f t y * imQ (direction he u y) :=
  isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq hf)
    (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))

include hdir hn in
/-- The derivative of `q f n`. -/
theorem norm_covariantPath_mul_mul_le {a : ℝ → Y → Fin 3 → ℝ} {q f : ℝ → Y → ℍ[ℝ]}
    (hq : IsSmoothFunctionFamily q) (hf : IsSmoothFunctionFamily f) {j : Option (Fin 3)} {t : ℝ}
    {y : Y} {b c : ℝ} (hb : ‖unitPath he j q t y‖ ≤ b) (hc : ‖q t y‖ ≤ c) :
    ‖covariantPath he u a j (fun t y => q t y * f t y * imQ (direction he u y)) t y‖ ≤
      b * ‖f t y‖ + c * ‖covariantPath he u a j f t y‖ := by
  have h : IsSmoothFunctionFamily fun t y => q t y * f t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq hf
  rw [covariantPath_mul_direction hdir hn j h, covariantPath_mul hq hf, norm_mul, norm_imQ (hn y),
    mul_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;> gcongr

variable [CompactSpace Y]

include hdir hn in
/-- **The derivative of the Laplacian of `β`.** -/
theorem exists_norm_covariantPath_laplacian_betaField_le (D : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v r z t y,
    0 ≤ r → IsFieldAt e D l v t y → IsPathAt he u l v r z t y → ‖(z t).2 y‖ ^ 2 ≤ D → ∀ j,
      ‖covariantPath he u (fun t => (z t).1) j
        (covariantLaplacian he u (fun t => (z t).1) (betaField he u v z)) t y‖ ≤
      C * (r * ((1 + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) *
          ‖betaField he u v z t y‖ +
            gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y) +
        1 + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y +
          hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) := by
  obtain ⟨Q₁, hQ₁, h₁⟩ := exists_norm_unitPath_imQ_le he D
  obtain ⟨Q₂, hQ₂, h₂⟩ := exists_norm_unitPath_unitPath_imQ_le he D
  obtain ⟨Q₃, hQ₃, h₃⟩ := exists_norm_unitPath_unitPath_unitPath_imQ_le he D
  obtain ⟨C₄, hC₄, h₄⟩ := exists_norm_laplacianRemainder_le he u
  obtain ⟨C₅, hC₅, h₅⟩ := exists_norm_covariantPath_laplacianRemainder_le (he := he) hdir hn
  set B := 1 + |D|
  refine ⟨B ^ 2 + |D| + (C₅ + Q₁ * C₄ + C₅ + 4 * (Q₃ + 3 * Q₂ + 2 * Q₁)) * B, by positivity,
    fun l v r z t y hr hv hz hφD j => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hβ := isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hv.smooth_direction hz.smooth
  have hV := isSmoothFunctionFamily_imQ hv.smooth_direction
  have hV₁ (i : Option (Fin 3)) := isSmoothFunctionFamily_unitPath (he := he) hV i
  have hV₂ (i : Option (Fin 3)) := isSmoothFunctionFamily_unitPath (he := he) (hV₁ i) i
  have hd (i : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath (he := he) hdir ha i hφ
  obtain ⟨hR, hR'⟩ := h₅ _ _ ha hφ
  set V : ℝ → Y → ℍ[ℝ] := fun t y => imQ (v t y)
  set a : ℝ → Y → Fin 3 → ℝ := fun t => (z t).1
  set φ : ℝ → Y → ℍ[ℝ] := fun t => (z t).2
  set R := laplacianRemainder he u 0 a φ
  have hc : IsSmoothFunctionFamily fun t y => r / 2 * (‖φ t y‖ ^ 2 + l t y) :=
    ((isSmoothFunctionFamily_norm_sq hφ).add hv.smooth_length).const_smul (r / 2)
  have f1 := isSmoothFunctionFamily_mul_mul hdir hV hR
  have f2 (i : Option (Fin 3)) := isSmoothFunctionFamily_mul_mul hdir (hV₂ i) hφ
  have f3 (i : Option (Fin 3)) := isSmoothFunctionFamily_mul_mul hdir (hV₁ i) (hd i)
  have f4 (i : Option (Fin 3)) := (f2 i).add ((f3 i).const_smul 2)
  have h6 : ∀ᶠ p in 𝓝 (t, y), covariantLaplacian he u a (betaField he u v z) p.1 p.2 =
      (r / 2 * (‖φ p.1 p.2‖ ^ 2 + l p.1 p.2)) • betaField he u v z p.1 p.2 + (1 / 2 : ℝ) •
        (R p.1 p.2 + V p.1 p.2 * R p.1 p.2 * imQ (direction he u p.2) +
          ∑ i, (unitPath he i (unitPath he i V) p.1 p.2 * φ p.1 p.2 * imQ (direction he u p.2) +
            (2 : ℝ) • (unitPath he i V p.1 p.2 * covariantPath he u a i φ p.1 p.2 *
              imQ (direction he u p.2)))) := by
    filter_upwards [hz.eventually, hv.eventually_dotProduct_self] with p hp hp1
    rw [covariantLaplacian_betaField_eq hdir hn hv.smooth_direction hp1 hp]
    simp only [add_mul, smul_mul_assoc]
    rfl
  rw [covariantPath_congr (g := fun t y => (r / 2 * (‖φ t y‖ ^ 2 + l t y)) • betaField he u v z t y
    + (1 / 2 : ℝ) • (R t y + V t y * R t y * imQ (direction he u y) +
      ∑ i, (unitPath he i (unitPath he i V) t y * φ t y * imQ (direction he u y) +
        (2 : ℝ) • (unitPath he i V t y * covariantPath he u a i φ t y * imQ (direction he u y)))))
      h6, covariantPath_add j (hc.smul hβ) (((hR.add f1).add (.sum f4)).const_smul _),
    covariantPath_smul j hc hβ, covariantPath_const_smul _ j ((hR.add f1).add (.sum f4)),
    covariantPath_add j (hR.add f1) (.sum f4), covariantPath_add j hR f1,
    covariantPath_sum _ j f4]
  have hB : 1 ≤ B := le_add_of_nonneg_right (abs_nonneg D)
  have hN0 := norm_nonneg (φ t y)
  have hN : ‖φ t y‖ ≤ B := by nlinarith [le_abs_self D]
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := a) (f := φ) t y
  have hH := hessianNorm_nonneg (he := he) (u := u) (a := a) (f := φ) t y
  have hg := gradientNorm_nonneg (he := he) (u := u) (a := a) (f := betaField he u v z) t y
  have hs := norm_nonneg (betaField he u v z t y)
  have hl : |l t y| ≤ |D| :=
    (norm_le_derivSize 3 l t y).trans (hv.derivSize_length_le.trans (le_abs_self D))
  have k0 := norm_covariantPath_le (he := he) (u := u) (a := a) (f := φ) j t y
  have k1 : |pathDeriv e j (fun t y => r / 2 * (‖φ t y‖ ^ 2 + l t y)) t y| ≤
      r / 2 * (2 * (B * gradientNorm he u a φ t y) + |D|) := by
    have hφ2 := isSmoothFunctionFamily_norm_sq hφ
    rw [pathDeriv_const_mul _ (hφ2.add hv.smooth_length), pathDeriv_add hφ2 hv.smooth_length,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / 2)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · exact (abs_pathDeriv_norm_sq_le (a := a) hdir hn hφ j t y).trans (by gcongr)
    · exact (norm_le_derivSize 2 _ t y).trans ((derivSize_pathDeriv_le 2 l j t y).trans
        (hv.derivSize_length_le.trans (le_abs_self D)))
  have k2 := hR' j t y
  have k3 := norm_covariantPath_mul_mul_le (a := a) hdir hn hV hR (h₁ l v t y hv j)
    (norm_imQ hv.eventually_dotProduct_self.self_of_nhds).le
  have k4 (i : Option (Fin 3)) : ‖covariantPath he u a j (fun t y =>
      unitPath he i (unitPath he i V) t y * φ t y * imQ (direction he u y) +
        (2 : ℝ) • (unitPath he i V t y * covariantPath he u a i φ t y * imQ (direction he u y)))
          t y‖ ≤ (Q₃ + 3 * Q₂ + 2 * Q₁) * (‖φ t y‖ + gradientNorm he u a φ t y +
            hessianNorm he u a φ t y) := by
    have k5 := norm_covariantPath_mul_mul_le (a := a) hdir hn (hV₂ i) hφ (h₃ l v t y hv j i i)
      (h₂ l v t y hv i i)
    have k6 := norm_covariantPath_mul_mul_le (a := a) hdir hn (hV₁ i) (hd i) (h₂ l v t y hv j i)
      (h₁ l v t y hv i)
    have k7 := norm_covariantPath_le (he := he) (u := u) (a := a) (f := φ) i t y
    have k8 := (norm_covariantPath_le (he := he) (u := u) (a := a) (f := covariantPath he u a i φ)
      j t y).trans (gradientNorm_covariantPath_le i t y)
    rw [covariantPath_add j (f2 i) ((f3 i).const_smul 2), covariantPath_const_smul _ j (f3 i)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    have e1 := mul_le_mul_of_nonneg_left k0 hQ₂
    have e2 := mul_le_mul_of_nonneg_left k7 hQ₂
    have e3 := mul_le_mul_of_nonneg_left k8 hQ₁
    have e4 : 0 ≤ (3 * Q₂ + 2 * Q₁) * ‖φ t y‖ := by positivity
    have e5 : 0 ≤ (Q₃ + 2 * Q₁) * gradientNorm he u a φ t y := by positivity
    have e6 : 0 ≤ (Q₃ + 3 * Q₂) * hessianNorm he u a φ t y := by positivity
    linarith
  have k5 : ‖∑ i, covariantPath he u a j (fun t y =>
      unitPath he i (unitPath he i V) t y * φ t y * imQ (direction he u y) +
        (2 : ℝ) • (unitPath he i V t y * covariantPath he u a i φ t y * imQ (direction he u y)))
          t y‖ ≤ 4 * ((Q₃ + 3 * Q₂ + 2 * Q₁) * (‖φ t y‖ + gradientNorm he u a φ t y +
            hessianNorm he u a φ t y)) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => k4 i).trans_eq
      (by simp))
  have k6 := norm_covariantPath_le (he := he) (u := u) (a := a) (f := betaField he u v z) j t y
  have k7 := mul_le_mul_of_nonneg_left (h₄ a φ t y) hQ₁
  have k8 : |r / 2 * (‖φ t y‖ ^ 2 + l t y)| ≤ r * (B ^ 2 + |D|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / 2)]
    have e1 : |‖φ t y‖ ^ 2 + l t y| ≤ B ^ 2 + |D| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (sq_nonneg _)]; gcongr) hl)
    have e2 := mul_le_mul_of_nonneg_left e1 hr
    have e3 : 0 ≤ r * (B ^ 2 + |D|) := by positivity
    linarith
  have k9 : r / 2 * (2 * (B * gradientNorm he u a φ t y) + |D|) ≤
      r * (B ^ 2 + |D|) * (1 + gradientNorm he u a φ t y) := by
    have e1 : r * B * gradientNorm he u a φ t y ≤ r * B ^ 2 * gradientNorm he u a φ t y := by
      gcongr
      exact le_self_pow₀ hB two_ne_zero
    have e2 : 0 ≤ r * |D| := by positivity
    have e3 : 0 ≤ r * B ^ 2 := by positivity
    have e4 : 0 ≤ r * |D| * gradientNorm he u a φ t y := by positivity
    linarith
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg one_half_pos.le]
  have k10 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k2 k3)) k5)
  have k11 := mul_le_mul_of_nonneg_right (k1.trans k9) hs
  have k12 := mul_le_mul k8 k6 (norm_nonneg _) (by positivity)
  set G := gradientNorm he u a φ t y
  set H := hessianNorm he u a φ t y
  set M := C₅ + Q₁ * C₄ + C₅ + 4 * (Q₃ + 3 * Q₂ + 2 * Q₁) with hM
  have hM0 : 0 ≤ M := by positivity
  have k13 : ‖φ t y‖ + G + H ≤ B * (1 + G + H) := by
    linarith [mul_le_mul_of_nonneg_right hB hG, mul_le_mul_of_nonneg_right hB hH]
  have k14 := mul_le_mul_of_nonneg_left k13 hM0
  have k15 : 0 ≤ M * (‖φ t y‖ + G + H) := by positivity
  have k16 : 0 ≤ M * B * (r * ((1 + G) * ‖betaField he u v z t y‖ +
      gradientNorm he u a (betaField he u v z) t y)) := by positivity
  have k17 : 0 ≤ (B ^ 2 + |D|) * (1 + G + H) := by positivity
  have k18 : 0 ≤ Q₁ * C₄ * H := by positivity
  have k19 : M * (‖φ t y‖ + G + H) = (C₅ + Q₁ * C₄ + C₅ + 4 * (Q₃ + 3 * Q₂ + 2 * Q₁)) *
    (‖φ t y‖ + G + H) := by rw [hM]
  linarith

include hdir hn in
/-- **The Laplacian of the derivative of `β`.** -/
theorem exists_le_metricLaplacian_gradient_betaField [T2Space Y] (D : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ l v r z t y, 1 ≤ r → IsSizedAt he u D l v r z t y → r * ‖betaField he u v z t y‖ ^ 2 ≤ D →
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤ D * r →
      hessianNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 -
          hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 / r -
          C * r * (gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 + 1) ≤
        metricLaplacian he (fun t y =>
          gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2) t y := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_le_metricLaplacian_gradientNorm_sq (he := he) hdir hn
  obtain ⟨K₂, hK₂, h₂⟩ := exists_curvature_bounds (he := he) hdir hn D
  obtain ⟨K₃, hK₃, h₃⟩ := exists_norm_covariantPath_laplacian_betaField_le (he := he) hdir hn D
  set B := 1 + |D|
  have hB : 1 ≤ B := le_add_of_nonneg_right (abs_nonneg D)
  have hDB : |D| ≤ B := le_add_of_nonneg_left zero_le_one
  set K := K₁ * (B + 2 + K₂ + K₂ * (2 * B) + K₃ * (3 * B + 1))
  refine ⟨K ^ 2 + 2 * K, by positivity, fun l v r z t y hr hz hs hG2 => ?_⟩
  have hr0 : 0 < r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hβ := isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hz.smooth_direction hz.smooth
  obtain ⟨h4, h5⟩ := h₂ l v r z t y hr hz
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have hH := hessianNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have hg := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaField he u v z) t y
  have hh := hessianNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaField he u v z) t y
  have hs0 := norm_nonneg (betaField he u v z t y)
  have h6 := h₁ _ _ ha hβ t y _ _ _ h4 h5
    (h₃ l v r z t y hr0.le hz.toIsFieldAt hz.toIsPathAt hz.norm_sq_le)
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set H := hessianNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set g := gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y
  set h := hessianNorm he u (fun t => (z t).1) (betaField he u v z) t y
  set s := ‖betaField he u v z t y‖
  have e0 : s ^ 2 ≤ r * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) hr
  have e1 : s ≤ B := by nlinarith [le_abs_self D]
  have e2 : G * s ≤ B := by
    have e3 : (G * s) ^ 2 ≤ |D| ^ 2 := by
      have e4 := mul_le_mul hG2 hs (by positivity) ((sq_nonneg G).trans hG2)
      have e5 : r * (G * s) ^ 2 ≤ r * |D| ^ 2 := by
        rw [sq_abs]
        linarith
      exact le_of_mul_le_mul_left e5 hr0
    exact (abs_le_of_sq_le_sq' e3 (abs_nonneg D)).2.trans hDB
  have e3 : G ≤ B * r := by
    refine (abs_le_of_sq_le_sq' (b := B * r) ?_ (by positivity)).2
    have e4 : D * r ≤ B ^ 2 * r ^ 2 := by
      gcongr
      · exact (le_abs_self D).trans (hDB.trans (le_self_pow₀ hB two_ne_zero))
      · exact le_self_pow₀ hr two_ne_zero
    linarith
  refine le_of_bochner_part (by positivity) hr hg (le_trans ?_ h6)
  have hB0 : 0 ≤ B := by linarith
  have hrg : 0 ≤ r * g := by positivity
  have e4 : (1 + G) * s ≤ 2 * B := by linarith
  have e5 : 1 ≤ r * (1 + g) + H + h := by linarith
  have e6 : s ≤ B * (r * (1 + g) + H + h) := e1.trans (le_mul_of_one_le_right hB0 e5)
  have e7 : K₂ * (r * g) ≤ K₂ * (r * (1 + g) + H + h) :=
    mul_le_mul_of_nonneg_left (by linarith) hK₂
  have e8 : K₂ * (r * ((1 + G) * s)) ≤ K₂ * ((r * (1 + g) + H + h) * (2 * B)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) e4 (by positivity) ?_) hK₂
    positivity
  have e9 : K₃ * (r * ((1 + G) * s + g) + 1 + G + H) ≤
      K₃ * ((3 * B + 1) * (r * (1 + g) + H + h)) := by
    refine mul_le_mul_of_nonneg_left ?_ hK₃
    have e10 := mul_le_mul_of_nonneg_left e4 hr0.le
    have e11 : 0 ≤ 3 * B * (r * g + H + h) := by positivity
    linarith
  have e10 : g ≤ r * g := le_mul_of_one_le_left hg hr
  have e11 := mul_le_mul_of_nonneg_left (show s + g + h + K₂ * r * g +
      K₂ * r * (1 + G) * s + K₃ * (r * ((1 + G) * s + g) + 1 + G + H) ≤
    (B + 2 + K₂ + K₂ * (2 * B) + K₃ * (3 * B + 1)) * (r * (1 + g) + H + h) by linarith)
      (mul_nonneg hK₁ hg)
  linarith

end SeibergWitten.MovingPath
