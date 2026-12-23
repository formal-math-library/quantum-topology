/-
The explicit field along a holomorphic curve with ends changes slowly at late times.
-/
import Canon.Lemmas.SeibergWitten.Conjugate.Pointwise
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# The explicit field at late times

Let a normal section and its first order data come to rest at both ends of the line. Then their
velocity decays with its first derivatives, and so does that of the vortex along the section, up to
powers of the width.

## Main results

* `SeibergWitten.VortexSurface.IsSteady.eventually_norm_deriv_le`: the velocity of paths that come
  to rest.
* `SeibergWitten.VortexSurface.hasDerivAt_pathDirac`: the velocity of the Dirac operator.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_deriv_vortexForm_le`: the velocity of the
  vortex.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Radial

variable {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g)

include hg in
/-- The derivative of the slope of a radial vortex. -/
private theorem hasDerivAt_slope {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slope g) (-(κ * (1 - (r * Real.exp (g r)) ^ 2) + 2 * slope g r) / r) r := by
  refine (((hasDerivAt_sq_mul_slope hg hr).fun_neg.fun_div (hasDerivAt_pow 2 r)
    (by positivity)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with s hs
    field_simp
  · field_simp
    ring

variable {C δ : ℝ} (hC : HasRadialBounds g C δ)
include hC

private theorem HasRadialBounds.abs_slope_le {r : ℝ} (hr : 0 ≤ r) : |slope g r| ≤ C :=
  (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right hr))).trans
    (hC.mul_slope_le r hr)

include hg in
/-- The velocity of the radial part of the connection of a vortex. -/
theorem norm_deriv_slope_smul_le (hκ : 0 ≤ κ) {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℍ[ℝ]} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    ‖deriv (fun s => slope g (ρ * ‖f s‖) • f s) t‖ ≤ (3 * C + κ) * ‖deriv f t‖ := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC.one_le
  have hL (q : ℍ[ℝ]) : |slope g (ρ * ‖q‖)| ≤ C := hC.abs_slope_le (by positivity)
  rcases eq_or_ne (f t) 0 with h0 | h0
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (norm_deriv_le_of_lip' (C := C * ‖deriv f t‖ + ε) (by positivity) ?_).trans ?_
    · filter_upwards [hf.hasDerivAt.isLittleO.bound (show 0 < ε / C by positivity)] with s hs
      have h1 := norm_sub_norm_le (f s) ((s - t) • deriv f t)
      rw [h0, sub_zero] at hs
      rw [norm_smul] at h1
      have h2 : ‖f s‖ ≤ (‖deriv f t‖ + ε / C) * ‖s - t‖ := by linarith
      rw [h0, smul_zero, sub_zero, norm_smul]
      refine (mul_le_mul (hL (f s)) h2 (norm_nonneg _) hC0.le).trans_eq ?_
      field_simp
    · gcongr
      linarith
  · have hr : 0 < ρ * ‖f t‖ := by positivity
    have h1 := ((differentiableAt_id (𝕜 := ℝ) (x := f t)).norm ℝ h0).hasFDerivAt.comp_hasDerivAt t
      hf.hasDerivAt
    have h2 : |fderiv ℝ norm (f t) (deriv f t)| ≤ ‖deriv f t‖ :=
      ((fderiv ℝ norm (f t)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm).trans_eq NNReal.coe_one))
    have h3 := ((hasDerivAt_slope hg hr).comp t (h1.const_mul ρ)).smul hf.hasDerivAt
    have h4 : |κ * (1 - (ρ * ‖f t‖ * Real.exp (g (ρ * ‖f t‖ : ℝ))) ^ 2) +
        2 * slope g (ρ * ‖f t‖)| ≤ κ + 2 * C := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg hκ (hC.one_sub_nonneg _ hr.le))]
        exact mul_le_of_le_one_right hκ (sub_le_self _ (sq_nonneg _))
      · rw [abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (hL _) zero_le_two
    rw [HasDerivAt.deriv (f := fun s => slope g (ρ * ‖f s‖) • f s) h3]
    refine (norm_add_le_of_le (norm_smul_le _ _) (norm_smul_le _ _)).trans ?_
    simp only [norm_mul, norm_div, norm_neg, norm_norm, Real.norm_of_nonneg hρ.le]
    calc _ ≤ C * ‖deriv f t‖ + (κ + 2 * C) / (ρ * ‖f t‖) * (ρ * ‖deriv f t‖) * ‖f t‖ := by
          gcongr
          · exact hL _
          · exact h4
          · exact h2
      _ = _ := by
          field_simp
          ring

end Radial

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The velocity of a section with an end. -/
theorem HasEnd.exists_norm_deriv_le {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]}
    (h : HasEnd e x σ) : ∃ C δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → ∀ y,
      ‖deriv (fun s => σ s y) t‖ ≤ C * Real.exp (-(δ * t)) ∧
        ∀ k, ‖pathDeriv e (fun s z => deriv (fun r => σ r z) s) t y (unit k)‖ ≤
          C * Real.exp (-(δ * t)) := by
  obtain ⟨δ, hδ, h⟩ := h
  have h1 : pathDerivs e (fun s z => σ s z - x z) [0] = fun s z => deriv (fun r => σ r z) s := by
    funext s z
    simp [pathDerivs, pathDeriv_unit_zero]
  have h2 (k : Fin 4) : pathDerivs e (fun s z => σ s z - x z) [k, 0] = fun s z =>
      pathDeriv e (fun s z => deriv (fun r => σ r z) s) s z (unit k) := by
    rw [← h1]
    rfl
  obtain ⟨C, hC⟩ := h [0]
  choose D hD using fun k : Fin 4 => h [k, 0]
  obtain ⟨A, hA⟩ := Finite.exists_le D
  simp only [h1] at hC
  simp only [h2] at hD
  refine ⟨max C A, δ, hδ, fun t ht y => ⟨(hC t ht y).trans ?_, fun k => (hD k t ht y).trans ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact (hA k).trans (le_max_right _ _)

/-- **The velocity of a path that comes to rest** decays with its first derivatives. -/
theorem IsSteady.eventually_norm_deriv_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Y → F} (hf : IsSteady e f) :
    ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝[>] 0, 0 < p.2 ∧ ∀ t y,
      ‖deriv (fun s => f s y) t‖ ≤ p.1 * Real.exp (-(p.2 * |t|)) ∧
        ∀ k, ‖VortexSurface.pathDeriv e (fun s z => deriv (fun r => f r z) s) t y (unit k)‖ ≤
          p.1 * Real.exp (-(p.2 * |t|)) := by
  obtain ⟨δ, hδ, h⟩ := hf.exists_velocity
  simp only [pathDeriv_unit_zero] at h
  obtain ⟨C, hC⟩ := h []
  choose D hD using fun k : Fin 4 => h [k]
  filter_upwards [((eventually_ge_atTop |C|).and (eventually_all.2 fun k =>
    eventually_ge_atTop |D k|)).prod_mk (Ioo_mem_nhdsGT hδ)] with ⟨A, ε⟩ ⟨⟨hA, hA'⟩, hε⟩
  have h1 {x c t : ℝ} (h : x ≤ c * Real.exp (-(δ * |t|))) (hc : |c| ≤ A) :
      x ≤ A * Real.exp (-(ε * |t|)) := by
    refine h.trans (mul_le_mul ((le_abs_self c).trans hc) ?_ (Real.exp_pos _).le
      ((abs_nonneg c).trans hc))
    gcongr
    exact hε.2.le
  exact ⟨hε.1, fun t y => ⟨h1 (hC (t, y) trivial) hA, fun k => h1 (hD k (t, y) trivial) (hA' k)⟩⟩

variable [IsManifold (𝓡 3) ∞ Y]

/-- The velocity of a derivative on the product. -/
theorem hasDerivAt_pathDeriv (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    (hf : IsSmoothFunctionFamily f) (h : ℍ[ℝ]) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => pathDeriv e f s y h)
      (pathDeriv e (fun s z => deriv (fun r => f r z) s) t y h) t := by
  have h1 (i : Fin 3) : HasDerivAt (fun s => frameDeriv e i (f s) y)
      (frameDeriv e i (fun z => deriv (fun r => f r z) t) y) t :=
    ((hf.frameDeriv he i).differentiableAt y t).hasDerivAt.congr_deriv (deriv_frameDeriv hf i t y)
  exact ((((hf.deriv.differentiableAt y t).hasDerivAt.const_smul _).add
    ((h1 0).const_smul _)).add ((h1 1).const_smul _)).add ((h1 2).const_smul _)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The velocity of the Dirac operator.** -/
theorem hasDerivAt_pathDirac {P φ : ℝ → Y → ℍ[ℝ]} (hP : IsSmoothFunctionFamily P)
    (hφ : IsSmoothFunctionFamily φ) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => pathDirac he u P φ s y)
      (pathDirac he u P (fun s z => deriv (fun r => φ r z) s) t y -
        (1 / 2 : ℝ) • (star (deriv (fun s => P s y) t) * φ t y * imQ (direction he u y))) t := by
  set L : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    { toFun := fun q => dirac he u y 0 q.1 q.2
      map_add' := fun a b => by simp [dirac_add]
      map_smul' := fun c a => by simp [dirac_smul] }
  have h1 : HasDerivAt (fun s => (φ s y, fun i => frameDeriv e i (φ s) y))
      (deriv (fun s => φ s y) t, fun i => frameDeriv e i (fun z => deriv (fun s => φ s z) t) y) t :=
    (hφ.differentiableAt y t).hasDerivAt.prodMk (hasDerivAt_pi.2 fun i =>
      ((hφ.frameDeriv he i).differentiableAt y t).hasDerivAt.congr_deriv
        (deriv_frameDeriv hφ i t y))
  refine (((hφ.deriv.differentiableAt y t).hasDerivAt.sub
    (L.hasFDerivAt.comp_hasDerivAt t h1)).sub ((((starQuaternionCLM.hasFDerivAt.comp_hasDerivAt t
      (hP.differentiableAt y t).hasDerivAt).mul (hφ.differentiableAt y t).hasDerivAt).mul_const
        (imQ (direction he u y))).const_smul (1 / 2 : ℝ))).congr_deriv ?_
  have h2 (q : ℍ[ℝ]) : starQuaternionCLM q = star q := rfl
  have h3 (q : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : L q = dirac he u y 0 q.1 q.2 := rfl
  simp only [pathDirac, h2, h3, Function.comp_apply, add_mul]
  module

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hn hn1

/-- The derivatives of the spinor of the vortex. -/
private theorem norm_pathDeriv_vortexSpinor_le {v : ℝ → Y → Fin 3 → ℝ} {κ ρ C K δ : ℝ} {g : ℂ → ℝ}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hg : IsProfile κ g) (hρ : 1 ≤ ρ)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
    (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u v σ P B K) {t : ℝ} {y : Y} {h : ℍ[ℝ]}
    {a : ℝ} (ha : ‖pathDeriv e σ t y h‖ ≤ a) (hb : ‖pathDeriv e B t y h‖ ≤ a) :
    ‖pathDeriv e (vortexSpinor κ g ρ σ B) t y h‖ ≤
      (√(2 * κ) * (2 * C ^ 2) + √(κ / 2) * (C ^ 2 + 4 * C ^ 2 * K)) * ρ ^ 2 * a := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hE := hC.exp_le hr
  have hxE := hC.radius_mul_exp_le hr
  have hH := hC.sq_mul_slope_le hr
  have hxL := hC.radius_mul_exp_neg_mul_slope_le hr
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hi : |⟪pathDeriv e σ t y h, σ t y⟫| ≤ a * ‖σ t y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  rw [pathDeriv_vortexSpinor hg hρ0 hn hn1 hv hv1 hσ hσv hB]
  refine (norm_sub_le_of_le (norm_add_le_of_le
    (r₁ := √(2 * κ) * (2 * C ^ 2 * ρ ^ 2 * a)) (r₂ := √(κ / 2) * (C ^ 2 * a)) ?_ ?_)
    (r₂ := √(κ / 2) * (4 * C ^ 2 * K * ρ * a)) ?_).trans ?_
  · have h1 : ‖(ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y h, σ t y⟫) • σ t y‖ ≤ C * a := by
      rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ρ), Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc _ ≤ ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (a * ‖σ t y‖) * ‖σ t y‖ := by gcongr
        _ = (ρ * ‖σ t y‖) ^ 2 * |slope g (ρ * ‖σ t y‖)| * a := by ring
        _ ≤ C * a := by gcongr
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ρ ^ 2 * √(2 * κ) * C * (a + C * a) := by
          gcongr
          exact norm_add_le_of_le ha h1
      _ ≤ ρ ^ 2 * √(2 * κ) * C * (C * a + C * a) := by
          gcongr
          exact le_mul_of_one_le_left ha0 hC.one_le
      _ = _ := by ring
  · rw [norm_smul, mul_assoc √(κ / 2), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hC.one_sub_mul_exp_neg_nonneg hr), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hC.one_sub_mul_exp_neg_le_const hr) hb
      (norm_nonneg _) (sq_nonneg C)) (Real.sqrt_nonneg _)
  · have h2 : ρ * ‖σ t y‖ * |Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) +
        Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖))| ≤
          4 * C ^ 2 := by
      have h3 := abs_add_le (Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖))
        (Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))
      rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp] at h3
      have h4 : |2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)| ≤ 3 * C := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
        linarith [hC.one_le]
      have h5 := mul_le_mul hxE h4 (abs_nonneg _) hC0
      linarith [mul_le_mul_of_nonneg_left h3 hr]
    rw [norm_smul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (sq_nonneg ρ), Real.norm_eq_abs ⟪_, _⟫, Real.norm_eq_abs (_ + _)]
    generalize hX : |(_ + _ : ℝ)| = X at h2 ⊢
    have hX0 : 0 ≤ X := hX ▸ abs_nonneg _
    calc _ ≤ √(κ / 2) * ρ ^ 2 * (a * ‖σ t y‖) * X * K := by
          gcongr
          exact hK.norm_spinor_le t y
      _ = √(κ / 2) * (ρ * a * K) * (ρ * ‖σ t y‖ * X) := by ring
      _ ≤ √(κ / 2) * (ρ * a * K) * (4 * C ^ 2) := by gcongr
      _ = _ := by ring
  · have h2 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ two_ne_zero
    calc _ ≤ √(2 * κ) * (2 * C ^ 2 * ρ ^ 2 * a) + √(κ / 2) * (C ^ 2 * (ρ ^ 2 * a)) +
            √(κ / 2) * (4 * C ^ 2 * K * ρ ^ 2 * a) := by
          gcongr
          exact le_mul_of_one_le_left ha0 (hρ.trans h2)
      _ = _ := by ring

variable {v : ℝ → Y → Fin 3 → ℝ} (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ}
  (hf : IsProfile κ f) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hσ : IsNormalSection he u v Ω σ P B)
include hv1 hκ hf hσ

/-- The velocity of the connection of the vortex. -/
private theorem norm_deriv_vortexForm_le
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    {ρ C K δ D : ℝ} (hρ : 1 ≤ ρ) (hC : HasRadialBounds f C δ) (hK : HasFieldBounds he u v σ P B K)
    {a t : ℝ} {y : Y} (hva : ‖deriv (fun s => v s y) t‖ ≤ a) (hσa : ‖deriv (fun s => σ s y) t‖ ≤ a)
    (hka : ∀ k, ‖pathDeriv e (fun s z => deriv (fun r => σ r z) s) t y (unit k)‖ ≤ a)
    (hPa : ‖deriv (fun s => P s y) t‖ ≤ a) (hD : ‖pathDirac he u P σ t y‖ ≤ D)
    (hDa : ‖pathDirac he u P (fun s z => deriv (fun r => σ r z) s) t y‖ ≤ D * a) :
    ‖deriv (fun s => vortexForm he u v f ρ P σ s y) t‖ ≤
      (1 + 2 * (‖imQCLM‖ * (4 * (K * (C * K))) + 4 * (K * (3 * C + κ) + C * K) +
        ((3 * C + κ) * D + C * K * (D + K)))) * ρ ^ 2 * a := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hv' : IsSmoothFunctionFamily v := hv
  have hσ' : IsSmoothFunctionFamily σ := hσ.contMDiff
  have hP' : IsSmoothFunctionFamily P := hσ.contMDiff_form
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have ha : 0 ≤ a := (norm_nonneg _).trans hσa
  have hn2 : ‖imQ (direction he u y)‖ = 1 := norm_imQ (hn1 y)
  set m : ℝ → ℍ[ℝ] := fun s => slope f (ρ * ‖σ s y‖) • σ s y with hm
  have hm1 : HasDerivAt m (deriv m t) t := ((show IsSmoothFunctionFamily fun s z =>
    slope f (ρ * ‖σ s z‖) • σ s z from contMDiff_slope_smul hf hρ0 hn hn1 hv hv1 hσ.contMDiff
      hσ.imQ_mul).differentiableAt y t).hasDerivAt
  have hm2 : ‖deriv m t‖ ≤ (3 * C + κ) * a :=
    (norm_deriv_slope_smul_le hf hC hκ.le hρ0 (hσ'.differentiableAt y t)).trans
      (mul_le_mul_of_nonneg_left hσa (by linarith [hC.nonneg]))
  have hm3 : ‖m t‖ ≤ C * K := (norm_smul_le _ _).trans
    (mul_le_mul (hC.abs_slope_le (by positivity)) (hK.norm_le t y) (norm_nonneg _) hC.nonneg)
  have h1 : (fun s => vortexForm he u v f ρ P σ s y) = fun s => P s y + (2 * ρ ^ 2) •
      (imQCLM (v s y) * ∑ k, ⟪pathDeriv e σ s y (unit k), m s⟫ • unit k -
        m s * imQ (direction he u y) * star (pathDirac he u P σ s y)) := by
    funext s
    have h2 (k : Fin 4) := pathDeriv_profile hf hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul s y
      (unit k)
    simp only [pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (x := (s, y)) (by simp))] at h2
    simp only [vortexForm, pathGradient, h2, hm, real_inner_smul_right, Fin.sum_univ_four,
      two_mul (_ * _), mul_add, mul_smul_comm, smul_mul_assoc, imQCLM_apply]
    module
  have h2 := ((hP'.differentiableAt y t).hasDerivAt.add ((((imQCLM.hasFDerivAt.comp_hasDerivAt t
    (hv'.differentiableAt y t).hasDerivAt).mul (HasDerivAt.fun_sum (u := Finset.univ)
      fun k _ => ((hasDerivAt_pathDeriv he hσ' (unit k) t y).inner ℝ hm1).smul_const
        (unit k))).sub ((hm1.mul_const (imQ (direction he u y))).mul
          (starQuaternionCLM.hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_pathDirac (he := he) (u := u) hP' hσ' t y)))).const_smul
              (2 * ρ ^ 2))).deriv
  rw [h1]
  refine (congrArg norm h2).trans_le ?_
  have h0 (k : Fin 4) : ‖pathDeriv e σ t y (unit k)‖ ≤ K := by
    simpa [norm_unit] using hK.norm_deriv_le t y (unit k)
  have h3 : ‖∑ k, (⟪pathDeriv e σ t y (unit k), deriv m t⟫ +
      ⟪pathDeriv e (fun s z => deriv (fun r => σ r z) s) t y (unit k), m t⟫) • unit k‖ ≤
        4 * (K * ((3 * C + κ) * a) + a * (C * K)) := by
    refine (norm_sum_le_of_le _ (n := fun _ => K * ((3 * C + κ) * a) + a * (C * K))
      fun k _ => ?_).trans_eq (by simp [mul_add])
    rw [norm_smul, norm_unit, mul_one]
    exact norm_add_le_of_le ((norm_inner_le_norm _ _).trans (mul_le_mul (h0 k) hm2 (norm_nonneg _)
      hK0)) ((norm_inner_le_norm _ _).trans (mul_le_mul (hka k) hm3 (norm_nonneg _) ha))
  have h3' : ‖∑ k, ⟪pathDeriv e σ t y (unit k), m t⟫ • unit k‖ ≤ 4 * (K * (C * K)) := by
    refine (norm_sum_le_of_le _ (n := fun _ => K * (C * K)) fun k _ => ?_).trans_eq (by simp)
    rw [norm_smul, norm_unit, mul_one]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (h0 k) hm3 (norm_nonneg _) hK0)
  have h4 : ‖pathDirac he u P (fun s z => deriv (fun r => σ r z) s) t y - (1 / 2 : ℝ) •
      (star (deriv (fun s => P s y) t) * σ t y * imQ (direction he u y))‖ ≤ (D + K) * a := by
    refine (norm_sub_le_of_le hDa (r₂ := K * a) ?_).trans_eq (by ring)
    rw [norm_smul, norm_mul, norm_mul, hn2, mul_one, norm_star, Real.norm_of_nonneg (by norm_num)]
    linarith [mul_le_mul hPa (hK.norm_le t y) (norm_nonneg _) ha, mul_nonneg hK0 ha]
  refine (norm_add_le_of_le hPa (r₂ := 2 * ρ ^ 2 * (‖imQCLM‖ * a * (4 * (K * (C * K))) +
    4 * (K * ((3 * C + κ) * a) + a * (C * K)) + ((3 * C + κ) * a * D + C * K * ((D + K) * a))))
      ?_).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine norm_sub_le_of_le (norm_add_le_of_le ?_ ?_) (norm_add_le_of_le ?_ ?_)
    · exact norm_mul_le_of_le (imQCLM.le_opNorm_of_le hva) h3'
    · rw [norm_mul, Function.comp_apply, imQCLM_apply, norm_imQ (hv1 t y), one_mul]
      exact h3
    · rw [norm_mul, norm_mul, hn2, mul_one]
      exact mul_le_mul hm2 ((norm_star _).trans_le hD) (norm_nonneg _)
        ((norm_nonneg _).trans hm2)
    · rw [norm_mul, norm_mul, hn2, mul_one]
      exact mul_le_mul hm3 ((norm_star _).trans_le h4) (norm_nonneg _)
        ((norm_nonneg _).trans hm3)
  · linarith [le_mul_of_one_le_left ha (one_le_pow₀ hρ (n := 2))]

/-- **The explicit field at late times** changes slowly. -/
theorem IsNormalSection.exists_norm_deriv_vortexForm_le [CompactSpace Y] (hv : IsSteady e v)
    (hσP : ∀ j, IsSteady e (![σ, P, B] j)) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ ρ, 1 ≤ ρ → ∀ t y,
      ‖deriv (fun s => vortexForm he u v f ρ P σ s y) t‖ ≤
        C * ρ ^ 3 * Real.exp (-(δ * |t|)) ∧
      ‖deriv (fun s => vortexSpinor κ f ρ σ B s y) t‖ ≤ C * ρ ^ 3 * Real.exp (-(δ * |t|)) := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨C, δ', hC⟩ := hf.exists_radialBounds hκ
  obtain ⟨⟨A, ε⟩, ⟨hε, hV⟩, hA⟩ := (hv.eventually_norm_deriv_le.and
    (eventually_all.2 fun j => (hσP j).eventually_norm_deriv_le)).exists
  replace hA (j) (t : ℝ) (y : Y) := (hA j).2 t y
  obtain ⟨L, hL, hdir⟩ := exists_norm_pathDirac_le hn
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hD {φ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y} {b : ℝ} (h1 : ‖φ t y‖ ≤ b)
      (h2 : ∀ k, ‖pathDeriv e φ t y (unit k)‖ ≤ b) :
      ‖pathDirac he u P φ t y‖ ≤ (L + 4 + K) * b := by
    rw [pathDirac_eq_sub 0 P, Pi.zero_apply, Pi.zero_apply, sub_zero]
    refine (norm_sub_le_of_le ((hdir φ t y).trans (add_le_add (mul_le_mul_of_nonneg_left h1 hL)
      (Finset.sum_le_sum fun k _ => h2 k))) (r₂ := K * b) ?_).trans_eq (by simp [add_mul])
    rw [norm_smul, norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one,
      Real.norm_of_nonneg (by norm_num)]
    linarith [mul_le_mul (hK.norm_form_le t y) h1 (norm_nonneg _) hK0,
      mul_nonneg hK0 ((norm_nonneg _).trans h1)]
  have h1 (ρ : ℝ) (hρ : 1 ≤ ρ) (t : ℝ) (y : Y) := norm_deriv_vortexForm_le hn hn1 hv1 hκ hf hσ
    hv.contMDiff hρ hC hK (hV t y).1 (hA 0 t y).1 (hA 0 t y).2 (hA 1 t y).1 (D := (L + 4 + K) * K)
    (hD (hK.norm_le t y) fun k => by simpa [norm_unit] using hK.norm_deriv_le t y (unit k))
    ((hD (hA 0 t y).1 (hA 0 t y).2).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hK.one_le) ((norm_nonneg _).trans (hA 0 t y).1)))
  have h2 (ρ : ℝ) (hρ : 1 ≤ ρ) (t : ℝ) (y : Y) := norm_pathDeriv_vortexSpinor_le hn hn1 hf hρ
    hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul hσ.contMDiff_spinor hC hK (h := unit 0)
    ((congrArg norm (pathDeriv_unit_zero σ t y)).trans_le (hA 0 t y).1)
    ((congrArg norm (pathDeriv_unit_zero B t y)).trans_le (hA 2 t y).1)
  simp only [pathDeriv_unit_zero] at h2
  generalize (1 : ℝ) + 2 * (_ + _) = M at h1
  generalize (_ + _ : ℝ) = N at h2
  refine ⟨(|M| + |N|) * A, ε, hε, fun ρ hρ t y => ?_⟩
  have h3 := (norm_nonneg _).trans (hA 0 t y).1
  have h4 {M' x : ℝ} (h : x ≤ M' * ρ ^ 2 * (A * Real.exp (-(ε * |t|)))) (hM : |M'| ≤ |M| + |N|) :
      x ≤ (|M| + |N|) * A * ρ ^ 3 * Real.exp (-(ε * |t|)) := by
    refine h.trans ?_
    calc _ ≤ (|M| + |N|) * ρ ^ 3 * (A * Real.exp (-(ε * |t|))) := by
          gcongr
          · exact (le_abs_self M').trans hM
          · norm_num
      _ = _ := by ring
  exact ⟨h4 (h1 ρ hρ t y) (le_add_of_nonneg_right (abs_nonneg _)),
    h4 (h2 ρ hρ t y) (le_add_of_nonneg_left (abs_nonneg _))⟩

end SeibergWitten.VortexSurface
