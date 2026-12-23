/-
The cut-off shear of a thickened triangle: an interior diffeotopy which is a linear shear in
plane coordinates away from the sides.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.Skein.Wall.AmbientBridge

/-!
# The cut-off shear of a thickened triangle

In the plane coordinates `p` of a smooth triangle and the height `z`, the map

  `(p, z) ↦ (p + (ρ u * ζ z * χ p) • w, z)`

is a shear of the thickened triangle along the horizontal vector `w`, cut off by a function `χ`
of the point and a function `ζ` of the height (`ρ` is the smooth transition function).  Where
`χ = 1` and `ζ z = z` it is the linear shear `(p, z) ↦ (p + z • w, z)` at the time `u = 1`, so
that the vertical projection of its image is the projection along the direction `(-w, 1)`;
where `χ = 0` it is the identity.  For a small vector `w` these maps form an interior
diffeotopy of the thickened surface.

## Main definitions and results

* `Skein.coreShear χ ζ w`: the cut-off shear of `ℝ² × ℝ`, as a map of `(u, (p, z))`.
* `Skein.contDiff_coreShear`, `Skein.injective_coreShear`, `Skein.bijective_fderiv_coreShear`:
  it is smooth, and for a small vector `w` each of its maps is injective with invertible
  differential.
* `Skein.exists_triangleCutoff`, `Skein.exists_heightCutoff`: the cut-off functions.
* `Skein.IsPlaneCoordinates.exists_isInteriorDiffeotopy_coreShear`: the cut-off shears are the
  plane form of an interior diffeotopy of the thickened surface.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Skein

/-! ### The shear of `ℝ² × ℝ` -/

/-- The cut-off shear of `ℝ² × ℝ` at the time `u`: the point `(p, z)` is moved horizontally by
the multiple `ρ u * ζ z * χ p` of the vector `w`, where `ρ` is the smooth transition function.
The argument is the pair `(u, (p, z))`. -/
def coreShear (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (ζ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (x : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (x.2.1 + (Real.smoothTransition x.1 * ζ x.2.2 * χ x.2.1) • w, x.2.2)

variable {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {ζ : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin 2)}

/-- The cut-off shear is smooth in the time and the point. -/
theorem contDiff_coreShear (hχ : ContDiff ℝ ∞ χ) (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (coreShear χ ζ w) := by
  unfold coreShear
  refine ContDiff.prodMk ?_ (contDiff_snd.comp contDiff_snd)
  refine (contDiff_fst.comp contDiff_snd).add (ContDiff.fun_smul ?_ contDiff_const)
  exact ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (hζ.comp (contDiff_snd.comp contDiff_snd))).mul (hχ.comp (contDiff_fst.comp contDiff_snd))

/-- At the time `0` the cut-off shear is the identity. -/
theorem coreShear_zero (q : EuclideanSpace ℝ (Fin 2) × ℝ) : coreShear χ ζ w (0, q) = q := by
  simp [coreShear, Real.smoothTransition.zero]

/-- The cut-off shear fixes the points at which one of the two cut-off functions vanishes. -/
theorem coreShear_of_eq_zero {u : ℝ} {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : χ q.1 = 0 ∨ ζ q.2 = 0) : coreShear χ ζ w (u, q) = q := by
  rcases h with h | h <;> simp [coreShear, h]

/-- The coefficient of a cut-off shear is bounded by a bound of the cut-off of the heights. -/
theorem abs_smoothTransition_mul_apply_le {B : ℝ} (hζ : ∀ z, |ζ z| ≤ B) (u z : ℝ) :
    |Real.smoothTransition u * ζ z| ≤ B := by
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
  calc Real.smoothTransition u * |ζ z| ≤ 1 * B :=
        mul_le_mul (Real.smoothTransition.le_one u) (hζ z) (abs_nonneg _) zero_le_one
    _ = B := one_mul B

/-- For a small vector `w` the cut-off shear is injective at every time. -/
theorem injective_coreShear {K : NNReal} {B : ℝ} (hχ : LipschitzWith K χ)
    (hζ : ∀ z, |ζ z| ≤ B) (hw : B * K * ‖w‖ < 1) (u : ℝ) :
    Function.Injective fun q => coreShear χ ζ w (u, q) := by
  rintro ⟨p, z⟩ ⟨p', z'⟩ h
  simp only [coreShear, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hB : 0 ≤ B := (abs_nonneg _).trans (hζ z)
  have hρ : |Real.smoothTransition u * ζ z| ≤ B := abs_smoothTransition_mul_apply_le hζ u z
  have h2 : p - p' = (Real.smoothTransition u * ζ z * (χ p' - χ p)) • w := by
    have : p - p' = (Real.smoothTransition u * ζ z * χ p') • w -
        (Real.smoothTransition u * ζ z * χ p) • w := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact h1.trans (add_comm _ _)
    rw [this, ← sub_smul]
    ring_nf
  have h3 : ‖p - p'‖ ≤ B * K * ‖w‖ * ‖p - p'‖ := by
    have h4 : |χ p' - χ p| ≤ K * ‖p - p'‖ := by
      have := hχ.dist_le_mul p' p
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at this
      exact this
    calc ‖p - p'‖ = |Real.smoothTransition u * ζ z * (χ p' - χ p)| * ‖w‖ := by
          rw [h2, norm_smul, Real.norm_eq_abs]
      _ = |Real.smoothTransition u * ζ z| * |χ p' - χ p| * ‖w‖ := by rw [abs_mul]
      _ ≤ B * (K * ‖p - p'‖) * ‖w‖ := by
          gcongr
      _ = B * K * ‖w‖ * ‖p - p'‖ := by ring
  have h5 : ‖p - p'‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖p - p'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  have : p = p' := sub_eq_zero.1 (norm_eq_zero.1 h5)
  rw [this]

/-- For a small vector `w` the differential of the cut-off shear is invertible at every point. -/
theorem bijective_fderiv_coreShear {K : NNReal} {B : ℝ} (hχ : LipschitzWith K χ)
    (hχd : Differentiable ℝ χ) (hζd : Differentiable ℝ ζ)
    (hζ : ∀ z, |ζ z| ≤ B) (hw : B * K * ‖w‖ < 1) (u : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    Function.Bijective (fderiv ℝ (fun q => coreShear χ ζ w (u, q)) q) := by
  set ρ := Real.smoothTransition u with hρdef
  have hB : 0 ≤ B := (abs_nonneg _).trans (hζ q.2)
  have hρB : |ρ * ζ q.2| ≤ B := abs_smoothTransition_mul_apply_le hζ u q.2
  -- the derivative of the coefficient
  let G' : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (ρ * ζ q.2) • (fderiv ℝ χ q.1).comp (ContinuousLinearMap.fst ℝ _ _) +
      χ q.1 • (ρ • (fderiv ℝ ζ q.2).comp (ContinuousLinearMap.snd ℝ _ _))
  have hG : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => ρ * ζ q.2 * χ q.1) G' q := by
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => ρ * ζ q.2)
        (ρ • (fderiv ℝ ζ q.2).comp (ContinuousLinearMap.snd ℝ _ _)) q :=
      ((hζd q.2).hasFDerivAt.comp q hasFDerivAt_snd).const_mul ρ
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => χ q.1)
        ((fderiv ℝ χ q.1).comp (ContinuousLinearMap.fst ℝ _ _)) q :=
      (hχd q.1).hasFDerivAt.comp q hasFDerivAt_fst
    exact h1.mul h2
  have hf : HasFDerivAt (fun q => coreShear χ ζ w (u, q))
      ((ContinuousLinearMap.fst ℝ _ _ + G'.smulRight w).prod (ContinuousLinearMap.snd ℝ _ _))
      q := by
    unfold coreShear
    exact (hasFDerivAt_fst.add (hG.smul_const w)).prodMk hasFDerivAt_snd
  rw [hf.fderiv]
  have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ +
      G'.smulRight w).prod (ContinuousLinearMap.snd ℝ _ _)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨d₁, d₂⟩ hd
    simp only [ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, Prod.mk_eq_zero] at hd
    obtain ⟨h1, rfl⟩ := hd
    have hG0 : G' (d₁, 0) = ρ * ζ q.2 * fderiv ℝ χ q.1 d₁ := by
      simp [G']
    rw [hG0] at h1
    have h2 : d₁ = -((ρ * ζ q.2 * fderiv ℝ χ q.1 d₁) • w) := eq_neg_of_add_eq_zero_left h1
    have h3 : ‖fderiv ℝ χ q.1 d₁‖ ≤ K * ‖d₁‖ :=
      ((fderiv ℝ χ q.1).le_opNorm d₁).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hχ) (norm_nonneg _))
    have h4 : ‖d₁‖ ≤ B * K * ‖w‖ * ‖d₁‖ := by
      calc ‖d₁‖ = |ρ * ζ q.2| * ‖fderiv ℝ χ q.1 d₁‖ * ‖w‖ := by
            conv_lhs => rw [h2]
            rw [norm_neg, norm_smul, norm_mul, Real.norm_eq_abs]
        _ ≤ B * (K * ‖d₁‖) * ‖w‖ := by gcongr
        _ = B * K * ‖w‖ * ‖d₁‖ := by ring
    have h5 : ‖d₁‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖d₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    rw [norm_eq_zero.1 h5]
    rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ +
      G'.smulRight w).prod (ContinuousLinearMap.snd ℝ _ _) :
        EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) :
        EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ))).1 hinj⟩

/-! ### Barycentric coordinates of a displaced point -/

/-- The linear parts of the three barycentric coordinates of the plane, at the vector `w`. -/
def baryLin (w : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![-(w 0 + w 1), w 0, w 1]

/-- The barycentric coordinates are affine functions of the point of the plane. -/
theorem planeToTriangle_add_smul (p w : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (i : Fin 3) :
    planeToTriangle (p + s • w) i = planeToTriangle p i + s * baryLin w i := by
  fin_cases i
  · change 1 - (p + s • w) 0 - (p + s • w) 1 = 1 - p 0 - p 1 + s * -(w 0 + w 1)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · change (p + s • w) 0 = p 0 + s * w 0
    simp
  · change (p + s • w) 1 = p 1 + s * w 1
    simp

/-- The linear parts of the barycentric coordinates are bounded by the sum of the absolute
values of the two coordinates of the vector. -/
theorem abs_baryLin_le (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    |baryLin w i| ≤ |w 0| + |w 1| := by
  fin_cases i
  · change |-(w 0 + w 1)| ≤ |w 0| + |w 1|
    rw [abs_neg]
    exact abs_add_le _ _
  · change |w 0| ≤ |w 0| + |w 1|
    linarith [abs_nonneg (w 1)]
  · change |w 1| ≤ |w 0| + |w 1|
    linarith [abs_nonneg (w 0)]

/-- A displacement moves each barycentric coordinate by at most the size of the displacement. -/
theorem abs_planeToTriangle_add_smul_sub_le (p w : EuclideanSpace ℝ (Fin 2)) {s η : ℝ}
    (hs : |s| * (|w 0| + |w 1|) ≤ η) (i : Fin 3) :
    |planeToTriangle (p + s • w) i - planeToTriangle p i| ≤ η := by
  rw [planeToTriangle_add_smul, add_sub_cancel_left, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_baryLin_le w i) (abs_nonneg s)).trans hs

/-! ### Cut-off functions -/

/-- A smooth cut-off function of the plane triangle: it takes its values in `[0, 1]`, vanishes
where a barycentric coordinate is at most `d / 4` and is `1` where all of them are at least
`d / 2`; its support is compact. -/
theorem exists_triangleCutoff {d : ℝ} (hd : 0 < d) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ i, planeToTriangle p i ≤ d / 4) → χ p = 0) ∧
      (∀ p, (∀ i, d / 2 ≤ planeToTriangle p i) → χ p = 1) ∧ HasCompactSupport χ := by
  set θ : ℝ → ℝ := fun u => Real.smoothTransition (4 * u / d - 1) with hθ
  have hθs : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const d).sub
      contDiff_const)
  have hθ01 : ∀ u, θ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθ0 : ∀ u, u ≤ d / 4 → θ u = 0 := fun u hu => by
    apply Real.smoothTransition.zero_of_nonpos
    have : 4 * u / d ≤ 1 := by
      rw [div_le_one hd]
      linarith
    linarith
  have hθ1 : ∀ u, d / 2 ≤ u → θ u = 1 := fun u hu => by
    apply Real.smoothTransition.one_of_one_le
    have : 2 ≤ 4 * u / d := by
      rw [le_div_iff₀ hd]
      linarith
    linarith
  refine ⟨fun p => θ (planeToTriangle p 0) * θ (planeToTriangle p 1) * θ (planeToTriangle p 2),
    ?_, fun p => ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => planeToTriangle p 0 := by
      change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => 1 - p 0 - p 1
      fun_prop
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => planeToTriangle p 1 := by
      change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 0
      fun_prop
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => planeToTriangle p 2 := by
      change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 1
      fun_prop
    exact ((hθs.comp h0).mul (hθs.comp h1)).mul (hθs.comp h2)
  · have a := hθ01 (planeToTriangle p 0)
    have b := hθ01 (planeToTriangle p 1)
    have c := hθ01 (planeToTriangle p 2)
    exact ⟨mul_nonneg (mul_nonneg a.1 b.1) c.1,
      mul_le_one₀ (mul_le_one₀ a.2 b.1 b.2) c.1 c.2⟩
  · obtain ⟨i, hi⟩ := hp
    have h := hθ0 _ hi
    fin_cases i
    · change θ (planeToTriangle p 0) = 0 at h
      simp [h]
    · change θ (planeToTriangle p 1) = 0 at h
      simp [h]
    · change θ (planeToTriangle p 2) = 0 at h
      simp [h]
  · simp [hθ1 _ (hp 0), hθ1 _ (hp 1), hθ1 _ (hp 2)]
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
      fun p hp => ?_
    by_contra hne
    apply hp
    have h1 : d / 4 < planeToTriangle p 1 := by
      by_contra h
      exact hne (by simp [hθ0 _ (not_lt.1 h)])
    have h2 : d / 4 < planeToTriangle p 2 := by
      by_contra h
      exact hne (by simp [hθ0 _ (not_lt.1 h)])
    have h0 : d / 4 < planeToTriangle p 0 := by
      by_contra h
      exact hne (by simp [hθ0 _ (not_lt.1 h)])
    rw [planeToTriangle_apply_one] at h1
    rw [planeToTriangle_apply_two] at h2
    rw [planeToTriangle_apply_zero] at h0
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h3 : Real.sqrt (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) ≤ Real.sqrt 4 := by
      apply Real.sqrt_le_sqrt
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    linarith

/-- A smooth cut-off of the heights: a bounded function with compact support which is the
identity on `[-Z, Z]`. -/
theorem exists_heightCutoff {Z : ℝ} (hZ : 0 < Z) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ z, |z| ≤ Z → ζ z = z) ∧ (∀ z, |ζ z| ≤ 2 * Z) ∧
      ∀ z, 2 * Z ≤ |z| → ζ z = 0 := by
  have hb0 : ∀ z : ℝ, 2 * Z ≤ |z| → Real.smoothTransition ((4 - (z / Z) ^ 2) / 3) = 0 := by
    intro z hz
    apply Real.smoothTransition.zero_of_nonpos
    have h1 : 2 ≤ |z / Z| := by
      rw [abs_div, abs_of_pos hZ, le_div_iff₀ hZ]
      exact hz
    have h2 : (4 : ℝ) ≤ (z / Z) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith
  refine ⟨fun z => z * Real.smoothTransition ((4 - (z / Z) ^ 2) / 3), ?_, fun z hz => ?_,
    fun z => ?_, fun z hz => ?_⟩
  · exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.div_const Z).pow 2)).div_const 3))
  · have h1 : |z / Z| ≤ 1 := by
      rw [abs_div, abs_of_pos hZ, div_le_one hZ]
      exact hz
    have h2 : (z / Z) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (z / Z)]
    have h3 : Real.smoothTransition ((4 - (z / Z) ^ 2) / 3) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    show z * Real.smoothTransition ((4 - (z / Z) ^ 2) / 3) = z
    rw [h3, mul_one]
  · show |z * Real.smoothTransition ((4 - (z / Z) ^ 2) / 3)| ≤ 2 * Z
    rcases le_total (2 * Z) |z| with h | h
    · simp only [hb0 z h, mul_zero, abs_zero]
      linarith
    · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc |z| * Real.smoothTransition ((4 - (z / Z) ^ 2) / 3) ≤ 2 * Z * 1 :=
            mul_le_mul h (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
              (by linarith)
        _ = 2 * Z := mul_one _
  · show z * Real.smoothTransition ((4 - (z / Z) ^ 2) / 3) = 0
    rw [hb0 z hz, mul_zero]

/-! ### The diffeotopy -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The cut-off shear is an interior diffeotopy.**  In global plane coordinates of a surface
over the plane triangle, the cut-off shears along a small vector `w`, for a cut-off function
`χ` of the triangle that vanishes near its sides and a bounded cut-off `ζ` of the heights with
bounded support, are the plane form of an interior diffeotopy of the thickened surface. -/
theorem IsPlaneCoordinates.exists_isInteriorDiffeotopy_coreShear [T2Space S]
    {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hc : IsPlaneCoordinates openPlaneTriangle (planeToTriangle ⁻¹' idealTriangle) par pl)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {ζ : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin 2)} {K : NNReal}
    {B R d : ℝ} (hd : 0 < d) (hχ : ContDiff ℝ ∞ χ) (hχL : LipschitzWith K χ)
    (hχ01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ p, (∃ i, planeToTriangle p i ≤ d / 4) → χ p = 0) (hζ : ContDiff ℝ ∞ ζ)
    (hζB : ∀ z, |ζ z| ≤ B) (hζ0 : ∀ z, R ≤ |z| → ζ z = 0) (hw : B * K * ‖w‖ < 1)
    (hwd : B * (|w 0| + |w 1|) < d / 4) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      ∀ (u : ℝ) (y : S) (z : ℝ),
        Φ u (y, z) = (par (pl y + (Real.smoothTransition u * ζ z * χ (pl y)) • w), z) := by
  classical
  set q : EuclideanSpace ℝ (Fin 2) × ℝ → S × ℝ := fun x => (par x.1, x.2) with hq
  set W : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := openPlaneTriangle ×ˢ univ with hW
  have hWo : IsOpen W := isOpen_openPlaneTriangle.prod isOpen_univ
  have hKD : openPlaneTriangle ⊆ planeToTriangle ⁻¹' idealTriangle := hc.subset
  have hinj : InjOn q W := by
    rintro ⟨p, z⟩ ⟨hp, -⟩ ⟨p', z'⟩ ⟨hp', -⟩ h
    simp only [hq, Prod.mk.injEq] at h
    have h1 : p = p' := by
      rw [← hc.pl_par p (hKD hp), ← hc.pl_par p' (hKD hp'), h.1]
    rw [h1, h.2]
  -- the parametrisation is a local diffeomorphism
  have hqloc : ∀ x ∈ W,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ q x := by
    intro x hx
    have htarget : IsOpen {y : S × ℝ | pl y.1 ∈ openPlaneTriangle} :=
      isOpen_openPlaneTriangle.preimage (hc.contMDiff_pl.continuous.comp continuous_fst)
    refine ⟨{ toFun := q
              invFun := fun y => (pl y.1, y.2)
              source := W
              target := {y : S × ℝ | pl y.1 ∈ openPlaneTriangle}
              map_source' := ?_
              map_target' := ?_
              left_inv' := ?_
              right_inv' := ?_
              open_source := hWo
              open_target := htarget
              contMDiffOn_toFun := ?_
              contMDiffOn_invFun := ?_ }, hx, fun _ _ => rfl⟩
    · rintro ⟨p, z⟩ ⟨hp, -⟩
      show pl (par p) ∈ openPlaneTriangle
      rw [hc.pl_par p (hKD hp)]
      exact hp
    · rintro ⟨y, z⟩ hy
      exact ⟨hy, mem_univ _⟩
    · rintro ⟨p, z⟩ ⟨hp, -⟩
      show (pl (par p), z) = (p, z)
      rw [hc.pl_par p (hKD hp)]
    · rintro ⟨y, z⟩ -
      show (par (pl y), z) = (y, z)
      rw [hc.par_pl]
    · have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 2) ∞
          (fun x : EuclideanSpace ℝ (Fin 2) × ℝ => par x.1) W :=
        hc.contMDiffOn_par.comp contDiff_fst.contMDiff.contMDiffOn fun x hx => hKD hx.1
      exact h1.prodMk contDiff_snd.contMDiff.contMDiffOn
    · have h1 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
          fun y : S × ℝ => (pl y.1, y.2) :=
        (hc.contMDiff_pl.comp contMDiff_fst).prodMk_space contMDiff_snd
      exact h1.contMDiffOn
  -- the support of the shears
  set C : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩
      {p | ∀ i, d / 4 ≤ planeToTriangle p i}) ×ˢ Icc (-R) R with hC
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 2) | ∀ i, d / 4 ≤ planeToTriangle p i} := by
    have : {p : EuclideanSpace ℝ (Fin 2) | ∀ i, d / 4 ≤ planeToTriangle p i} =
        ⋂ i : Fin 3, {p | d / 4 ≤ planeToTriangle p i} := by
      ext p
      simp
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_apply i).comp continuous_planeToTriangle)
  have hCc : IsCompact C :=
    ((isCompact_closedBall _ _).inter_right hclosed).prod isCompact_Icc
  have hCW : C ⊆ W := fun x hx => ⟨fun i => lt_of_lt_of_le (by linarith) (hx.1.2 i), mem_univ _⟩
  have hball : ∀ p : EuclideanSpace ℝ (Fin 2), (∀ i, d / 4 ≤ planeToTriangle p i) →
      p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro p hp
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    rw [planeToTriangle_apply_one] at h1
    rw [planeToTriangle_apply_two] at h2
    rw [planeToTriangle_apply_zero] at h0
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h3 : Real.sqrt (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) ≤ Real.sqrt 4 := by
      apply Real.sqrt_le_sqrt
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    linarith
  have hid : ∀ v, ∀ x ∉ C, coreShear χ ζ w (v, x) = x := by
    intro v x hx
    apply coreShear_of_eq_zero
    by_contra hne
    rw [not_or] at hne
    apply hx
    have h1 : ∀ i, d / 4 ≤ planeToTriangle x.1 i := by
      intro i
      by_contra hi
      exact hne.1 (hχ0 _ ⟨i, (not_le.1 hi).le⟩)
    refine ⟨⟨hball _ h1, h1⟩, abs_le.1 ?_⟩
    by_contra hR
    exact hne.2 (hζ0 _ (not_le.1 hR).le)
  have hmaps : ∀ v, ∀ x ∈ W, coreShear χ ζ w (v, x) ∈ W := by
    rintro v ⟨p, z⟩ ⟨hp, -⟩
    refine ⟨?_, mem_univ _⟩
    show p + (Real.smoothTransition v * ζ z * χ p) • w ∈ openPlaneTriangle
    by_cases hχp : χ p = 0
    · rw [hχp, mul_zero, zero_smul, add_zero]
      exact hp
    · have h1 : ∀ i, d / 4 < planeToTriangle p i := by
        intro i
        by_contra hi
        exact hχp (hχ0 _ ⟨i, not_lt.1 hi⟩)
      intro i
      show 0 < planeToTriangle (p + (Real.smoothTransition v * ζ z * χ p) • w) i
      have h2 : |Real.smoothTransition v * ζ z * χ p| * (|w 0| + |w 1|) ≤
          B * (|w 0| + |w 1|) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [abs_mul, abs_of_nonneg (hχ01 p).1]
        calc |Real.smoothTransition v * ζ z| * χ p ≤ B * 1 :=
              mul_le_mul (abs_smoothTransition_mul_apply_le hζB v z) (hχ01 p).2 (hχ01 p).1
                ((abs_nonneg _).trans (hζB z))
          _ = B := mul_one B
      have h3 := abs_planeToTriangle_add_smul_sub_le p w h2 i
      have h4 := (abs_le.1 h3).1
      linarith [h1 i]
  have hΦ := isInteriorDiffeotopy_implantOn (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) hWo hqloc hinj hCc hCW
    (contDiff_coreShear hχ hζ) hid hmaps coreShear_zero
    (fun v _ => injective_coreShear hχL hζB hw v) (fun v _ x => by
      have hv : ContDiff ℝ ∞ fun x => coreShear χ ζ w (v, x) :=
        (contDiff_coreShear hχ hζ).comp (contDiff_const.prodMk contDiff_id)
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun y => hv.contMDiff.contMDiffAt) ?_
      rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_coreShear hχL (hχ.differentiable (by simp))
        (hζ.differentiable (by simp)) hζB hw v x)
  refine ⟨_, hΦ, fun u y z => ?_⟩
  by_cases hy : pl y ∈ openPlaneTriangle
  · have h1 : ((y, z) : S × ℝ) = q (pl y, z) := by
      simp only [hq, hc.par_pl]
    have h2 := Manifold.implantOn_apply hinj (fun x => coreShear χ ζ w (u, x))
      (show ((pl y, z) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ W from ⟨hy, mem_univ _⟩)
    rw [← h1] at h2
    exact h2
  · have h1 : ((y, z) : S × ℝ) ∉ q '' W := by
      rintro ⟨⟨p, z'⟩, ⟨hp, -⟩, h⟩
      simp only [hq, Prod.mk.injEq] at h
      apply hy
      rw [← h.1, hc.pl_par p (hKD hp)]
      exact hp
    have h2 : χ (pl y) = 0 := by
      apply hχ0
      by_contra hne
      push Not at hne
      exact hy fun i => lt_trans (by linarith) (hne i)
    show Manifold.implantOn q W (fun x => coreShear χ ζ w (u, x)) (y, z) = _
    rw [Manifold.implantOn_of_notMem _ h1, h2, mul_zero, zero_smul, add_zero, hc.par_pl]

end Skein
