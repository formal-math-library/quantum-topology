/-
Conormal spinors in conformal coordinates of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts

/-!
# Conformal coordinates

Where the linearised equation of a holomorphic curve begins like `I ∂₁ ± ∂_I`, the coordinates are
conformal. There the density of the area is the square of the length of a tangent vector, and
products with conormal spinors are given by products in the plane.

## Main results

* `SeibergWitten.VortexSurface.IsSurfaceChart.imQ_mul_eq`: the coordinates are conformal.
* `SeibergWitten.VortexSurface.IsSurfaceChart.sqrt_eq_norm_sq`: the density of the area.
* `SeibergWitten.VortexSurface.IsSurfaceChart.exists_norm_mul_eq`: norms of normal vectors.
* `SeibergWitten.VortexSurface.IsSurfaceChart.inner_mul_eq`: products with conormal spinors.
* `SeibergWitten.VortexSurface.IsSurfaceChart.exists_isCurveChart_of_conformal`: the linearised
  equation and the lengths of its terms.
-/

open Complex SeibergWitten.LargeField SeibergWitten.VortexPosition Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Norms of sums of vectors in the complex line of a unit field and in another complex line. -/
private theorem norm_eq_and_exists {V : ℍ[ℝ]} (hV : V * V = -1) (hVs : star V = -V) (h : ℍ[ℝ])
    (a b : ℂ) : ‖(b.re : ℍ[ℝ]) + b.im • V‖ = ‖b‖ ∧ (b ≠ 0 → ∃ c : ℂ,
      ‖((a.re : ℍ[ℝ]) + a.im • V) * h + (b.re + b.im • V)‖ * ‖h‖ =
        ‖b‖ * ‖h + c.re + c.im • V‖) := by
  let φ := Complex.liftAux V hV
  have hφ (z : ℂ) : (z.re : ℍ[ℝ]) + z.im • V = φ z := (Complex.liftAux_apply V hV z).symm
  have hs (z : ℂ) : star (φ z) = φ (starRingEnd ℂ z) := by
    rw [← hφ, ← hφ, star_add, Quaternion.star_smul, hVs]
    simp
  have hr (r : ℝ) : φ r = (r : ℍ[ℝ]) := by rw [← hφ, ofReal_re, ofReal_im, zero_smul, add_zero]
  have hn (z : ℂ) : ‖φ z‖ = ‖z‖ := by
    have h1 : φ z * star (φ z) = φ ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hs, ← map_mul, mul_conj, normSq_eq_norm_sq]
    rw [hr, Quaternion.self_mul_star, Quaternion.coe_inj, Quaternion.normSq_eq_norm_mul_self,
      ← sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  refine ⟨hφ b ▸ hn b, fun hb => ⟨(‖h‖ ^ 2 : ℝ) * starRingEnd ℂ (a / b), ?_⟩⟩
  have h1 : h * star h = φ (‖h‖ ^ 2 : ℝ) := by
    rw [hr, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h2 : star ((φ a * h + φ b) * star h) =
      (h + φ ((‖h‖ ^ 2 : ℝ) * starRingEnd ℂ (a / b))) * star (φ b) := by
    rw [star_mul, star_star, star_add, star_mul, mul_add, ← mul_assoc, h1, hs, hs, add_mul,
      ← map_mul, ← map_mul, mul_assoc, ← map_mul, div_mul_cancel₀ a hb, add_comm]
  have h3 := congrArg norm h2
  rwa [norm_star, norm_mul, norm_mul, norm_star, norm_star, hn, mul_comm _ ‖b‖, ← hφ, ← hφ, ← hφ,
    ← add_assoc h] at h3

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → ℂ →L[ℝ] ℂ}

section

variable (hF : IsSurfaceChart he v K U F E A A' C)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z : ℂ} (hz : z ∈ U)
  (hA : ∀ b, A z b = I * b) {τ : ℝ} (hτ : |τ| = 1) (hA' : ∀ b, A' z b = τ * b) {h h' : ℍ[ℝ]}
  (h1 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h)
  (h2 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) h')

include hF hu hu0 hv hv1 hσ h0 hz hA hA' h1 h2

/-- **The field in conformal coordinates** turns the tangent vectors and the normal vectors. -/
theorem IsSurfaceChart.imQ_mul_eq : imQ (v (F z).1 (F z).2) * h = -τ • h' ∧
    ∀ b, imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z b) =
      -derivMap e σ (F z) (E z (I * b)) := by
  have hp := hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz
  obtain ⟨N, G, J, hG, hzN, hGF⟩ := hF.exists_isComplexChart z hz
  obtain ⟨-, hGz, hGE, hGA, hGA', -⟩ := hGF z hzN
  have hGd := (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hzN)).mdifferentiableAt (by simp)
  set M := surfaceMap he F E z with hM
  set D := derivMap e σ (F z)
  set V := imQ (v (F z).1 (F z).2)
  have hVV (q : ℍ[ℝ]) : V * (V * q) = -q := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 _ _), neg_one_mul]
  have hME (b : ℂ) : M (0, b) = E z b := by
    rw [hM, surfaceMap, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
  -- the almost complex structure in the coordinates
  have hM1 (a : ℂ) : boxQuaternion he G (z, 0) (a, 0) = M (a, 0) := by
    have h3 : F =ᶠ[𝓝 z] G ∘ fun x => (x, 0) := by
      have h4 : ContinuousAt (fun x : ℂ => (x, (0 : ℂ))) z := by fun_prop
      exact (h4.eventually (hG.isOpen.mem_nhds hzN)).mono fun x hx => (hGF x hx).2.1.symm
    have h4 := hGd.hasMFDerivAt.comp z (f := fun x : ℂ => (x, (0 : ℂ)))
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt
    refine injective_tangentVector he (p := G (z, 0)) ?_
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hGd, hGz, ← hF.mfderiv_eq hz,
      (h4.congr_of_eventuallyEq h3).mfderiv]
    rfl
  have hM2 (b : ℂ) : boxQuaternion he G (z, 0) (0, b) = M (0, b) := by
    refine injective_tangentVector he (p := G (z, 0)) ?_
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hGd, hGE, hGz, hME]
  have hMG (a : ℂ × ℂ) : boxQuaternion he G (z, 0) a = M a := by
    have h3 : a = (a.1, 0) + (0, a.2) := by simp
    rw [h3, map_add, map_add, hM1, hM2]
  have hMJ (a : ℂ × ℂ) : M (J (z, 0) a) = V * M a := by
    rw [← hMG, ← hMG, hG.boxQuaternion_apply hzN, hGz]
  set α := (J (z, 0) (1, 0)).1 with hα
  have hkM (a : ℂ × ℂ) : D (M a) = D (E z a.2) := by
    rw [hp.apply_eq, ← hME]
    rfl
  have hki {b b' : ℂ} (hb : D (E z b) = D (E z b')) : b = b' := by
    refine hp.injective_chartNormal ?_
    show D (M (0, b)) = D (M (0, b'))
    rwa [hME, hME]
  have hVk (b : ℂ) : V * D (E z b) = -D (E z (I * b + α.re * b)) := by
    have h3 : (J (z, 0) (0, b)).2 = I * b + α.re * b := by
      have h4 := hA b
      rw [hGA, curveLead] at h4
      simp at h4
      rw [← h4]
      ring
    rw [← h3, ← hkM, hMJ, hp.apply_imQ_mul, neg_neg, hME]
  have hα0 : α.re = 0 := by
    have h3 := hVV (D (E z 1))
    rw [hVk, mul_neg, hVk, neg_neg, ← map_neg, ← map_neg] at h3
    have h4 := congrArg im (hki h3)
    simp at h4
    linarith
  have hα1 : α = -τ * I := by
    have h3 := hA' 1
    rw [hGA', curveTurn] at h3
    simp at h3
    refine Complex.ext (by simp [hα0]) ?_
    have h4 := congrArg re h3
    simp at h4
    simp
    linarith
  have hJ0 : (J (z, 0) (1, 0)).2 = 0 := hki (by
    rw [← hkM, hMJ, hp.apply_imQ_mul, hp.apply_tangent, mul_zero, neg_zero, map_zero, map_zero])
  obtain rfl : h = M (1, 0) := injective_tangentVector he (h1.symm.trans (hF.mfderiv_eq hz 1))
  obtain rfl : h' = M (I, 0) := injective_tangentVector he (h2.symm.trans (hF.mfderiv_eq hz I))
  refine ⟨?_, fun b => by rw [hVk, hα0, ofReal_zero, zero_mul, add_zero]⟩
  rw [← hMJ, ← map_smul]
  refine congrArg M (Prod.ext ?_ ?_)
  · show α = -τ • I
    rw [hα1, real_smul, ofReal_neg]
  · rw [hJ0]
    simp

include hτ

/-- **The density of the area** in conformal coordinates. -/
theorem IsSurfaceChart.sqrt_eq_norm_sq : √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) = ‖h‖ ^ 2 := by
  obtain ⟨hVh, -⟩ := hF.imQ_mul_eq hu hu0 hv hv1 hσ h0 hz hA hA' h1 h2
  have h3 : ‖h'‖ = ‖h‖ := by
    have h3 := congrArg norm hVh
    rw [norm_mul, norm_imQ (hv1 _ _), one_mul, norm_smul, Real.norm_eq_abs, abs_neg, hτ,
      one_mul] at h3
    exact h3.symm
  have h4 : ⟪h, h'⟫ = 0 := by
    have h4 := inner_imQ_mul (v (F z).1 (F z).2) h h
    rw [real_inner_comm, self_eq_neg, hVh, real_inner_smul_right] at h4
    refine (mul_eq_zero.1 h4).resolve_left fun h5 => ?_
    rw [neg_eq_zero.1 h5, abs_zero] at hτ
    exact zero_ne_one hτ
  rw [h3, h4, ← mul_pow, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (by positivity), ← sq]

/-- **Norms of normal vectors** in conformal coordinates, for the frame `1`, `v`. -/
theorem IsSurfaceChart.exists_norm_mul_eq
    (hE : ∀ b, E z b = (b.re : ℍ[ℝ]) + b.im • imQ (v (F z).1 (F z).2)) (b : ℂ) :
    ‖derivMap e σ (F z) (E z b)‖ ≤ ‖b‖ ∧ ∃ c : ℂ, ‖derivMap e σ (F z) (E z b)‖ * ‖h‖ =
      ‖b‖ * ‖h + c.re + c.im • imQ (v (F z).1 (F z).2)‖ := by
  have hp := hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz
  obtain ⟨hVh, -⟩ := hF.imQ_mul_eq hu hu0 hv hv1 hσ h0 hz hA hA' h1 h2
  obtain ⟨a, ha, hab⟩ := hp.exists_chartNormal_eq (hp.imQ_mul (E z b))
  set D := derivMap e σ (F z)
  set V := imQ (v (F z).1 (F z).2)
  have hV := norm_eq_and_exists (imQ_mul_self_of_dotProduct_self (hv1 (F z).1 (F z).2))
    (star_imQ _) h ⟨a.1.re, -τ * a.1.im⟩ b
  have h3 := hp.norm_adjoint (hp.imQ_mul (E z b))
  refine ⟨?_, ?_⟩
  · have h4 : ‖D (E z b)‖ ^ 2 ≤ ‖D (E z b)‖ * ‖E z b‖ := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
      exact (real_inner_le_norm _ _).trans_eq (by rw [h3])
    rw [hE, hV.1, ← hE] at h4
    rcases (norm_nonneg (D (E z b))).eq_or_lt with h5 | h5
    · exact h5 ▸ norm_nonneg b
    · rw [sq] at h4
      exact le_of_mul_le_mul_left h4 h5
  · rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨0, by simp⟩
    obtain ⟨c, hc⟩ := hV.2 hb
    have h4 : a.2 = b := hp.injective_chartNormal (hab.trans (by
      show D (E z b) = D (surfaceMap he F E z (0, b))
      rw [surfaceMap, ContinuousLinearMap.coprod_apply, map_zero, zero_add]))
    have h5 : h' = -τ • (V * h) := by
      rw [hVh, smul_smul, neg_mul_neg, ← abs_mul_abs_self, hτ, one_mul, one_smul]
    have h6 : surfaceMap he F E z a =
        ((a.1.re : ℍ[ℝ]) + (-τ * a.1.im) • V) * h + (b.re + b.im • V) := by
      have h7 : a = a.1.re • ((1 : ℂ), (0 : ℂ)) + a.1.im • (I, 0) + (0, a.2) :=
        Prod.ext (by simp [re_add_im]) (by simp)
      conv_lhs => rw [h7, map_add, map_add, map_smul, map_smul,
        ← injective_tangentVector he (h1.symm.trans (hF.mfderiv_eq hz 1)),
        ← injective_tangentVector he (h2.symm.trans (hF.mfderiv_eq hz I)), h5, h4]
      rw [← hE, add_mul, smul_mul_assoc, Quaternion.coe_mul_eq_smul, smul_smul, mul_comm (-τ),
        surfaceMap, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
    refine ⟨c, ?_⟩
    rw [← hc, ← h3, ← ha, h6]

/-- **Products with conormal spinors** in conformal coordinates. -/
theorem IsSurfaceChart.inner_mul_eq {k' : ℂ →L[ℝ] ℍ[ℝ]}
    (hk' : ∀ b, h * k' b = imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z b)) {W : ℍ[ℝ]} {g : ℂ}
    (hW : ∀ b, ⟪W, k' b⟫ * √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) = ⟪g, b⟫) (b : ℂ) :
    ⟪h * W, derivMap e σ (F z) (E z b)⟫ = ⟪g, I * b⟫ := by
  obtain ⟨-, hVk⟩ := hF.imQ_mul_eq hu hu0 hv hv1 hσ h0 hz hA hA' h1 h2
  have h5 : derivMap e σ (F z) (E z b) = h * k' (I * b) := by
    rw [hk', hVk, ← mul_assoc, I_mul_I, neg_one_mul, map_neg, map_neg, neg_neg]
  have h6 (p q r : ℍ[ℝ]) : ⟪p * q, p * r⟫ = ‖p‖ ^ 2 * ⟪q, r⟫ := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    ring
  rw [← hW, h5, h6, hF.sqrt_eq_norm_sq hu hu0 hv hv1 hσ h0 hz hA hτ hA' h1 h2, mul_comm]

end

/-- **The linearised equation in conformal coordinates** with the frame `1`, `v`, and the lengths of
normal vectors and conormal spinors. -/
theorem IsSurfaceChart.exists_isCurveChart_of_conformal [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hF : IsSurfaceChart he v K U F E A A' C) (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hK : 1 ≤ K) (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0)
    (hA : ∀ z ∈ U, ∀ b, A z b = I * b) {τ : ℝ} (hτ : |τ| = 1) (hA' : ∀ z ∈ U, ∀ b, A' z b = τ * b)
    (hE : ∀ z ∈ U, ∀ b, E z b = (b.re : ℍ[ℝ]) + b.im • imQ (v (F z).1 (F z).2)) :
    ∃ (k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (a : ℂ → ℝ),
      IsCurveChart he u v σ P B d foot (K ^ 6) U F (fun z => (derivMap e σ (F z)).comp (E z)) k' A
        A' C ∧
      IsDualChart he u v σ d foot Ω (K ^ 6) U F (fun z => (derivMap e σ (F z)).comp (E z)) k' a ∧
      ContinuousOn a U ∧ ∀ z ∈ U, ∀ h : ℍ[ℝ],
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
          a z = ‖h‖ ^ 2 ∧ ∀ b, ‖k' z b‖ ^ 2 * a z = ‖derivMap e σ (F z) (E z b)‖ ^ 2 ∧
            ‖derivMap e σ (F z) (E z b)‖ ≤ ‖b‖ ∧ ∃ c : ℂ, ‖derivMap e σ (F z) (E z b)‖ ^ 2 * a z =
              ‖b‖ ^ 2 * ‖h + c.re + c.im • imQ (v (F z).1 (F z).2)‖ ^ 2 := by
  obtain ⟨k', hk, hk'⟩ := hF.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK h0
  obtain ⟨a, ha⟩ := hF.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK h0 hk'
  have ha1 (z : ℂ) (hz : z ∈ U) : a z = ‖surfaceMap he F E z (1, 0)‖ ^ 2 := by
    rw [ha.density_eq z hz _ _ (hF.mfderiv_eq hz 1) (hF.mfderiv_eq hz I)]
    exact hF.sqrt_eq_norm_sq hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
      hS.isNormalSection h0 hz (hA z hz) hτ (hA' z hz) (hF.mfderiv_eq hz 1) (hF.mfderiv_eq hz I)
  refine ⟨k', a, hk, ha, ?_, fun z hz h hh => ?_⟩
  · exact ((hF.contDiffOn_surfaceMap.continuousOn.clm_apply
      continuousOn_const).norm.pow 2).congr ha1
  · have h1 : h = surfaceMap he F E z (1, 0) :=
      injective_tangentVector he (hh.symm.trans (hF.mfderiv_eq hz 1))
    have h2 : a z = ‖h‖ ^ 2 := h1 ▸ ha1 z hz
    refine ⟨h2, fun b => ?_⟩
    obtain ⟨h3, c, hc⟩ := hF.exists_norm_mul_eq hS.contMDiff_field hS.field_ne_zero hS.contMDiff
      hS.dotProduct_self hS.isNormalSection h0 hz (hA z hz) hτ (hA' z hz) hh (hF.mfderiv_eq hz I)
      (hE z hz) b
    refine ⟨?_, h3, c, ?_⟩
    · have h4 := congrArg norm (hk' z hz b h hh)
      rw [norm_mul, norm_mul, norm_imQ (hS.dotProduct_self _ _), one_mul] at h4
      rw [← h4, h2, mul_pow, mul_comm]
    · rw [h2, ← mul_pow, hc, mul_pow]

end SeibergWitten.VortexSurface
