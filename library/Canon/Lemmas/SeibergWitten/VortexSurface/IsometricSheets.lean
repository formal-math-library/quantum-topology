/-
Parts of a holomorphic curve on which lengths are those of the plane.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveArea
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.TangentModes

/-!
# Isometric parts of a curve

On some parts of a holomorphic curve the lengths are those of the plane, up to a constant factor.
Then coordinates on this part keep the norms in mean square, with a bound that does not depend on
the curve.

## Main definitions

* `SeibergWitten.VortexSurface.IsIsometricSheet`: such parts of a curve.

## Main results

* `SeibergWitten.VortexSurface.IsCurveChart.subset`: a part of a chart, with its own bound.
* `SeibergWitten.VortexSurface.norm_derivMap_eq`: the derivative of a normal section keeps the
  length of the vectors orthogonal to its zeros.
* `SeibergWitten.VortexSurface.IsIsometricSheet.isCurveChart`: **the chart has the bound four**.
-/

open Complex MeasureTheory SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

open Quaternion

variable {V x y : ℍ[ℝ]} (h0 : V.re = 0) (hV : V * V = -1)
include h0 hV

private theorem sum_sq_eq_one : V.imI ^ 2 + V.imJ ^ 2 + V.imK ^ 2 = 1 := by
  have h1 := congrArg QuaternionAlgebra.re hV
  simp only [re_mul, h0, re_neg, re_one] at h1
  linarith

/-- Quaternions that commute with the unit `V` are in the plane of `1` and `V`. -/
private theorem eq_add_smul (h : y + V * y * V = 0) : y = y.re + ⟪V, y⟫ • V := by
  have h1 := sum_sq_eq_one h0 hV
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul, imK_mul, h0, imI_zero, imJ_zero,
    imK_zero] at h2 h3 h4
  rw [inner_def]
  ext
  · simp [h0]
  · simp [h0]
    linear_combination (1 / 2) * h2 - (1 / 2) * y.imI * h1
  · simp [h0]
    linear_combination (1 / 2) * h3 - (1 / 2) * y.imJ * h1
  · simp [h0]
    linear_combination (1 / 2) * h4 - (1 / 2) * y.imK * h1

/-- Quaternions orthogonal to `1` and the unit `V` anticommute with `V`. -/
private theorem mul_mul_eq_self (h1 : x.re = 0) (h2 : ⟪V, x⟫ = 0) : V * x * V = x := by
  have h3 := sum_sq_eq_one h0 hV
  rw [inner_def] at h2
  simp [h0] at h2
  ext
  · simp [h0, h1]
    ring
  · simp [h0, h1]
    linear_combination x.imI * h3 - 2 * V.imI * h2
  · simp [h0, h1]
    linear_combination x.imJ * h3 - 2 * V.imJ * h2
  · simp [h0, h1]
    linear_combination x.imK * h3 - 2 * V.imK * h2

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The derivative of a normal section keeps the length of the vectors that are orthogonal to its
zeros. -/
theorem norm_derivMap_eq (hS : IsCurveSetting he u v Ω σ P B d foot R) {p : ℝ × Y} (hp : p ∈ Ω)
    (h0 : σ p.1 p.2 = 0) {h h' x : ℍ[ℝ]} (hh : derivMap e σ p h = 0) (hh' : derivMap e σ p h' = 0)
    (hi : LinearIndependent ℝ ![h, h']) (hx : ⟪h, x⟫ = 0) (hx' : ⟪h', x⟫ = 0) :
    ‖derivMap e σ p x‖ = ‖x‖ := by
  have hσ := hS.isNormalSection
  have hn0 := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hh0 : h ≠ 0 := hi.ne_zero 0
  have key := normalVector_derivMap hσ hn0 hn1 hS.contMDiff hS.dotProduct_self h0 hp hh hh0
  have hV := imQ_mul_self_of_dotProduct_self (hS.dotProduct_self p.1 p.2)
  have hV0 : (imQ (v p.1 p.2)).re = 0 := rfl
  set V := imQ (v p.1 p.2)
  have hm (a b : ℍ[ℝ]) : ⟪a * h, b * h⟫ = ‖h‖ ^ 2 * ⟪a, b⟫ := by
    rw [Quaternion.inner_def, star_mul, ← mul_assoc, mul_assoc a, Quaternion.self_mul_star,
      Quaternion.inner_def, ← Quaternion.coe_commutes, mul_assoc, Quaternion.coe_mul_eq_smul,
      Quaternion.re_smul, smul_eq_mul, Quaternion.normSq_eq_norm_mul_self, sq]
  have h1 (a : ℍ[ℝ]) : ∃ b, a * h⁻¹ = b ∧ a = b * h :=
    ⟨_, rfl, (inv_mul_cancel_right₀ hh0 a).symm⟩
  have h2 : ‖h‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hh0)
  obtain ⟨y, hy, hy'⟩ := h1 h'
  obtain ⟨w, hw, hw'⟩ := h1 x
  have h3 := key h'
  have h4 := key x
  rw [hh', normalVector_eq_adjoint, map_zero, hy] at h3
  rw [hw] at h4
  have h5 : y + V * y * V = 0 := by simpa [hh0] using h3.symm
  have h6 := eq_add_smul hV0 hV h5
  have h7 : w.re = 0 := by
    have h7 := hm 1 w
    rw [one_mul, ← hw', hx] at h7
    simpa [Quaternion.inner_def, h2] using h7.symm
  have h8 : ⟪V, w⟫ = 0 := by
    have h8 := hm y w
    rw [← hy', ← hw', hx', eq_comm, mul_eq_zero, or_iff_right h2, h6, inner_add_left,
      real_inner_smul_left] at h8
    have h9 : ⟪(y.re : ℍ[ℝ]), w⟫ = 0 := by simp [Quaternion.inner_def, h7]
    rw [h9, zero_add, mul_eq_zero] at h8
    refine h8.resolve_left fun h10 => ?_
    rw [h10, zero_smul, add_zero] at h6
    have h11 := LinearIndependent.pair_iff.1 hi y.re (-1) (by
      rw [hy', h6]
      simp [Quaternion.coe_mul_eq_smul])
    simp at h11
  rw [mul_mul_eq_self hV0 hV h7 h8, ← two_smul ℝ, smul_mul_assoc, ← hw', smul_smul] at h4
  rw [← hσ.norm_normalVector h0 hp (hσ.imQ_mul_derivMap hn0 hS.contMDiff h0 _), h4]
  norm_num

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a section is zero along a surface of zeros. -/
theorem derivMap_eq_zero
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {F : ℂ → ℝ × Y}
    {z a : ℂ} {h : ℍ[ℝ]} (hF : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z)
    (h0 : ∀ᶠ z in 𝓝 z, σ (F z).1 (F z).2 = 0)
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a = tangentVector e (F z) h) :
    derivMap e σ (F z) h = 0 := by
  have h1 := hσ.mdifferentiableAt (x := F z) (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun z => σ (F z).1 (F z).2) z = 0 :=
    (Filter.EventuallyEq.mfderiv_eq h0).trans (mfderiv_const ..)
  rw [derivMap_apply, pathDeriv_eq_mfderiv_apply h1, ← hh]
  exact (DFunLike.congr_fun (mfderiv_comp z h1 hF) a).symm.trans (DFunLike.congr_fun h2 a)

/-- A part of a curve on which lengths are those of the plane, up to the factor `c`: the derivatives
of the coordinates `F` along `1` and `I` are orthogonal and have the length `c`. The vectors `E z b`
are orthogonal to the curve and have the length of `b`. -/
structure IsIsometricSheet (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (c : ℝ) (V : Set ℂ)
    (F : ℂ → ℝ × Y) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) : Prop where
  isOpen : IsOpen V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F V
  injOn : InjOn F V
  exists_tangent (z : ℂ) (hz : z ∈ V) : ∃ h h' : ℍ[ℝ],
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h ∧
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) h' ∧
    ‖h‖ = c ∧ ‖h'‖ = c ∧ ⟪h, h'⟫ = 0 ∧ ∀ b, ⟪h, E z b⟫ = 0 ∧ ⟪h', E z b⟫ = 0 ∧ ‖E z b‖ = ‖b‖

section Sheet

variable {c K K' : ℝ} {U V : Set ℂ} {F : ℂ → ℝ × Y} {E k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- Orthogonal vectors of the same positive length are independent. -/
private theorem linearIndependent_of_inner_eq_zero {h h' : ℍ[ℝ]} (hc : 0 < c) (hh : ‖h‖ = c)
    (hh' : ‖h'‖ = c) (h0 : ⟪h, h'⟫ = 0) : LinearIndependent ℝ ![h, h'] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have e1 := congrArg (⟪h, ·⟫) hst
  have e2 := congrArg (⟪·, h'⟫) hst
  simp only [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, h0,
    real_inner_self_eq_norm_sq, hh, hh', inner_zero_right, inner_zero_left, mul_zero, add_zero,
    zero_add, mul_eq_zero, pow_eq_zero_iff two_ne_zero, hc.ne', or_false] at e1 e2
  exact ⟨e1, e2⟩

/-- On an isometric part of a curve functions have the length of the normal vectors. -/
theorem IsIsometricSheet.norm_derivMap (hF : IsIsometricSheet e c V F E) (hc : 0 < c)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hp : ∀ z ∈ V, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z : ℂ} (hz : z ∈ V) (b : ℂ) :
    ‖derivMap e σ (F z) (E z b)‖ = ‖b‖ := by
  obtain ⟨h, h', h1, h2, h3, h4, h5, h6⟩ := hF.exists_tangent z hz
  obtain ⟨h7, h8, h9⟩ := h6 b
  have h10 := (hF.contMDiffOn.contMDiffAt (hF.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have h11 : ∀ᶠ z in 𝓝 z, σ (F z).1 (F z).2 = 0 :=
    (hF.isOpen.eventually_mem hz).mono fun z hz => (hp z hz).2
  rw [norm_derivMap_eq hS (interior_subset (hp z hz).1) (hp z hz).2
    (derivMap_eq_zero hS.isNormalSection.contMDiff h10 h11 h1)
    (derivMap_eq_zero hS.isNormalSection.contMDiff h10 h11 h2)
    (linearIndependent_of_inner_eq_zero hc h3 h4 h5) h7 h8, h9]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **A part of a chart**, with its own bound. -/
theorem IsCurveChart.subset (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hd : IsRetraction e σ d foot R) (hV : V ⊆ U)
    (h : ∀ φ : ℝ → Y → ℍ[ℝ], (Continuous fun p : ℝ × Y => φ p.1 p.2) → ∀ Q : Set ℂ, IsCompact Q →
      Q ⊆ V → (∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ F '' Q) → ∀ g : ℂ → ℂ,
      ((∀ z ∈ V, φ (F z).1 (F z).2 = k z (g z)) ∨ ∀ z ∈ V, φ (F z).1 (F z).2 = k' z (g z)) →
      curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ K' * ∫ z in V, ‖g z‖ ^ 2 ∧
        ∫ z in V, ‖g z‖ ^ 2 ≤ K' * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2) :
    IsCurveChart he u v σ P B d foot K' V F k k' A A' C where
  exists_field g hg := by
    obtain ⟨η, w, h1, h2, h3, h4, h5, h6⟩ :=
      hF.exists_field g ⟨hg.contDiff, hg.hasCompactSupport, hg.tsupport_subset.trans hV⟩
    exact ⟨η, w, h1, h2, h3, h4, fun z hz => h5 z (hV hz), h6⟩
  curveOperator_eq η hη hηs hηv g z hz := hF.curveOperator_eq η hη hηs hηv g z (hV hz)
  exists_function w hw hc Q hQ hQV hwQ := by
    obtain ⟨f, hf, h1, h2, -⟩ :=
      hF.exists_function_eq_zero hd hQ.isClosed (hQV.trans hV) hw hc hQ le_rfl hwQ
    exact ⟨f, ⟨hf.contDiff, hf.hasCompactSupport, (closure_minimal
      (Function.support_subset_iff'.2 h2) hQ.isClosed).trans hQV⟩, fun z hz => h1 z (hV hz)⟩
  exists_conormal f hf := by
    obtain ⟨w, h1, h2, h3, h4⟩ :=
      hF.exists_conormal f ⟨hf.contDiff, hf.hasCompactSupport, hf.tsupport_subset.trans hV⟩
    exact ⟨w, h1, h2, fun z hz => h3 z (hV hz), h4⟩
  curveIntegral_le φ hφ Q hQ hQV hφQ g hg := h φ hφ Q hQ hQV hφQ g hg

variable [T2Space Y] [CompactSpace Y]

/-- The integral over an isometric part of a curve. -/
theorem IsIsometricSheet.curveIntegral_eq (hF : IsIsometricSheet e c V F E) (hc : 0 < c)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hp : ∀ z ∈ V, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {f : ℝ → Y → ℝ}
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {Q : Set ℂ} (hQ : IsCompact Q) (hQV : Q ⊆ V)
    (h0 : ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ F '' Q) :
    curveIntegral e σ foot f = c ^ 2 * ∫ z in V, f (F z).1 (F z).2 := by
  choose! h h' h1 h2 h3 h4 h5 h6 using hF.exists_tangent
  have h7 : ∫ z in V, f (F z).1 (F z).2 = ∫ z in Q, f (F z).1 (F z).2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hF.isOpen.measurableSet hQV
      fun z hz => ?_
    by_contra h7
    obtain ⟨w, hw, h8⟩ := h0 _ _ (hp z hz.1).2 h7
    exact hz.2 (hF.injOn (hQV hw) hz.1 h8 ▸ hw)
  rw [h7, curveIntegral_eq_integral hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hF.isOpen hQ hQV
    hF.contMDiffOn hF.injOn hp (fun z hz => ⟨h1 z hz, h2 z hz,
      linearIndependent_of_inner_eq_zero hc (h3 z hz) (h4 z hz) (h5 z hz)⟩) hf h0,
    ← integral_const_mul]
  refine setIntegral_congr_fun hQ.measurableSet fun z hz => ?_
  rw [h3 z (hQV hz), h4 z (hQV hz), h5 z (hQV hz), zero_pow two_ne_zero, sub_zero,
    Real.sqrt_mul_self (sq_nonneg _), mul_comm]

/-- **An isometric part of a curve** has coordinates with the bound four. -/
theorem IsIsometricSheet.isCurveChart (hF : IsIsometricSheet e c V F E) (hc : c ∈ Icc (1 / 2) 1)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hp : ∀ z ∈ V, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0)
    (h : IsCurveChart he u v σ P B d foot K U F (fun z => (derivMap e σ (F z)).comp (E z)) k' A A'
      C) (hV : V ⊆ U) (hk' : ∀ z ∈ V, ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
        h * k' z b = -(imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z b))) :
    IsCurveChart he u v σ P B d foot 4 V F (fun z => (derivMap e σ (F z)).comp (E z)) k' A A'
      C := by
  have hc0 : 0 < c := one_half_pos.trans_le hc.1
  refine h.subset hS.isRetraction hV fun φ hφ Q hQ hQV hφQ g hg => ?_
  rw [hF.curveIntegral_eq hc0 hS hp (f := fun t y => ‖φ t y‖ ^ 2) (hφ.norm.pow 2) hQ hQV
    fun t y h0 h1 => hφQ t y h0 fun h2 => h1 (by rw [h2, norm_zero, zero_pow two_ne_zero])]
  have h2 : 0 ≤ ∫ z in V, ‖φ (F z).1 (F z).2‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h3 : 1 ≤ 4 * c ^ 2 := by nlinarith [hc.1]
  have h4 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc.2
  have h5 (z : ℂ) (hz : z ∈ V) (b : ℂ) : c * ‖k' z b‖ = ‖b‖ := by
    obtain ⟨w, w', h5, -, h6, -⟩ := hF.exists_tangent z hz
    have h7 := congrArg norm (hk' z hz b w h5)
    rwa [norm_mul, norm_neg, norm_mul, norm_imQ (hS.dotProduct_self _ _), one_mul, h6,
      hF.norm_derivMap hc0 hS hp hz] at h7
  rcases hg with hg | hg
  · rw [setIntegral_congr_fun hF.isOpen.measurableSet fun z hz =>
      show ‖g z‖ ^ 2 = ‖φ (F z).1 (F z).2‖ ^ 2 by
        rw [hg z hz, ← hF.norm_derivMap hc0 hS hp hz]; rfl]
    constructor <;> nlinarith
  · rw [setIntegral_congr_fun hF.isOpen.measurableSet fun z hz =>
      show ‖g z‖ ^ 2 = c ^ 2 * ‖φ (F z).1 (F z).2‖ ^ 2 by rw [hg z hz, ← h5 z hz, mul_pow],
      integral_const_mul]
    constructor <;> nlinarith

end Sheet

end SeibergWitten.VortexSurface
