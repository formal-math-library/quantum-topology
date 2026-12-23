/-
Motions of the late zeros of a section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.LateZeros

/-!
# Motions of late zeros

The derivative of a normal section takes normal vectors of the curve to normal spinors, and up to a
factor to conormal ones. If a section comes to rest, then linear families of such spinors at its
late zeros belong to motions of the zeros that have limits.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_lateMotion`
-/

open Filter Manifold SeibergWitten.LargeField Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products of tangent vectors and conormal spinors are in the line bundle. -/
private theorem imQ_mul_mul_of_conormal {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h1 : ∀ h, D (imQ v * h) = -(imQ v * D h))
    (h2 : ∀ w, imQ v * w = w * imQ n → D (D.adjoint w) = w) {θ w : ℍ[ℝ]} (hθ : D θ = 0)
    (hw : ∀ a b : ℍ[ℝ], imQ v * a = a * imQ n → imQ v * b = b * imQ n →
      ⟪w, star (D.adjoint a) * b⟫ = 0) : imQ v * (θ * w) = θ * w * imQ n := by
  obtain ⟨a, ha, ha0⟩ : ∃ a : ℍ[ℝ], imQ v * a = a * imQ n ∧ a ≠ 0 := by
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero v n
    exact ⟨_, imQ_mul_alphaPart hv hn, hq⟩
  set ν := D.adjoint a
  have hν : ν ≠ 0 := fun h => ha0 (by rw [← h2 a ha, show D.adjoint a = 0 from h, map_zero])
  -- `ν * star θ` is orthogonal to the complex structure
  have h3 : imQ v * (ν * star θ) = -(ν * star θ * imQ v) := by
    have h4 : (ν * star θ).re = 0 := by
      rw [← Quaternion.inner_def, ContinuousLinearMap.adjoint_inner_left, hθ, inner_zero_right]
    have h5 : (ν * star (imQ v * θ)).re = 0 := by
      rw [← Quaternion.inner_def, ContinuousLinearMap.adjoint_inner_left, h1, hθ, mul_zero,
        neg_zero, inner_zero_right]
    rw [star_mul, star_imQ, ← mul_assoc] at h5
    generalize ν * star θ = q at h4 h5
    simp only [mul_neg, Quaternion.re_neg, Quaternion.re_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      at h5
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h4] <;>
      first | ring1 | linear_combination -2 * h5
  set c := betaPart v n (θ * w)
  have h4 : imQ v * (ν * star θ * c) = ν * star θ * c * imQ n := by
    rw [← mul_assoc, h3, neg_mul, mul_assoc _ (imQ v), imQ_mul_betaPart hv hn, mul_neg, neg_neg,
      ← mul_assoc]
  have h5 : ‖ν‖ ^ 2 * ⟪θ * w, c⟫ = ⟪w, star ν * (ν * star θ * c)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Quaternion.inner_def, star_mul, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  have h6 : c = 0 := by
    rw [hw a _ ha h4, ← alphaPart_add_betaPart v n (θ * w), inner_add_left,
      inner_alphaPart_betaPart hv hn, zero_add] at h5
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (by positivity))
  rw [← alphaPart_add_betaPart v n (θ * w), show betaPart v n (θ * w) = 0 from h6, add_zero]
  exact imQ_mul_alphaPart hv hn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Normal spinors and conormal ones as values of the derivative of a normal section. -/
theorem IsCurveSetting.apply_adjoint_derivMap (h : IsCurveSetting he u v Ω σ P B d foot R)
    {p : ℝ × Y} (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0) :
    let D := derivMap e σ p
    let θ := 1 - D.adjoint (D 1)
    (∀ w, imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) → D (D.adjoint w) = w) ∧ ∀ w,
      (∀ a b, imQ (v p.1 p.2) * a = a * imQ (direction he u p.2) →
        imQ (v p.1 p.2) * b = b * imQ (direction he u p.2) →
          ⟪w, star (normalVector e σ p.1 p.2 a) * b⟫ = 0) → θ ≠ 0 →
            θ⁻¹ * D (D.adjoint (θ * w)) = w := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have h1 (w) (hw : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2)) :
      derivMap e σ p ((derivMap e σ p).adjoint w) = w := by
    rw [← normalVector_eq_adjoint]
    exact h.isNormalSection.derivMap_normalVector hn h.contMDiff h0 hp hw
  refine ⟨h1, fun w hw hθ => ?_⟩
  have h2 := imQ_mul_mul_of_conormal (h.dotProduct_self _ _) (hn1 _)
    (h.isNormalSection.derivMap_imQ_mul hn hn1 h.contMDiff h.dotProduct_self h0 hp) h1
    (θ := 1 - (derivMap e σ p).adjoint (derivMap e σ p 1))
    (by rw [map_sub, h1 _ (h.isNormalSection.imQ_mul_derivMap hn h.contMDiff h0 1), sub_self])
    fun a b ha hb => normalVector_eq_adjoint (e := e) (σ := σ) p a ▸ hw a b ha hb
  rw [h1 _ h2, inv_mul_cancel_left₀ hθ]

/-- **Motions of late zeros**: if a section comes to rest, and two families `L`, `L'` of normal and
conormal spinors at its late zeros have limits, then they belong to motions that have limits. -/
theorem IsCurveSetting.exists_lateMotion (h : IsCurveSetting he u v Ω σ P B d foot R) {s : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) {ς : ℝ} (hς : |ς| = 1)
    (hσ : HasEnd e s fun t => σ (ς * t)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set Y} {l l' : Y → E →L[ℝ] ℍ[ℝ]} {L L' : ℝ × Y → E →L[ℝ] ℍ[ℝ]}
    (hL : ∀ y ∈ Z, Tendsto L (lateZeros σ ς y) (𝓝 (l y)) ∧
      Tendsto L' (lateZeros σ ς y) (𝓝 (l' y)) ∧ ∀ᶠ p in lateZeros σ ς y, p ∈ Ω ∧ ∀ b,
        imQ (v p.1 p.2) * L p b = L p b * imQ (direction he u p.2) ∧ ∀ w w' : ℍ[ℝ],
          imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
            imQ (v p.1 p.2) * w' = w' * imQ (direction he u p.2) →
              ⟪L' p b, star (normalVector e σ p.1 p.2 w) * w'⟫ = 0) :
    ∃ (X X' : ℝ × Y → E →L[ℝ] ℍ[ℝ]) (H : ℝ × Y → ℍ[ℝ]), ∀ y ∈ Z,
      Tendsto X (lateZeros σ ς y) (𝓝 ((derivMap e (fun _ => s) (0, y)).adjoint ∘L l y)) ∧
      Tendsto X' (lateZeros σ ς y) (𝓝 ((derivMap e (fun _ => s) (0, y)).adjoint ∘L l' y)) ∧
      Tendsto H (lateZeros σ ς y) (𝓝 1) ∧ ∀ᶠ p in lateZeros σ ς y, ∀ b,
        L p b = pathDeriv e σ p.1 p.2 (X p b) ∧
          L' p b = H p * pathDeriv e σ p.1 p.2 (X' p b) := by
  let D (p : ℝ × Y) := derivMap e σ p
  let θ (p : ℝ × Y) : ℍ[ℝ] := 1 - (D p).adjoint (D p 1)
  refine ⟨fun p => (D p).adjoint ∘L L p, fun p => (D p).adjoint ∘L .mul ℝ ℍ[ℝ] (θ p) ∘L L' p,
    fun p => (θ p)⁻¹, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL y hy
  obtain ⟨h4, h5, h6⟩ := tendsto_lateZeros.1 (tendsto_id (x := lateZeros σ ς y))
  set D₀ := derivMap e (fun _ => s) (0, y)
  -- the derivatives at late times
  have hD : Tendsto D (lateZeros σ ς y) (𝓝 D₀) := by
    have h7 (A : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :
        A = ∑ k, ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ] (innerSL ℝ (unit k)) (A (unit k)) := by
      ext1 x
      conv_lhs => rw [← sum_inner_unit_smul x, map_sum]
      simp
    rw [h7 D₀, funext fun p => h7 (D p)]
    refine tendsto_finsetSum _ fun k _ => ((ContinuousLinearMap.continuous _).tendsto _).comp ?_
    simp only [D, D₀, derivMap_apply]
    exact hσ.tendsto_pathDeriv_late (he := he) hς h4 h5 h.isNormalSection.contMDiff hs
      tendsto_const_nhds
  have hD' : Tendsto (fun p => (D p).adjoint) (lateZeros σ ς y) (𝓝 D₀.adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto D₀).comp hD
  have hcomp {A : ℝ × Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {A₀ : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {C : ℝ × Y → E →L[ℝ] ℍ[ℝ]}
      {C₀ : E →L[ℝ] ℍ[ℝ]}
      (hA : Tendsto A (lateZeros σ ς y) (𝓝 A₀)) (hC : Tendsto C (lateZeros σ ς y) (𝓝 C₀)) :
      Tendsto (fun p => A p ∘L C p) (lateZeros σ ς y) (𝓝 (A₀ ∘L C₀)) :=
    (isBoundedBilinearMap_comp.continuous.tendsto (A₀, C₀)).comp (hA.prodMk_nhds hC)
  have hθ : Tendsto θ (lateZeros σ ς y) (𝓝 1) := by
    have h7 := (isBoundedBilinearMap_apply.continuous.tendsto (D₀.adjoint, D₀ 1)).comp
      (hD'.prodMk_nhds
        (((ContinuousLinearMap.apply ℝ ℍ[ℝ] (1 : ℍ[ℝ])).continuous.tendsto _).comp hD))
    have h8 : D₀ 1 = 0 := by simp [D₀, derivMap_apply, pathDeriv]
    simpa [h8] using h7.const_sub 1
  refine ⟨hcomp hD' h1, ?_, ?_, ?_⟩
  · have h7 := hcomp hD'
      (hcomp (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.tendsto 1).comp hθ) h2)
    rw [show ContinuousLinearMap.mul ℝ ℍ[ℝ] 1 ∘L l' y = l' y by ext1 b; simp] at h7
    exact h7
  · simpa using hθ.inv₀ one_ne_zero
  · filter_upwards [h3, h6, hθ.eventually_ne one_ne_zero] with p hp hp0 hpθ b
    have h7 := h.apply_adjoint_derivMap hp.1 hp0
    rw [← derivMap_apply, ← derivMap_apply]
    exact ⟨(h7.1 _ (hp.2 b).1).symm, (h7.2 _ (hp.2 b).2 hpθ).symm⟩

end SeibergWitten.VortexSurface
