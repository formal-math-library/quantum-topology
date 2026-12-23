/-
Zeros of sections where they are normal coordinates up to terms of second order.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalAlgebra
import Canon.Lemmas.SeibergWitten.VortexSurface.DiracTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.MetricCorrection

/-!
# Normal zeros

Let `σ` be a section of the line bundle `v σ = σ n`. At a normal zero its derivative is complex
linear and an isometry on the normal vectors, and the second property holds up to terms of second
order. There the derivative of the Dirac operator of `σ` along the normal vectors is given by a
one-form and by a spinor with `v B = -B n`.

## Main definitions

* `SeibergWitten.VortexSurface.IsNormalZero`: normal zeros.
* `SeibergWitten.VortexSurface.derivForm`, `SeibergWitten.VortexSurface.derivSpinor`: the one-form
  and the spinor.

## Main results

* `SeibergWitten.VortexSurface.isNormalZero_of_eventually`: the corrected section has normal zeros.
* `SeibergWitten.VortexSurface.IsNormalZero.pathDeriv_pathDirac_eq`: the derivative of the Dirac
  operator.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

open LargeField VortexLine

/-- **Linear maps on the line bundle** as sums of a complex linear and an antilinear map. -/
theorem eq_form_add_spinor {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {φ T : Fin 4 → ℍ[ℝ]} (hφ : ∀ k, imQ v * φ k = φ k * imQ n) {N A : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hA : ∀ s, A s = ∑ k, ⟪φ k, s⟫ • T k) (hNv : ∀ s, N (imQ v * s) = -(imQ v * N s))
    (hN1 : ∀ s, imQ v * s = s * imQ n → ‖N s‖ = ‖s‖)
    (h : ∀ s a, imQ v * s = s * imQ n → imQ v * a = a * imQ n →
      ⟪A s + A (s * imQ n) * imQ n, star (N s) * a⟫ = 0) {s : ℍ[ℝ]} (hs : imQ v * s = s * imQ n) :
    A s = (1 / 2 : ℝ) • (star (imQ v * ∑ k, φ k * star (T k)) * s * imQ n) +
      star (N s) * ((1 / 2 : ℝ) • betaPart v n (∑ k, N (φ k) * T k)) := by
  have hv2 := imQ_mul_self_of_dotProduct_self hv
  have hn2 := imQ_mul_self_of_dotProduct_self hn
  rcases eq_or_ne s 0 with rfl | h0
  · simp
  wlog h1 : ‖s‖ = 1 generalizing s
  · have h2 := congrArg (‖s‖ • ·) (this (s := ‖s‖⁻¹ • s)
      (by rw [mul_smul_comm, hs, smul_mul_assoc])
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0)) h0) (norm_smul_inv_norm h0))
    simp only [map_smul, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
      at h2
    rw [mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), mul_one, one_smul] at h2
    rw [h2, mul_smul_comm]
  have hs1 : star s * s = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1]
    simp
  have hN : star (N s) * N s = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hN1 s hs, h1]
    simp
  have h2 (k : Fin 4) : φ k = ⟪φ k, s⟫ • s + ⟪φ k, imQ v * s⟫ • (imQ v * s) := by
    rw [real_inner_comm s, real_inner_comm (imQ v * s)]
    exact eq_inner_smul_add hn hs (hφ k) h1
  have h3 : ∑ k, φ k * star (T k) = s * star (A s) + imQ v * s * star (A (imQ v * s)) := by
    rw [hA, hA, star_sum, star_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [h2 k]
    simp only [add_mul, smul_mul_assoc, Quaternion.star_smul, mul_smul_comm]
  have h4 : ∑ k, N (φ k) * T k = N s * A s + N (imQ v * s) * A (imQ v * s) := by
    rw [hA, hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [h2 k]
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, mul_smul_comm]
  set a := A s
  set b := A (imQ v * s)
  -- the antilinear part
  have h5 : betaPart v n (N s * a + N (imQ v * s) * b) = N s * (a + b * imQ n) := by
    set q := N s * (a + b * imQ n)
    have h6 : betaPart v n (N s * a + N (imQ v * s) * b) = betaPart v n q := by
      have h7 (x : ℍ[ℝ]) : imQ v * (imQ v * x) = -x := by rw [← mul_assoc, hv2, neg_one_mul]
      simp only [betaPart, q, hNv, mul_add, add_mul, mul_assoc, neg_mul, mul_neg, h7, hn2, mul_one]
      congr 1
      abel
    have h7 : alphaPart v n q = 0 := by
      have h8 := imQ_mul_alphaPart (φ := q) hv hn
      have h9 := h s (alphaPart v n q) hs h8
      rw [← hs] at h9
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_alphaPart_left hv hn h8]
      refine Eq.trans ?_ h9
      simp only [q, Quaternion.inner_def, star_mul, star_star, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
        Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
      ring
    have h8 := alphaPart_add_betaPart v n q
    rw [h7, zero_add] at h8
    rw [h6, h8]
  have h6 : star (imQ v * (s * star a + imQ v * s * star b)) * s * imQ n = a - b * imQ n := by
    have h7 : star (imQ v * (s * star a + imQ v * s * star b)) =
        -(a * star s * imQ v) - b * star s := by
      simp only [star_mul, star_add, star_star, star_imQ, add_mul, mul_neg, neg_mul, neg_neg,
        mul_assoc, hv2, mul_one]
      abel
    rw [h7, sub_mul, sub_mul, neg_mul, neg_mul, mul_assoc _ (imQ v), hs, mul_assoc b, hs1, mul_one,
      mul_assoc a, ← mul_assoc (star s), hs1, one_mul, mul_assoc a, hn2, mul_neg_one, neg_neg]
  rw [h3, h4, h5, h6, mul_smul_comm, ← mul_assoc, hN, one_mul]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
  {σ σ' : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- Where the derivative is complex linear, the normal vectors are so too. -/
theorem normalVector_imQ_mul (h : ∀ a, defect e (v t) σ t y a = 0) (w : ℍ[ℝ]) :
    normalVector e σ t y (imQ (v t y) * w) = -(imQ (v t y) * normalVector e σ t y w) := by
  refine ext_inner_left ℝ fun a => ?_
  have h1 := eq_neg_of_add_eq_zero_left (h a)
  rw [inner_neg_right, ← LargeField.inner_imQ_mul, ← inner_pathDeriv, ← inner_pathDeriv, h1,
    inner_neg_left, LargeField.inner_imQ_mul, neg_neg]

/-- The one-form that contains the complex linear part of the derivative of `T` along the normal
vectors of the zeros of `σ`. -/
def derivForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)
    (σ T : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  imQ (v t y) * ∑ k, pathDeriv e σ t y (unit k) * star (pathDeriv e T t y (unit k))

/-- The spinor that contains the antilinear part of the derivative of `T` along the normal vectors
of the zeros of `σ`. -/
def derivSpinor (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)
    (n : Y → Fin 3 → ℝ) (σ T : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • betaPart (v t y) (n y)
    (∑ k, normalVector e σ t y (pathDeriv e σ t y (unit k)) * pathDeriv e T t y (unit k))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- At the point `(t, y)` the section `σ` has a zero, where its derivative is complex linear. On
normal vectors it is an isometry, and this is so up to terms of second order. -/
structure IsNormalZero (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ)
    (y : Y) : Prop where
  eq_zero : σ t y = 0
  defect_eq_zero (a : ℍ[ℝ]) : defect e (v t) σ t y a = 0
  metricDefect_eq_zero : metricDefect e v (direction he u) σ t y = 0
  pathDeriv_metricDefect (s : ℍ[ℝ]) (hs : imQ (v t y) * s = s * imQ (direction he u y)) :
    pathDeriv e (metricDefect e v (direction he u) σ) t y (normalVector e σ t y s) = 0

variable [CompactSpace Y] [T2Space Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hn hn1 hv hv1 hσ in
/-- **The corrected section is normal** at the zeros where the section defines the right metric. -/
theorem isNormalZero_of_eventually (hs : IsSteady e σ) (h0 : σ t y = 0)
    (hd : ∀ a, defect e (v t) σ t y a = 0) (hS : metricDefect e v (direction he u) σ t y = 0)
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y),
      σ' p.1 p.2 = σ p.1 p.2 + metricCorrection e v (direction he u) σ p.1 p.2) :
    IsNormalZero he u v σ' t y := by
  set ρ := metricCorrection e v (direction he u) σ
  have hρ : IsSteady e ρ := hv.metricCorrection he hn hs
  have h1 (X : ℍ[ℝ]) : pathDeriv e ρ t y X = 0 :=
    pathDeriv_quadraticSection_eq_zero he (isSteady_alphaCLM he hn hv)
      (fun l => (hv.metricDefect he hn hs).pathDeriv he l) (hv.alphaDeriv he hn hs) hs h0 X
  have h2 (X : ℍ[ℝ]) : pathDeriv e σ' t y X = pathDeriv e σ t y X := by
    rw [pathDeriv_congr (g := fun t y => σ t y + ρ t y) h, hs.pathDeriv_add hρ.1, h1, add_zero]
  have h3 (s : ℍ[ℝ]) : normalVector e σ' t y s = normalVector e σ t y s := by
    simp only [normalVector, h2]
  have h4 (s : ℍ[ℝ]) (hs' : imQ (v t y) * s = s * imQ (direction he u y)) :=
    pathDeriv_metricDefect_metricCorrection he hn hn1 hv hv1 hσ hs h0 hS hs'
  refine ⟨?_, fun a => ?_, ?_, fun s hs' => ?_⟩
  · rw [h.self_of_nhds]
    simp [h0, ρ, metricCorrection, quadraticSection]
  · rw [defect, h2, h2]
    exact hd a
  · rw [metricDefect_congr (σ' := fun t y => σ t y + ρ t y) h]
    exact (h4 0 (by simp)).1
  · rw [h3, pathDeriv_congr (g := metricDefect e v (direction he u) fun t y => σ t y + ρ t y)
      (h.eventually_nhds.mono fun p hp => metricDefect_congr hp)]
    exact (h4 s hs').2

include hv hv1 in
/-- The derivatives of the projection have no component in the line bundle. -/
theorem inner_pathDeriv_alphaCLM
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (X : ℍ[ℝ]) {a : ℍ[ℝ]} (ha : imQ (v t y) * a = a * imQ (n y)) :
    ⟪pathDeriv e (fun t y => alphaCLM (v t y) (n y)) t y X a, a⟫ = 0 := by
  have hA := isSteady_alphaCLM he hn hv
  have h1 := hA.apply he (.const he (contMDiff_const (c := a)))
  have h2 := hA.pathDeriv_bilin (IsSteady.const he (contMDiff_const (c := a))).1
    (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) X
  have h3 := hA.pathDeriv_bilin h1.1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) X
  have h4 : (fun t y => ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (alphaCLM (v t y) (n y))
      (alphaCLM (v t y) (n y) a)) = fun t y => ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (alphaCLM (v t y) (n y)) a := funext₂ fun t y => alphaCLM_alphaCLM hv1 hn1 a
  have h5 := alphaCLM_eq_self (hn1 y) ha
  rw [pathDeriv_const, map_zero, add_zero] at h2
  rw [h4, h2] at h3
  have h6 : alphaCLM (v t y) (n y)
      (pathDeriv e (fun t y => alphaCLM (v t y) (n y)) t y X a) = 0 := by
    have h7 := h3
    rw [h5] at h7
    have h8 := add_eq_left.1 h7.symm
    exact (congrArg (alphaCLM (v t y) (n y)) h2.symm).trans h8
  rw [← h5, ← inner_alphaCLM, h5, h6, inner_zero_left]

namespace IsNormalZero

include hv1 in
omit [CompactSpace Y] [T2Space Y] in
/-- The Dirac operator vanishes where the derivative is complex linear. -/
theorem pathDirac_eq_zero (h : IsNormalZero he u v σ t y) :
    pathDirac he u 0 σ t y = 0 := by
  have h1 := sum_star_unit_mul_eq_zero (hv1 t y) (L := (derivMap e σ (t, y)).toLinearMap)
    fun a => by
      simp only [ContinuousLinearMap.coe_coe, derivMap_apply]
      exact eq_neg_of_add_eq_zero_left (h.defect_eq_zero a)
  simp only [ContinuousLinearMap.coe_coe, derivMap_apply] at h1
  rw [pathDirac_eq_sum_add, h1, h.eq_zero, map_zero, add_zero]

include hn1

omit [CompactSpace Y] [T2Space Y] in
/-- Normal vectors have the right length. -/
theorem norm_normalVector (h : IsNormalZero he u v σ t y) {a : ℍ[ℝ]}
    (ha : imQ (v t y) * a = a * imQ (direction he u y)) : ‖normalVector e σ t y a‖ = ‖a‖ := by
  have h1 := normalVector_alphaCLM (e := e) (v := v) (n := direction he u) (σ := σ) (t := t)
    (y := y) a
  rw [alphaCLM_eq_self (hn1 y) ha] at h1
  have h2 := congrArg (fun b => ⟪a, b⟫) (sum_inner_smul_alphaDeriv hn1 h.metricDefect_eq_zero ha)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq a, ← h2, h1]
  simp only [inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left, ← unitBasis_apply,
    unitBasis.inner_eq_ite]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [real_inner_comm a]

include hn hv hσ

/-- The derivative along a normal vector. -/
theorem pathDeriv_eq (h : IsNormalZero he u v σ t y) (hs : IsSteady e σ) {s : ℍ[ℝ]}
    (hs' : imQ (v t y) * s = s * imQ (direction he u y)) :
    pathDeriv e σ t y (normalVector e σ t y s) = s := by
  rw [pathDeriv_normalVector hn1 σ hs']
  simp only [← alphaDeriv_eq he hn hn1 hv hσ hs h.eq_zero]
  exact sum_inner_smul_alphaDeriv hn1 h.metricDefect_eq_zero hs'

/-- The derivative of the Dirac operator along a normal vector. -/
theorem pathDeriv_pathDirac (h : IsNormalZero he u v σ t y) (hs : IsSteady e σ) (X : ℍ[ℝ]) :
    pathDeriv e (pathDirac he u 0 σ) t y X =
      ∑ k, star (unit k) * pathDeriv e (alphaDeriv e v (direction he u) σ k) t y X +
        lineTerm he u v t y (pathDeriv e σ t y X) := by
  have h1 (k : Fin 4) := (hv.alphaDeriv he hn hs k).clm he (.mul ℝ ℍ[ℝ] (star (unit k)))
  have h2 := (isSteady_lineTerm (he := he) (u := u) hn hv).apply he hs
  have h3 : pathDirac he u 0 σ = fun t y => _ := funext₂ fun t y =>
    pathDirac_eq_sum_alphaDeriv hn hn1 hv hs.1 hσ t y
  have h4 := (IsSteady.sum he Finset.univ h1).pathDeriv_add h2.1 (t := t) (y := y) X
  have h5 := HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ (fun k => (h1 k).1) X
  have h6 (k : Fin 4) := (hv.alphaDeriv he hn hs k).pathDeriv_clm (t := t) (y := y)
    (.mul ℝ ℍ[ℝ] (star (unit k))) X
  have h7 := (isSteady_lineTerm (he := he) (u := u) hn hv).pathDeriv_bilin_of_eq_zero hs.1
    (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h.eq_zero X
  rw [h3]
  exact h4.trans (congrArg₂ (· + ·) (h5.trans (Finset.sum_congr rfl fun k _ => h6 k)) h7)

include hv1

/-- The derivative of the terms of order one in the Dirac operator is conormal. -/
theorem inner_sum_eq_zero (h : IsNormalZero he u v σ t y) (hs : IsSteady e σ) {s a b : ℍ[ℝ]}
    (hs' : imQ (v t y) * s = s * imQ (direction he u y))
    (ha : imQ (v t y) * a = a * imQ (direction he u y))
    (hb : imQ (v t y) * b = b * imQ (direction he u y)) :
    ⟪∑ k, star (unit k) * pathDeriv e (alphaDeriv e v (direction he u) σ k) t y
      (normalVector e σ t y s), star (normalVector e σ t y a) * b⟫ = 0 := by
  set X := normalVector e σ t y s
  set ξ : Fin 4 → ℍ[ℝ] := fun k => pathDeriv e (alphaDeriv e v (direction he u) σ k) t y X
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ∑ k, innerSMul (unit k) (ξ k)
  have hL (c : ℍ[ℝ]) : L c = ∑ k, ⟪unit k, c⟫ • ξ k := by simp [L, sum_apply, innerSMul_apply]
  have hLu (k : Fin 4) : L (unit k) = ξ k := by
    simp [hL, ← unitBasis_apply, unitBasis.inner_eq_ite]
  have hφ := hv.alphaDeriv he hn hs
  have hφ0 := alphaDeriv_eq he hn hn1 hv hσ hs h.eq_zero
  have h1 (a : ℍ[ℝ]) : imQ (v t y) * pathDeriv e σ t y a =
      pathDeriv e σ t y a * imQ (direction he u y) :=
    imQ_mul_pathDeriv (p := (t, y)) hn hv.contMDiff (hs.contMDiff.mdifferentiableAt (by simp))
      (.of_forall fun q => hσ q.1 q.2) h.eq_zero a
  have h2 := inner_sum_star_unit_mul_eq_zero (hv1 t y) (hn1 y) (A := derivMap e σ (t, y)) (L := L)
    (N := normalCLM e σ t y) (fun a => by rw [derivMap_apply]; exact h1 a)
    (fun a => by
      rw [derivMap_apply, derivMap_apply]
      exact eq_neg_of_add_eq_zero_left (h.defect_eq_zero a))
    (fun a b => by rw [normalCLM_apply]; exact inner_normalVector (t, y) a b)
    (fun a ha => by rw [normalCLM_apply]; exact h.norm_normalVector hn1 ha) ?_ ?_ ha hb
  · simpa only [hLu, normalCLM_apply] using h2
  · intro c hc
    rw [derivMap_apply] at hc
    have h3 (k : Fin 4) := (hφ k).clm he (⟪unit k, c⟫ • .id ℝ ℍ[ℝ])
    have h4 := IsSteady.sum he Finset.univ h3
    have h5 := HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ (fun k => (h3 k).1) X
    have h6 (k : Fin 4) := (hφ k).pathDeriv_clm (t := t) (y := y) (⟪unit k, c⟫ • .id ℝ ℍ[ℝ]) X
    have h7 := imQ_mul_pathDeriv (σ := fun t y => ∑ k, (⟪unit k, c⟫ • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (alphaDeriv e v (direction he u) σ k t y)) (p := (t, y)) hn hv.contMDiff
      (h4.contMDiff.mdifferentiableAt (by simp)) (.of_forall fun q => ?_) ?_ X
    · have h8 : pathDeriv e (fun t y => ∑ k, (⟪unit k, c⟫ • ContinuousLinearMap.id ℝ ℍ[ℝ])
          (alphaDeriv e v (direction he u) σ k t y)) t y X = L c :=
        h5.trans ((Finset.sum_congr rfl fun k _ => h6 k).trans (hL c).symm)
      rwa [h8] at h7
    · simp only [smul_apply, ContinuousLinearMap.id_apply, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [alphaDeriv, imQ_mul_alphaCLM (hv1 q.1 q.2) (hn1 q.2)]
    · simp only [smul_apply, ContinuousLinearMap.id_apply, hφ0]
      rw [← pathDeriv_eq_sum]
      exact hc
  · intro a ha
    have h3 (k : Fin 4) := IsSteady.bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (hφ k) (hφ k) innerSMul
    have h4 (k : Fin 4) := (hφ k).pathDeriv_bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hφ k).1 innerSMul
      (t := t) (y := y) X
    have h5 := HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ (fun k => (h3 k).1) X
    have h6 := (hv.metricDefect he hn hs).pathDeriv_add (isSteady_alphaCLM he hn hv).1 (t := t)
      (y := y) X
    have h7 : (fun t y => metricDefect e v (direction he u) σ t y +
        alphaCLM (v t y) (direction he u y)) = fun t y => ∑ k, innerSMul
          (alphaDeriv e v (direction he u) σ k t y) (alphaDeriv e v (direction he u) σ k t y) :=
      funext₂ fun t y => sub_add_cancel _ _
    rw [h7, h.pathDeriv_metricDefect s hs', zero_add] at h6
    have h8 := inner_pathDeriv_alphaCLM (t := t) hv hv1 he hn hn1 X ha
    have h9 (k : Fin 4) : ⟪unit k, normalVector e σ t y a⟫ =
        ⟪alphaDeriv e v (direction he u) σ k t y, a⟫ := by rw [← inner_pathDeriv, hφ0]
    rw [← h6, h5] at h8
    simp only [h4, sum_apply, add_apply, innerSMul_apply, sum_inner, inner_add_left,
      real_inner_smul_left] at h8
    rw [normalCLM_apply, hL]
    simp only [sum_inner, real_inner_smul_left, h9]
    refine (mul_eq_zero.1 (Eq.trans ?_ h8)).resolve_left two_ne_zero
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **The derivative of the Dirac operator** along the normal vectors. -/
theorem pathDeriv_pathDirac_eq (h : IsNormalZero he u v σ t y) (hs : IsSteady e σ) {s : ℍ[ℝ]}
    (hs' : imQ (v t y) * s = s * imQ (direction he u y)) :
    pathDeriv e (pathDirac he u 0 σ) t y (normalVector e σ t y s) =
      (1 / 2 : ℝ) • (star (derivForm e v σ (pathDirac he u 0 σ) t y) * s * imQ (direction he u y)) +
        star (normalVector e σ t y s) *
          derivSpinor e v (direction he u) σ (pathDirac he u 0 σ) t y := by
  set φ : Fin 4 → ℍ[ℝ] := fun k => pathDeriv e σ t y (unit k)
  set T : Fin 4 → ℍ[ℝ] := fun k => pathDeriv e (pathDirac he u 0 σ) t y (unit k)
  set A : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ∑ k, innerSMul (φ k) (T k)
  have hA (s : ℍ[ℝ]) : A s = ∑ k, ⟪φ k, s⟫ • T k := by simp [A, sum_apply, innerSMul_apply]
  have hA' (s : ℍ[ℝ]) : A s = pathDeriv e (pathDirac he u 0 σ) t y (normalVector e σ t y s) := by
    rw [hA, pathDeriv_eq_sum]
    simp only [← inner_pathDeriv]
    rfl
  have hφ (k : Fin 4) : imQ (v t y) * φ k = φ k * imQ (direction he u y) :=
    imQ_mul_pathDeriv (p := (t, y)) hn hv.contMDiff (hs.contMDiff.mdifferentiableAt (by simp))
      (.of_forall fun q => hσ q.1 q.2) h.eq_zero (unit k)
  have hN (s : ℍ[ℝ]) : normalCLM e σ t y s = normalVector e σ t y s := normalCLM_apply t y s
  have h1 := eq_form_add_spinor (hv1 t y) (hn1 y) (T := T) hφ (N := (normalCLM e σ t y).toLinearMap)
    (A := A.toLinearMap) hA (fun s => by
      simp only [ContinuousLinearMap.coe_coe, hN]
      exact normalVector_imQ_mul h.defect_eq_zero s) (fun s hs => by
        simp only [ContinuousLinearMap.coe_coe, hN]
        exact h.norm_normalVector hn1 hs) (fun s a hs1 ha => ?_) hs'
  · simp only [ContinuousLinearMap.coe_coe, hN, hA'] at h1
    exact h1
  · have hs2 : imQ (v t y) * (s * imQ (direction he u y)) =
        s * imQ (direction he u y) * imQ (direction he u y) := by rw [← mul_assoc, hs1]
    have ha2 : imQ (v t y) * (a * imQ (direction he u y)) =
        a * imQ (direction he u y) * imQ (direction he u y) := by rw [← mul_assoc, ha]
    have h2 := h.inner_sum_eq_zero hn hn1 hv hv1 hσ hs hs1 hs1 ha
    have h3 := h.inner_sum_eq_zero hn hn1 hv hv1 hσ hs hs2 hs1 ha2
    simp only [ContinuousLinearMap.coe_coe, hN, hA']
    rw [h.pathDeriv_pathDirac hn hn1 hv hσ hs, h.pathDeriv_pathDirac hn hn1 hv hσ hs,
      h.pathDeriv_eq hn hn1 hv hσ hs hs1, h.pathDeriv_eq hn hn1 hv hσ hs hs2,
      lineTerm_mul_direction hn hn1 hv hv1 hs1, add_mul, mul_assoc (lineTerm he u v t y s),
      imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one, add_add_add_comm, add_neg_cancel,
      add_zero, inner_add_left, h2, inner_mul_imQ, mul_assoc, h3, neg_zero, add_zero]

end IsNormalZero

end SeibergWitten.VortexSurface
