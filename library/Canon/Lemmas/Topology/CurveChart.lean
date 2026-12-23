/-
Charts that straighten a piece of a curve.
-/
import Canon.Lemmas.Tangle.Unfolding
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Charts that straighten a piece of a curve in space

Let `e` be a linear identification of `ℝ × ℂ` with `ℝ³`. A piece of a continuous curve on which
the first coordinate, read in `e`, is injective is the graph of a continuous function of that
coordinate. The shear by this function is a homeomorphism of `ℝ × ℂ` with `ℝ³` that carries a
segment of the axis onto the piece.

## Main results

* `TangleB.exists_frame`: a nonzero vector extends to a linear identification of `ℝ × ℂ` with
  `ℝ³` that sends `(1, 0)` to it.
* `TangleB.shearChart`: the homeomorphism given by a linear identification and a continuous
  function.
* `TangleB.exists_continuous_inverse`: the inverse of a strictly increasing function on a
  segment, extended continuously to the line.
* `TangleB.exists_curveChart`: the chart of a piece of a curve.
* `TangleB.exists_strictMonoOn_fst`: near a parameter with positive first coordinate of the
  velocity the first coordinate increases strictly.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace TangleB

/-- The linear map with the columns `v`, `n`, `w`, on `ℝ × ℂ`. -/
def frameMap (v n w : ℝ × ℝ × ℝ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun q := q.1 • v + q.2.re • n + q.2.im • w
  map_add' q q' := by
    simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, add_smul]
    abel
  map_smul' c q := by
    simp [smul_add, smul_smul]

/-- The value of `frameMap`. -/
theorem frameMap_apply (v n w : ℝ × ℝ × ℝ) (q : ℝ × ℂ) :
    frameMap v n w q = q.1 • v + q.2.re • n + q.2.im • w :=
  rfl

/-- The map of two orthogonal nonzero vectors and their cross product is injective. -/
theorem frameMap_injective {v n : ℝ × ℝ × ℝ} (hv : dotL v v ≠ 0) (hn : dotL n n ≠ 0)
    (hvn : dotL v n = 0) (hw : dotL (cross n v) (cross n v) ≠ 0) :
    Function.Injective (frameMap v n (cross n v)) := by
  have hnv : dotL n v = 0 := by
    rw [dotL_apply] at hvn ⊢
    linarith
  have h1 : dotL (cross n v) v = 0 := dotL_cross_right n v
  have h2 : dotL (cross n v) n = 0 := dotL_cross_left n v
  have h1' : dotL v (cross n v) = 0 := by
    rw [dotL_apply] at h1 ⊢
    linarith
  have h2' : dotL n (cross n v) = 0 := by
    rw [dotL_apply] at h2 ⊢
    linarith
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [frameMap_apply] at hq
  have a := congrArg (dotL v) hq
  have b := congrArg (dotL n) hq
  have c := congrArg (dotL (cross n v)) hq
  simp only [map_add, map_smul, map_zero, smul_eq_mul, hvn, hnv, h1, h2, h1', h2', mul_zero,
    add_zero, zero_add, mul_eq_zero, hv, hn, hw, or_false] at a b c
  exact Prod.ext a (Complex.ext b c)

/-- The linear identification of `ℝ × ℂ` with `ℝ³` given by an orthogonal pair of nonzero
vectors and their cross product. -/
def frameEquiv {v n : ℝ × ℝ × ℝ} (hv : dotL v v ≠ 0) (hn : dotL n n ≠ 0)
    (hvn : dotL v n = 0) (hw : dotL (cross n v) (cross n v) ≠ 0) :
    (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  ((frameMap v n (cross n v)).linearEquivOfInjective (frameMap_injective hv hn hvn hw)
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv

/-- The value of `frameEquiv`. -/
theorem frameEquiv_apply {v n : ℝ × ℝ × ℝ} (hv : dotL v v ≠ 0) (hn : dotL n n ≠ 0)
    (hvn : dotL v n = 0) (hw : dotL (cross n v) (cross n v) ≠ 0) (q : ℝ × ℂ) :
    frameEquiv hv hn hvn hw q = q.1 • v + q.2.re • n + q.2.im • cross n v :=
  rfl

/-- The scalar square of a nonzero vector is not zero. -/
theorem dotL_self_ne_zero {v : ℝ × ℝ × ℝ} (h : v ≠ 0) : dotL v v ≠ 0 := by
  obtain ⟨a, b, c⟩ := v
  rw [dotL_apply]
  intro he
  apply h
  simp only [Prod.mk_eq_zero]
  simp only at he
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- Every nonzero vector extends to a linear identification of `ℝ × ℂ` with `ℝ³` that sends
`(1, 0)` to it. -/
theorem exists_frame {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ, e (1, 0) = v := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨n, hn, hvn⟩ : ∃ n : ℝ × ℝ × ℝ, n ≠ 0 ∧ dotL (a, b, c) n = 0 := by
    by_cases h : a = 0 ∧ b = 0
    · refine ⟨(1, 0, 0), by simp, ?_⟩
      simp [dotL_apply, h.1]
    · refine ⟨(-b, a, 0), by simp; tauto, ?_⟩
      simp [dotL_apply]
      ring
  have hvv := dotL_self_ne_zero hv
  have hnn := dotL_self_ne_zero hn
  have hw : dotL (cross n (a, b, c)) (cross n (a, b, c)) ≠ 0 := by
    have hLag : dotL (cross n (a, b, c)) (cross n (a, b, c)) =
        dotL n n * dotL (a, b, c) (a, b, c) - dotL (a, b, c) n ^ 2 := by
      simp [dotL_apply, cross]
      ring
    rw [hLag, hvn]
    simpa using mul_ne_zero hnn hvv
  exact ⟨frameEquiv hvv hnn hvn hw, by simp [frameEquiv_apply]⟩

/-- The homeomorphism `(s, z) ↦ e (s, z + g s)` of `ℝ × ℂ` with `ℝ³`. -/
def shearChart (e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ) (g : C(ℝ, ℂ)) : ℝ × ℂ ≃ₜ ℝ × ℝ × ℝ :=
  ({ toFun := fun q => (q.1, q.2 + g q.1)
     invFun := fun q => (q.1, q.2 - g q.1)
     left_inv := fun q => by simp
     right_inv := fun q => by simp
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop } : ℝ × ℂ ≃ₜ ℝ × ℂ).trans e.toHomeomorph

/-- The value of a shear chart. -/
theorem shearChart_apply (e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ) (g : C(ℝ, ℂ)) (q : ℝ × ℂ) :
    shearChart e g q = e (q.1, q.2 + g q.1) :=
  rfl

/-- The inverse of a shear chart. -/
theorem shearChart_symm_apply (e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ) (g : C(ℝ, ℂ)) (x : ℝ × ℝ × ℝ) :
    (shearChart e g).symm x = ((e.symm x).1, (e.symm x).2 - g (e.symm x).1) :=
  rfl

/-- A function that is continuous and strictly increasing on a segment has an inverse on the
image that extends to a continuous function from the line to the segment. -/
theorem exists_continuous_inverse {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hfc : ContinuousOn f (Icc t₀ t₁)) (hm : StrictMonoOn f (Icc t₀ t₁)) :
    ∃ T : C(ℝ, ℝ), (∀ s, T s ∈ Icc t₀ t₁) ∧ (∀ t ∈ Icc t₀ t₁, T (f t) = t) ∧
      ∀ s ∈ Icc (f t₀) (f t₁), f (T s) = s := by
  have himg : f '' Icc t₀ t₁ = Icc (f t₀) (f t₁) := hm.monotoneOn.image_Icc_subset.antisymm
    (intermediate_value_Icc ht hfc)
  have hle : f t₀ ≤ f t₁ := hm.monotoneOn (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  let F : Icc t₀ t₁ → Icc (f t₀) (f t₁) := fun t => ⟨f t, himg ▸ mem_image_of_mem f t.2⟩
  have hFb : Function.Bijective F := by
    refine ⟨fun t t' h => Subtype.ext (hm.injOn t.2 t'.2 (congrArg Subtype.val h)), fun s => ?_⟩
    obtain ⟨t, ht', hts⟩ : (s : ℝ) ∈ f '' Icc t₀ t₁ := by
      rw [himg]; exact s.2
    exact ⟨⟨t, ht'⟩, Subtype.ext hts⟩
  let Fh : Icc t₀ t₁ ≃ₜ Icc (f t₀) (f t₁) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb)
      ((continuousOn_iff_continuous_domRestrict.1 hfc).subtype_mk _)
  refine ⟨⟨fun s => (Fh.symm (projIcc _ _ hle s) : ℝ), by fun_prop⟩, fun s => (Fh.symm _).2,
    fun t ht' => ?_, fun s hs => ?_⟩
  · have : projIcc _ _ hle (f t) = Fh ⟨t, ht'⟩ :=
      (projIcc_of_mem hle (F ⟨t, ht'⟩).2).trans (Subtype.ext rfl)
    simp only [ContinuousMap.coe_mk, this, Homeomorph.symm_apply_apply]
  · have : (Fh (Fh.symm (projIcc _ _ hle s)) : ℝ) = projIcc _ _ hle s := by
      rw [Homeomorph.apply_symm_apply]
    rw [projIcc_of_mem hle hs] at this
    simp only [ContinuousMap.coe_mk, projIcc_of_mem hle hs]
    exact this

/-- **The chart of a piece of a curve.** If the first coordinate in `e` of a continuous curve `a`
increases strictly on `[t₀, t₁]`, then a shear chart of `e` straightens this piece: the point
`a t` has the coordinates `(first coordinate, 0)`, and the segment of the axis between the first
coordinates of the ends is carried into the piece. -/
theorem exists_curveChart (e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ) {a : ℝ → ℝ × ℝ × ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (ha : ContinuousOn a (Icc t₀ t₁))
    (hm : StrictMonoOn (fun t => (e.symm (a t)).1) (Icc t₀ t₁)) :
    ∃ g : C(ℝ, ℂ),
      (∀ t ∈ Icc t₀ t₁, (shearChart e g).symm (a t) = ((e.symm (a t)).1, 0)) ∧
      ∀ s ∈ Icc (e.symm (a t₀)).1 (e.symm (a t₁)).1,
        ∃ t ∈ Icc t₀ t₁, (e.symm (a t)).1 = s ∧ shearChart e g (s, 0) = a t := by
  obtain ⟨T, hT, hTf, hfT⟩ := exists_continuous_inverse ht
    (show ContinuousOn (fun t => (e.symm (a t)).1) (Icc t₀ t₁) from
      continuous_fst.comp_continuousOn (e.symm.continuous.comp_continuousOn ha)) hm
  refine ⟨⟨fun s => (e.symm (a (T s))).2,
    continuous_snd.comp (e.symm.continuous.comp (ha.comp_continuous T.continuous hT))⟩,
    fun t ht' => ?_, fun s hs => ⟨T s, hT s, hfT s hs, ?_⟩⟩
  · rw [shearChart_symm_apply]
    refine Prod.ext rfl ?_
    rw [ContinuousMap.coe_mk, hTf t ht', sub_self]
  · rw [shearChart_apply, zero_add]
    refine (congrArg e ?_).trans (e.apply_symm_apply (a (T s)))
    exact Prod.ext (hfT s hs).symm rfl

/-- Near a parameter at which the first coordinate in `e` of the velocity of a continuously
differentiable curve is positive, the first coordinate increases strictly. -/
theorem exists_strictMonoOn_fst (e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ) {a : ℝ → ℝ × ℝ × ℝ}
    (ha : ContDiff ℝ 1 a) {t : ℝ} (h : 0 < (e.symm (deriv a t)).1) :
    ∃ δ > 0, StrictMonoOn (fun s => (e.symm (a s)).1) (Icc (t - δ) (t + δ)) := by
  have hc : Continuous fun s => (e.symm (deriv a s)).1 :=
    continuous_fst.comp (e.symm.continuous.comp (ha.continuous_deriv le_rfl))
  obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.1
    ((hc.continuousAt (x := t)).eventually_const_lt h)
  refine ⟨δ / 2, by linarith, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_fst.comp (e.symm.continuous.comp ha.continuous)).continuousOn fun s hs => ?_⟩
  rw [interior_Icc] at hs
  have hd : HasDerivAt (fun s => (e.symm (a s)).1) (e.symm (deriv a s)).1 s :=
    (((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
      (e.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℂ)).hasFDerivAt.comp_hasDerivAt s
      ((ha.differentiable one_ne_zero) s).hasDerivAt)
  rw [hd.deriv]
  exact hpos (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)

end TangleB
