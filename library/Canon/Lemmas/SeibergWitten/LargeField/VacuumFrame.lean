/-
Vacua in another frame and for another field.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.SpinorDerivative
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists

/-!
# Vacua in another frame

Let `e` and `e'` be frames of a three-manifold, and let `v` and `v'` be fields without divergence
for them.  Off the zeros a spinor with the vector `v` solves the Dirac equation if and only if its
products with its derivatives are given by the curl of `v`.  So a map `g` to the quaternions that
takes the vectors `v` to the vectors `v'` takes the vacua of `v` to vacua of `v'`, if the
connections are changed by a one-form that depends on `g` and the fields only.

## Main definition

* `SeibergWitten.LargeField.spinorMapForm`: this one-form, times the length of `v'`.

## Main results

* `SeibergWitten.LargeField.dirac_eq_zero_iff`: the Dirac equation.
* `SeibergWitten.LargeField.IsVacuumAt.mul`: the vacua.
* `SeibergWitten.LargeField.spinorMapForm_eq_zero`: constant factors do not change the connections.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

theorem imQ_eq_zero {w : Fin 3 → ℝ} : imQ w = 0 ↔ w = 0 := by
  rw [← imQCLM_apply, ← map_zero imQCLM, imQCLM_apply, imQCLM_apply]
  exact ⟨fun h => (coe_add_imQ_inj (c := 0) (d := 0) (congrArg _ h)).2, congrArg imQ⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The Dirac operator in terms of the vector of the spinor** and the products of the spinor with
its derivatives. -/
theorem dirac_mul_mul_star {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y) :
    dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) * imQ (direction he u y) *
      star (x.2 y) = ((1 / 2 * FrameHodge.codifferential he
        (fun i y => spinorVector (direction he u y) (x.2 y) i) y : ℝ) : ℍ[ℝ]) +
      imQ fun k => 1 / 2 * frameCurl he (fun i y => spinorVector (direction he u y) (x.2 y) i) k y -
        ⟪spinorDeriv he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) k,
          x.2 y * imQ (direction he u y)⟫ := by
  have hφ : IsSmoothFunctionFamily fun (_ : ℝ) => x.2 := isSmoothFunctionFamily_const hx.2
  have hφN : IsSmoothFunctionFamily fun (_ : ℝ) y => x.2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  set P : Fin 3 → ℍ[ℝ] := fun k => covariantPath he u (fun _ => x.1) (some k) (fun _ => x.2) 0 y *
    imQ (direction he u y) * star (x.2 y)
  have h1 (k : Fin 3) : unitDeriv he (some k)
      (fun y => imQ (spinorVector (direction he u y) (x.2 y))) y = P k - star (P k) := by
    simp only [imQ_spinorVector]
    rw [unitDeriv_mul_star (a := fun _ => x.1) hφN hφ hdir hn (t := 0),
      covariantPath_mul_direction hdir hn _ hφ, sub_eq_add_neg]
    congr 1
    simp only [P, star_mul, star_star, star_imQ]
    noncomm_ring
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => spinorVector (direction he u y) (x.2 y) :=
    (contMDiff_pi_space.2 fun k => (isSmoothFunctionFamily_spinorVector hdir hφ k).contMDiff 0)
  have h2 := sum_units_mul_unitDeriv_imQ (he := he) hs y
  have h5 : dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) *
      imQ (direction he u y) * star (x.2 y) = ∑ k : Fin 3, imQ (Pi.single k 1) * P k := by
    simp only [dirac_eq_sum_covariantPath, P, Finset.sum_mul, mul_assoc]
  have h6 (k : Fin 3) : (P k).re = -⟪spinorDeriv he u y (x.1 y) (x.2 y)
      (fun i => frameDeriv e i x.2 y) k, x.2 y * imQ (direction he u y)⟫ := by
    rw [← inner_mul_imQ, Quaternion.inner_def, ← covariantPath_some (a := fun _ => x.1)
      (f := fun _ => x.2) k 0 y]
  simp only [h1] at h2
  rw [h5]
  simp only [sub_eq_add_neg, ← h6]
  have h7 := Quaternion.ext_iff.1 h2
  simp only [Fin.sum_univ_three, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h7
  obtain ⟨h7, h8, h9, h10⟩ := h7
  ext <;> simp only [Fin.sum_univ_three, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> simp at h7 h8 h9 h10 ⊢ <;> linarith

include hdir hn in
/-- **The Dirac equation** for a spinor whose vector `v` has no divergence. -/
theorem dirac_eq_zero_iff {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {y : Y}
    (hv : ∀ᶠ z in 𝓝 y, spinorVector (direction he u z) (x.2 z) = v z) (hy : v y ≠ 0)
    (hdiv : FrameHodge.codifferential he (fun i y => v y i) y = 0) :
    dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) = 0 ↔
      ∀ k, ⟪spinorDeriv he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) k,
        x.2 y * imQ (direction he u y)⟫ = 1 / 2 * frameCurl he (fun i y => v y i) k y := by
  have h1 := dirac_mul_mul_star hdir hn hx y
  have h2 (i j : Fin 3) : frameDeriv e i (fun y => spinorVector (direction he u y) (x.2 y) j) y =
      frameDeriv e i (fun y => v y j) y :=
    frameDeriv_eq_of_eventuallyEq (hv.mono fun z hz => congrFun hz j) i
  have h3 : FrameHodge.codifferential he
      (fun i y => spinorVector (direction he u y) (x.2 y) i) y = 0 := by
    rw [← hdiv]
    simp only [FrameHodge.codifferential, h2, hv.self_of_nhds]
  have h4 (k : Fin 3) : frameCurl he (fun i y => spinorVector (direction he u y) (x.2 y) i) k y =
      frameCurl he (fun i y => v y i) k y := by
    simp only [frameCurl, h2, hv.self_of_nhds]
  have h5 : x.2 y ≠ 0 := by
    rintro h
    refine hy ((hv.self_of_nhds.symm).trans (funext fun k => ?_))
    simp [spinorVector, h]
  have h6 : imQ (direction he u y) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_imQ (hn y)]; simp)
  simp only [h3, h4, mul_zero, Quaternion.coe_zero, zero_add] at h1
  have h7 : dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) = 0 ↔
      dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) * imQ (direction he u y) *
        star (x.2 y) = 0 := by
    simp [h5, h6]
  rw [h7, h1, imQ_eq_zero, funext_iff]
  exact forall_congr' fun k => sub_eq_zero.trans eq_comm

variable {e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℍ[ℝ]}

variable (he he' g) in
/-- The derivative along `e' k` of the map `g` from the spinors of the frame `e` to those of the
frame `e'`. -/
def spinorMapDeriv (y : Y) (k : Fin 3) : ℍ[ℝ] :=
  frameDeriv e' k g y + (1 / 2 : ℝ) • (spinCoeff he' k y * g y -
    g y * ∑ j, frameMatrix he e' y k j • spinCoeff he j y)

/-- The derivatives of a spinor in another frame. -/
theorem spinorDeriv_mul (hu : direction he' u' = direction he u) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (y : Y) (k : Fin 3) :
    spinorDeriv he' u' y (frameMatrix he e' y *ᵥ x.1 y) (g y * x.2 y)
      (fun i => frameDeriv e' i (fun y => g y * x.2 y) y) k =
    spinorMapDeriv he he' g y k * x.2 y + g y * ∑ j, frameMatrix he e' y k j •
      spinorDeriv he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) j := by
  have h1 := spinorDeriv_mulVec he he' hu y (x.1 y) (fun y => g y * x.2 y) k
  have h2 (j : Fin 3) : spinorDeriv he u y (x.1 y) (g y * x.2 y)
      (fun i => frameDeriv e i (fun y => g y * x.2 y) y) j =
        unitDeriv he (some j) g y * x.2 y + g y * spinorDeriv he u y (x.1 y) (x.2 y)
          (fun i => frameDeriv e i x.2 y) j := by
    have h := congrFun (congrFun (covariantPath_mul_left (he := he) (u := u) (a := fun _ => x.1)
      (some j) hg (isSmoothFunctionFamily_const (P := ℝ) hx.2)) 0) y
    rwa [covariantPath_some, covariantPath_some] at h
  rw [h1, spinorMapDeriv, frameDeriv_eq_sum_frameMatrix_smul he e' k g y]
  simp only [h2, unitDeriv, leftForm, Fin.sum_univ_three, smul_add, smul_sub, mul_add, add_mul,
    sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
  module

/-- The products of the derivatives of a spinor in another frame. -/
theorem inner_spinorDeriv_mul (hu : direction he' u' = direction he u) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (y : Y) (k : Fin 3) :
    ⟪spinorDeriv he' u' y (frameMatrix he e' y *ᵥ x.1 y) (g y * x.2 y)
      (fun i => frameDeriv e' i (fun y => g y * x.2 y) y) k,
        g y * x.2 y * imQ (direction he' u' y)⟫ =
    ⟪spinorMapDeriv he he' g y k, g y * imQ (spinorVector (direction he u y) (x.2 y))⟫ +
      ‖g y‖ ^ 2 * ∑ j, frameMatrix he e' y k j *
        ⟪spinorDeriv he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) j,
          x.2 y * imQ (direction he u y)⟫ := by
  have h1 (p q r : ℍ[ℝ]) : ⟪p * r, q⟫ = ⟪p, q * star r⟫ := by
    simp only [Quaternion.inner_def, star_mul, star_star, mul_assoc]
  have h2 (p q : ℍ[ℝ]) : ⟪g y * p, g y * q⟫ = ‖g y‖ ^ 2 * ⟪p, q⟫ := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [Quaternion.inner_def, star_mul, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [spinorDeriv_mul hu hx hg, hu, inner_add_left, h1, imQ_spinorVector, mul_assoc (g y), h2,
    sum_inner]
  simp only [real_inner_smul_left, mul_assoc]

variable (he he' g) in
/-- The change of the connection of the vacua by the map `g` from the spinors of the frame `e` with
the vector `v` to those of the frame `e'` with the vector `v'`, times the length of `v'`. -/
def spinorMapForm (v v' : Y → Fin 3 → ℝ) (y : Y) (k : Fin 3) : ℝ :=
  2 * ⟪spinorMapDeriv he he' g y k, g y * imQ (v y)⟫ + ‖g y‖ ^ 2 * ∑ j, frameMatrix he e' y k j *
    frameCurl he (fun i y => v y i) j y - frameCurl he' (fun i y => v' y i) k y

include hdir hn in
/-- **The vacua in another frame.** -/
theorem IsVacuumAt.mul {v' : Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsVacuumAt he u v x y) (hu : direction he' u' = direction he u)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hgv : ∀ᶠ z in 𝓝 y, g z * imQ (v z) * star (g z) = imQ (v' z)) (hy : v' y ≠ 0)
    (hv' : Continuous v')
    (hdiv : ∀ z, FrameHodge.codifferential he (fun i y => v y i) z = 0)
    (hdiv' : ∀ z, FrameHodge.codifferential he' (fun i y => v' y i) z = 0)
    {c : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hcv : ∀ᶠ z in 𝓝 y, ∀ k, ‖imQ (v' z)‖ * c z k = spinorMapForm he he' g v v' z k) :
    IsVacuumAt he' u' v' (fun y => frameMatrix he e' y *ᵥ x.1 y + c y, fun y => g y * x.2 y) y := by
  have h1 : ∀ᶠ z in 𝓝 y, spinorVector (direction he' u' z) (g z * x.2 z) = v' z := by
    filter_upwards [hgv, hx.spinorVector_eq] with z h2 h3
    refine (coe_add_imQ_inj (c := 0) (d := 0) ?_).2
    rw [imQ_spinorVector, hu, ← h2, ← h3, imQ_spinorVector, star_mul]
    simp only [mul_assoc]
  have h2 : IsSmoothField
      (fun y => frameMatrix he e' y *ᵥ x.1 y + c y, fun y => g y * x.2 y) :=
    ⟨(contMDiff_pi_space.2 fun i => .sum (t := Finset.univ) fun j _ =>
      (contMDiff_frameMatrix he he' i j).mul (contMDiff_pi_space.1 hx.isSmoothField.1 j)).add hc,
      contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg hx.isSmoothField.2⟩
  refine ⟨h2, h1, ?_⟩
  filter_upwards [h1.eventually_nhds, hx.spinorVector_eq.eventually_nhds, hx.dirac_eq_zero, hcv,
    hgv, hv'.continuousAt.eventually_ne hy] with z h3 h4 h5 h6 h7 h8
  have h9 : v z ≠ 0 := fun h => by
    rw [imQ_eq_zero.2 h, mul_zero, zero_mul] at h7
    exact h8 (imQ_eq_zero.1 h7.symm)
  refine (dirac_eq_zero_iff (he := he') (hu ▸ hdir) (hu ▸ hn) h2 h3 h8 (hdiv' z)).2 fun k => ?_
  have h10 := (dirac_eq_zero_iff hdir hn hx.isSmoothField h4 h9 (hdiv z)).1 h5
  have h11 := inner_spinorDeriv_mul (he' := he') hu hx.isSmoothField hg z k
  simp only [h10, h4.self_of_nhds] at h11
  have hn' : direction he' u' z ⬝ᵥ direction he' u' z = 1 := by rw [hu, hn]
  have h12 := norm_imQ_spinorVector hn' (g z * x.2 z)
  have h13 : ⟪g z * x.2 z * imQ (direction he' u' z), g z * x.2 z * imQ (direction he' u' z)⟫ =
      ‖imQ (v' z)‖ := by
    rw [real_inner_self_eq_norm_sq, norm_mul, norm_imQ hn', mul_one, ← h12, h3.self_of_nhds]
  have h14 : spinorDeriv he' u' z (frameMatrix he e' z *ᵥ x.1 z + c z) (g z * x.2 z)
      (fun i => frameDeriv e' i (fun y => g y * x.2 y) z) k =
        spinorDeriv he' u' z (frameMatrix he e' z *ᵥ x.1 z) (g z * x.2 z)
          (fun i => frameDeriv e' i (fun y => g y * x.2 y) z) k -
            (c z k / 2) • (g z * x.2 z * imQ (direction he' u' z)) := by
    simp only [spinorDeriv, Pi.add_apply]
    module
  have h15 := h6 k
  change ⟪spinorDeriv he' u' z (frameMatrix he e' z *ᵥ x.1 z + c z) (g z * x.2 z)
    (fun i => frameDeriv e' i (fun y => g y * x.2 y) z) k, _⟫ = _
  rw [h14, inner_sub_left, h11, real_inner_smul_left, h13]
  simp only [spinorMapForm, mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum] at h15 ⊢
  linarith

/-- The structure functions of a multiple of a frame. -/
theorem structureFunction_of_frameMatrix {μ : ℝ} {y : Y}
    (h : ∀ᶠ z in 𝓝 y, frameMatrix he e' z = μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (i j k : Fin 3) :
    structureFunction he' i j k y = μ * structureFunction he i j k y := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h1 := (isUnit_det_frameMatrix he he' y).ne_zero
    simp [h.self_of_nhds] at h1
  have h1 := sum_structureFunction_mul_frameMatrix he he' i j k y
  have h2 (i j k : Fin 3) : frameDeriv e' i (fun y => frameMatrix he e' y j k) y = 0 :=
    (frameDeriv_eq_of_eventuallyEq (h.mono fun z hz => by rw [hz]) i).trans
      (frameDeriv_fun_const e' i ((μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) j k) y)
  simp only [h2, h.self_of_nhds, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    add_zero, sub_zero] at h1
  exact mul_right_cancel₀ hμ (h1.trans (by ring))

/-- The derivatives along a multiple of a frame. -/
theorem frameDeriv_of_frameMatrix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : ℝ}
    {y : Y} (h : frameMatrix he e' y = μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (i : Fin 3) (f : Y → V) :
    frameDeriv e' i f y = μ • frameDeriv e i f y := by
  rw [frameDeriv_eq_sum_frameMatrix_smul he, h]
  simp [Matrix.one_apply]

/-- The curls of multiples of a one-form for multiples of a frame. -/
theorem frameCurl_of_frameMatrix {μ c : ℝ} {v' : Y → Fin 3 → ℝ} {y : Y}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (h : ∀ᶠ z in 𝓝 y, frameMatrix he e' z = μ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hv : ∀ᶠ z in 𝓝 y, v' z = c • v z) (k : Fin 3) :
    frameCurl he' (fun i y => v' y i) k y = μ * c * frameCurl he (fun i y => v y i) k y := by
  have h1 (i j : Fin 3) : frameDeriv e' i (fun y => v' y j) y =
      μ * (c * frameDeriv e i (fun y => v y j) y) := by
    rw [frameDeriv_of_frameMatrix h.self_of_nhds, smul_eq_mul]
    congr 1
    exact (frameDeriv_eq_of_eventuallyEq (hv.mono fun z hz => congrFun hz j) i).trans
      (frameDeriv_const_smul i c ((contMDiff_pi_space.1 hs j).mdifferentiableAt (by simp)))
  simp only [frameCurl, structureFunction_of_frameMatrix (he' := he') h, h1, hv.self_of_nhds,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Constant multiples of the frame do not change the connection of the vacua. -/
theorem spinorMapForm_eq_zero (hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {μ : ℝ}
    {v' : Y → Fin 3 → ℝ} {y : Y}
    (h : ∀ᶠ z in 𝓝 y, frameMatrix he e' z = μ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hg : ∀ᶠ z in 𝓝 y, g z = (μ : ℍ[ℝ])) (hv : ∀ᶠ z in 𝓝 y, v' z = μ ^ 2 • v z) (k : Fin 3) :
    spinorMapForm he he' g v v' y k = 0 := by
  have h1 (i j k : Fin 3) : frameLeviCivitaCoeff he' i j k y =
      μ * frameLeviCivitaCoeff he i j k y := by
    simp only [frameLeviCivitaCoeff, structureFunction_of_frameMatrix (he' := he') h]
    ring
  have h2 (k : Fin 3) : spinCoeff he' k y = μ • spinCoeff he k y := by
    ext
    all_goals simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul]
    all_goals simp [spinCoeff, h1]
  have h3 : spinorMapDeriv he he' g y k = 0 := by
    simp only [spinorMapDeriv, h2, hg.self_of_nhds, h.self_of_nhds,
      (frameDeriv_eq_of_eventuallyEq hg k).trans (frameDeriv_fun_const e' k (μ : ℍ[ℝ]) y)]
    simp [Matrix.one_apply, Quaternion.coe_commutes]
  simp only [spinorMapForm, h3, frameCurl_of_frameMatrix (he' := he') hs h hv, hg.self_of_nhds,
    h.self_of_nhds]
  simp [Matrix.one_apply]
  ring

end SeibergWitten.LargeField
