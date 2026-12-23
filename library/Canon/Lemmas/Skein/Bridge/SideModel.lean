/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.TurnWindow
import Canon.Lemmas.Skein.CoverTube
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The determinants of the model bands of a crossing and of its smoothings

A flat band of the standard crossing or of one of its smoothings, and the band standing over the
same core — the arm of the crossing turned about its core, or the upright ribbon over the core
of a strip of a smoothing — are compared by the determinant of three vectors: the two partial
derivatives of the flat band at a point of the core and the transversal derivative of the
standing band there.  This file computes these determinants in Euclidean three-space, together
with the determinants of the two partial derivatives of the flat bands and the vertical unit
vector, which tell the sense in which a flat band runs around in the plane.

## Main results

* `Skein.Bridge.det_overStrip_turnedOver`, `Skein.Bridge.det_underStrip_turnedUnder`: the
  determinant of a flat arm of the crossing and of the turned arm is the sine of the angle of
  the turn, up to the speeds of the parameters, with opposite signs on the two arms.
* `Skein.Bridge.det_overStrip_plane`, `Skein.Bridge.det_underStrip_plane`: the two flat arms of
  the crossing run around in the plane in opposite senses.
* `Skein.Bridge.det_smoothingStrip_pos`: the strip of a smoothing is positively oriented in the
  plane.
* `Skein.Bridge.det_smoothingStrip_standing`, `Skein.Bridge.det_smoothingStrip_plane`: the
  determinant of a reparametrised strip of a smoothing and of the upright ribbon over its core,
  and its determinant in the plane.
-/

open Set Filter

open scoped ContDiff Topology

open Skein.KauffmanSphere

noncomputable section

namespace Skein.Bridge

/-! ### Determinants and partial derivatives in coordinates -/

/-- The determinant of three vectors of Euclidean three-space in the standard basis, in
coordinates. -/
theorem basisFun_det_eq_coord (a b c : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c] =
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0) := by
  rw [basisFun_det_eq_inner_cross, Knot.inner_eq_three]
  simp only [Knot.cross]
  simp
  ring

/-- The determinant of two vectors of Euclidean three-space and the vertical unit vector is the
determinant of the two vectors in the plane. -/
theorem basisFun_det_vertical (a b : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, !₂[(0 : ℝ), 0, 1]] =
      a 0 * b 1 - a 1 * b 0 := by
  rw [basisFun_det_eq_coord]
  simp

/-- The value on a vector of the derivative of a differentiable map of the plane is the
derivative of the map along the line in the direction of the vector. -/
theorem fderiv_apply_eq_of_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ × ℝ → V} {p w : ℝ × ℝ} {F' : V} (hF : DifferentiableAt ℝ F p)
    (h : HasDerivAt (fun u : ℝ => F (p + u • w)) F' 0) : fderiv ℝ F p w = F' :=
  (HasFDerivAt.hasLineDerivAt hF.hasFDerivAt w).unique h

/-- A map of the plane to Euclidean three-space with differentiable coordinates is
differentiable. -/
private theorem differentiableAt_vec3 {a b c : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hc : DifferentiableAt ℝ c p) :
    DifferentiableAt ℝ (fun q => (!₂[a q, b q, c q] : EuclideanSpace ℝ (Fin 3))) p := by
  rw [differentiableAt_euclidean]
  intro k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc

/-- The hill is differentiable, with its derivative. -/
private theorem hasDerivAt_hill (x : ℝ) : HasDerivAt hill (deriv hill x) x :=
  ((contDiff_hill.differentiable (by simp)) x).hasDerivAt

/-- The lengthwise parameter of a band run through with the speed `v`, along the line of the
core. -/
private theorem hasDerivAt_affine (A v s : ℝ) : HasDerivAt (fun u : ℝ => A + v * (s + u)) v 0 :=
  ((((hasDerivAt_id' (0 : ℝ)).const_add s).const_mul v).const_add A).congr_deriv (mul_one v)

/-- The height of the hill over the lengthwise parameter, along the line of the core. -/
private theorem hasDerivAt_hill_affine (A v s : ℝ) :
    HasDerivAt (fun u : ℝ => hill (A + v * (s + u))) (v * deriv hill (A + v * s)) 0 := by
  have hh : HasDerivAt hill (deriv hill (A + v * s)) (A + v * (s + 0)) := by
    rw [add_zero]
    exact hasDerivAt_hill _
  exact (hh.comp (0 : ℝ) (hasDerivAt_affine A v s)).congr_deriv (mul_comm _ _)

/-! ### The flat arms of the crossing -/

/-- The upper arm of the standard crossing, run through with the speeds `v` and `eps`, is
differentiable at the points of its core. -/
theorem differentiableAt_overStrip_affine (A v eps s : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2)) (s, 0) := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => A + v * q.1) (s, 0) :=
    (differentiableAt_fst.const_mul v).const_add A
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => eps * q.2 / 4) (s, 0) := by fun_prop
  exact differentiableAt_vec3 h1 h2
    ((contDiff_hill.differentiable (by simp)).differentiableAt.comp _ h1)

/-- The lower arm of the standard crossing, run through with the speeds `v` and `eps`, is
differentiable at the points of its core. -/
theorem differentiableAt_underStrip_affine (A v eps s : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2)) (s, 0) := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => A + v * q.1) (s, 0) :=
    (differentiableAt_fst.const_mul v).const_add A
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => eps * q.2 / 4) (s, 0) := by fun_prop
  exact differentiableAt_vec3 h2 h1
    ((contDiff_hill.differentiable (by simp)).differentiableAt.comp _ h1).neg

/-- The lengthwise derivative of the upper arm of the standard crossing at a point of its
core. -/
theorem fderiv_overStrip_affine_fst (A v eps s : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2)) (s, 0) (1, 0) =
      !₂[v, 0, v * deriv hill (A + v * s)] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_overStrip_affine A v eps s) ?_
  have key := EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_affine A v s)
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_hill_affine A v s)
  have hfun : (fun u : ℝ => (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2))
      ((s, 0) + u • ((1 : ℝ), (0 : ℝ)))) =
      fun u => !₂[A + v * (s + u), 0, hill (A + v * (s + u))] := by
    funext u
    simp [overStrip]
  rw [hfun]
  exact key

/-- The transversal derivative of the upper arm of the standard crossing at a point of its
core. -/
theorem fderiv_overStrip_affine_snd (A v eps s : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2)) (s, 0) (0, 1) =
      !₂[0, eps / 4, 0] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_overStrip_affine A v eps s) ?_
  simpa using hasDerivAt_overStrip_transversal eps (A + v * s)

/-- The lengthwise derivative of the lower arm of the standard crossing at a point of its
core. -/
theorem fderiv_underStrip_affine_fst (A v eps s : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2)) (s, 0) (1, 0) =
      !₂[0, v, -(v * deriv hill (A + v * s))] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_underStrip_affine A v eps s) ?_
  have key := EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (hasDerivAt_affine A v s) (hasDerivAt_hill_affine A v s).neg
  have hfun : (fun u : ℝ => (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2))
      ((s, 0) + u • ((1 : ℝ), (0 : ℝ)))) =
      fun u => !₂[0, A + v * (s + u), -hill (A + v * (s + u))] := by
    funext u
    simp [underStrip]
  rw [hfun]
  exact key

/-- The transversal derivative of the lower arm of the standard crossing at a point of its
core. -/
theorem fderiv_underStrip_affine_snd (A v eps s : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2)) (s, 0) (0, 1) =
      !₂[eps / 4, 0, 0] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_underStrip_affine A v eps s) ?_
  simpa using hasDerivAt_underStrip_transversal eps (A + v * s)

/-- The upper arm of the standard crossing, run through with the speeds `v` and `eps`, runs
around in the plane in the sense of the sign of `v * eps`. -/
theorem det_overStrip_plane (A v eps s : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2)) (s, 0) (1, 0),
        fderiv ℝ (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2)) (s, 0) (0, 1),
        !₂[(0 : ℝ), 0, 1]] = v * eps / 4 := by
  rw [fderiv_overStrip_affine_fst, fderiv_overStrip_affine_snd, basisFun_det_vertical]
  simp
  ring

/-- The lower arm of the standard crossing, run through with the speeds `v` and `eps`, runs
around in the plane in the sense opposite to the sign of `v * eps`. -/
theorem det_underStrip_plane (A v eps s : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2)) (s, 0) (1, 0),
        fderiv ℝ (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2)) (s, 0) (0, 1),
        !₂[(0 : ℝ), 0, 1]] = -(v * eps / 4) := by
  rw [fderiv_underStrip_affine_fst, fderiv_underStrip_affine_snd, basisFun_det_vertical]
  simp
  ring

/-! ### The turned arms of the crossing -/

/-- The upper arm of the standard crossing turned about its core, run through lengthwise with
the speed `v`, is differentiable at the points of its core. -/
theorem differentiableAt_turnedOver_affine (A v e₁ s : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => turnedOver e₁ (A + v * q.1, q.2)) (s, 0) := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((A + v * q.1, q.2) : ℝ × ℝ)) (s, 0) :=
    ((differentiableAt_fst.const_mul v).const_add A).prodMk differentiableAt_snd
  exact ((contDiff_turnedOver e₁).differentiable (by simp)).differentiableAt.comp _ h1

/-- The lower arm of the standard crossing turned about its core, run through lengthwise with
the speed `v`, is differentiable at the points of its core. -/
theorem differentiableAt_turnedUnder_affine (A v e₂ s : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => turnedUnder e₂ (A + v * q.1, q.2)) (s, 0) := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((A + v * q.1, q.2) : ℝ × ℝ)) (s, 0) :=
    ((differentiableAt_fst.const_mul v).const_add A).prodMk differentiableAt_snd
  exact ((contDiff_turnedUnder e₂).differentiable (by simp)).differentiableAt.comp _ h1

/-- The transversal derivative of the turned upper arm at a point of its core. -/
theorem fderiv_turnedOver_affine_snd (A v e₁ s : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => turnedOver e₁ (A + v * q.1, q.2)) (s, 0) (0, 1) =
      !₂[0, e₁ / 4 * Real.cos (angle (A + v * s)), Real.sin (angle (A + v * s)) / 4] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_turnedOver_affine A v e₁ s) ?_
  simpa using hasDerivAt_turnedOver_transversal e₁ (A + v * s)

/-- The transversal derivative of the turned lower arm at a point of its core. -/
theorem fderiv_turnedUnder_affine_snd (A v e₂ s : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => turnedUnder e₂ (A + v * q.1, q.2)) (s, 0) (0, 1) =
      !₂[e₂ / 4 * Real.cos (angle (A + v * s)), 0, Real.sin (angle (A + v * s)) / 4] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_turnedUnder_affine A v e₂ s) ?_
  simpa using hasDerivAt_turnedUnder_transversal e₂ (A + v * s)

/-- **The turned upper arm stands on one side of the flat one.**  The determinant of the two
partial derivatives of the flat upper arm of the standard crossing and of the transversal
derivative of the arm turned about its core is the sine of the angle of the turn, up to the
speeds `v` and `eps` of the parameters of the flat arm. -/
theorem det_overStrip_turnedOver (A v eps e₁ s : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2)) (s, 0) (1, 0),
        fderiv ℝ (fun q : ℝ × ℝ => overStrip (A + v * q.1, eps * q.2)) (s, 0) (0, 1),
        fderiv ℝ (fun q : ℝ × ℝ => turnedOver e₁ (A + v * q.1, q.2)) (s, 0) (0, 1)] =
      v * eps * Real.sin (angle (A + v * s)) / 16 := by
  rw [fderiv_overStrip_affine_fst, fderiv_overStrip_affine_snd, fderiv_turnedOver_affine_snd,
    basisFun_det_eq_coord]
  simp
  ring

/-- **The turned lower arm stands on the other side of the flat one.**  The determinant of the
two partial derivatives of the flat lower arm of the standard crossing and of the transversal
derivative of the arm turned about its core is minus the sine of the angle of the turn, up to
the speeds `v` and `eps` of the parameters of the flat arm. -/
theorem det_underStrip_turnedUnder (A v eps e₂ s : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2)) (s, 0) (1, 0),
        fderiv ℝ (fun q : ℝ × ℝ => underStrip (A + v * q.1, eps * q.2)) (s, 0) (0, 1),
        fderiv ℝ (fun q : ℝ × ℝ => turnedUnder e₂ (A + v * q.1, q.2)) (s, 0) (0, 1)] =
      -(v * eps * Real.sin (angle (A + v * s)) / 16) := by
  rw [fderiv_underStrip_affine_fst, fderiv_underStrip_affine_snd,
    fderiv_turnedUnder_affine_snd, basisFun_det_eq_coord]
  simp
  ring

/-! ### The strips of the smoothings -/

section Strip

variable {d d' : Fin 4}

/-- The strip of a smoothing is differentiable. -/
private theorem differentiableAt_smoothingStrip (v v' : ℝ × ℝ) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (smoothingStrip v v') p :=
  ((contDiff_smoothingStrip v v').differentiable (by simp)).differentiableAt

/-- The derivative of the strip of a smoothing has its values in the plane. -/
theorem fderiv_smoothingStrip_apply_two (v v' : ℝ × ℝ) (p w : ℝ × ℝ) :
    fderiv ℝ (smoothingStrip v v') p w 2 = 0 := by
  have h1 : HasFDerivAt (⇑(EuclideanSpace.proj (2 : Fin 3)) ∘ smoothingStrip v v')
      ((EuclideanSpace.proj (2 : Fin 3)).comp (fderiv ℝ (smoothingStrip v v') p)) p :=
    (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp p
      (differentiableAt_smoothingStrip v v' p).hasFDerivAt
  have hfun : ⇑(EuclideanSpace.proj (2 : Fin 3)) ∘ smoothingStrip v v' = fun _ => (0 : ℝ) :=
    funext fun q => smoothingStrip_apply_two v v' q
  rw [hfun] at h1
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) (h1.unique (hasFDerivAt_const (0 : ℝ) p))

/-- The determinant in the plane of the two partial derivatives of the strip of a smoothing. -/
private def stripJacobian (d d' : Fin 4) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (smoothingStrip (axis d) (axis d')) p (1, 0) 0 *
      fderiv ℝ (smoothingStrip (axis d) (axis d')) p (0, 1) 1 -
    fderiv ℝ (smoothingStrip (axis d) (axis d')) p (1, 0) 1 *
      fderiv ℝ (smoothingStrip (axis d) (axis d')) p (0, 1) 0

/-- The determinant of the strip of a smoothing is continuous. -/
private theorem continuous_stripJacobian (d d' : Fin 4) : Continuous (stripJacobian d d') := by
  have hc : Continuous (fderiv ℝ (smoothingStrip (axis d) (axis d'))) :=
    (contDiff_smoothingStrip _ _).continuous_fderiv (by simp)
  have hk : ∀ (w : ℝ × ℝ) (k : Fin 3),
      Continuous fun p => fderiv ℝ (smoothingStrip (axis d) (axis d')) p w k := fun w k =>
    (EuclideanSpace.proj k).continuous.comp (hc.clm_apply continuous_const)
  exact ((hk _ 0).mul (hk _ 1)).sub ((hk _ 1).mul (hk _ 0))

/-- The determinant of the strip of a smoothing does not vanish on the closed strip. -/
private theorem stripJacobian_ne_zero (h : d' = d + 1 ∨ d' = d + 3) {p : ℝ × ℝ}
    (ht : |p.2| ≤ 1) : stripJacobian d d' p ≠ 0 := by
  intro h0
  have hinj : Function.Injective (fderiv ℝ (smoothingStrip (axis d) (axis d')) p) :=
    injective_fderiv_smoothingStrip h (T := p.1) (t := p.2) ht
  set L := fderiv ℝ (smoothingStrip (axis d) (axis d')) p with hL
  have a2 : L (1, 0) 2 = 0 := fderiv_smoothingStrip_apply_two _ _ _ _
  have b2 : L (0, 1) 2 = 0 := fderiv_smoothingStrip_apply_two _ _ _ _
  have h0' : L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0 = 0 := h0
  have hcomb : ∀ x y : ℝ, L (x, y) = x • L (1, 0) + y • L (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have e1 : L (-(L (0, 1) 0), L (1, 0) 0) = L 0 := by
    rw [hcomb, map_zero]
    ext k
    fin_cases k
    · simp
      ring
    · simp
      linarith
    · simp [a2, b2]
  have e2 : L (-(L (0, 1) 1), L (1, 0) 1) = L 0 := by
    rw [hcomb, map_zero]
    ext k
    fin_cases k
    · simp
      linarith
    · simp
      ring
    · simp [a2, b2]
  have a0 : L (1, 0) 0 = 0 := (Prod.ext_iff.1 (hinj e1)).2
  have a1 : L (1, 0) 1 = 0 := (Prod.ext_iff.1 (hinj e2)).2
  have e3 : L (1, 0) = L 0 := by
    rw [map_zero]
    ext k
    fin_cases k
    · simpa using a0
    · simpa using a1
    · simpa using a2
  exact one_ne_zero (Prod.ext_iff.1 (hinj e3)).1

/-- The determinant of the strip of a smoothing on its entry end. -/
private theorem stripJacobian_entry (h : d' = d + 1 ∨ d' = d + 3) :
    stripJacobian d d' (-2, 0) = 1 / 4 := by
  have hev : smoothingStrip (axis d) (axis d') =ᶠ[𝓝 ((-2 : ℝ), (0 : ℝ))]
      fun p => flatEnd (axis d) (1 / 4 - p.1) (-p.2) := by
    have hopen : IsOpen {p : ℝ × ℝ | p.1 < -(3 / 2) ∧ |p.2| < 1} :=
      (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    filter_upwards [hopen.mem_nhds (show ((-2 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ |
      p.1 < -(3 / 2) ∧ |p.2| < 1} from ⟨by norm_num, by simp⟩)] with p hp
    exact smoothingStrip_of_le h hp.1.le hp.2.le
  have hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => flatEnd (axis d) (1 / 4 - p.1) (-p.2))
      (-2, 0) := by
    unfold flatEnd
    exact differentiableAt_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 : fderiv ℝ (fun p : ℝ × ℝ => flatEnd (axis d) (1 / 4 - p.1) (-p.2)) (-2, 0) (1, 0) =
      !₂[-(axis d).1, -(axis d).2, 0] := by
    refine fderiv_apply_eq_of_hasDerivAt hF ?_
    have k1 : HasDerivAt (fun u : ℝ => (1 / 4 - (-2 + u)) * (axis d).1) (-(axis d).1) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add (-2)).const_sub (1 / 4)).mul_const _).congr_deriv
        (by ring)
    have k2 : HasDerivAt (fun u : ℝ => (1 / 4 - (-2 + u)) * (axis d).2) (-(axis d).2) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add (-2)).const_sub (1 / 4)).mul_const _).congr_deriv
        (by ring)
    have key := EuclideanSurface.hasDerivAt_vec3 k1 k2 (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hfun : (fun u : ℝ => (fun p : ℝ × ℝ => flatEnd (axis d) (1 / 4 - p.1) (-p.2))
        ((-2, 0) + u • ((1 : ℝ), (0 : ℝ)))) =
        fun u => !₂[(1 / 4 - (-2 + u)) * (axis d).1, (1 / 4 - (-2 + u)) * (axis d).2, 0] := by
      funext u
      simp [flatEnd]
    rw [hfun]
    exact key
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => flatEnd (axis d) (1 / 4 - p.1) (-p.2)) (-2, 0) (0, 1) =
      !₂[(axis d).2 / 4, -((axis d).1 / 4), 0] := by
    refine fderiv_apply_eq_of_hasDerivAt hF ?_
    have k1 : HasDerivAt (fun u : ℝ => (1 / 4 - -2) * (axis d).1 - -u / 4 * (axis d).2)
        ((axis d).2 / 4) 0 :=
      (((((hasDerivAt_id' (0 : ℝ)).neg.div_const 4).mul_const _).const_sub _)).congr_deriv
        (by ring)
    have k2 : HasDerivAt (fun u : ℝ => (1 / 4 - -2) * (axis d).2 + -u / 4 * (axis d).1)
        (-((axis d).1 / 4)) 0 :=
      (((((hasDerivAt_id' (0 : ℝ)).neg.div_const 4).mul_const _).const_add _)).congr_deriv
        (by ring)
    have key := EuclideanSurface.hasDerivAt_vec3 k1 k2 (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hfun : (fun u : ℝ => (fun p : ℝ × ℝ => flatEnd (axis d) (1 / 4 - p.1) (-p.2))
        ((-2, 0) + u • ((0 : ℝ), (1 : ℝ)))) =
        fun u => !₂[(1 / 4 - -2) * (axis d).1 - -u / 4 * (axis d).2,
          (1 / 4 - -2) * (axis d).2 + -u / 4 * (axis d).1, 0] := by
      funext u
      simp [flatEnd]
    rw [hfun]
    exact key
  have hnorm : (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 := by
    fin_cases d <;> simp [axis]
  rw [stripJacobian, hev.fderiv_eq, h1, h2]
  simp
  linear_combination hnorm / 4

/-- **The strip of a smoothing is positively oriented in the plane.**  On the closed strip
`|t| ≤ 1` the determinant of the two partial derivatives of the strip of a smoothing and of the
vertical unit vector is positive. -/
theorem det_smoothingStrip_pos (h : d' = d + 1 ∨ d' = d + 3) {T t : ℝ} (ht : |t| ≤ 1) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t) (1, 0),
        fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, t) (0, 1), !₂[(0 : ℝ), 0, 1]] := by
  rw [basisFun_det_vertical]
  show 0 < stripJacobian d d' (T, t)
  by_contra hneg
  have hlt : stripJacobian d d' (T, t) < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (stripJacobian_ne_zero h ht)
  have hγ : Continuous fun l : ℝ => ((-2 + l * (T + 2), l * t) : ℝ × ℝ) := by fun_prop
  have hf : ContinuousOn (fun l : ℝ => stripJacobian d d' (-2 + l * (T + 2), l * t))
      (Icc 0 1) := ((continuous_stripJacobian d d').comp hγ).continuousOn
  have h0 : stripJacobian d d' (-2 + 0 * (T + 2), 0 * t) = 1 / 4 := by
    rw [zero_mul, zero_mul, add_zero]
    exact stripJacobian_entry h
  have h1 : stripJacobian d d' (-2 + 1 * (T + 2), 1 * t) = stripJacobian d d' (T, t) := by
    rw [one_mul, one_mul, neg_add_cancel_comm_assoc]
  obtain ⟨l, hl, hl0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf
    (show (0 : ℝ) ∈ Icc (stripJacobian d d' (-2 + 1 * (T + 2), 1 * t))
      (stripJacobian d d' (-2 + 0 * (T + 2), 0 * t)) from
      ⟨by rw [h1]; exact hlt.le, by rw [h0]; norm_num⟩)
  refine stripJacobian_ne_zero h (p := (-2 + l * (T + 2), l * t)) ?_ hl0
  show |l * t| ≤ 1
  rw [abs_mul, abs_of_nonneg hl.1]
  exact mul_le_one₀ hl.2 (abs_nonneg t) ht

/-- The strip of a smoothing, run through lengthwise by a function `θ` and across with the
speed `e`, is differentiable at the points of its core where `θ` is. -/
theorem differentiableAt_smoothingStrip_comp {θ : ℝ → ℝ} {s : ℝ} (e : ℝ)
    (hθ : DifferentiableAt ℝ θ s) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0) := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((θ q.1, e * q.2) : ℝ × ℝ)) (s, 0) :=
    (hθ.comp (s, (0 : ℝ)) differentiableAt_fst).prodMk (differentiableAt_snd.const_mul e)
  exact (differentiableAt_smoothingStrip _ _ _).comp _ h1

/-- The upright ribbon over the core of the strip of a smoothing, run through lengthwise by a
function `θ`, is differentiable at the points of its core where `θ` is. -/
theorem differentiableAt_standing {θ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      (!₂[smoothingStrip (axis d) (axis d') (θ q.1, 0) 0,
        smoothingStrip (axis d) (axis d') (θ q.1, 0) 1, q.2 / 4] : EuclideanSpace ℝ (Fin 3)))
      (s, 0) := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((θ q.1, 0) : ℝ × ℝ)) (s, 0) :=
    (hθ.comp (s, (0 : ℝ)) differentiableAt_fst).prodMk (differentiableAt_const 0)
  have h2 : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, 0)) (s, 0) :=
    (differentiableAt_smoothingStrip _ _ _).comp _ h1
  have h3 : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.2 / 4) (s, 0) := by fun_prop
  exact differentiableAt_vec3 (differentiableAt_euclidean.1 h2 0)
    (differentiableAt_euclidean.1 h2 1) h3

/-- The lengthwise derivative of a reparametrised strip of a smoothing at a point of its
core. -/
theorem fderiv_smoothingStrip_comp_fst {θ : ℝ → ℝ} {s : ℝ} (e : ℝ)
    (hθ : DifferentiableAt ℝ θ s) :
    fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0)
        (1, 0) =
      deriv θ s • fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0) (1, 0) := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_smoothingStrip_comp e hθ) ?_
  have hθ' : HasDerivAt (fun u : ℝ => θ (s + u)) (deriv θ s) 0 := by
    have h1 : HasDerivAt θ (deriv θ s) (s + 0) := by
      rw [add_zero]
      exact hθ.hasDerivAt
    exact (h1.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add s)).congr_deriv (mul_one _)
  have hm : HasDerivAt (fun u : ℝ => ((θ (s + u), 0) : ℝ × ℝ)) (deriv θ s, 0) 0 :=
    hθ'.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hP : HasFDerivAt (smoothingStrip (axis d) (axis d'))
      (fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0)) (θ (s + 0), 0) := by
    rw [add_zero]
    exact (differentiableAt_smoothingStrip _ _ _).hasFDerivAt
  have key := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((θ (s + u), 0) : ℝ × ℝ))
    (0 : ℝ) hP hm
  have hv : ((deriv θ s, 0) : ℝ × ℝ) = deriv θ s • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [hv, map_smul] at key
  have hfun : (fun u : ℝ => (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d')
      (θ q.1, e * q.2)) ((s, 0) + u • ((1 : ℝ), (0 : ℝ)))) =
      smoothingStrip (axis d) (axis d') ∘ fun u : ℝ => ((θ (s + u), 0) : ℝ × ℝ) := by
    funext u
    simp
  rw [hfun]
  exact key

/-- The transversal derivative of a reparametrised strip of a smoothing at a point of its
core. -/
theorem fderiv_smoothingStrip_comp_snd {θ : ℝ → ℝ} {s : ℝ} (e : ℝ)
    (hθ : DifferentiableAt ℝ θ s) :
    fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0)
        (0, 1) =
      e • fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0) (0, 1) := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_smoothingStrip_comp e hθ) ?_
  have hm : HasDerivAt (fun u : ℝ => ((θ s, e * u) : ℝ × ℝ)) (0, e) 0 :=
    (hasDerivAt_const (0 : ℝ) (θ s)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).const_mul e).congr_deriv (mul_one e))
  have hP : HasFDerivAt (smoothingStrip (axis d) (axis d'))
      (fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0)) (θ s, e * 0) := by
    rw [mul_zero]
    exact (differentiableAt_smoothingStrip _ _ _).hasFDerivAt
  have key := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((θ s, e * u) : ℝ × ℝ))
    (0 : ℝ) hP hm
  have hv : ((0, e) : ℝ × ℝ) = e • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_smul] at key
  have hfun : (fun u : ℝ => (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d')
      (θ q.1, e * q.2)) ((s, 0) + u • ((0 : ℝ), (1 : ℝ)))) =
      smoothingStrip (axis d) (axis d') ∘ fun u : ℝ => ((θ s, e * u) : ℝ × ℝ) := by
    funext u
    simp
  rw [hfun]
  exact key

/-- The transversal derivative of the upright ribbon over the core of the strip of a
smoothing. -/
theorem fderiv_standing_snd {θ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s) :
    fderiv ℝ (fun q : ℝ × ℝ =>
      (!₂[smoothingStrip (axis d) (axis d') (θ q.1, 0) 0,
        smoothingStrip (axis d) (axis d') (θ q.1, 0) 1, q.2 / 4] : EuclideanSpace ℝ (Fin 3)))
      (s, 0) (0, 1) = !₂[0, 0, 1 / 4] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_standing hθ) ?_
  have k3 : HasDerivAt (fun u : ℝ => u / 4) (1 / 4) 0 := (hasDerivAt_id' (0 : ℝ)).div_const 4
  have key := EuclideanSurface.hasDerivAt_vec3
    (hasDerivAt_const (0 : ℝ) (smoothingStrip (axis d) (axis d') (θ s, 0) 0))
    (hasDerivAt_const (0 : ℝ) (smoothingStrip (axis d) (axis d') (θ s, 0) 1)) k3
  have hfun : (fun u : ℝ => (fun q : ℝ × ℝ =>
      (!₂[smoothingStrip (axis d) (axis d') (θ q.1, 0) 0,
        smoothingStrip (axis d) (axis d') (θ q.1, 0) 1, q.2 / 4] : EuclideanSpace ℝ (Fin 3)))
      ((s, 0) + u • ((0 : ℝ), (1 : ℝ)))) =
      fun u => !₂[smoothingStrip (axis d) (axis d') (θ s, 0) 0,
        smoothingStrip (axis d) (axis d') (θ s, 0) 1, u / 4] := by
    funext u
    simp
  rw [hfun]
  exact key

/-- **The upright ribbon over the core of a strip of a smoothing stands on one side of the
strip.**  The determinant of the two partial derivatives of the strip of a smoothing, run
through lengthwise by a function `θ` and across with the speed `e`, and of the transversal
derivative of the upright ribbon over its core is the determinant of the strip in the plane,
up to the speeds of the parameters. -/
theorem det_smoothingStrip_standing {θ : ℝ → ℝ} {s e : ℝ} (hθ : DifferentiableAt ℝ θ s) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0)
          (1, 0),
        fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0)
          (0, 1),
        fderiv ℝ (fun q : ℝ × ℝ =>
          (!₂[smoothingStrip (axis d) (axis d') (θ q.1, 0) 0,
            smoothingStrip (axis d) (axis d') (θ q.1, 0) 1, q.2 / 4] :
              EuclideanSpace ℝ (Fin 3))) (s, 0) (0, 1)] =
      deriv θ s * e / 4 * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0) (1, 0),
          fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0) (0, 1), !₂[(0 : ℝ), 0, 1]] := by
  rw [fderiv_smoothingStrip_comp_fst e hθ, fderiv_smoothingStrip_comp_snd e hθ,
    fderiv_standing_snd hθ, basisFun_det_eq_coord, basisFun_det_vertical]
  simp
  ring

/-- **A reparametrised strip of a smoothing in the plane.**  The determinant of the two partial
derivatives of the strip of a smoothing, run through lengthwise by a function `θ` and across
with the speed `e`, and of the vertical unit vector is the determinant of the strip, up to the
speeds of the parameters. -/
theorem det_smoothingStrip_plane {θ : ℝ → ℝ} {s e : ℝ} (hθ : DifferentiableAt ℝ θ s) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0)
          (1, 0),
        fderiv ℝ (fun q : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) (s, 0)
          (0, 1), !₂[(0 : ℝ), 0, 1]] =
      deriv θ s * e * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0) (1, 0),
          fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0) (0, 1), !₂[(0 : ℝ), 0, 1]] := by
  rw [fderiv_smoothingStrip_comp_fst e hθ, fderiv_smoothingStrip_comp_snd e hθ,
    basisFun_det_vertical, basisFun_det_vertical]
  simp
  ring

end Strip

end Skein.Bridge
