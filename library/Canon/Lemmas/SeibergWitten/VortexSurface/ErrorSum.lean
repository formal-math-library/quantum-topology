/-
The Seiberg-Witten equations on the product near a field.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.GradientAdd
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.Equations
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates

/-!
# The equations near a field

The error of a connection and a spinor in the Seiberg-Witten equations on the product is a
polynomial of degree two.

## Main result

* `SeibergWitten.VortexSurface.pathError_add`: the error near a field.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open FarTopology.InstantonClosed (FrameFields systemApply)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}

/-- The error in terms of the slices. -/
private theorem pathError_eq (w : ℝ → Y → Fin 3 → ℝ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2) (t : ℝ) (y : Y) :
    pathError he u w A φ t y = extendedSection (0,
        timeDeriv 1 (fun s => ((fun y => imPart (A s y), φ s) : MonopoleFloer.Field Y)) t +
        gradient he u (perturbation 0 0 0) (fun y => imPart (A t y), φ t) +
        orbitDirection he u (fun y => imPart (A t y), φ t) (fun y => (A t y).re / 2)) y +
      WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w t y), 0) := by
  rw [timeDeriv_add_gradient_add_orbitDirection hA, extendedSection_apply, pathError]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ (add_zero _).symm)
  have h1 : (pathCurvature he u A t y - φ t y * imQ (direction he u y) * star (φ t y)) =
      imQ (imPart (pathCurvature he u A t y - φ t y * imQ (direction he u y) * star (φ t y) +
        (0 : ℝ) • imQ ((0 : Y → Fin 3 → ℝ) y) - imQ ((0 : Y → Fin 3 → ℝ) y))) := by
    rw [← VortexLine.imQ_spinorVector, pathCurvature]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart]
  change (1 / 2 : ℝ) • (_ + _) = (1 / 2 : ℝ) • imQ (imPart _) - ((0 : ℝ) : ℍ[ℝ]) + _
  rw [← h1, Quaternion.coe_zero, sub_zero, smul_add]
  rfl

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)

omit [IsManifold (𝓡 3) ∞ Y] in
include hA hV in
/-- The one-form of a connection after a smooth variation is smooth. -/
theorem contMDiff_sub_two_mul_star_fst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × Y => A p.1 p.2 - 2 * star (V p.1 p.2).fst := by
  have h := contMDiff_star_quaternion ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)
  simp only [two_mul]
  exact hA.sub (h.add h)

omit [IsManifold (𝓡 3) ∞ Y] in
include hφ hV in
/-- The spinor after a smooth variation is smooth. -/
theorem contMDiff_add_snd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × Y => φ p.1 p.2 + (V p.1 p.2).snd :=
  hφ.add ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)

include hu hu0 hA hφ hV

/-- **The equations near a field.** The real part of the first component of the linearised
equations is the gauge condition. -/
theorem pathError_add (w : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) {E : SpinorPair}
    (hE : E = pathError he u w A φ t y + pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y)) :
    pathError he u w (fun t y => A t y - 2 * star (V t y).fst)
      (fun t y => φ t y + (V t y).snd) t y = WithLp.toLp 2 (E.fst.im, E.snd) := by
  have hn := contMDiff_direction he u hu hu0
  have hV1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => (V p.1 p.2).fst :=
    (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV
  have hV2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => (V p.1 p.2).snd :=
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV
  set z : ℝ → MonopoleFloer.Field Y := fun s => (fun y => imPart (A s y), φ s) with hz
  set W : ℝ → Extended Y := fun s => extendedSection.symm (V s) with hW
  have hz1 : IsSmoothField (z t) :=
    ⟨imVecCLM.contMDiff.comp (IsSmoothFunctionFamily.contMDiff hA t),
      IsSmoothFunctionFamily.contMDiff hφ t⟩
  have h1 (s : ℝ) : ((fun y => imPart (A s y - 2 * star (V s y).fst),
      fun y => φ s y + (V s y).snd) : MonopoleFloer.Field Y) = z s + (W s).2 := by
    refine Prod.ext (funext fun y => ?_) rfl
    funext k
    fin_cases k <;> simp [hz, hW, imPart, extendedSection, two_mul] <;> ring
  have h2 : (fun y => (A t y - 2 * star (V t y).fst).re / 2) =
      (fun y => (A t y).re / 2) + (W t).1 := by
    funext y
    simp [hW, extendedSection, two_mul]
    ring
  have h3 : timeDeriv 1 (fun s => z s + (W s).2) t =
      timeDeriv 1 z t + timeDeriv 1 (fun s => (W s).2) t := by
    have h7 (y : Y) : DifferentiableAt ℝ (fun s => (W s).2.1 y) t := by
      have h8 (s : ℝ) : (W s).2.1 y = (2 : ℝ) • imVecCLM (V s y).fst := by
        funext k
        fin_cases k <;> rfl
      simp only [h8]
      exact (imVecCLM.differentiableAt.comp t (IsSmoothFunctionFamily.differentiableAt
        (u := fun t y => (V t y).fst) hV1 y t)).const_smul (2 : ℝ)
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · have h := deriv_fun_add (imVecCLM.differentiableAt.comp t
        (IsSmoothFunctionFamily.differentiableAt hA y t)) (h7 y)
      simp only [timeDeriv, iteratedDeriv_one]
      exact h
    · simp only [timeDeriv, iteratedDeriv_one]
      exact deriv_fun_add (IsSmoothFunctionFamily.differentiableAt hφ y t)
        (IsSmoothFunctionFamily.differentiableAt (u := fun t y => (V t y).snd) hV2 y t)
  have h4 : orbitDirection he u (z t + (W t).2) ((fun y => (A t y).re / 2) + (W t).1) =
      orbitDirection he u (z t + (W t).2) (W t).1 + (orbitDirection he u (z t)
        (fun y => (A t y).re / 2) + (0, fun y => ((A t y).re / 2) •
          spinorSMul (direction he u y) Complex.I (V t y).snd)) := by
    have h7 : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) fun y => (A t y).re / 2 := by
      have h8 := ((innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp
        (IsSmoothFunctionFamily.contMDiff hA t)).mdifferentiable (by simp)
      refine fun y => ((h8 y).const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp [Quaternion.inner_def]
      ring
    have h9 : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) (W t).1 := by
      have h8 := ((innerSL ℝ (-1 : ℍ[ℝ])).contMDiff.comp (IsSmoothFunctionFamily.contMDiff
        (u := fun t y => (V t y).fst) hV1 t)).mdifferentiable (by simp)
      refine fun y => (h8 y).congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp [Quaternion.inner_def, hW, extendedSection]
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · have h := frameDeriv_fun_add e k (h7 y) (h9 y)
      simp only [orbitDirection, Prod.fst_add, Pi.add_apply, add_zero]
      rw [show frameDeriv e k ((fun y => (A t y).re / 2) + (W t).1) y = _ from h]
      ring
    · have h (a b : ℍ[ℝ]) : spinorSMul (direction he u y) Complex.I (a + b) =
          spinorSMul (direction he u y) Complex.I a +
            spinorSMul (direction he u y) Complex.I b := by
        simp only [spinorSMul_I, add_mul, neg_add]
      simp only [orbitDirection, Prod.snd_add, Pi.add_apply, h, add_smul, smul_add]
      change _ + _ = _ + (_ + _ • spinorSMul (direction he u y) Complex.I ((W t).2.2 y))
      abel
  have h5 := extendedSection_gradient_add (v := 0) (b := 0) hn hz1
    (.mk he (V t) (IsSmoothFunctionFamily.contMDiff hV t)) 0 y
  have h6 := pathError_eq (he := he) (u := u) (A := fun t y => A t y - 2 * star (V t y).fst)
    (φ := fun t y => φ t y + (V t y).snd) w (contMDiff_sub_two_mul_star_fst hA hV) t y
  simp only [h1, h2] at h6
  rw [h3, h4] at h6
  rw [coe_sliceOperator_zero] at h5
  have k1 (a b : MonopoleFloer.Field Y) : extendedSection ((0, a + b) : Extended Y) y =
      extendedSection ((0, a) : Extended Y) y + extendedSection ((0, b) : Extended Y) y := by
    have h := congrFun (map_add extendedSection ((0, a) : Extended Y) (0, b)) y
    rwa [Prod.mk_add_mk, add_zero] at h
  have k2 (f : Y → ℝ) (a : MonopoleFloer.Field Y) : extendedSection ((f, a) : Extended Y) y =
      extendedSection ((0, a) : Extended Y) y - WithLp.toLp 2 ((f y : ℍ[ℝ]), 0) := by
    simp only [extendedSection_apply]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;> simp
  have k3 : extendedSection ((0, timeDeriv 1 (fun s => (W s).2) t) : Extended Y) y =
      deriv (fun s => V s y) t -
        WithLp.toLp 2 ((((deriv (fun s => V s y) t).fst.re : ℝ) : ℍ[ℝ]), 0) := by
    have hd := IsSmoothFunctionFamily.differentiableAt hV y t
    have h7 (s : ℝ) : (W s).2.1 y =
        ((2 : ℝ) • imVecCLM.comp (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ])) (V s y) := by
      funext k
      fin_cases k <;> rfl
    have h8 (s : ℝ) : (W s).2.2 y = WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ] (V s y) := rfl
    rw [extendedSection_apply]
    simp only [timeDeriv, iteratedDeriv_one, h7, h8]
    have h9 (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (L : SpinorPair →L[ℝ] F) :
        deriv (fun s => L (V s y)) t = L (deriv (fun s => V s y) t) :=
      (L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    rw [h9, h9]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imVecCLM, imVec]
    · simp
  have k4 : fieldTerm 1 (direction he u y) (A t y) (φ t y) (V t y) =
      (massTerm ((z t).2 y * imQ (direction he u y)) (V t y) +
        WithLp.toLp 2 (0, (1 / 2 : ℝ) • (imQ ((z t).1 y) * (V t y).snd * imQ (direction he u y)))) +
      extendedSection ((0, (0, fun y => ((A t y).re / 2) •
          spinorSMul (direction he u y) Complex.I (V t y).snd)) : Extended Y) y := by
    have h7 : (A t y).im = imQ ((z t).1 y) := by
      ext <;> simp [hz, imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [fieldTerm, extendedSection_apply, h7, add_assoc]
    congr 1
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · simp only [spinorSMul_I, one_mul, sub_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc]
      simp
      module
  have k5 : pathQuadratic (direction he u y) (V t y) (V t y) = WithLp.toLp 2
      ((-(1 / 2) : ℝ) • ((V t y).snd * imQ (direction he u y) * star (V t y).snd),
        (V t y).fst * (V t y).snd * imQ (direction he u y)) := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;> simp [pathQuadratic, add_mul] <;>
      module
  obtain ⟨r, hr⟩ : ∃ r : ℝ, E = pathError he u w (fun t y => A t y - 2 * star (V t y).fst)
      (fun t y => φ t y + (V t y).snd) t y + WithLp.toLp 2 ((r : ℍ[ℝ]), 0) := by
    rw [k2] at h5
    simp only [FrameFields.coe_mk, systemApply] at h5
    rw [sliceTerm_eq_add, k1] at h5
    refine ⟨(deriv (fun s => V s y) t).fst.re - orbitAdjoint he u (z t) (W t).2 y, ?_⟩
    have h7 (a b : ℝ) : (WithLp.toLp 2 (((a - b : ℝ) : ℍ[ℝ]), 0) : SpinorPair) =
        WithLp.toLp 2 ((a : ℍ[ℝ]), 0) - WithLp.toLp 2 ((b : ℍ[ℝ]), 0) := by
      rw [Quaternion.coe_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
    rw [hE, pathError_eq w hA t y, h6, pathHessian_eq, h7, k4, k5]
    simp only [k1, k3, systemApply, one_smul]
    linear_combination (norm := abel) -h5
  have h9 : (pathError he u w (fun t y => A t y - 2 * star (V t y).fst)
      (fun t y => φ t y + (V t y).snd) t y).fst.re = 0 := by
    rw [h6]
    simp [extendedSection_apply, imQ_re]
  rw [hr]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · ext <;> simp [h9]
  · simp

end SeibergWitten.VortexSurface
