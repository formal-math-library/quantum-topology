/-
The equations of another frame as a polynomial of degree two in the variables of a reference frame.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.Pointwise
import Canon.Lemmas.SeibergWitten.Dirac
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra

/-!
# The transported equations as a polynomial

The Seiberg-Witten map of a second frame, read in the variables of a reference frame and weighted
by the ratio of the volumes, is the value at zero of the map of the reference frame plus a linear
expression in the jet and a bilinear one in its value.

## Main results

* `SeibergWitten.transported_seibergWittenAt`: the expansion.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The linear part of the transported equations at a point. -/
def transportLinear (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (u' : (x : M) → TangentSpace I x) (x : M) :
    (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) where
  toFun J := (frameRatio he e' x •
      dirac he' u' x 0 J.1.1 (fun i => ∑ k, frameMatrix he e' x i k • (J.2 k).1),
    fun l => -((J.2 (l + 1)).2 (l + 2) - (J.2 (l + 2)).2 (l + 1)
      - ∑ n, structureFunction he (l + 1) (l + 2) n x * J.1.2 n))
  map_add' J K := by
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [← smul_add, ← dirac_add]
      rfl
    · simp [mul_add, Finset.sum_add_distrib]
      ring
  map_smul' c J := by
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      have h : (fun i => ∑ k, frameMatrix he e' x i k • c • (J.2 k).1) =
          c • fun i => ∑ k, frameMatrix he e' x i k • (J.2 k).1 :=
        funext fun i => by simp [Finset.smul_sum, smul_comm c]
      rw [h, dirac_smul, smul_comm]
    · simp [mul_sub, Finset.mul_sum, mul_left_comm]

/-- The bilinear part of the transported equations, for a direction `n`, at a point. -/
def transportQuadratic (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (n : Fin 3 → ℝ) (x : M) :
    ℍ[ℝ] × (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun p q =>
      (frameRatio he e' x • (1 / 2 : ℝ) • spinorSMul n Complex.I
          (clifford (fun m => ∑ k, frameMatrix he e' x m k * p.2 k) q.1),
        fun l => frameRatio he e' x * ∑ k, frameMatrix he e' x k l *
          ((1 / 2) * (quadraticPolar n p.1 q.1 (Pi.single k 1)).im)))
    (fun p p' q => by
      refine Prod.ext ?_ (funext fun l => ?_)
      · have h : (fun m => ∑ k, frameMatrix he e' x m k * (p + p').2 k) =
            (fun m => ∑ k, frameMatrix he e' x m k * p.2 k) +
              fun m => ∑ k, frameMatrix he e' x m k * p'.2 k :=
          funext fun m => by simp [mul_add, Finset.sum_add_distrib]
        simp only [Prod.fst_add, h, clifford_add_left, spinorSMul_add, smul_add]
      · simp [quadraticPolar_im, clifford_add, spinorInner_add_left, mul_add,
          Finset.sum_add_distrib])
    (fun c p q => by
      refine Prod.ext ?_ (funext fun l => ?_)
      · have h : (fun m => ∑ k, frameMatrix he e' x m k * (c • p).2 k) =
            c • fun m => ∑ k, frameMatrix he e' x m k * p.2 k :=
          funext fun m => by simp [Finset.mul_sum, mul_left_comm]
        simp only [Prod.smul_fst, h, clifford_smul_left, spinorSMul_smul]
        module
      · simp [quadraticPolar_im, clifford_smul, spinorInner_smul_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring)
    (fun p q q' => by
      refine Prod.ext ?_ (funext fun l => ?_)
      · simp only [Prod.fst_add, clifford_add, spinorSMul_add, smul_add]
      · simp [quadraticPolar_im, spinorInner_add_right, mul_add, Finset.sum_add_distrib])
    (fun c p q => by
      refine Prod.ext ?_ (funext fun l => ?_)
      · simp only [Prod.smul_fst, clifford_smul, spinorSMul_smul]
        module
      · simp [quadraticPolar_im, spinorInner_smul_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring)

/-- **The transported equations are a polynomial of degree two**, with the value of the reference
map at zero as constant term. -/
theorem transported_seibergWittenAt [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u u' : (x : M) → TangentSpace I x}
    (hdir : direction he' u' = direction he u)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (hdet : 0 < (frameMatrix he e' x).det)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    ((frameRatio he e' x • (seibergWittenAt he' u' η x (transportJet he e' x J)).1,
      fun l => frameRatio he e' x * ∑ k, frameMatrix he e' x k l *
        (seibergWittenAt he' u' η x (transportJet he e' x J)).2 k) : ℍ[ℝ] × (Fin 3 → ℝ)) =
      seibergWittenAt he u η x 0 + transportLinear he he' u' x J
        + transportQuadratic he e' (direction he u x) x J.1 J.1 := by
  refine Prod.ext ?_ (funext fun l => ?_)
  · simp only [seibergWittenAt, transportJet, transportLinear, transportQuadratic, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mk₂_apply, Prod.fst_add]
    rw [dirac_eq_add he' u' x, smul_add, hdir]
    simp [dirac, spinorDeriv, clifford]
  · refine (transported_form_row he he' hdir η x hdet J l).trans ?_
    simp only [seibergWittenAt, transportLinear, transportQuadratic, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mk₂_apply, Prod.snd_add, Pi.add_apply, quadraticPolar_diag]
    simp [curvature, quadratic, spinorInner, clifford]
    ring

end SeibergWitten
