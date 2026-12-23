/-
The Seiberg-Witten map at a point is a quadratic polynomial in the first-order jet, with the
linearised operator as its derivative.
-/
import Canon.Lemmas.SeibergWitten.Dirac
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.SeibergWitten.LinearizationSymbol
import Canon.SeibergWitten.Monopole
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Seiberg-Witten map as a quadratic polynomial

At a point the linearised operator `T_(ψ,A)` depends affinely on `(ψ, a)`: it is the operator of
`(0, A₀)` plus an expression bilinear in `(ψ, a)` and the value of the triple on which it acts.
The Seiberg-Witten map is a polynomial of degree two in the jet, whose linear part at a jet is the
part of `T_(ψ,A)` on pairs `(φ, b)` and whose quadratic part is half of the bilinear expression.

## Main results

* `SeibergWitten.linearizationSymbol_eq_add_cross`: the operator is affine in the configuration.
* `SeibergWitten.seibergWittenAt_add`: the expansion of the Seiberg-Witten map.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

/-- A pair of a spinor and a one-form as a triple with vanishing function. -/
def pairToTriple : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).prod 0)

/-- A triple without its function. -/
def tripleToPair : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem pairToTriple_apply (p : ℍ[ℝ] × (Fin 3 → ℝ)) :
    pairToTriple p = (p.1, p.2, 0) := rfl

@[simp] theorem tripleToPair_apply (q : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleToPair q = (q.1, q.2.1) := rfl

/-- A jet of a pair as the jet of a triple with vanishing function. -/
def pairJetToTriple :
    (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ]
      (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  pairToTriple.prodMap (ContinuousLinearMap.pi fun i => pairToTriple.comp (ContinuousLinearMap.proj i))

@[simp] theorem pairJetToTriple_apply
    (K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    pairJetToTriple K = ((K.1.1, K.1.2, 0), fun i => ((K.2 i).1, (K.2 i).2, 0)) := rfl

/-- The bilinear expression in a configuration and a triple by which the linearised operator
differs from that of the configuration `(0, A₀)`, before continuity is recorded. -/
def linearizationCrossFun (n : Fin 3 → ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ))
    (q : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  ((1 / 2 : ℝ) • spinorSMul n Complex.I (clifford p.2 q.1)
      + (1 / 2 : ℝ) • spinorSMul n Complex.I (clifford q.2.1 p.1)
      - q.2.2 • spinorSMul n Complex.I p.1,
    fun k => (quadraticPolar n p.1 q.1 (Pi.single k 1)).im,
    -(spinorInner n q.1 p.1).im)

theorem quadraticPolar_im (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    (quadraticPolar n ψ φ v).im = -(1 / 2) * (spinorInner n (clifford v ψ) φ).im := by
  rw [quadraticPolar_eq]
  simp

theorem linearizationCrossFun_add_left (n : Fin 3 → ℝ) (p p' : ℍ[ℝ] × (Fin 3 → ℝ))
    (q : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearizationCrossFun n (p + p') q =
      linearizationCrossFun n p q + linearizationCrossFun n p' q := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [linearizationCrossFun, clifford_add_left, clifford_add, spinorSMul_add, smul_add]
    abel
  · simp [linearizationCrossFun, quadraticPolar_im, clifford_add, spinorInner_add_left]
    ring
  · simp [linearizationCrossFun, spinorInner_add_right]
    ring

theorem linearizationCrossFun_smul_left (n : Fin 3 → ℝ) (t : ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ))
    (q : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearizationCrossFun n (t • p) q = t • linearizationCrossFun n p q := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationCrossFun, Prod.smul_fst, Prod.smul_snd, clifford_smul_left,
      clifford_smul, spinorSMul_smul]
    module
  · simp [linearizationCrossFun, quadraticPolar_im, clifford_smul, spinorInner_smul_left]
    ring
  · simp [linearizationCrossFun, spinorInner_smul_right]

theorem linearizationCrossFun_add_right (n : Fin 3 → ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ))
    (q q' : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearizationCrossFun n p (q + q') =
      linearizationCrossFun n p q + linearizationCrossFun n p q' := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationCrossFun, Prod.fst_add, Prod.snd_add, clifford_add_left, clifford_add,
      spinorSMul_add]
    module
  · simp [linearizationCrossFun, quadraticPolar_im, spinorInner_add_right]
    ring
  · simp [linearizationCrossFun, spinorInner_add_left]
    ring

theorem linearizationCrossFun_smul_right (n : Fin 3 → ℝ) (t : ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ))
    (q : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearizationCrossFun n p (t • q) = t • linearizationCrossFun n p q := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationCrossFun, Prod.smul_fst, Prod.smul_snd, clifford_smul_left,
      clifford_smul, spinorSMul_smul, smul_eq_mul]
    module
  · simp [linearizationCrossFun, quadraticPolar_im, spinorInner_smul_right]
    ring
  · simp [linearizationCrossFun, spinorInner_smul_left]

/-- The bilinear expression in a configuration and a triple by which the linearised operator
differs from that of the configuration `(0, A₀)`. -/
def linearizationCross (n : Fin 3 → ℝ) :
    ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ (linearizationCrossFun n) (linearizationCrossFun_add_left n)
        (linearizationCrossFun_smul_left n) (linearizationCrossFun_add_right n)
        (linearizationCrossFun_smul_right n)))

theorem linearizationCross_apply (n : Fin 3 → ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ))
    (q : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearizationCross n p q = linearizationCrossFun n p q := rfl

/-- The part of degree two of the Seiberg-Witten map at a point, as a bilinear map of two pairs. -/
def monopoleQuadratic (n : Fin 3 → ℝ) :
    ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ
        (fun p q => (1 / 2 : ℝ) • tripleToPair (linearizationCross n p (pairToTriple q)))
        (fun p p' q => by rw [map_add, _root_.add_apply, map_add, smul_add])
        (fun t p q => by rw [map_smul, _root_.smul_apply, map_smul, smul_comm])
        (fun p q q' => by rw [map_add, map_add, map_add, smul_add])
        (fun t p q => by rw [map_smul, map_smul, map_smul, smul_comm])))

theorem monopoleQuadratic_apply (n : Fin 3 → ℝ) (p q : ℍ[ℝ] × (Fin 3 → ℝ)) :
    monopoleQuadratic n p q =
      (1 / 2 : ℝ) • tripleToPair (linearizationCross n p (pairToTriple q)) := rfl

theorem quadraticPolar_diag (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n ψ ψ v = quadratic n ψ v := by
  apply Complex.ext <;>
  · simp [quadraticPolar, quadratic, spinorInner, clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

theorem spinorSMul_I (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    spinorSMul n Complex.I ψ = -(ψ * imQ n) := by
  simp [spinorSMul]

theorem sum_clifford_single_smul (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    ∑ i, a i • clifford (Pi.single i 1) ψ = clifford a ψ := by
  ext <;> simp [clifford, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The Dirac operator is affine in the one-form: it is that of `A₀` plus one half of `c(i a)`. -/
theorem dirac_eq_add (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x a ψ dψ = dirac he u x 0 ψ dψ
      + (1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford a ψ) := by
  rw [spinorSMul_I, ← sum_clifford_single_smul a, Finset.sum_mul, ← Finset.sum_neg_distrib,
    Finset.smul_sum, dirac, dirac, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [spinorDeriv, clifford, mul_sub, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc,
    Pi.zero_apply, zero_div, zero_smul, sub_zero]
  module

/-- **The linearised operator is affine in the configuration.** -/
theorem linearizationSymbol_eq_add_cross (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x ψ a J =
      linearizationSymbol he u x 0 0 J + linearizationCross (direction he u x) (ψ, a) J.1 := by
  have h0 : ∀ v : Fin 3 → ℝ, clifford v 0 = 0 := fun v => mul_zero _
  have hI : ∀ n : Fin 3 → ℝ, spinorSMul n Complex.I 0 = 0 := fun n => zero_mul _
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSymbol, linearizationSpinor, linearizationCross_apply,
      linearizationCrossFun, Prod.fst_add, h0, hI, smul_zero, sub_zero, add_zero]
    rw [dirac_eq_add]
    abel
  · simp [linearizationSymbol, linearizationForm, linearizationCross_apply, linearizationCrossFun,
      quadraticPolar_im, clifford, spinorInner]
    ring
  · simp [linearizationSymbol, linearizationFunction, linearizationCross_apply,
      linearizationCrossFun, spinorInner, spinorSMul_I]
    ring

/-- **The expansion of the Seiberg-Witten map.**  At every point the map is the value at a jet,
plus the linearised operator on the increment, plus half of the bilinear expression in the value of
the increment. -/
theorem seibergWittenAt_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x (J + K) = seibergWittenAt he u η x J
      + tripleToPair (linearizationSymbol he u x J.1.1 J.1.2 (pairJetToTriple K))
      + (1 / 2 : ℝ) •
        tripleToPair (linearizationCross (direction he u x) K.1 (pairToTriple K.1)) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      tripleToPair_apply, pairJetToTriple_apply, pairToTriple_apply, linearizationSymbol,
      linearizationSpinor, linearizationCross_apply, linearizationCrossFun, zero_smul, sub_zero]
    rw [dirac_eq_add he u x (J.1.2 + K.1.2), dirac_eq_add he u x J.1.2 J.1.1,
      dirac_eq_add he u x J.1.2 K.1.1]
    have hd : (fun i => (J.2 i).1 + (K.2 i).1) = (fun i => (J.2 i).1) + fun i => (K.2 i).1 := rfl
    rw [hd]
    have hadd : dirac he u x 0 (J.1.1 + K.1.1) ((fun i => (J.2 i).1) + fun i => (K.2 i).1) =
        dirac he u x 0 J.1.1 (fun i => (J.2 i).1) + dirac he u x 0 K.1.1 (fun i => (K.2 i).1) :=
      dirac_add he u x 0 _ _ _ _
    rw [hadd]
    simp only [clifford_add, clifford_add_left, spinorSMul_add]
    module
  · simp only [seibergWittenAt, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, tripleToPair_apply, pairJetToTriple_apply, pairToTriple_apply,
      linearizationSymbol, linearizationForm, linearizationCross_apply, linearizationCrossFun,
      curvature]
    rw [← quadraticPolar_diag, ← quadraticPolar_diag]
    simp only [quadraticPolar_im, clifford_add, spinorInner_add_left, spinorInner_add_right,
      Complex.add_im, Fin.sum_univ_three]
    have hsym : (spinorInner (direction he u x) (clifford (Pi.single k 1) K.1.1) J.1.1).im =
        (spinorInner (direction he u x) (clifford (Pi.single k 1) J.1.1) K.1.1).im := by
      simp [spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    rw [hsym]
    ring

/-- The bilinear expression, on two pairs and without its function, is symmetrised by one half. -/
theorem tripleToPair_cross_symm (n : Fin 3 → ℝ) (p q : ℍ[ℝ] × (Fin 3 → ℝ)) :
    (1 / 2 : ℝ) • tripleToPair (linearizationCross n p (pairToTriple q))
      + (1 / 2 : ℝ) • tripleToPair (linearizationCross n q (pairToTriple p)) =
      tripleToPair (linearizationCross n p (pairToTriple q)) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [linearizationCross_apply, linearizationCrossFun, pairToTriple_apply,
      tripleToPair_apply, Prod.fst_add, Prod.smul_fst, zero_smul, sub_zero]
    module
  · simp only [linearizationCross_apply, linearizationCrossFun, pairToTriple_apply,
      tripleToPair_apply, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      quadraticPolar_im]
    simp [spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- The Seiberg-Witten map at a jet, from its value at the zero jet. -/
theorem seibergWittenAt_zero_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x 0 + tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple K))
      + (1 / 2 : ℝ) • tripleToPair (linearizationCross (direction he u x) K.1 (pairToTriple K.1)) =
      seibergWittenAt he u η x K := by
  conv_rhs => rw [← zero_add K, seibergWittenAt_add]
  rfl

end SeibergWitten
