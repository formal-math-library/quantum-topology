/-
Spinor transition functions from an integral lift of the sign of quaternion lifts.
-/
import Canon.Lemmas.Manifold.CechDeRham.Nerve
import Canon.Manifold.SpincFour.Connection
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Spin-c structures from integral lifts

Frame lifts over an open cover are transition matrices of determinant one for which Clifford
multiplication is compatible and which compose up to a sign.  An integral cochain `n` with this
sign modulo two, a cocycle over an open set `W`, and a partition of unity `ρ` make honest
transition matrices over `W`: with `f i j = ∑ n (i, j, l) ρ l` they are `exp (π i f)` times the
lifts.  The connection forms `θ i = 2π ∑ f i l dρ l` fit them, and the curvature is exactly the
form of the cochain `n`.

## Main definitions and results

* `Manifold.SpincStructureFour.Existence.FrameLifts`: the lifts.
* `Manifold.SpincStructureFour.Existence.IsLift`: the integral cochains lifting the sign.
* `Manifold.SpincStructureFour.Existence.IsLift.coordPlus_mul`,
  `Manifold.SpincStructureFour.Existence.IsLift.mfderiv_det`,
  `Manifold.SpincStructureFour.Existence.IsLift.extDeriv_theta`: the identities over `W`.
* `Manifold.SpincStructureFour.Existence.IsLift.toStructure`,
  `Manifold.SpincStructureFour.Existence.IsLift.toConnection`,
  `Manifold.SpincStructureFour.Existence.IsLift.hasCurvature`: the case of the whole manifold.
-/

open Bundle Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.Existence

open CechDeRham

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Orientation (𝓡 4) M)

/-- Transition matrices of determinant one of two spinor bundles with Clifford multiplication,
composing up to signs that are constant on each triple intersection. -/
structure FrameLifts (ι : Type) where
  /-- The open sets. -/
  baseSet : ι → Set M
  /-- They are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- The lifts on the positive side. -/
  plus : ι → ι → M → Matrix (Fin 2) (Fin 2) ℂ
  /-- The lifts on the negative side. -/
  minus : ι → ι → M → Matrix (Fin 2) (Fin 2) ℂ
  /-- The positive lifts are unitary of determinant one. -/
  plus_mem : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j,
    plus i j x ∈ unitaryGroup (Fin 2) ℂ ∧ (plus i j x).det = 1
  /-- The negative lifts are unitary of determinant one. -/
  minus_mem : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j,
    minus i j x ∈ unitaryGroup (Fin 2) ℂ ∧ (minus i j x).det = 1
  /-- The positive lifts are smooth. -/
  contMDiffOn_plus : ∀ i j a b,
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => plus i j x a b) (baseSet i ∩ baseSet j)
  /-- The negative lifts are smooth. -/
  contMDiffOn_minus : ∀ i j a b,
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => minus i j x a b) (baseSet i ∩ baseSet j)
  /-- The sign of a triple. -/
  sign : ι → ι → ι → ZMod 2
  /-- The positive lifts compose up to the sign. -/
  plus_mul : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    plus i j x * plus j k x = ((-1 : ℂ) ^ (sign i j k).val) • plus i k x
  /-- The negative lifts compose up to the same sign. -/
  minus_mul : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    minus i j x * minus j k x = ((-1 : ℂ) ^ (sign i j k).val) • minus i k x
  /-- Clifford multiplication in each frame. -/
  clifford : ι → (x : M) → TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ
  /-- It is smooth. -/
  contMDiffOn_clifford : ∀ i a b, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
    (fun p : TangentBundle (𝓡 4) M => clifford i p.proj p.2 a b)
    (TotalSpace.proj ⁻¹' baseSet i)
  /-- The lifts change it. -/
  clifford_change : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j, ∀ v,
    clifford i x v * plus i j x = minus i j x * clifford j x v
  /-- It is isometric. -/
  conjTranspose_clifford_mul : ∀ i, ∀ x ∈ baseSet i, ∀ v,
    (clifford i x v)ᴴ * clifford i x v = (g.inner x v v : ℂ) • 1
  /-- Its determinant is the squared norm. -/
  det_clifford : ∀ i, ∀ x ∈ baseSet i, ∀ v, (clifford i x v).det = (g.inner x v v : ℂ)
  /-- It is positive. -/
  clifford_orientation : ∀ i, ∀ x ∈ baseSet i, ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
    (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
        (clifford i x (b 0))ᴴ * clifford i x (b 1) * (clifford i x (b 2))ᴴ * clifford i x (b 3) = -1

variable {g o} {ι : Type} [Fintype ι] (L : FrameLifts g o ι)

/-- The integral cochain `n` lifts the sign of `L` and is a cocycle over the open set `W`, and
`ρ` is a partition subordinate to the cover of `L`. -/
structure IsLift (ρ : ι → M → ℝ) (W : Set M) (n : ι → ι → ι → ℤ) : Prop where
  /-- The partition. -/
  partition : IsPartition (𝓡 4) ρ
  /-- It is subordinate to the cover. -/
  tsupport_subset : ∀ i, tsupport (ρ i) ⊆ L.baseSet i
  /-- The region is open. -/
  isOpen : IsOpen W
  /-- The parity of `n` is the sign. -/
  parity : ∀ i j k, ∀ x ∈ W, x ∈ L.baseSet i → x ∈ L.baseSet j → x ∈ L.baseSet k →
    ((n i j k : ℤ) : ZMod 2) = L.sign i j k
  /-- It is a cocycle over `W`. -/
  cocycle : ∀ i j k l, ∀ x ∈ W, x ∈ L.baseSet i → x ∈ L.baseSet j → x ∈ L.baseSet k →
    x ∈ L.baseSet l → n j k l - n i k l + n i j l - n i j k = 0

/-- The logarithm of the determinant transition: `∑ n (i, j, l) ρ l`. -/
def logTransition (ρ : ι → M → ℝ) (n : ι → ι → ι → ℤ) (i j : ι) (x : M) : ℝ :=
  ∑ l, (n i j l : ℝ) * ρ l x

/-- The phase `exp (π i f)`. -/
def phase (ρ : ι → M → ℝ) (n : ι → ι → ι → ℤ) (i j : ι) (x : M) : ℂ :=
  Complex.exp (((Real.pi * logTransition ρ n i j x : ℝ) : ℂ) * I)

/-- The transition matrices of the positive spinors. -/
def coordPlus (ρ : ι → M → ℝ) (n : ι → ι → ι → ℤ) (i j : ι) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  phase ρ n i j x • L.plus i j x

/-- The transition matrices of the negative spinors. -/
def coordMinus (ρ : ι → M → ℝ) (n : ι → ι → ι → ℤ) (i j : ι) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  phase ρ n i j x • L.minus i j x

/-- The connection form `2π ∑ f (i, l) dρ l`. -/
def theta (ρ : ι → M → ℝ) (n : ι → ι → ι → ℤ) (i : ι) :
    (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ l, fun x => (2 * Real.pi * logTransition ρ n i l x) • differential (𝓡 4) (ρ l) x

/-- The real cochain of an integral one. -/
def realCochain (n : ι → ι → ι → ℤ) (t : Fin 3 → ι) : ℝ := (n (t 0) (t 1) (t 2) : ℝ)

variable {ρ : ι → M → ℝ} {W : Set M} {n : ι → ι → ι → ℤ}

/-- The phase has norm one. -/
theorem norm_phase (i j : ι) (x : M) : ‖phase ρ n i j x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- A unit multiple of a unitary matrix is unitary. -/
theorem smul_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) : c • A ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA ⊢
  rw [star_eq_conjTranspose] at hA ⊢
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, Complex.star_def,
    Complex.conj_mul', hc]
  simp

/-- The logarithms are smooth. -/
theorem contMDiff_logTransition (hρ : IsPartition (𝓡 4) ρ) (i j : ι) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (logTransition ρ n i j) :=
  contMDiff_finset_sum fun l _ => contMDiff_const.mul (hρ.smooth l)

/-- The phases are smooth. -/
theorem contMDiff_phase (hρ : IsPartition (𝓡 4) ρ) (i j : ι) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (phase ρ n i j) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((Real.pi * t : ℝ) : ℂ) * I) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact h.contMDiff.comp (contMDiff_logTransition hρ i j)

/-- The value of the connection form. -/
theorem theta_apply (i : ι) (x : M) (v : TangentSpace (𝓡 4) x) :
    theta ρ n i x ![v] =
      ∑ l, 2 * Real.pi * logTransition ρ n i l x * differential (𝓡 4) (ρ l) x ![v] := by
  rw [theta, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- The connection forms are smooth. -/
theorem isSmoothForm_theta (hρ : IsPartition (𝓡 4) ρ) (i : ι) :
    IsSmoothForm (𝓡 4) (theta ρ n i) :=
  isSmoothForm_sum _ fun l _ => (isSmoothForm_differential (hρ.smooth l)).fun_smul
    (contMDiff_const.mul (contMDiff_logTransition hρ i l))

/-- The differential of a multiple of a function. -/
theorem differential_const_mul {u : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) (y : M)
    (v : TangentSpace (𝓡 4) y) :
    differential (𝓡 4) (fun z => c * u z) y ![v] = c * differential (𝓡 4) u y ![v] := by
  rw [differential_mul mdifferentiable_const (hu.mdifferentiable (by simp)), differential_const]
  simp

/-- The wedge of a differential with a one-form on two vectors. -/
theorem diffWedge_oneForm_apply (u : M → ℝ)
    (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (y : M)
    (v : Fin 2 → TangentSpace (𝓡 4) y) :
    diffWedge (𝓡 4) u a y v = differential (𝓡 4) u y ![v 0] * a y ![v 1] -
      differential (𝓡 4) u y ![v 1] * a y ![v 0] := by
  rw [diffWedge_apply, Fin.sum_univ_two]
  have e0 : Fin.removeNth (0 : Fin 2) v = ![v 1] := by funext k; fin_cases k; rfl
  have e1 : Fin.removeNth (1 : Fin 2) v = ![v 0] := by funext k; fin_cases k; rfl
  rw [e0, e1]
  simp
  ring

/-- The form of a pair cochain on two vectors. -/
theorem tupleForm_two_apply (c : (Fin 2 → ι) → ℝ) (y : M) (v : Fin 2 → TangentSpace (𝓡 4) y) :
    tupleForm (𝓡 4) ρ 2 c y v = ∑ a, ∑ b, c ![a, b] *
      (differential (𝓡 4) (ρ a) y ![v 0] * differential (𝓡 4) (ρ b) y ![v 1] -
        differential (𝓡 4) (ρ a) y ![v 1] * differential (𝓡 4) (ρ b) y ![v 0]) := by
  have h1 : ∀ (e : (Fin 1 → ι) → ℝ) (w : TangentSpace (𝓡 4) y),
      tupleForm (𝓡 4) ρ 1 e y ![w] = ∑ b, e ![b] * differential (𝓡 4) (ρ b) y ![w] := by
    intro e w
    rw [tupleForm_succ, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [diffWedge_apply, tupleForm, functionForm, mul_comm]
  rw [tupleForm_succ, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diffWedge_oneForm_apply, h1, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : (Fin.cons a ![b] : Fin 2 → ι) = ![a, b] := rfl
  rw [e]
  ring

namespace IsLift

variable {L} (hn : IsLift L ρ W n)
include hn

/-- The logarithms compose up to the integer. -/
theorem logTransition_add {i j k : ι} {x : M} (hx : x ∈ W) (hi : x ∈ L.baseSet i)
    (hj : x ∈ L.baseSet j) (hk : x ∈ L.baseSet k) :
    logTransition ρ n j k x - logTransition ρ n i k x + logTransition ρ n i j x = n i j k := by
  have h1 : (n i j k : ℝ) = ∑ l, (n i j k : ℝ) * ρ l x := by
    rw [← Finset.mul_sum, hn.partition.sum_eq, mul_one]
  rw [h1, logTransition, logTransition, logTransition, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ρ l x = 0
  · simp [hl]
  · have hz : ((n j k l - n i k l + n i j l - n i j k : ℤ) : ℝ) = 0 := by
      exact_mod_cast hn.cocycle i j k l x hx hi hj hk
        (hn.tsupport_subset l (subset_tsupport _ hl))
    push_cast at hz
    linear_combination ρ l x * hz

/-- The phases compose up to the sign. -/
theorem phase_mul {i j k : ι} {x : M} (hx : x ∈ W) (hi : x ∈ L.baseSet i)
    (hj : x ∈ L.baseSet j) (hk : x ∈ L.baseSet k) :
    phase ρ n i j x * phase ρ n j k x * ((-1 : ℂ) ^ (L.sign i j k).val) = phase ρ n i k x := by
  have h := hn.logTransition_add hx hi hj hk
  have hp : phase ρ n i j x * phase ρ n j k x =
      Complex.exp ((n i j k : ℂ) * ((Real.pi : ℂ) * I)) * phase ρ n i k x := by
    rw [phase, phase, phase, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hc := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at hc ⊢
    linear_combination ((Real.pi : ℂ) * I) * hc
  rw [hp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hs : ((-1 : ℂ) ^ (n i j k)) = (-1 : ℂ) ^ (L.sign i j k).val := by
    rw [← hn.parity i j k x hx hi hj hk]
    obtain ⟨t, ht⟩ | ⟨t, ht⟩ := Int.even_or_odd (n i j k)
    · have hz : ((n i j k : ℤ) : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
      rw [hz, Even.neg_one_zpow ⟨t, ht⟩]
      simp
    · have hz : ((n i j k : ℤ) : ZMod 2) = 1 := by
        have h2 : (((n i j k - 1 : ℤ)) : ZMod 2) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
        rwa [Int.cast_sub, Int.cast_one, sub_eq_zero] at h2
      rw [hz, Odd.neg_one_zpow ⟨t, ht⟩]
      simp [ZMod.val_one]
  rw [hs]
  rcases neg_one_pow_eq_or ℂ (L.sign i j k).val with e | e <;> simp [e]

/-- The positive transition matrices are unitary. -/
theorem coordPlus_mem {i j : ι} {x : M} (hx : x ∈ L.baseSet i ∩ L.baseSet j) :
    coordPlus L ρ n i j x ∈ unitaryGroup (Fin 2) ℂ :=
  smul_mem_unitaryGroup (norm_phase i j x) (L.plus_mem i j x hx).1

/-- The negative transition matrices are unitary. -/
theorem coordMinus_mem {i j : ι} {x : M} (hx : x ∈ L.baseSet i ∩ L.baseSet j) :
    coordMinus L ρ n i j x ∈ unitaryGroup (Fin 2) ℂ :=
  smul_mem_unitaryGroup (norm_phase i j x) (L.minus_mem i j x hx).1

/-- The cocycle law of the positive transition matrices over `W`. -/
theorem coordPlus_mul {i j k : ι} {x : M} (hx : x ∈ W) (hi : x ∈ L.baseSet i)
    (hj : x ∈ L.baseSet j) (hk : x ∈ L.baseSet k) :
    coordPlus L ρ n i j x * coordPlus L ρ n j k x = coordPlus L ρ n i k x := by
  rw [coordPlus, coordPlus, coordPlus, Matrix.smul_mul, Matrix.mul_smul,
    L.plus_mul i j k x ⟨⟨hi, hj⟩, hk⟩, smul_smul, smul_smul, hn.phase_mul hx hi hj hk]

/-- The cocycle law of the negative transition matrices over `W`. -/
theorem coordMinus_mul {i j k : ι} {x : M} (hx : x ∈ W) (hi : x ∈ L.baseSet i)
    (hj : x ∈ L.baseSet j) (hk : x ∈ L.baseSet k) :
    coordMinus L ρ n i j x * coordMinus L ρ n j k x = coordMinus L ρ n i k x := by
  rw [coordMinus, coordMinus, coordMinus, Matrix.smul_mul, Matrix.mul_smul,
    L.minus_mul i j k x ⟨⟨hi, hj⟩, hk⟩, smul_smul, smul_smul, hn.phase_mul hx hi hj hk]

/-- The positive transition matrices are smooth. -/
theorem contMDiffOn_coordPlus (i j : ι) (a b : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => coordPlus L ρ n i j x a b)
      (L.baseSet i ∩ L.baseSet j) :=
  (((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff (n := ∞)).contMDiff.comp_contMDiffOn
    (((contMDiff_phase hn.partition i j).contMDiffOn).prodMk_space
      (L.contMDiffOn_plus i j a b))).congr fun x _ => rfl

/-- The negative transition matrices are smooth. -/
theorem contMDiffOn_coordMinus (i j : ι) (a b : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => coordMinus L ρ n i j x a b)
      (L.baseSet i ∩ L.baseSet j) :=
  (((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff (n := ∞)).contMDiff.comp_contMDiffOn
    (((contMDiff_phase hn.partition i j).contMDiffOn).prodMk_space
      (L.contMDiffOn_minus i j a b))).congr fun x _ => rfl

omit hn in
/-- Clifford multiplication is compatible with the transition matrices. -/
theorem clifford_coordChange {i j : ι} {x : M} (hx : x ∈ L.baseSet i ∩ L.baseSet j)
    (v : TangentSpace (𝓡 4) x) :
    L.clifford i x v * coordPlus L ρ n i j x = coordMinus L ρ n i j x * L.clifford j x v := by
  rw [coordPlus, coordMinus, Matrix.mul_smul, Matrix.smul_mul, L.clifford_change i j x hx v]

omit hn in
/-- The determinant of a positive transition matrix. -/
theorem det_coordPlus {i j : ι} {x : M} (hx : x ∈ L.baseSet i ∩ L.baseSet j) :
    (coordPlus L ρ n i j x).det = phase ρ n i j x ^ 2 := by
  rw [coordPlus, Matrix.det_smul, (L.plus_mem i j x hx).2, Fintype.card_fin, mul_one]

/-- The differentials of the partition add up to zero. -/
theorem sum_mfderiv (x : M) (v : TangentSpace (𝓡 4) x) :
    ∑ l, differential (𝓡 4) (ρ l) x ![v] = 0 := by
  have h := differential_sum (I := 𝓡 4) Finset.univ fun l _ => hn.partition.smooth l
  rw [hn.partition.sum_eq_const, differential_const] at h
  have hx := congrArg (fun α : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ => α x ![v]) h
  simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply] at hx
  exact hx.symm.trans rfl

/-- The connection forms differ by the derivative of the logarithm. -/
theorem theta_sub {i j : ι} {x : M} (hx : x ∈ W) (hi : x ∈ L.baseSet i)
    (hj : x ∈ L.baseSet j) (v : TangentSpace (𝓡 4) x) :
    theta ρ n j x ![v] - theta ρ n i x ![v] =
      2 * Real.pi * ∑ l, (n i j l : ℝ) * differential (𝓡 4) (ρ l) x ![v] := by
  rw [theta_apply, theta_apply, ← Finset.sum_sub_distrib]
  have e : ∀ l, 2 * Real.pi * logTransition ρ n j l x * differential (𝓡 4) (ρ l) x ![v] -
      2 * Real.pi * logTransition ρ n i l x * differential (𝓡 4) (ρ l) x ![v] =
      2 * Real.pi * ((n i j l : ℝ) * differential (𝓡 4) (ρ l) x ![v]) -
        2 * Real.pi * logTransition ρ n i j x * differential (𝓡 4) (ρ l) x ![v] := by
    intro l
    by_cases hl : x ∈ tsupport (ρ l)
    · linear_combination (2 * Real.pi * differential (𝓡 4) (ρ l) x ![v]) *
        hn.logTransition_add hx hi hj (hn.tsupport_subset l hl)
    · rw [differential_eq_zero hl]
      simp
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hn.sum_mfderiv]
  ring

/-- The connection forms fit the transition matrices over `W`. -/
theorem mfderiv_det {i j : ι} {x : M} (hx : x ∈ W) (hi : x ∈ L.baseSet i)
    (hj : x ∈ L.baseSet j) (v : TangentSpace (𝓡 4) x) :
    (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (coordPlus L ρ n i j y).det) x v : ℂ) =
      I * ((theta ρ n j x ![v] - theta ρ n i x ![v] : ℝ) : ℂ) *
        (coordPlus L ρ n i j x).det := by
  have hev : (fun y => (coordPlus L ρ n i j y).det) =ᶠ[𝓝 x] fun y => phase ρ n i j y ^ 2 :=
    Filter.eventually_of_mem
      (((L.isOpen_baseSet i).inter (L.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩)
      fun y hy => det_coordPlus hy
  rw [hev.mfderiv_eq, det_coordPlus ⟨hi, hj⟩, hn.theta_sub hx hi hj]
  set f := logTransition ρ n i j with hf
  have hfd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f x :=
    (contMDiff_logTransition hn.partition i j).mdifferentiable (by simp) x
  have hφ : HasDerivAt (fun t : ℝ => Complex.exp (((Real.pi * t : ℝ) : ℂ) * I) ^ 2)
      ((2 * Real.pi : ℝ) * I * Complex.exp (((Real.pi * f x : ℝ) : ℂ) * I) ^ 2) (f x) := by
    have h1 : HasDerivAt (fun t : ℝ => ((Real.pi * t : ℝ) : ℂ) * I) ((Real.pi : ℂ) * I) (f x) := by
      simpa using (((hasDerivAt_id (f x)).const_mul Real.pi).ofReal_comp).mul_const I
    have h2 := h1.cexp.fun_pow 2
    refine h2.congr_deriv ?_
    push_cast
    ring
  have hcomp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => phase ρ n i j y ^ 2) x _ :=
    hφ.hasFDerivAt.hasMFDerivAt.comp x hfd.hasMFDerivAt
  rw [hcomp.mfderiv]
  have hdf : differential (𝓡 4) f x ![v] =
      ∑ l, (n i j l : ℝ) * differential (𝓡 4) (ρ l) x ![v] := by
    rw [show f = fun y => ∑ l, (n i j l : ℝ) * ρ l y from rfl,
      differential_sum Finset.univ (F := fun l y => (n i j l : ℝ) * ρ l y) fun l _ =>
        contMDiff_const.mul (hn.partition.smooth l),
      Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl := (hn.partition.smooth l).mdifferentiable (by simp)
    rw [differential_mul (mdifferentiable_const) hl, differential_const]
    simp
  rw [← hdf, differential_apply hfd]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x v = d := ⟨_, rfl⟩
  change ContinuousLinearMap.toSpanSingleton ℝ
    ((2 * Real.pi : ℝ) * I * Complex.exp (((Real.pi * f x : ℝ) : ℂ) * I) ^ 2)
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x v) = _
  rw [hd]
  rw [ContinuousLinearMap.toSpanSingleton_apply]
  rw [Complex.real_smul, phase, ← hf]
  push_cast
  ring

/-- **The curvature over `W` is exactly the form of the cochain.** -/
theorem extDeriv_theta {i : ι} {x : M} (hx : x ∈ W) (hi : x ∈ L.baseSet i) :
    extDeriv (𝓡 4) (theta ρ n i) x =
      -((2 * Real.pi) • cochainForm (𝓡 4) ρ 2 (realCochain n) x) := by
  have hρ := hn.partition
  have hs : ∀ l, IsSmoothForm (𝓡 4)
      (fun y => (2 * Real.pi * logTransition ρ n i l y) • differential (𝓡 4) (ρ l) y) := fun l =>
    (isSmoothForm_differential (hρ.smooth l)).fun_smul
      (contMDiff_const.mul (contMDiff_logTransition hρ i l))
  -- the curvature in the frame `i`
  have h1 : extDeriv (𝓡 4) (theta ρ n i) =
      -((2 * Real.pi) • tupleForm (𝓡 4) ρ 2 fun t => realCochain n (Fin.cons i t)) := by
    funext y
    ext v
    have hl : ∀ l, extDeriv (𝓡 4) (fun y => (2 * Real.pi * logTransition ρ n i l y) •
        differential (𝓡 4) (ρ l) y) y v = ∑ m, 2 * Real.pi * (n i l m : ℝ) *
          (differential (𝓡 4) (ρ m) y ![v 0] * differential (𝓡 4) (ρ l) y ![v 1] -
            differential (𝓡 4) (ρ m) y ![v 1] * differential (𝓡 4) (ρ l) y ![v 0]) := by
      intro l
      rw [extDeriv_fun_smul (f := fun y => 2 * Real.pi * logTransition ρ n i l y)
          (contMDiff_const.mul (contMDiff_logTransition hρ i l))
          (isSmoothForm_differential (hρ.smooth l)),
        show extDeriv (𝓡 4) (differential (𝓡 4) (ρ l)) = 0 from
          extDeriv_extDeriv (isSmoothForm_functionForm (hρ.smooth l)),
        show (fun y => 2 * Real.pi * logTransition ρ n i l y) =
          fun y => ∑ m, 2 * Real.pi * (n i l m : ℝ) * ρ m y from funext fun y => by
            simp [logTransition, Finset.mul_sum, mul_assoc]]
      rw [Pi.add_apply, ContinuousAlternatingMap.add_apply,
        show wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 4)
          (fun y => ∑ m, 2 * Real.pi * (n i l m : ℝ) * ρ m y)) (differential (𝓡 4) (ρ l)) =
          diffWedge (𝓡 4) (fun y => ∑ m, 2 * Real.pi * (n i l m : ℝ) * ρ m y)
            (differential (𝓡 4) (ρ l)) from rfl,
        diffWedge_oneForm_apply,
        differential_sum Finset.univ (F := fun m z => 2 * Real.pi * (n i l m : ℝ) * ρ m z)
          fun m _ => contMDiff_const.mul (hρ.smooth m)]
      simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
        differential_const_mul (hρ.smooth _), Finset.sum_mul, ← Finset.sum_sub_distrib,
        Pi.zero_apply, smul_zero, ContinuousAlternatingMap.coe_zero, add_zero]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [theta, extDeriv_sum _ fun l _ => hs l, Finset.sum_apply,
      ContinuousAlternatingMap.sum_apply, Finset.sum_congr rfl fun l _ => hl l]
    simp only [Pi.neg_apply, Pi.smul_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, tupleForm_two_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib, realCochain, Fin.cons_zero]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    simp
    ring
  -- the form of the cochain in the frame `i`
  have h2 : cochainForm (𝓡 4) ρ 2 (realCochain n) x =
      tupleForm (𝓡 4) ρ 2 (fun t => realCochain n (Fin.cons i t)) x := by
    rw [cochainForm, Finset.sum_apply]
    have hb : ∀ b, ρ b x • tupleForm (𝓡 4) ρ 2 (fun t => realCochain n (Fin.cons b t)) x =
        ρ b x • tupleForm (𝓡 4) ρ 2 (fun t => realCochain n (Fin.cons i t)) x := by
      intro b
      by_cases hb : ρ b x = 0
      · simp [hb]
      · congr 1
        set h : (Fin 1 → ι) → ℝ := fun t => (n i b (t 0) : ℝ) with hh
        rw [tupleForm_congr (e := (fun t => realCochain n (Fin.cons i t)) - coboundary h)
          fun t ht => ?_, tupleForm_sub, hρ.tupleForm_coboundary, sub_zero]
        have hz : ((n b (t 0) (t 1) - n i (t 0) (t 1) + n i b (t 1) - n i b (t 0) : ℤ) : ℝ) = 0 := by
          exact_mod_cast hn.cocycle i b (t 0) (t 1) x hx hi
            (hn.tsupport_subset b (subset_tsupport _ hb)) (hn.tsupport_subset _ (ht 0))
            (hn.tsupport_subset _ (ht 1))
        push_cast at hz
        rw [Pi.sub_apply, coboundary, Fin.sum_univ_two]
        have c0 : Fin.removeNth (0 : Fin 2) t = ![t 1] := by funext k; fin_cases k; rfl
        have c1 : Fin.removeNth (1 : Fin 2) t = ![t 0] := by funext k; fin_cases k; rfl
        have c2 : ∀ c : ι, (Fin.cons c t : Fin 3 → ι) 2 = t 1 := fun c => rfl
        simp [realCochain, hh, c0, c1, c2]
        linear_combination hz
    rw [Finset.sum_congr rfl fun b _ => hb b, ← Finset.sum_smul, hρ.sum_eq, one_smul]
  rw [h1, h2]
  rfl

end IsLift

namespace IsLift

variable {L} (hn : IsLift L ρ univ n)
include hn

/-- Some member of the partition is nonzero at each point. -/
theorem exists_mem_baseSet (x : M) : ∃ i, x ∈ L.baseSet i := by
  by_contra h
  rw [not_exists] at h
  have h0 : ∀ i, ρ i x = 0 := fun i =>
    image_eq_zero_of_notMem_tsupport fun hi => h i (hn.tsupport_subset i hi)
  simpa [h0] using hn.partition.sum_eq x

/-- **The spin-c structure of an integral lift of the sign.** -/
def toStructure : SpincStructureFour g o where
  Index := ι
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  indexAt x := (hn.exists_mem_baseSet x).choose
  mem_baseSet_at x := (hn.exists_mem_baseSet x).choose_spec
  coordPlus := Existence.coordPlus L ρ n
  coordMinus := Existence.coordMinus L ρ n
  coordPlus_mem_unitaryGroup _ _ _ hx := hn.coordPlus_mem hx
  coordMinus_mem_unitaryGroup _ _ _ hx := hn.coordMinus_mem hx
  coordPlus_mul _ _ _ x hx := hn.coordPlus_mul (mem_univ x) hx.1.1 hx.1.2 hx.2
  coordMinus_mul _ _ _ x hx := hn.coordMinus_mul (mem_univ x) hx.1.1 hx.1.2 hx.2
  contMDiffOn_coordPlus i j a b := hn.contMDiffOn_coordPlus i j a b
  contMDiffOn_coordMinus i j a b := hn.contMDiffOn_coordMinus i j a b
  clifford := L.clifford
  contMDiffOn_clifford := L.contMDiffOn_clifford
  clifford_coordChange _ _ _ hx v := clifford_coordChange hx v
  conjTranspose_clifford_mul := L.conjTranspose_clifford_mul
  clifford_orientation := L.clifford_orientation

/-- The connection of an integral lift. -/
def toConnection : DeterminantConnection hn.toStructure where
  form i := theta (ι := ι) ρ n i
  contDiffOn_form i x₀ := (isSmoothForm_theta hn.partition i x₀).mono inter_subset_left
  mfderiv_det_coordPlus _ _ x hx v := hn.mfderiv_det (mem_univ x) hx.1 hx.2 v

/-- **The first Chern form of the structure of `n` is the form of `n`.** -/
theorem hasCurvature :
    hn.toConnection.lineConnection.HasCurvature (cochainForm (𝓡 4) ρ 2 (realCochain n)) :=
  fun i x hx => show extDeriv (𝓡 4) (theta ρ n i) x = _ from hn.extDeriv_theta (mem_univ x) hx

end IsLift

end Manifold.SpincStructureFour.Existence
