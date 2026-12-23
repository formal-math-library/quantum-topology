/-
Semi-invariants that single out neighbourhoods of stable points.
-/
import Canon.Lemmas.QuantumRep.SUnVelocity
import Canon.Lemmas.ShortProofs.QuiverStability.UnitaryAverage
import Canon.QuantumGroup.QuantumQuiver.Reduction
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# From unitary invariance to the Lie algebra

A polynomial multiplied by a power of `∏ det ^ θ` under unitary changes of basis is multiplied
by the same multiple of the traces under all derivations of `gl_d`.  So its image in the
coordinate ring is a semi-invariant, and a stable point has a basic open neighbourhood of stable
points cut out by such a semi-invariant.

## Main results

* `ShortProofs.QuiverStability.familyDerivation_eq_smul`: the infinitesimal form of invariance.
* `ShortProofs.QuiverStability.exists_semiInvariant_ne_zero_forall_isStablePoint`: stable points
  are covered by basic open sets of stable points.
-/

noncomputable section

universe u v

namespace ShortProofs.QuiverStability

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum Matrix
  MvPolynomial

/-- A curve of unitary matrices through `1` with a given skew-Hermitian velocity. -/
theorem exists_unitary_curve {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (hB : Bᴴ = -B) :
    ∃ c : ℝ → Matrix.unitaryGroup (Fin N) ℂ, c 0 = 1 ∧
      ∀ i j, HasDerivAt (fun t => (c t).val i j) (B i j) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  refine ⟨fun t => ⟨NormedSpace.exp (t • B), NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_⟩,
    Subtype.ext (by simp), fun i j => ?_⟩
  · rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, hB]
    simp
  · have h : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      simpa using hasDerivAt_exp_smul_const B (0 : ℝ)
    exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) h

/-- The derivative of the entries of `P A R` along curves through `1`. -/
theorem hasDerivAt_mul_mul {m n : ℕ} {P : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {R : ℝ → Matrix (Fin n) (Fin n) ℂ} {P' : Matrix (Fin m) (Fin m) ℂ}
    {R' : Matrix (Fin n) (Fin n) ℂ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hP : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) 0) (hP₀ : P 0 = 1)
    (hR : ∀ i j, HasDerivAt (fun t => R t i j) (R' i j) 0) (hR₀ : R 0 = 1) (i : Fin m)
    (j : Fin n) : HasDerivAt (fun t => (P t * A * R t) i j) ((P' * A + A * R') i j) 0 := by
  simp only [Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun b _ =>
    (HasDerivAt.fun_sum fun a _ => (hP i a).mul_const (A a b)).mul (hR b j)).congr_deriv ?_
  simp [hP₀, hR₀, Matrix.mul_apply, Matrix.one_apply, Finset.sum_add_distrib]

/-- The chain rule for a polynomial along a curve, written with a derivation. -/
theorem hasDerivAt_eval {σ : Type*} (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (z : ℝ → σ → ℂ) (hz : ∀ e, HasDerivAt (fun t => z t e) (eval (z 0) (D (X e))) 0)
    (f : MvPolynomial σ ℂ) : HasDerivAt (fun t => eval (z t) f) (eval (z 0) (D f)) 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℝ) c
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p e hp =>
    simp only [map_mul, eval_X]
    refine (hp.mul (hz e)).congr_deriv ?_
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X]
    ring

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The velocity of a change of basis is the derivation of the transposed matrices. -/
theorem hasDerivAt_changeBasis_unitary [DecidableEq Q.I₀]
    (c : ℝ → UnitaryBases Q d) (hc : c 0 = 1) {B : VertexMatrices Q d ℂ}
    (hB : ∀ v, (B v)ᴴ = -B v)
    (hcB : ∀ v i j, HasDerivAt (fun t => (c t v).val i j) (B v i j) 0) (y : Q.Entry d → ℂ)
    (e : Q.Entry d) :
    HasDerivAt (fun t => changeBasis (unitaryUnits (c t)) y e)
      (eval y (familyDerivation (fun v => (B v)ᵀ) (X e))) 0 := by
  have hinv : ∀ v i j, HasDerivAt (fun t => ((unitaryUnits (c t) v)⁻¹).val i j)
      ((-B v) i j) 0 := fun v i j => by
    rw [← hB v]
    exact (hcB v j i).star
  refine (hasDerivAt_mul_mul (arrowMatrix y e.1) (hcB _) (by simp [hc]) (hinv _)
    (by simp [unitaryUnits, hc]) e.2.1 e.2.2).congr_deriv ?_
  rw [familyDerivation, mkDerivation_X, bracketWith_apply, map_sub]
  simp [Matrix.mul_apply, arrowMatrix, coordMatrix, constMatrix, sub_eq_add_neg]

variable [Fintype Q.I₀]

/-- Invariance under unitary matrices gives the derivations of skew-Hermitian matrices. -/
theorem familyDerivation_eq_smul_of_conjTranspose [DecidableEq Q.I₀] {θ : Q.I₀ → ℤ} {n : ℕ}
    {f : MvPolynomial (Q.Entry d) ℂ}
    (hf : ∀ (k : UnitaryBases Q d) (y : Q.Entry d → ℂ), eval (changeBasis (unitaryUnits k) y) f =
      ((weightUnit θ (unitaryUnits k) : ℂ)⁻¹) ^ n * eval y f)
    (A : VertexMatrices Q d ℂ) (hA : ∀ v, (A v)ᴴ = -A v) :
    familyDerivation A f = ((n : ℂ) * ∑ v, (θ v : ℂ) * (A v).trace) • f := by
  have hB : ∀ v, ((A v)ᵀ)ᴴ = -(A v)ᵀ := fun v => by
    ext i j
    simpa using congrFun (congrFun (hA v) j) i
  choose c hc₀ hc using fun v => exists_unitary_curve (A v)ᵀ (hB v)
  refine MvPolynomial.funext fun y => ?_
  rw [smul_eval]
  have hk₀ : unitaryUnits (fun v => c v 0) = fun _ => 1 :=
    funext fun v => by simp [unitaryUnits, hc₀]
  have hy₀ : changeBasis (unitaryUnits fun v => c v 0) y = y := by
    simp [hk₀, changeBasis, conjugate_one]
  have hleft : HasDerivAt (fun t => eval (changeBasis (unitaryUnits fun v => c v t) y) f)
      (eval y (familyDerivation A f)) 0 := by
    have h := hasDerivAt_eval (familyDerivation A)
      (fun t => changeBasis (unitaryUnits fun v => c v t) y) (fun e => ?_) f
    · simpa only [hy₀] using h
    · rw [hy₀]
      simpa [transpose_transpose] using
        hasDerivAt_changeBasis_unitary (fun t v => c v t) (funext hc₀) hB hc y e
  have hdet : ∀ v, HasDerivAt (fun t => (c v t).val.det ^ ((n : ℤ) * θ v))
      ((n : ℂ) * θ v * (A v).trace) 0 := fun v => by
    have h₁ : (c v 0).val.det = 1 := by simp [hc₀]
    have h := (hasDerivAt_zpow ((n : ℤ) * θ v) (c v 0).val.det (Or.inl (by simp [h₁]))).comp
      (0 : ℝ) (QuantumRep.SUn.Velocity.hasDerivAt_det (hc v) (by simp [hc₀]))
    simpa [h₁, Function.comp_def] using h
  have hright : HasDerivAt
      (fun t => (weightUnit θ (unitaryUnits fun v => c v t) : ℂ)⁻¹ ^ n * eval y f)
      ((n : ℂ) * (∑ v, (θ v : ℂ) * (A v).trace) * eval y f) 0 := by
    classical
    have hW : (fun t => (weightUnit θ (unitaryUnits fun v => c v t) : ℂ)⁻¹ ^ n * eval y f) =
        fun t => (∏ v, (c v t).val.det ^ ((n : ℤ) * θ v)) * eval y f := by
      funext t
      simp only [weightUnit, Units.coe_prod, Units.val_zpow_eq_zpow_val]
      rw [← Finset.prod_inv_distrib, ← Finset.prod_pow]
      refine congrArg (· * eval y f) (Finset.prod_congr rfl fun v _ => ?_)
      rw [mul_comm (n : ℤ), _root_.zpow_mul, zpow_natCast, _root_.zpow_neg, inv_inv]
      rfl
    rw [hW]
    refine ((HasDerivAt.fun_finsetProd fun v _ => hdet v).mul_const _).congr_deriv ?_
    simp [hc₀, Finset.mul_sum, mul_assoc]
  exact hleft.unique (hright.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => hf (fun v => c v t) y))

/-- **Invariance under unitary matrices, infinitesimally.** -/
theorem familyDerivation_eq_smul [DecidableEq Q.I₀] {θ : Q.I₀ → ℤ} {n : ℕ}
    {f : MvPolynomial (Q.Entry d) ℂ}
    (hf : ∀ (k : UnitaryBases Q d) (y : Q.Entry d → ℂ), eval (changeBasis (unitaryUnits k) y) f =
      ((weightUnit θ (unitaryUnits k) : ℂ)⁻¹) ^ n * eval y f)
    (A : VertexMatrices Q d ℂ) :
    familyDerivation A f = ((n : ℂ) * ∑ v, (θ v : ℂ) * (A v).trace) • f := by
  have hskew := familyDerivation_eq_smul_of_conjTranspose hf
  obtain ⟨B₁, B₂, h₁, h₂, rfl⟩ : ∃ B₁ B₂ : VertexMatrices Q d ℂ,
      (∀ v, (B₁ v)ᴴ = -B₁ v) ∧ (∀ v, (B₂ v)ᴴ = -B₂ v) ∧ A = B₁ + Complex.I • B₂ := by
    refine ⟨fun v => (1 / 2 : ℂ) • (A v - (A v)ᴴ), fun v => (-Complex.I / 2) • (A v + (A v)ᴴ),
      fun v => ?_, fun v => ?_, funext fun v => ?_⟩
    · ext i j
      simp
      ring
    · ext i j
      simp
      ring
    · ext i j
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      linear_combination ((A v i j + (A v)ᴴ i j) / 2) * Complex.I_mul_I
  have hlin : familyDerivation (B₁ + Complex.I • B₂) =
      familyDerivation B₁ + Complex.I • familyDerivation B₂ :=
    (map_add familyDerivationHom B₁ (Complex.I • B₂)).trans
      (congrArg (familyDerivation B₁ + ·) (map_smul familyDerivationHom Complex.I B₂))
  rw [hlin, Derivation.add_apply, Derivation.smul_apply, hskew _ h₁, hskew _ h₂, smul_smul,
    ← add_smul]
  congr 1
  simp only [Pi.add_apply, Pi.smul_apply, trace_add, trace_smul, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun v _ => by ring)

omit [Fintype Q.I₀] in
/-- An element on which the Lie algebra at every vertex `v` acts by `n θ_v` times the trace is a
semi-invariant of weight `θ ^ n`. -/
theorem mem_semiInvariants_of_trace {Z : Type*} [CommRing Z] [Algebra ℂ Z] (σ : GlModuleAlgebra d Z)
    (I : Ideal Z) {θ : Q.I₀ → ℤ} {n : ℕ} {z : Z}
    (h : ∀ v X', (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ X') z =
      ((n : ℂ) * ((θ v : ℂ) * (lieVectorRep (d v) X').trace)) • z) :
    z ∈ σ.semiInvariants I θ n := by
  refine fun v => ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · have hμ : (μ fun _ => θ v) = θ v * ∑ i, μ (Pi.single i 1) := by
      rw [← map_sum, Finset.univ_sum_single, ← smul_eq_mul, ← map_zsmul]
      simp [Pi.smul_def]
    rw [h, lieVectorRep_h]
    simp [coweightMatrix, hμ]
  · rw [h, lieVectorRep_e, Matrix.trace_single_eq_of_ne _ _ _ (by simp [Fin.ext_iff])]
    simp
  · rw [h, lieVectorRep_f, Matrix.trace_single_eq_of_ne _ _ _ (by simp [Fin.ext_iff])]
    simp

variable [Fintype Q.I₁]

/-- At a representation that is not destabilised some polynomial does not vanish which vanishes at
all destabilised ones and on which the Lie algebras act by multiples of the trace. -/
theorem exists_trace_semiInvariant [DecidableEq Q.I₀] {θ : Q.I₀ → ℤ}
    (hθ : ∑ v, θ v * (d v : ℤ) = 0) {y : Q.Entry d → ℂ} (hy : ¬ IsDestabilised θ y) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : MvPolynomial (Q.Entry d) ℂ, eval y f ≠ 0 ∧
      (∀ y', IsDestabilised θ y' → eval y' f = 0) ∧
      ∀ v X', ((naturalAction (Q := Q) (d := d)).atVertex v).act (envelopingAlgebra.ι _ ℂ X') f =
        ((n : ℂ) * ((θ v : ℂ) * (lieVectorRep (d v) X').trace)) • f := by
  obtain ⟨n, hn, f, hfx, hfW, hfk⟩ := exists_unitary_semiInvariant hθ hy
  refine ⟨n, hn, f, hfx, hfW, fun v X' => ?_⟩
  refine (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ (naturalDerivation v) X' f).trans ?_
  refine (familyDerivation_eq_smul hfk _).trans ?_
  congr 2
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [actingFamily, vertexMatrix_of_ne hw])
    (fun h => absurd (Finset.mem_univ v) h)]
  simp [actingFamily, vertexMatrix_self]

/-- **Stable points are covered by semi-invariant basic open sets of stable points**, relative
to any ideal: the semi-invariants are so before dividing by it. -/
theorem exists_semiInvariant_ne_zero_forall_isStablePoint [DecidableEq Q.I₀]
    (I : Ideal (FramedCoordinateRing ℂ Q d)) (θ : Q.I₀ → ℤ)
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (hx : FramedCoordinateRing.IsStablePoint θ x) :
    ∃ m, 0 < m ∧ ∃ f ∈ (FramedCoordinateRing.action Q d).semiInvariants I θ m, x f ≠ 0 ∧
      ∀ y : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, y f ≠ 0 →
        FramedCoordinateRing.IsStablePoint θ y := by
  obtain ⟨hθ, hd, hdest⟩ := (isStablePoint_iff θ x).1 hx
  obtain ⟨n, hn, f, hfx, hfW, hf⟩ := exists_trace_semiInvariant hθ hdest
  have heval : ∀ y : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
      y (toFramed f) = eval (coordinates y) f := fun y => by
    rw [← coe_aeval_eq_eval]
    have h : (y.comp toFramed : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] ℂ) = aeval (coordinates y) :=
      MvPolynomial.algHom_ext fun e => by rw [aeval_X]; rfl
    exact DFunLike.congr_fun h f
  refine ⟨n, hn, toFramed f, mem_semiInvariants_of_trace _ I fun v X' => ?_, heval x ▸ hfx,
    fun y hy => (isStablePoint_iff θ y).2 ⟨hθ, hd, fun h => hy (by rw [heval, hfW _ h])⟩⟩
  exact (framedAction_toFramed v _ f).trans ((congrArg toFramed (hf v X')).trans
    (map_smul toFramed _ f))

end ShortProofs.QuiverStability
