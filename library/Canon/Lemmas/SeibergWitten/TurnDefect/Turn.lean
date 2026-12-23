/-
The turn of triples by a unit field and the defect of the linearised operator to commute with it.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Reducible
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Triple

/-!
# Turns of triples and the turn defect

In the coordinates `(φ, b, 2 f)` the principal symbol of the linearised operator is a Clifford
action.  A unit vector `q` gives a complex structure of forms and functions which commutes with
it, and next to the phase of spinors it commutes with the coupling at a real spinor when `q` is
the direction.  For a field `q` the failure of the operator on forms and functions to commute with
this turn is of order zero; half of it, the turn defect, is symmetric, and the operator plus the
turn defect commutes with the turn.

## Main definitions

* `SeibergWitten.formTurn`, `SeibergWitten.turnPair`: the turns.
* `SeibergWitten.formBase`: the part of order zero on forms and functions.
* `SeibergWitten.turnDefect`: the defect.
* `SeibergWitten.scaledSymbol`: the linearised operator in the coordinates `(φ, b, 2 f)`.

## Main results

* `SeibergWitten.inner_turnDefect`: the defect is symmetric.
* `SeibergWitten.scaledSymbol_turn`: the operator plus the defect commutes with the turn.
* `SeibergWitten.turnDefect_eq_zero`: no defect for a constant field on a flat region.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The turn of forms and functions by the vector `q`: right multiplication of `g - b` by `q`. -/
def formTurnFun (q : Fin 3 → ℝ) (v : V₈) : V₈ :=
  (0, v.2.2 • q - v.2.1 ⨯₃ q, -(v.2.1 ⬝ᵥ q))

/-- The turn of forms and functions, linear in the vector. -/
def formTurn : (Fin 3 → ℝ) →L[ℝ] V₈ →L[ℝ] V₈ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ formTurnFun
        (fun q q' v => by simp [formTurnFun, smul_add, map_add, dotProduct_add]; constructor <;> module)
        (fun c q v => by simp [formTurnFun, smul_sub, smul_comm c v.2.2, dotProduct_smul])
        (fun q v v' => by simp [formTurnFun, add_smul, map_add, add_dotProduct]; constructor <;> module)
        (fun c q v => by simp [formTurnFun, smul_sub, smul_smul, smul_dotProduct])))

/-- The value of the turn. -/
theorem formTurn_apply (q : Fin 3 → ℝ) (v : V₈) :
    formTurn q v = (0, v.2.2 • q - v.2.1 ⨯₃ q, -(v.2.1 ⬝ᵥ q)) := rfl

/-- Multiplication of spinors by `i` for the direction `n`, linear in it. -/
def spinorTurn : (Fin 3 → ℝ) →L[ℝ] V₈ →L[ℝ] V₈ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun n v => ((spinorSMul n Complex.I v.1, 0, 0) : V₈))
        (fun n n' v => by simp [spinorSMul, ← imQCLM_apply, mul_add, add_comm])
        (fun c n v => by simp [spinorSMul, ← imQCLM_apply])
        (fun n v v' => by simp [spinorSMul, add_mul, add_comm])
        (fun c n v => by simp [spinorSMul])))

/-- The value of the multiplication. -/
theorem spinorTurn_apply (n : Fin 3 → ℝ) (v : V₈) :
    spinorTurn n v = (spinorSMul n Complex.I v.1, 0, 0) := rfl

/-- The turn of triples by a direction and a vector, linear in the pair. -/
def turnPair : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] V₈ →L[ℝ] V₈ :=
  spinorTurn.coprod formTurn

/-- The value of the turn of triples. -/
theorem turnPair_apply (n q : Fin 3 → ℝ) (v : V₈) :
    turnPair (n, q) v =
      (spinorSMul n Complex.I v.1, v.2.2 • q - v.2.1 ⨯₃ q, -(v.2.1 ⬝ᵥ q)) := by
  simp [turnPair, spinorTurn_apply, formTurn_apply]

/-- The turns commute with the Clifford generators. -/
theorem tripleClifford_formTurn (i : Fin 3) (q : Fin 3 → ℝ) (v : V₈) :
    tripleClifford i (formTurn q v) = formTurn q (tripleClifford i v) := by
  refine Prod.ext (by simp [formTurn_apply, tripleClifford_apply, clifford]) (Prod.ext ?_ ?_)
  · funext k
    fin_cases i <;> fin_cases k <;>
      simp [formTurn_apply, tripleClifford_apply, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_three] <;>
      ring
  · fin_cases i <;>
      simp [formTurn_apply, tripleClifford_apply, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_three] <;>
      ring

/-- Two turns anticommute up to the product of the vectors. -/
theorem formTurn_anticomm (p q : Fin 3 → ℝ) (v : V₈) :
    formTurn p (formTurn q v) + formTurn q (formTurn p v) = (-2 * (p ⬝ᵥ q)) • (0, v.2) := by
  refine Prod.ext (by simp [formTurn_apply]) (Prod.ext ?_ ?_)
  · funext k
    fin_cases k <;> simp [formTurn_apply, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_three] <;> ring
  · simp [formTurn_apply, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_three]
    ring

/-- A turn by a unit vector squares to minus one. -/
theorem formTurn_formTurn {q : Fin 3 → ℝ} (hq : q ⬝ᵥ q = 1) (v : V₈) :
    formTurn q (formTurn q v) = -(0, v.2) := by
  have h := formTurn_anticomm q q v
  rw [hq, ← two_smul ℝ] at h
  calc formTurn q (formTurn q v)
      = (2 : ℝ)⁻¹ • ((2 : ℝ) • formTurn q (formTurn q v)) := by rw [smul_smul]; norm_num
    _ = _ := by rw [h, smul_smul]; norm_num

/-- The turns are skew. -/
theorem inner_formTurn (q : Fin 3 → ℝ) (v w : V₈) :
    ⟪tripleEquiv (formTurn q v), tripleEquiv w⟫ = -⟪tripleEquiv v, tripleEquiv (formTurn q w)⟫ := by
  simp [inner_tripleEquiv 0, formTurn_apply, spinorInner, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The turn of triples squares to minus one. -/
theorem turnPair_turnPair {n q : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hq : q ⬝ᵥ q = 1) (v : V₈) :
    turnPair (n, q) (turnPair (n, q) v) = -v := by
  have h := formTurn_formTurn hq v
  simp only [formTurn_apply] at h
  refine Prod.ext ?_ ?_
  · have hN : imQ n * imQ n = -1 := by
      rw [imQ_mul_imQ_eq, hn, cross_self]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp [turnPair_apply, spinorSMul, mul_assoc, hN]
  · simpa [turnPair_apply] using congrArg Prod.snd h

/-- The turn of triples is skew. -/
theorem inner_turnPair (n q : Fin 3 → ℝ) (v w : V₈) :
    ⟪tripleEquiv (turnPair (n, q) v), tripleEquiv w⟫ =
      -⟪tripleEquiv v, tripleEquiv (turnPair (n, q) w)⟫ := by
  simp [inner_tripleEquiv 0, turnPair_apply, spinorInner, spinorSMul, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct,
    imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

/-- The part of order zero of the operator on forms and functions. -/
def formBase (x : M) : V₈ →L[ℝ] V₈ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (0, fun k => ∑ m, structureFunction he (k + 1) (k + 2) m x * v.2.1 m,
        -∑ i, frameDivergence he i x * v.2.1 i)
      map_add' := fun v w => by
        simp [mul_add, Finset.sum_add_distrib, funext_iff, add_comm]
      map_smul' := fun c v => by
        simp [Finset.mul_sum, mul_left_comm, funext_iff] }

/-- The value of the part of order zero. -/
theorem formBase_apply (x : M) (v : V₈) :
    formBase he x v = (0, fun k => ∑ m, structureFunction he (k + 1) (k + 2) m x * v.2.1 m,
      -∑ i, frameDivergence he i x * v.2.1 i) := rfl

/-- The part of order zero is symmetric up to the divergence of the frame. -/
theorem inner_formBase_sub (x : M) (v w : V₈) :
    ⟪tripleEquiv (formBase he x v), tripleEquiv w⟫ - ⟪tripleEquiv v, tripleEquiv (formBase he x w)⟫ =
      ∑ i, frameDivergence he i x *
        ⟪tripleEquiv (tripleClifford i (0, v.2)), tripleEquiv w⟫ := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => by unfold structureFunction; rw [VectorField.mlieBracket_swap_apply, map_neg]
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hc i i k]
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp [inner_tripleEquiv 0, formBase_apply, tripleClifford_apply, spinorInner, clifford,
    frameDivergence, dotProduct, Fin.sum_univ_three, e01, e02, e11, e12, e21, e22, h0, hc 1 0,
    hc 2 0, hc 2 1]
  ring

/-- **The turn defect**: half the failure of the operator on forms and functions to commute with
the turn by the field `q`. -/
def turnDefect (q : M → Fin 3 → ℝ) (x : M) : V₈ →L[ℝ] V₈ :=
  (-(1 / 2) : ℝ) •
    (formTurn (q x) ∘L (∑ i, (tripleClifford i).toContinuousLinearMap ∘L
        formTurn (frameDeriv e i q x)) +
      formTurn (q x) ∘L formBase he x ∘L formTurn (q x) + formBase he x)

variable {q : M → Fin 3 → ℝ} {x : M}

/-- The value of the defect. -/
theorem turnDefect_apply (v : V₈) :
    turnDefect he q x v = (-(1 / 2) : ℝ) •
      (∑ i, formTurn (q x) (tripleClifford i (formTurn (frameDeriv e i q x) v)) +
        formTurn (q x) (formBase he x (formTurn (q x) v)) + formBase he x v) := by
  simp [turnDefect]

/-- The defect has no spinor. -/
@[simp]
theorem turnDefect_fst (v : V₈) : (turnDefect he q x v).1 = 0 := by
  simp [turnDefect_apply, formTurn_apply, formBase_apply, Prod.fst_sum]

/-- The defect does not see the spinor. -/
theorem turnDefect_snd_congr {v w : V₈} (h : v.2 = w.2) :
    turnDefect he q x v = turnDefect he q x w := by
  simp [turnDefect_apply, formTurn_apply, formBase_apply, h]

/-- **No defect on a flat region where the field is constant.** -/
theorem turnDefect_eq_zero (hc : ∀ i j k, structureFunction he i j k x = 0)
    (hd : ∀ i, frameDeriv e i q x = 0) : turnDefect he q x = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hB : ∀ w, formBase he x w = 0 := fun w => by
    simp [formBase_apply, frameDivergence, hc, funext_iff]
  simp [turnDefect_apply, hd, hB]

/-- **The defect is symmetric.** -/
theorem inner_turnDefect (hq : q x ⬝ᵥ q x = 1) (hd : ∀ i, q x ⬝ᵥ frameDeriv e i q x = 0)
    (v w : V₈) :
    ⟪tripleEquiv (turnDefect he q x v), tripleEquiv w⟫ =
      ⟪tripleEquiv v, tripleEquiv (turnDefect he q x w)⟫ := by
  set K := formTurn (q x)
  have hσ : ∀ i a b, ⟪tripleEquiv (tripleClifford i a), tripleEquiv b⟫ =
      -⟪tripleEquiv a, tripleEquiv (tripleClifford i b)⟫ := fun i a b => by
    simpa [frameClifford] using inner_frameClifford i (tripleEquiv a) (tripleEquiv b)
  have hS : ∀ i, ⟪tripleEquiv (K (tripleClifford i (formTurn (frameDeriv e i q x) v))),
      tripleEquiv w⟫ =
      ⟪tripleEquiv v, tripleEquiv (K (tripleClifford i (formTurn (frameDeriv e i q x) w)))⟫ := by
    intro i
    have h0 := formTurn_anticomm (q x) (frameDeriv e i q x) w
    rw [hd i, mul_zero, zero_smul] at h0
    rw [inner_formTurn, hσ, inner_formTurn, tripleClifford_formTurn,
      ← tripleClifford_formTurn i (q x) (formTurn _ w), eq_neg_of_add_eq_zero_left h0]
    simp only [map_neg, inner_neg_right, neg_neg]
    simp only [tripleClifford_formTurn]
  have hB : ⟪tripleEquiv (K (formBase he x (K v)) + formBase he x v), tripleEquiv w⟫ =
      ⟪tripleEquiv v, tripleEquiv (K (formBase he x (K w)) + formBase he x w)⟫ := by
    have h1 := inner_formBase_sub he x (K v) (K w)
    have h2 := inner_formBase_sub he x v w
    have h3 : ∀ i, ⟪tripleEquiv (tripleClifford i (0, (K v).2)), tripleEquiv (K w)⟫ =
        ⟪tripleEquiv (tripleClifford i (0, v.2)), tripleEquiv w⟫ := fun i => by
      have e : ((0, (K v).2) : V₈) = K (0, v.2) := by simp [K, formTurn_apply]
      rw [e, tripleClifford_formTurn, inner_formTurn, formTurn_formTurn hq, map_neg,
        inner_neg_right, neg_neg]
      simp [inner_tripleEquiv 0, tripleClifford_apply, spinorInner, clifford]
    simp only [h3] at h1
    simp only [map_add, inner_add_left, inner_add_right]
    rw [inner_formTurn, ← neg_eq_iff_eq_neg.2 (inner_formTurn (q x) v (formBase he x (K w)))]
    linarith
  simp only [turnDefect_apply, map_smul, map_add, map_sum, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, sum_inner, inner_sum, conj_trivial]
  simp only [map_add, inner_add_left, inner_add_right] at hB
  rw [Finset.sum_congr rfl fun i _ => hS i]
  linear_combination (-(1 / 2) : ℝ) * hB

/-- The linearised operator in the coordinates `(φ, b, 2 f)`. -/
def scaledSymbol (u : (x : M) → TangentSpace I x) (x : M) (c : C₇) (J : V₈ × (Fin 3 → V₈)) : V₈ :=
  scaleFunction 2⁻¹ (linearizationSymbol he u x c.1 c.2
    (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i)))

/-- The scaled operator is the one at zero and the scaled coupling. -/
theorem scaledSymbol_eq_add (u : (x : M) → TangentSpace I x) (c : C₇) (J : V₈ × (Fin 3 → V₈)) :
    scaledSymbol he u x c J = scaledSymbol he u x 0 J +
      scaleFunction 2⁻¹ (linearizationCross (direction he u x) c (scaleFunction 2⁻¹ J.1)) := by
  unfold scaledSymbol
  rw [linearizationSymbol_eq_add_cross, map_add]
  rfl

/-- Forms and functions of the scaled operator at the zero configuration. -/
theorem scaledSymbol_zero_snd (u : (x : M) → TangentSpace I x) (J : V₈ × (Fin 3 → V₈)) :
    (scaledSymbol he u x 0 J).2 =
      (∑ i, tripleClifford i (J.2 i) + formBase he x J.1).2 := by
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  refine Prod.ext (funext fun k => ?_) ?_
  · fin_cases k <;>
      simp [scaledSymbol, linearizationSymbol, linearizationForm, quadraticPolar_eq, spinorInner,
        spinorSMul, clifford, tripleClifford_apply, formBase_apply, Fin.sum_univ_three,
        e01, e02, e11, e12, e21, e22] <;>
      ring
  · simp [scaledSymbol, linearizationSymbol, linearizationFunction, spinorInner, spinorSMul,
      tripleClifford_apply, formBase_apply, Fin.sum_univ_three]
    ring

/-- **The coupling commutes with the turn** at a real spinor, along the direction where it is not
zero. -/
theorem linearizationCross_turnPair {n p : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (ρ : ℝ)
    (a : Fin 3 → ℝ) (hρ : ρ = 0 ∨ p = n) (v : V₈) :
    scaleFunction 2⁻¹ (linearizationCross n ((ρ : ℍ[ℝ]), a)
        (scaleFunction 2⁻¹ (turnPair (n, p) v))) =
      turnPair (n, p)
        (scaleFunction 2⁻¹ (linearizationCross n ((ρ : ℍ[ℝ]), a) (scaleFunction 2⁻¹ v))) := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  obtain ⟨φ, b, g⟩ := v
  rcases hρ with rfl | rfl
  · refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · ext <;> simp [linearizationCross_apply, linearizationCrossFun, turnPair_apply, clifford,
        spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
    · fin_cases k <;> simp [linearizationCross_apply, linearizationCrossFun, turnPair_apply,
        quadraticPolar_im, clifford, spinorInner, spinorSMul, cross_apply, Matrix.vecHead, Matrix.vecTail]
    · simp [linearizationCross_apply, linearizationCrossFun, turnPair_apply, quadraticPolar_im,
        clifford, spinorInner, spinorSMul, dotProduct]
  · refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
    · ext <;> simp [linearizationCross_apply, linearizationCrossFun, turnPair_apply, clifford,
        spinorSMul, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ,
        imQ_imK] <;> grind
    · fin_cases k <;> simp [linearizationCross_apply, linearizationCrossFun, turnPair_apply,
        quadraticPolar_im, clifford, spinorInner, spinorSMul, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct,
        Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> grind
    · simp [linearizationCross_apply, linearizationCrossFun, turnPair_apply, quadraticPolar_im,
        clifford, spinorInner, spinorSMul, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_three, imQ_re,
        imQ_imI, imQ_imJ, imQ_imK]
      grind

/-- **The operator plus the defect commutes with the turn**, at a configuration with a real spinor
which is zero where the field is not the direction. -/
theorem scaledSymbol_turn {u : (x : M) → TangentSpace I x} (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : q x ⬝ᵥ q x = 1)
    (hd : ∀ i, q x ⬝ᵥ frameDeriv e i q x = 0) (ρ : ℝ) (a : Fin 3 → ℝ)
    (hρ : ρ = 0 ∨ q x = direction he u x) (J : V₈ × (Fin 3 → V₈)) :
    scaledSymbol he u x ((ρ : ℍ[ℝ]), a)
        (turnPair (direction he u x, q x) J.1, fun i =>
          turnPair (direction he u x, q x) (J.2 i) +
            turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) J.1) +
        turnDefect he q x (turnPair (direction he u x, q x) J.1) =
      turnPair (direction he u x, q x)
        (scaledSymbol he u x ((ρ : ℍ[ℝ]), a) J + turnDefect he q x J.1) := by
  obtain ⟨v, dv⟩ := J
  have hunit : direction he u x ⬝ᵥ direction he u x = 1 := by
    rw [← direction_sq_add_sq_add_sq he u (hu x)]
    simp [dotProduct, Fin.sum_univ_three, sq]
  set n := direction he u x
  set J' := fun i => turnPair (n, q x) (dv i) +
    turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) v
  have hcross := linearizationCross_turnPair hunit ρ a hρ v
  rw [scaledSymbol_eq_add he u ((ρ : ℍ[ℝ]), a) (turnPair (n, q x) v, J'),
    scaledSymbol_eq_add he u ((ρ : ℍ[ℝ]), a) (v, dv), map_add, map_add, ← hcross]
  suffices h : scaledSymbol he u x 0 (turnPair (n, q x) v, J') +
      turnDefect he q x (turnPair (n, q x) v) =
      turnPair (n, q x) (scaledSymbol he u x 0 (v, dv)) +
        turnPair (n, q x) (turnDefect he q x v) by
    rw [add_right_comm, h, add_right_comm]
  have hsplit : ∀ m p w, (turnPair (m, p) w).2 = (formTurn p w).2 := fun m p w => by
    simp [turnPair_apply, formTurn_apply]
  refine Prod.ext ?_ ?_
  · -- spinors: the operator at spinor zero commutes with the quarter phase
    have hq' := congrArg Prod.fst (linearizationSymbol_zero_quarterTurn he hu hdir x 0
      ((v.1, 0, 0), fun i => ((dv i).1, 0, 0)))
    have hfr : ∀ i, frameDeriv e i
        (fun y => ((Complex.I.re : ℝ) : ℍ[ℝ]) - Complex.I.im • imQ (direction he u y)) x =
        -imQ (frameDeriv e i (direction he u) x) := fun i => by
      rw [show (fun y => ((Complex.I.re : ℝ) : ℍ[ℝ]) - Complex.I.im • imQ (direction he u y)) =
        fun y => (-imQCLM) (direction he u y) by funext y; simp [imQCLM_apply],
        frameDeriv_clm_apply e i _ (hdir.mdifferentiableAt (by simp))]
      simp [imQCLM_apply]
    simp only [hfr, gaugeRotation_apply] at hq'
    simp only [Prod.fst_add, turnDefect_fst, add_zero, turnPair_apply] at hq' ⊢
    simp [scaledSymbol, linearizationSymbol, linearizationSpinor, J', turnPair_apply, n,
      spinorSMul, clifford] at hq' ⊢
    exact hq'
  · -- forms and functions
    rw [Prod.snd_add, Prod.snd_add, hsplit, hsplit, scaledSymbol_zero_snd he u]
    have hsn : ∀ {a b : V₈}, a.2 = b.2 → formTurn (q x) a = formTurn (q x) b := fun h => by
      simp [formTurn_apply, h]
    rw [hsn (scaledSymbol_zero_snd he u (v, dv))]
    have hKt : formTurn (q x) (turnPair (n, q x) v) = -(0, v.2) := by
      rw [hsn (b := formTurn (q x) v) (hsplit _ _ _), formTurn_formTurn hq]
    have hCt : turnDefect he q x (turnPair (n, q x) v) = turnDefect he q x (formTurn (q x) v) :=
      turnDefect_snd_congr he (hsplit _ _ _)
    have hBt : formBase he x (turnPair (n, q x) v) = formBase he x (formTurn (q x) v) := by
      simp [formBase_apply, hsplit]
    rw [hCt, hBt, ← Prod.snd_add, ← Prod.snd_add]
    have hσ2 : ∀ i, (tripleClifford i (J' i)).2 = (formTurn (q x) (tripleClifford i (dv i)) +
        tripleClifford i (formTurn (frameDeriv e i q x) v)).2 := fun i => by
      rw [← tripleClifford_formTurn, ← map_add]
      simp [J', tripleClifford_apply, hsplit]
    have hB0 : ∀ w : V₈, formBase he x (-(0, w.2)) = -formBase he x w := fun w => by
      rw [map_neg]; simp [formBase_apply]
    have hKK : ∀ w : V₈, formTurn (q x) (formTurn (q x) w) = -(0, w.2) := formTurn_formTurn hq
    have hanti : ∀ i (w : V₈), formTurn (frameDeriv e i q x) (formTurn (q x) w) =
        -formTurn (q x) (formTurn (frameDeriv e i q x) w) := fun i w => by
      have h := formTurn_anticomm (frameDeriv e i q x) (q x) w
      rw [dotProduct_comm, hd i, mul_zero, zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have h0 : ∀ w : V₈, w.1 = 0 → ((0, w.2) : V₈) = w := fun w h => by rw [← h]
    simp only [Prod.snd_add, Prod.snd_sum, hσ2]
    simp only [turnDefect_apply, hKK, hanti, hB0, map_add, map_smul, map_neg, map_sum,
      tripleClifford_formTurn, Finset.sum_neg_distrib, Finset.sum_add_distrib, Prod.snd_add,
      Prod.smul_snd, Prod.snd_neg, Prod.snd_sum, neg_neg]
    module

end SeibergWitten

end
