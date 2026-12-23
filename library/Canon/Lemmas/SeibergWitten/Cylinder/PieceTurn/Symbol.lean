/-
The turn of a piece at configurations with a complex spinor, and the defect on parallel regions.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelSymbol
import Canon.Lemmas.SeibergWitten.TurnDefect.Turn

/-!
# The turn at spinors which carry the direction to the field

The operator with turn defect commutes with the turn by a direction `n` and a field `q` wherever
the spinor `ψ` carries `n` to `q`, in the sense `ψ n = q ψ` of quaternions: so at the zero spinor,
and where `q` is the direction and the spinor is complex for it.  Where the direction is parallel
the turn has no defect, so on the ends of a piece the defect vanishes.

## Main results

* `SeibergWitten.scaledSymbol_turn_of_intertwined`: the operator commutes with the turn.
* `SeibergWitten.scaledSymbol_turn_of_commute`: the case of a complex spinor.
* `SeibergWitten.Cylinder.IsParallelAt.turnDefect_eq_zero`: no defect at parallel directions.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- A triple is determined by its spinor and its form and function as one quaternion. -/
private theorem triple_ext {v w : V₈} (h1 : v.1 = w.1)
    (h2 : (v.2.2 : ℍ[ℝ]) - imQ v.2.1 = (w.2.2 : ℍ[ℝ]) - imQ w.2.1) : v = w := by
  obtain ⟨φ, b, g⟩ := v
  obtain ⟨φ', b', g'⟩ := w
  obtain rfl : φ = φ' := h1
  simp [Quaternion.ext_iff, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2
  obtain ⟨rfl, h0, h1', h2'⟩ := h2
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  fin_cases k <;> assumption

/-- The turn in quaternions. -/
private theorem turnPair_quaternion (n q : Fin 3 → ℝ) (v : V₈) :
    (turnPair (n, q) v).1 = -(v.1 * imQ n) ∧
      ((turnPair (n, q) v).2.2 : ℍ[ℝ]) - imQ (turnPair (n, q) v).2.1 =
        -(((v.2.2 : ℍ[ℝ]) - imQ v.2.1) * imQ q) := by
  refine ⟨by simp [turnPair_apply, spinorSMul], ?_⟩
  ext <;> simp [turnPair_apply, cross_apply, Matrix.vecHead, Matrix.vecTail, dotProduct,
    Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The halved coupling in quaternions. -/
private theorem linearizationCross_quaternion (n a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : V₈) :
    (scaleFunction 2⁻¹ (linearizationCross n (ψ, a) (scaleFunction 2⁻¹ v))).1 =
        -((2 : ℝ)⁻¹ • ((imQ a * v.1 - ((v.2.2 : ℍ[ℝ]) - imQ v.2.1) * ψ) * imQ n)) ∧
      ((scaleFunction 2⁻¹ (linearizationCross n (ψ, a) (scaleFunction 2⁻¹ v))).2.2 : ℍ[ℝ]) -
          imQ (scaleFunction 2⁻¹ (linearizationCross n (ψ, a) (scaleFunction 2⁻¹ v))).2.1 =
        -((2 : ℝ)⁻¹ • (v.1 * imQ n * star ψ)) := by
  obtain ⟨φ, b, g⟩ := v
  constructor
  · ext <;> simp [linearizationCross_apply, linearizationCrossFun, clifford, spinorSMul,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · ext <;> simp [linearizationCross_apply, linearizationCrossFun, quadraticPolar_im, clifford,
      spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, -Quaternion.coe_mul,
      -Quaternion.coe_inv] <;> ring

/-- **The coupling commutes with the turn** where the spinor carries the direction to the vector
of the turn. -/
theorem linearizationCross_turnPair_of_intertwined {n q : Fin 3 → ℝ} {ψ : ℍ[ℝ]}
    (h : ψ * imQ n = imQ q * ψ) (a : Fin 3 → ℝ) (v : V₈) :
    scaleFunction 2⁻¹ (linearizationCross n (ψ, a) (scaleFunction 2⁻¹ (turnPair (n, q) v))) =
      turnPair (n, q)
        (scaleFunction 2⁻¹ (linearizationCross n (ψ, a) (scaleFunction 2⁻¹ v))) := by
  obtain ⟨hv1, hv2⟩ := turnPair_quaternion n q v
  set O := scaleFunction 2⁻¹ (linearizationCross n (ψ, a) (scaleFunction 2⁻¹ v))
  obtain ⟨hO1, hO2⟩ := linearizationCross_quaternion n a ψ v
  obtain ⟨hT1, hT2⟩ := linearizationCross_quaternion n a ψ (turnPair (n, q) v)
  obtain ⟨hR1, hR2⟩ := turnPair_quaternion n q O
  have hn : star (imQ n) = -imQ n := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hq : star (imQ q) = -imQ q := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h' : imQ n * star ψ = star ψ * imQ q := by
    simpa [hn, hq] using congrArg star h
  refine triple_ext ?_ ?_
  · rw [hT1, hR1, hO1, hv1, hv2]
    set X := (v.2.2 : ℍ[ℝ]) - imQ v.2.1
    simp only [mul_neg, neg_mul, sub_neg_eq_add, smul_mul_assoc, mul_assoc, ← h]
    simp only [sub_mul, add_mul, neg_mul, smul_add, smul_sub, mul_assoc, neg_neg, smul_neg]
    abel
  · rw [hT2, hR2, hO2, hv1]
    simp [mul_assoc, ← h']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {q : M → Fin 3 → ℝ} {x : M}

/-- **The operator plus the defect commutes with the turn** where the spinor carries the
direction to the field. -/
theorem scaledSymbol_turn_of_intertwined (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : q x ⬝ᵥ q x = 1)
    (hd : ∀ i, q x ⬝ᵥ frameDeriv e i q x = 0) (c : ℍ[ℝ] × (Fin 3 → ℝ))
    (hc : c.1 * imQ (direction he u x) = imQ (q x) * c.1) (J : V₈ × (Fin 3 → V₈)) :
    scaledSymbol he u x c
        (turnPair (direction he u x, q x) J.1, fun i =>
          turnPair (direction he u x, q x) (J.2 i) +
            turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) J.1) +
        turnDefect he q x (turnPair (direction he u x, q x) J.1) =
      turnPair (direction he u x, q x)
        (scaledSymbol he u x c J + turnDefect he q x J.1) := by
  obtain ⟨ψ, a⟩ := c
  have h0 : (((0 : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)) = (0 : ℍ[ℝ] × (Fin 3 → ℝ)) :=
    Prod.ext (Quaternion.coe_zero (R := ℝ)) rfl
  have hs := scaledSymbol_turn he hu hdir hq hd 0 0 (Or.inl rfl) J
  rw [h0] at hs
  rw [scaledSymbol_eq_add he u (ψ, a) J, scaledSymbol_eq_add he u (ψ, a) (_, _),
    linearizationCross_turnPair_of_intertwined hc a J.1, add_right_comm, hs, map_add, map_add,
    map_add]
  abel

/-- **The operator plus the defect commutes with the turn** where the spinor is zero or complex
for the field, which is the direction there. -/
theorem scaledSymbol_turn_of_commute (hu : ∀ y, u y ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : q x ⬝ᵥ q x = 1)
    (hd : ∀ i, q x ⬝ᵥ frameDeriv e i q x = 0) (c : ℍ[ℝ] × (Fin 3 → ℝ))
    (hc : c.1 = 0 ∨ q x = direction he u x ∧ Commute c.1 (imQ (q x)))
    (J : V₈ × (Fin 3 → V₈)) :
    scaledSymbol he u x c
        (turnPair (direction he u x, q x) J.1, fun i =>
          turnPair (direction he u x, q x) (J.2 i) +
            turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) J.1) +
        turnDefect he q x (turnPair (direction he u x, q x) J.1) =
      turnPair (direction he u x, q x)
        (scaledSymbol he u x c J + turnDefect he q x J.1) :=
  scaledSymbol_turn_of_intertwined hu hdir hq hd c
    (hc.elim (fun h => by simp [h]) fun ⟨hqn, hcomm⟩ => hqn ▸ hcomm.eq) J

namespace Cylinder

/-- The structure functions from the connection vectors. -/
private theorem structureFunction_eq_spinVector (i j k : Fin 3) :
    structureFunction he i j k x =
      (spinVector he i x ⨯₃ (Pi.single j 1 : Fin 3 → ℝ)) k -
        (spinVector he j x ⨯₃ (Pi.single i 1 : Fin 3 → ℝ)) k := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => by unfold structureFunction; rw [VectorField.mlieBracket_swap_apply, map_neg]
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hc i i k]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [spinVector, frameLeviCivitaCoeff, cross_apply, h0, hc 1 0, hc 2 0, hc 2 1] <;> ring

/-- **No defect where the field is a parallel direction.** -/
theorem IsParallelAt.turnDefect_eq_zero (h : IsParallelAt he u x) :
    turnDefect he (direction he u) x = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hn := h.dotProduct_self
  have hW := h.dotProduct_spinVector
  have h0 := hW 0
  have h1 := hW 1
  have h2 := hW 2
  simp only [dotProduct, Fin.sum_univ_three] at hn h0 h1 h2
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [turnDefect_apply, _root_.zero_apply, smul_eq_zero]
  refine Or.inr ?_
  simp only [formBase_apply, frameDivergence, structureFunction_eq_spinVector, h.frameDeriv_eq,
    Fin.sum_univ_three]
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [formTurn_apply]
  · fin_cases k <;>
      simp [formTurn_apply, tripleClifford_apply, cross_apply, Matrix.vecHead, Matrix.vecTail,
        dotProduct,
        Fin.sum_univ_three, e01, e02, e11, e12, e21, e22] <;> grind
  · simp [formTurn_apply, tripleClifford_apply, cross_apply, Matrix.vecHead, Matrix.vecTail,
        dotProduct,
        Fin.sum_univ_three, e01, e02, e11, e12, e21, e22]
    grind

end Cylinder

end SeibergWitten
