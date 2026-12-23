/-
The one-parameter subgroup of a destabilised representation of a quiver, and its limit.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.UnitCombination

/-!
# The limit of a destabilised representation

A representation `y` with subspaces `U_v` that all arrows preserve has a one-parameter subgroup
`λ` of `GL_d`, with `λ(t)` equal to `t⁻¹` on `U` and to one on a complement, along which it has a
limit at `t = 0`: the direct sum of `U` and the quotient, which `λ` fixes.

## Main results

* `ShortProofs.QuiverStability.IsDestabilised.exists_limit`: the subgroup and the limit.
-/

noncomputable section

universe u v

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix Polynomial

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The diagonal matrix with `t⁻¹` at the coordinates in `S` and one at the others. -/
def coordinateScaling {N : ℕ} (S : Finset (Fin N)) (t : ℂˣ) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  Units.map (Matrix.diagonalRingHom (Fin N) ℂ).toMonoidHom
    (MulEquiv.piUnits.symm fun i => if i ∈ S then t⁻¹ else 1)

theorem coordinateScaling_val {N : ℕ} (S : Finset (Fin N)) (t : ℂˣ) :
    (coordinateScaling S t).val = diagonal fun i => if i ∈ S then (t : ℂ)⁻¹ else 1 := by
  refine congrArg diagonal (funext fun i => ?_)
  by_cases h : i ∈ S <;> simp [h]

theorem det_coordinateScaling {N : ℕ} (S : Finset (Fin N)) (t : ℂˣ) :
    (coordinateScaling S t).val.det = (t : ℂ)⁻¹ ^ S.card := by
  rw [coordinateScaling_val, det_diagonal, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- **The one-parameter subgroup of a destabilised representation** `y` and its limit: the matrices
`c` have polynomials as entries, with value `l(t) y l(t)⁻¹` at each `t ≠ 0` and a value at zero that
`l` fixes.  The determinant of `l(t)` at `v` is `t ^ (-n v)`, with `∑ θ_v n_v ≥ 0`, and no two of
the `l(t)` differ by a scalar. -/
theorem IsDestabilised.exists_limit [Fintype Q.I₀] {θ : Q.I₀ → ℤ} {y : Q.Entry d → ℂ}
    (h : IsDestabilised θ y) :
    ∃ (l : ℂˣ → ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) (n : Q.I₀ → ℕ) (c : Q.Entry d → ℂ[X]),
      0 ≤ ∑ v, θ v * (n v : ℤ) ∧ (∀ t v, (l t v).val.det = (t : ℂ)⁻¹ ^ n v) ∧
        (∀ t : ℂˣ, (fun e => (c e).eval (t : ℂ)) = changeBasis (l t) y) ∧
        (∀ t, changeBasis (l t) (fun e => (c e).eval 0) = fun e => (c e).eval 0) ∧
        ∀ s t (a : ℂ), (∀ v, (l t v).val = a • (l s v).val) → s = t := by
  obtain ⟨k, S, ⟨v₁, i₁, h₁⟩, ⟨v₂, h₂⟩, h₃, h₄⟩ := h
  let D (t : ℂˣ) (v : Q.I₀) := coordinateScaling (S v) t
  let c' : Q.Entry d → ℂ[X] := fun e => C (changeBasis k y e) *
    if e.2.1 ∉ S (Q.doubledSource e.1) ∧ e.2.2 ∈ S (Q.doubledTarget e.1) then X else 1
  let c : Q.Entry d → ℂ[X] :=
    changeBasis (fun v => Units.map (C : ℂ →+* ℂ[X]).mapMatrix.toMonoidHom (k v)⁻¹) c'
  have hc (t : ℂ) : (fun e => (c e).eval t) =
      changeBasis (fun v => (k v)⁻¹) fun e => (c' e).eval t := by
    refine (map_changeBasis (evalRingHom t) _ c').trans (congrArg (changeBasis · _) ?_)
    refine funext fun v => Units.ext (Matrix.ext fun i j => ?_)
    exact eval_C
  have hl (t : ℂˣ) (y' : Q.Entry d → ℂ) : changeBasis (fun v => (k v)⁻¹ * D t v * k v) y' =
      changeBasis (fun v => (k v)⁻¹) (changeBasis (D t) (changeBasis k y')) := by
    rw [changeBasis_mul, changeBasis_mul]
  refine ⟨fun t v => (k v)⁻¹ * D t v * k v, fun v => (S v).card, c, h₃, fun t v => ?_, fun t => ?_,
    fun t => ?_, fun s t a hst => ?_⟩
  · rw [← det_coordinateScaling, Units.val_mul, det_mul, mul_comm, ← det_mul, ← Units.val_mul,
      ← mul_assoc, mul_inv_cancel, one_mul]
  · rw [hc, hl]
    refine congrArg _ (funext fun e => (Eq.trans ?_ (changeBasis_diagonal _ _ e).symm))
    by_cases h : e.2.1 ∈ S (Q.doubledSource e.1) <;> by_cases h' : e.2.2 ∈ S (Q.doubledTarget e.1)
    · simp [c', h, h', mul_right_comm _ (changeBasis k y e)]
    · have h0 : changeBasis k y e = 0 := h₄ e h h'
      simp only [c', h0, map_zero, zero_mul, eval_zero, mul_zero]
    · simp [c', h, h']
    · simp [c', h, h']
  · rw [hc, hl, show changeBasis k (changeBasis (fun v => (k v)⁻¹) fun e => (c' e).eval 0) =
      fun e => (c' e).eval 0 by simpa using changeBasis_inv_changeBasis (fun v => (k v)⁻¹) _]
    refine congrArg _ (funext fun e => (changeBasis_diagonal _ _ e).trans ?_)
    by_cases h : e.2.1 ∈ S (Q.doubledSource e.1) <;> by_cases h' : e.2.2 ∈ S (Q.doubledTarget e.1)
    · simp [c', h, h', mul_right_comm _ (changeBasis k y e)]
    · have h0 : changeBasis k y e = 0 := h₄ e h h'
      simp only [c', h0, map_zero, zero_mul, eval_zero, mul_zero]
    · simp [c', h, h']
    · simp [c', h, h']
  · have hD (v : Q.I₀) : (D t v).val = a • (D s v).val := by
      have := congrArg (fun M => (k v).val * M * ((k v)⁻¹).val) (hst v)
      simpa [Units.val_mul, mul_assoc] using this
    obtain ⟨i₂, h₂⟩ : ∃ i, i ∉ S v₂ := by
      by_contra! h
      exact h₂ (Finset.eq_univ_of_forall h)
    have e1 := congrFun (congrFun (hD v₁) i₁) i₁
    have e2 := congrFun (congrFun (hD v₂) i₂) i₂
    simp only [D, coordinateScaling_val, Matrix.smul_apply, diagonal_apply_eq, h₁, h₂, if_true,
      if_false, smul_eq_mul, mul_one] at e1 e2
    rw [← e2, one_mul, _root_.inv_inj] at e1
    exact Units.ext e1.symm

end ShortProofs.QuiverStability

end
