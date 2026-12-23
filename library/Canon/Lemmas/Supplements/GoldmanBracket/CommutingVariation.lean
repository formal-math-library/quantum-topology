/-
Tangent vectors at the diagonal representations of a commutative group in `SL₂(ℂ)`.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.FirstVariation

/-!
# Diagonal representations of a commutative group

Let a representation of a commutative group in `SL₂(ℂ)` have a value with two different eigenvalues.
Up to a coboundary a cocycle has its values in the line of the trace-free matrices that commute with
that value, so it is the velocity of a curve of representations.

## Main results

* `Supplements.exists_firstVariation_eq_of_curve`: velocities of curves as first variations.
* `Supplements.surjective_firstVariation_of_commute`: every cocycle is a first variation.
-/

open ComparisonTheorems.GoldmanBracket CharacterVariety Matrix groupCohomology
open LieAlgebra.SpecialLinear
open scoped Matrix.Norms.Operator

noncomputable section

namespace Supplements

section Matrices

variable {M N X : Matrix (Fin 2) (Fin 2) ℂ}

/-- Trace-free matrices of size two anticommute up to a multiple of the identity. -/
theorem mul_add_mul_of_trace_eq_zero (hM : M.trace = 0) (hN : N.trace = 0) :
    M * N + N * M = (M * N).trace • 1 := by
  rw [trace_fin_two] at hM hN
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, trace_fin_two]
  · linear_combination M 0 0 * hN - N 1 1 * hM
  · linear_combination N 0 1 * hM + M 0 1 * hN
  · linear_combination N 1 0 * hM + M 1 0 * hN
  · linear_combination N 1 1 * hM - M 0 0 * hN

variable {δ : ℂ} (hδ : δ ≠ 0) (hX : X.trace = 0) (hXX : X * X = δ • 1)

include hδ hX hXX in
/-- A trace-free matrix that commutes with a trace-free invertible matrix is a multiple of it. -/
theorem eq_smul_of_commute (hM : M.trace = 0) (h : M * X = X * M) :
    M = ((M * X).trace / (2 * δ)) • X := by
  have h1 := mul_add_mul_of_trace_eq_zero hM hX
  rw [← h, ← two_smul ℂ] at h1
  have h2 := congrArg (· * X) h1
  simp only [smul_mul_assoc, mul_assoc, hXX, mul_smul_comm, mul_one, one_mul, smul_smul] at h2
  rw [div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hδ),
    one_smul]

include hδ hX hXX in
/-- For a matrix `s + X` of determinant one with `X` trace-free and invertible, a trace-free matrix
`V` with `tr (V X) = 0` is the difference of a trace-free matrix and its conjugate. -/
theorem exists_sub_conj_eq {s : ℂ} (hs : s ^ 2 - δ = 1) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V.trace = 0) (h : (V * X).trace = 0) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 ∧ Y - (s • 1 + X) * Y * (s • 1 - X) = V := by
  have h1 : X * V = -(V * X) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, mul_add_mul_of_trace_eq_zero hV hX, h, zero_smul]
  refine ⟨(2 * δ)⁻¹ • (V * (s • X + δ • 1)), ?_, ?_⟩
  · rw [trace_smul, mul_add, trace_add, mul_smul_comm, mul_smul_comm, mul_one, trace_smul,
      trace_smul, h, hV, smul_zero, smul_zero, add_zero, smul_zero]
  · have h2 : (s • 1 + X) * (V * (s • X + δ • 1)) * (s • 1 - X) =
        V * ((s • 1 - X) * (s • X + δ • 1) * (s • 1 - X)) := by
      rw [← mul_assoc, add_mul, h1, smul_mul_assoc, one_mul, ← sub_eq_add_neg]
      nth_rw 1 [← mul_one V]
      rw [← mul_smul_comm, ← mul_sub, mul_assoc, mul_assoc, mul_assoc]
    have h3 : (s • 1 - X) * (s • X + δ • 1) = X := by
      calc (s • 1 - X) * (s • X + δ • 1) = (s ^ 2 - δ) • X := by
            simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hXX]
            module
        _ = X := by rw [hs, one_smul]
    rw [mul_smul_comm, smul_mul_assoc, h2, h3, ← smul_sub, ← mul_sub V, mul_sub X, mul_smul_comm,
      mul_one, hXX, sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left, ← two_smul ℂ, smul_smul,
      mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hδ), one_smul]

end Matrices

variable {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}

/-- The velocity of a curve of representations, translated back to the identity, is the first
variation of a tangent vector. -/
theorem exists_firstVariation_eq_of_curve {u : π → sl (Fin 2) ℂ}
    {σ : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ} (h0 : σ 0 = ρ)
    (hσ : ∀ γ, HasDerivAt (fun t => (σ t γ).1) ((u γ).1 * (ρ γ).1) 0) :
    ∃ D, ∀ γ, firstVariation ρ D γ = u γ := by
  obtain ⟨D, hD⟩ := exists_tangent_of_curve h0 hσ
  refine ⟨D, fun γ => Subtype.ext ?_⟩
  have h : velocity D γ = (u γ).1 * (ρ γ).1 := Matrix.ext fun i j => (hD (entry γ i j)).unique
    ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hσ γ))
  have h1 : (ρ γ).1 * (ρ γ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ γ))
  show velocity D γ * (ρ γ)⁻¹.1 = (u γ).1
  rw [h, mul_assoc, h1, mul_one]

/-- A cocycle whose values are multiples of a trace-free matrix that commutes with the
representation is a first variation. -/
theorem exists_firstVariation_eq_of_smul {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0)
    (hρ : ∀ γ, (ρ γ).1 * X = X * (ρ γ).1) {l : π → ℂ} (hl : ∀ γ δ, l (γ * δ) = l γ + l δ) :
    ∃ D, ∀ γ, (firstVariation ρ D γ).1 = l γ • X := by
  let E : ℂ → SpecialLinearGroup (Fin 2) ℂ := fun z => ⟨NormedSpace.exp (z • X), by
    rw [Gauge.det_exp_fin_two, trace_smul, hX, smul_zero, Complex.exp_zero]⟩
  have hE : ∀ z z', E (z + z') = E z * E z' := fun z z' => Subtype.ext <| by
    show NormedSpace.exp ((z + z') • X) = NormedSpace.exp (z • X) * NormedSpace.exp (z' • X)
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left z).smul_right z')]
  have hEρ : ∀ z γ, ρ γ * E z = E z * ρ γ := fun z γ => Subtype.ext
    ((show Commute (ρ γ).1 X from hρ γ).smul_right z).exp_right
  have hl1 : l 1 = 0 := by simpa using hl 1 1
  let σ : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ := fun t =>
    MonoidHom.mk' (fun γ => E (t * l γ) * ρ γ) fun γ δ => by
      rw [hl, mul_add, hE, map_mul, mul_assoc, mul_assoc, ← mul_assoc (ρ γ), hEρ, mul_assoc]
  have h0 : σ 0 = ρ := MonoidHom.ext fun γ => Subtype.ext <| by
    show NormedSpace.exp ((0 * l γ) • X) * (ρ γ).1 = (ρ γ).1
    rw [zero_mul, zero_smul, NormedSpace.exp_zero, one_mul]
  obtain ⟨D, hD⟩ := exists_firstVariation_eq_of_curve (u := fun γ => l γ • ⟨X, hX⟩) h0 fun γ => by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (l γ • X) (0 : ℂ)
    rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
    exact (h.mul_const (ρ γ).1).congr_of_eventuallyEq (.of_forall fun t =>
      congrArg (NormedSpace.exp · * (ρ γ).1) (mul_smul t (l γ) X))
  exact ⟨D, fun γ => congrArg Subtype.val (hD γ)⟩

/-- The trace-free part of a matrix of determinant one, its square and the inverse of the matrix. -/
theorem traceFree_eq (A : SpecialLinearGroup (Fin 2) ℂ) {s : ℂ} (hs : A.1.trace = 2 * s) :
    (A.1 - s • 1).trace = 0 ∧ (A.1 - s • 1) * (A.1 - s • 1) = (s ^ 2 - 1) • 1 ∧
      A⁻¹.1 = s • 1 - (A.1 - s • 1) := by
  have hdet := A.2
  rw [det_fin_two] at hdet
  rw [trace_fin_two] at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, trace_fin_two, hs]
    push_cast
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    · linear_combination -hdet + A.1 0 0 * hs
    · linear_combination A.1 0 1 * hs
    · linear_combination A.1 1 0 * hs
    · linear_combination -hdet + A.1 1 1 * hs
  · rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination hs
    · linear_combination hs

/-- For a commutative group and a value with two different eigenvalues, a trace-free cocycle is the
sum of a coboundary and an additive multiple of a matrix that commutes with the representation. -/
theorem exists_eq_coboundary_add_smul (hπ : ∀ γ δ : π, γ * δ = δ * γ) {γ₀ : π}
    (h₀ : (ρ γ₀).1.trace ^ 2 ≠ 4) {u : π → Matrix (Fin 2) (Fin 2) ℂ} (hu0 : ∀ a, (u a).trace = 0)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).1 * u b * (ρ a)⁻¹.1) :
    ∃ (Y X : Matrix (Fin 2) (Fin 2) ℂ) (l : π → ℂ), Y.trace = 0 ∧ X.trace = 0 ∧
      (∀ γ, (ρ γ).1 * X = X * (ρ γ).1) ∧ (∀ a b, l (a * b) = l a + l b) ∧
      ∀ γ, u γ = Y - (ρ γ).1 * Y * (ρ γ)⁻¹.1 + l γ • X := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (ρ γ₀).1.trace = 2 * s := ⟨(ρ γ₀).1.trace / 2, by ring⟩
  obtain ⟨hX, hXX, hB⟩ := traceFree_eq (ρ γ₀) hs
  obtain ⟨X, hXdef⟩ : ∃ X, X = (ρ γ₀).1 - s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := ⟨_, rfl⟩
  rw [← hXdef] at hX hXX hB
  have hA : (ρ γ₀).1 = s • 1 + X := by rw [hXdef, add_sub_cancel]
  obtain ⟨δ, hδs⟩ : ∃ δ, s ^ 2 - 1 = δ := ⟨_, rfl⟩
  rw [hδs] at hXX
  have hδ : δ ≠ 0 := fun h => h₀ (by rw [hs]; linear_combination 4 * hδs + 4 * h)
  have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
  have htr : (X * X).trace = 2 * δ := by
    rw [hXX, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm, Nat.cast_ofNat]
  have hinv : ∀ γ, (ρ γ).1 * (ρ γ)⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel (ρ γ))
  have hinv' : ∀ γ, (ρ γ)⁻¹.1 * (ρ γ).1 = 1 := fun γ => congrArg Subtype.val (inv_mul_cancel (ρ γ))
  have hcomm : ∀ γ, (ρ γ).1 * X = X * (ρ γ).1 := fun γ => by
    have h : (ρ γ).1 * (ρ γ₀).1 = (ρ γ₀).1 * (ρ γ).1 := congrArg Subtype.val
      ((map_mul ρ γ γ₀).symm.trans ((congrArg ρ (hπ γ γ₀)).trans (map_mul ρ γ₀ γ)))
    rw [hXdef, mul_sub, sub_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  -- a coboundary removes the part of the value at `γ₀` that does not commute with `ρ γ₀`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, ((u γ₀) * X).trace = τ * (2 * δ) :=
    ⟨_, (div_mul_cancel₀ _ h2δ).symm⟩
  obtain ⟨Y, hY, hYV⟩ := exists_sub_conj_eq hδ hX hXX (s := s) (by rw [← hδs, sub_sub_cancel])
    (V := u γ₀ - τ • X) (by rw [trace_sub, trace_smul, hX, smul_zero, sub_zero, hu0])
    (by rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, htr, hτ, smul_eq_mul, sub_self])
  rw [← hA, ← hB] at hYV
  obtain ⟨w, hw⟩ : ∃ w : π → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ γ, w γ = u γ - (Y - (ρ γ).1 * Y * (ρ γ)⁻¹.1) := ⟨_, fun _ => rfl⟩
  have hw₀ : w γ₀ = τ • X := by rw [hw, hYV, sub_sub_cancel]
  have hconj : ∀ a b Z, (ρ (a * b)).1 * Z * (ρ (a * b))⁻¹.1 =
      (ρ a).1 * ((ρ b).1 * Z * (ρ b)⁻¹.1) * (ρ a)⁻¹.1 := fun a b Z => by
    have h1 : (ρ (a * b)).1 = (ρ a).1 * (ρ b).1 := congrArg Subtype.val (map_mul ρ a b)
    have h2 : (ρ (a * b))⁻¹.1 = (ρ b)⁻¹.1 * (ρ a)⁻¹.1 := congrArg Subtype.val
      (show (ρ (a * b))⁻¹ = (ρ b)⁻¹ * (ρ a)⁻¹ by rw [map_mul, _root_.mul_inv_rev])
    rw [h1, h2]
    simp only [mul_assoc]
  have hmul : ∀ a b, w (a * b) = w a + (ρ a).1 * w b * (ρ a)⁻¹.1 := fun a b => by
    rw [hw, hw, hw, hu, hconj, mul_sub, sub_mul, mul_sub, sub_mul]
    abel
  have hw0 : ∀ γ, (w γ).trace = 0 := fun γ => by
    rw [hw, trace_sub, trace_sub, hu0, trace_mul_comm, ← mul_assoc, hinv', one_mul, sub_self,
      sub_zero]
  -- so the values of the remaining cocycle are multiples of `X`
  have hwX : ∀ γ, w γ = ((w γ * X).trace / (2 * δ)) • X := fun γ => by
    refine eq_smul_of_commute hδ hX hXX (hw0 γ) ?_
    have h1 := hmul γ γ₀
    rw [hπ, hmul, hw₀, mul_smul_comm, smul_mul_assoc, hcomm, mul_assoc X, hinv, mul_one,
      add_comm, add_left_inj] at h1
    have h2 : (ρ γ₀).1 * w γ = w γ * (ρ γ₀).1 := by
      nth_rw 2 [← h1]
      rw [mul_assoc, hinv', mul_one]
    rw [hXdef, mul_sub, sub_mul, h2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨Y, X, fun γ => (w γ * X).trace / (2 * δ), hY, hX, hcomm, fun a b => ?_, fun γ => ?_⟩
  · have h : (ρ a)⁻¹.1 * X = X * (ρ a)⁻¹.1 := by
      have h := hcomm a⁻¹
      rwa [map_inv] at h
    have h' : ((ρ a).1 * w b * (ρ a)⁻¹.1 * X).trace = (w b * X).trace := by
      rw [mul_assoc, h, trace_mul_comm, mul_assoc X, ← mul_assoc _ (ρ a).1, hinv', one_mul,
        trace_mul_comm]
    beta_reduce
    rw [hmul, add_mul, trace_add, h', add_div]
  · rw [← hwX, hw, add_sub_cancel]

/-- **Diagonal representations of a commutative group.**  If a value of the representation has two
different eigenvalues, then every cocycle is the first variation of a tangent vector. -/
theorem surjective_firstVariation_of_commute (hπ : ∀ γ δ : π, γ * δ = δ * γ) {γ₀ : π}
    (h₀ : (ρ γ₀).1.trace ^ 2 ≠ 4) : Function.Surjective (firstVariation ρ) := by
  intro u
  obtain ⟨Y, X, l, hY, hX, hcomm, hl, hu⟩ := exists_eq_coboundary_add_smul hπ h₀
    (u := fun γ => (u γ).1) (fun a => (u a).2)
    fun a b => (congrArg Subtype.val ((mem_cocycles₁_iff _).1 u.2 a b)).trans (add_comm _ _)
  have hY' : ∀ γ, (Y - (ρ γ).1 * Y * (ρ γ)⁻¹.1).trace = 0 := fun γ => by
    have h : (ρ γ)⁻¹.1 * (ρ γ).1 = 1 := congrArg Subtype.val (inv_mul_cancel (ρ γ))
    rw [trace_sub, trace_mul_comm, ← mul_assoc, h, one_mul, sub_self]
  obtain ⟨A, hA0, hAd⟩ := exists_curve_coboundary ρ hY
  obtain ⟨D₁, hD₁⟩ := exists_firstVariation_eq_of_curve
    (u := fun γ => ⟨Y - (ρ γ).1 * Y * (ρ γ)⁻¹.1, hY' γ⟩) (σ := fun t => conjRep (A t) ρ)
    (by rw [hA0]; exact MonoidHom.ext fun γ => by simp [conjRep]) hAd
  obtain ⟨D₂, hD₂⟩ := exists_firstVariation_eq_of_smul hX hcomm hl
  refine ⟨D₁ + D₂, Subtype.ext (funext fun γ => Subtype.ext ?_)⟩
  rw [map_add]
  exact (congrArg₂ (· + ·) (congrArg Subtype.val (hD₁ γ)) (hD₂ γ)).trans (hu γ).symm

end Supplements
