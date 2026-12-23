import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.WeylSystem.StoneVonNeumann
import Canon.Lemmas.QuantumTeichmuller.Dilog.Involution
import Canon.Lemmas.QuantumTeichmuller.Projective.MonomialMap

/-!
# Irreducible systems of a skew-symmetric matrix with given character

For a skew-symmetric matrix and a linear functional on its radical the irreducible Weyl system
with that character is unique up to a unitary, which is unique up to a phase.  So mutations have
unitary operators, unique up to a phase.

## Main definitions and results

* `QuantumTeichmuller.IsCharacterSystem`: the systems.
* `QuantumTeichmuller.IsCharacterSystem.exists_intertwines`,
  `QuantumTeichmuller.IsCharacterSystem.exists_phase`: existence and uniqueness of intertwiners.
* `QuantumTeichmuller.IsCharacterSystem.exists_mutationUnitary`,
  `QuantumTeichmuller.IsCharacterSystem.exists_phase_mutation`: mutation operators.
-/

open Cluster WeylSystem
open Complex (fockGoncharovPhiLine)

noncomputable section

namespace QuantumTeichmuller

variable {I : Type*} [Fintype I] [DecidableEq I] {H H' : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- An irreducible Weyl system of the form of a matrix with all multipliers one, acting on the
radical by the exponential of a functional. -/
structure IsCharacterSystem (ħ : ℝ) (ε : Matrix I I ℤ) (θ : (I → ℝ) →ₗ[ℝ] ℝ)
    (W : (I → ℝ) → H →L[ℂ] H) : Prop where
  /-- The system is a Weyl system. -/
  weyl : WeylSystem (xForm ħ ε fun _ => 1) W
  /-- It is irreducible. -/
  irreducible : WeylSystem.Irreducible W
  /-- It has the given character. -/
  character : ∀ r ∈ formRadical ε, W r = Complex.exp ((θ r : ℝ) * Complex.I) • 1
  /-- The space is not zero. -/
  nontrivial : Nontrivial H

variable [CompleteSpace H] [CompleteSpace H'] {ħ : ℝ} {ε ε' : Matrix I I ℤ}
  {θ θ' : (I → ℝ) →ₗ[ℝ] ℝ} {W : (I → ℝ) → H →L[ℂ] H} {W' : (I → ℝ) → H' →L[ℂ] H'}

open MeasureTheory in
omit [CompleteSpace H] [CompleteSpace H'] [Fintype I] [DecidableEq I] in
/-- The space of square-integrable functions is not zero. -/
theorem nontrivial_L2 (N : ℕ) : Nontrivial (Schrodinger.L2 (Fin N)) := by
  refine nontrivial_of_ne (indicatorConstLp 2 (measurableSet_ball (x := (0 : Fin N → ℝ)) (ε := 1))
    measure_ball_lt_top.ne (1 : ℂ)) 0 fun h => ?_
  have := congrArg norm h
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_zero] at this
  have hpos : 0 < (volume : Measure (Fin N → ℝ)).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp [(Real.rpow_pos_of_pos hpos _).ne'] at this

omit [CompleteSpace H] [CompleteSpace H'] in
/-- An irreducible system exists, on the functions of half the rank of the matrix variables. -/
theorem exists_dim_isCharacterSystem (hskew : ∀ i j, ε i j = -ε j i) (θ : (I → ℝ) →ₗ[ℝ] ℝ)
    (hħ : ħ ≠ 0) :
    ∃ N, 2 * N + Module.finrank ℝ (formRadical ε) = Fintype.card I ∧
      ∃ W : (I → ℝ) → Schrodinger.L2 (Fin N) →L[ℂ] Schrodinger.L2 (Fin N),
        IsCharacterSystem ħ ε θ W := by
  have halt : ∀ v, xForm ħ ε (fun _ => 1) v v = 0 := fun v => by
    rw [xForm_one_apply]
    refine mul_eq_zero_of_right _ ?_
    have h : ∑ p, ∑ q, v p * v q * (ε p q : ℝ) = -∑ p, ∑ q, v p * v q * (ε p q : ℝ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hskew q p]
      push_cast
      ring
    linarith
  obtain ⟨m, V, hm, hV, hirr, hθ⟩ := exists_irreducible halt θ
  have hker : LinearMap.ker (xForm ħ ε fun _ => 1) = formRadical ε := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.ext_iff, ← forall_xForm_eq_zero_iff hħ]
    rfl
  rw [hker, Module.finrank_fintype_fun_eq_card] at hm
  exact ⟨m, hm, V, hV, hirr, fun r hr => hθ r ((forall_xForm_eq_zero_iff hħ).2 hr),
    nontrivial_L2 m⟩

omit [CompleteSpace H] [CompleteSpace H'] in
/-- An irreducible system exists, the number of variables being given. -/
theorem exists_isCharacterSystem (hskew : ∀ i j, ε i j = -ε j i) (θ : (I → ℝ) →ₗ[ℝ] ℝ)
    (hħ : ħ ≠ 0) {N : ℕ} (hN : 2 * N + Module.finrank ℝ (formRadical ε) = Fintype.card I) :
    ∃ W : (I → ℝ) → Schrodinger.L2 (Fin N) →L[ℂ] Schrodinger.L2 (Fin N),
      IsCharacterSystem ħ ε θ W := by
  obtain ⟨m, hm, hW⟩ := exists_dim_isCharacterSystem hskew θ hħ
  obtain rfl : m = N := by omega
  exact hW

variable (hħ : ħ ≠ 0) (hW : IsCharacterSystem ħ ε θ W) (hW' : IsCharacterSystem ħ ε' θ' W')
  {L : (I → ℝ) →ₗ[ℝ] I → ℝ} (hL : Function.Surjective L)
  (hform : ∀ u v, xForm ħ ε (fun _ => 1) (L u) (L v) = xForm ħ ε' (fun _ => 1) u v)

include hħ hW hW' hL hform

omit [CompleteSpace H] [CompleteSpace H'] hW hW' in
/-- A surjection that carries the forms carries the radical into the radical. -/
theorem map_mem_formRadical {r : I → ℝ} (hr : r ∈ formRadical ε') : L r ∈ formRadical ε := by
  rw [← forall_xForm_eq_zero_iff hħ] at hr ⊢
  intro w
  obtain ⟨w, rfl⟩ := hL w
  rw [hform, hr]

/-- **Existence of intertwiners** along a surjection that carries the forms and characters. -/
theorem IsCharacterSystem.exists_intertwines (hθ : ∀ r ∈ formRadical ε', θ (L r) = θ' r) :
    ∃ K : H' ≃ₗᵢ[ℂ] H, ∀ v x, K (W' v x) = W (L v) (K x) := by
  have := hW.nontrivial
  have := hW'.nontrivial
  have hV : WeylSystem (xForm ħ ε' fun _ => 1) fun v => W (L v) :=
    { alt := hW'.weyl.alt
      map_zero := by rw [_root_.map_zero, hW.weyl.map_zero]
      map_mul := fun u v => by rw [hW.weyl.map_mul, hform, _root_.map_add]
      norm_map := fun u x => hW.weyl.norm_map _ x
      continuous := fun u x => by simpa only [map_smul] using hW.weyl.continuous (L u) x }
  refine WeylSystem.exists_intertwiner hW'.weyl hV hW'.irreducible ?_ fun r hr => ?_
  · intro K hK hinv
    refine hW.irreducible K hK fun v x hx => ?_
    obtain ⟨u, rfl⟩ := hL v
    exact hinv u x hx
  · have hr' := (forall_xForm_eq_zero_iff hħ).1 hr
    exact ⟨_, hW'.character r hr', by
      rw [hW.character _ (map_mem_formRadical hħ hL hform hr'), hθ r hr']⟩

omit [CompleteSpace H] hħ hW hL hform in
/-- **Intertwiners are unique up to a phase.** -/
theorem IsCharacterSystem.exists_phase {K₁ K₂ : H' ≃ₗᵢ[ℂ] H}
    (h₁ : ∀ v x, K₁ (W' v x) = W (L v) (K₁ x)) (h₂ : ∀ v x, K₂ (W' v x) = W (L v) (K₂ x)) :
    ∃ z : Circle, ∀ x, K₂ x = (z : ℂ) • K₁ x := by
  have := hW'.nontrivial
  obtain ⟨z, hz, h⟩ := exists_eq_smul_of_intertwiners hW'.weyl hW'.irreducible K₁ K₂
    (W' := fun v => W (L v)) h₁ h₂
  exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, h⟩

omit hħ hW' hL hform in
/-- Schur's lemma for the systems. -/
theorem IsCharacterSystem.schur (S : H →L[ℂ] H) (hS : ∀ v, Commute S (W v)) :
    ∃ a : ℂ, S = a • 1 :=
  exists_eq_smul_one_of_commute hW.weyl hW.irreducible hS

omit hħ hL hform

variable {k : I}

omit hW' [CompleteSpace H'] in
/-- A mutation has a unitary operator. -/
theorem IsCharacterSystem.exists_mutationUnitary (hħ : 0 < ħ) (K : H' ≃ₗᵢ[ℂ] H)
    (hK : ∀ v x, K (W' v x) = W (monomialMap ε k v) (K x)) :
    ∃ A : H' ≃ₗᵢ[ℂ] H,
      IsXMutationOperator ħ (fun _ => 1) ε k hW.weyl W' (A.toContinuousLinearEquiv : H' →L[ℂ] H) :=
    by
  have hu := (hW.weyl.group (xFrame k)).calculus_mem_unitary
    (f := fockGoncharovPhiLine (ħ / 1)) (norm_fockGoncharovPhiLine (by simpa using hħ))
  refine ⟨K.trans (Unitary.linearIsometryEquiv ⟨_, hu⟩), 1,
    (K.toContinuousLinearEquiv : H' →L[ℂ] H), hK, ?_⟩
  rw [one_smul]
  rfl

/-- Mutation operators are unique up to a phase. -/
theorem IsCharacterSystem.exists_phase_mutation (hħ : 0 < ħ) {A B : H' ≃ₗᵢ[ℂ] H}
    (hA : IsXMutationOperator ħ (fun _ => 1) ε k hW.weyl W'
      (A.toContinuousLinearEquiv : H' →L[ℂ] H))
    (hB : IsXMutationOperator ħ (fun _ => 1) ε k hW.weyl W'
      (B.toContinuousLinearEquiv : H' →L[ℂ] H)) :
    ∃ z : Circle, ∀ x, A x = (z : ℂ) • B x := by
  obtain ⟨a, ha, h⟩ := hA.exists_eq_smul hħ (fun _ => one_pos) hW.weyl hW'.weyl hB A.norm_map
    B.norm_map hW.schur
  exact ⟨⟨a, mem_sphere_zero_iff_norm.2 ha⟩, fun x => DFunLike.congr_fun h x⟩

end QuantumTeichmuller
