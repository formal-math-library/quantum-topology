import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Entire
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ExchangeRelations
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalHalfTurn

/-!
# Existence of the monodromy representation at a formal parameter

In the matrices of a basis of the tensor power, operators over power series are power series of
matrices. The series of exchanged half-turns of the chords of a symmetric invariant tensor satisfy
Artin's relations and have invertible constant coefficients, so they give the monodromy
representation of the Knizhnik–Zamolodchikov equations at a formal parameter.

## Main definitions

* `Canon.FiniteType.KZ.endSeries`: operators over power series as power series of matrices.
* `Canon.FiniteType.KZ.rateFamily`: the chords in matrices, divided by `2πi`.

## Main results

* `Canon.FiniteType.KZ.exists_isFormalMonodromy`: existence of the formal monodromy.
-/

open scoped TensorProduct
open Complex Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

open NilpotentODE
open LinearExpansion (mat hasWeakDeriv_iff)

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}

/-- The matrices of operators on a tensor power. -/
abbrev PowerMatrix (V : Type u) [AddCommGroup V] [Module ℂ V] (n : ℕ) : Type :=
  Matrix (Fin (Module.finrank ℂ (⨂[ℂ] _ : Fin n, V)))
    (Fin (Module.finrank ℂ (⨂[ℂ] _ : Fin n, V))) ℂ

variable (V n) in
/-- Operators over power series as power series of matrices. -/
def endSeriesHom : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) →+*
    PowerSeries (PowerMatrix V n) where
  toFun A := PowerSeries.mk fun m => mat _ (endCoeff A m)
  map_one' := by
    ext1 m
    rw [PowerSeries.coeff_mk, show (1 : Module.End (PowerSeries ℂ)
      (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) =
        (LinearMap.id : Module.End ℂ (⨂[ℂ] _ : Fin n, V)).baseChange (PowerSeries ℂ) from
      LinearMap.baseChange_id.symm]
    rcases m with _ | m
    · rw [endCoeff_baseChange_zero, ← Module.End.one_eq_id, map_one]
      simp
    · rw [endCoeff_baseChange_succ, map_zero]
      simp [PowerSeries.coeff_one]
  map_mul' A B := by
    ext1 m
    rw [PowerSeries.coeff_mk, endCoeff_mul, map_sum, PowerSeries.coeff_mul]
    simp
  map_zero' := by
    ext1 m
    rw [PowerSeries.coeff_mk, map_zero, show endCoeff (0 : Module.End (PowerSeries ℂ)
      (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) m = 0 from
        LinearMap.ext fun w => by simp [endCoeff_apply], map_zero]
  map_add' A B := by
    ext1 m
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← map_add]
    exact congrArg _ (LinearMap.ext fun w => by simp [endCoeff_apply])

/-- Every series of matrices is that of an operator over power series. -/
theorem endSeriesHom_bijective : Function.Bijective (endSeriesHom V n) := by
  refine ⟨fun A B h => endCoeff_injective fun m => (mat _).injective ?_, fun F => ?_⟩
  · simpa [endSeriesHom] using congrArg (PowerSeries.coeff m) h
  set b := Module.finBasis ℂ (⨂[ℂ] _ : Fin n, V)
  refine ⟨(b.baseChange (PowerSeries ℂ)).constr (PowerSeries ℂ) fun j => ∑ k,
    PowerSeries.mk (fun m => b.repr ((mat _).symm (PowerSeries.coeff m F) (b j)) k) •
      (1 : PowerSeries ℂ) ⊗ₜ[ℂ] b k, PowerSeries.ext fun m => ?_⟩
  rw [endSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  refine (((mat _).symm_apply_eq).1 ?_).symm
  refine b.ext fun j => ?_
  conv_rhs => rw [endCoeff_apply, ← Module.Basis.baseChange_apply, Module.Basis.constr_basis,
    map_sum]
  conv_lhs => rw [← b.sum_repr ((mat _).symm (PowerSeries.coeff m F) (b j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [TensorProduct.smul_tmul', coeffMap]

variable (V n) in
/-- Operators over power series are power series of matrices. -/
def endSeries : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) ≃+*
    PowerSeries (PowerMatrix V n) :=
  RingEquiv.ofBijective (endSeriesHom V n) endSeriesHom_bijective

/-- The coefficients of the series of an operator. -/
theorem coeff_endSeries
    (A : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) (m : ℕ) :
    PowerSeries.coeff m (endSeries V n A) = mat _ (endCoeff A m) :=
  PowerSeries.coeff_mk m fun k => mat _ (endCoeff A k)

/-- An extended operator has a constant series. -/
theorem endSeries_baseChange (e : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) :
    endSeries V n (e.baseChange (PowerSeries ℂ)) = PowerSeries.C (mat _ e) := by
  ext1 m
  rw [coeff_endSeries]
  rcases m with _ | m
  · simp [endCoeff_baseChange_zero]
  · simp [endCoeff_baseChange_succ]

section Family

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [LieRingModule g V] [LieModule ℂ g V]
  {t : g ⊗[ℂ] g}

variable (V) in
/-- The chords in matrices, divided by `2πi`. -/
def rateFamily (t : g ⊗[ℂ] g) (a b : Fin n) : PowerMatrix V n :=
  (1 / (2 * Real.pi * I : ℂ)) • mat _ (chord V t a b)

variable (V) in
/-- The matrix of the exchange. -/
def exchangeMatrix {m : ℕ} (i : Fin m) : PowerMatrix V (m + 1) :=
  mat _ (exchange V (n := m + 1) i)

/-- The family satisfies the infinitesimal braid relations. -/
theorem isInfinitesimalBraidFamily_rateFamily (ht : IsQuasitriangularTensor t) :
    IsInfinitesimalBraidFamily (rateFamily (n := n) V t) :=
  have h := isInfinitesimalBraidFamily_chord (V := V) (n := n) ht
  { symm := fun a b => by rw [rateFamily, rateFamily, h.symm a b]
    diag := fun a => by rw [rateFamily, h.diag a, map_zero, smul_zero]
    disjoint := fun h₁ h₂ h₃ h₄ h₅ h₆ =>
      (((h.disjoint h₁ h₂ h₃ h₄ h₅ h₆).map (mat _)).smul_left _).smul_right _
    fourTerm := fun h₁ h₂ h₃ => by
      simpa only [rateFamily, ← smul_add, map_add] using
        (((h.fourTerm h₁ h₂ h₃).map (mat _)).smul_left (1 / (2 * Real.pi * I : ℂ))).smul_right
          (1 / (2 * Real.pi * I : ℂ)) }

/-- The matrix of an exchange is an involution. -/
theorem exchangeMatrix_mul_self {m : ℕ} (i : Fin m) :
    exchangeMatrix V i * exchangeMatrix V i = 1 := by
  rw [exchangeMatrix, ← map_mul, exchange_mul_exchange (n := m + 1), map_one]

/-- The exchange relabels the family. -/
theorem exchangeMatrix_rateFamily {m : ℕ} (t : g ⊗[ℂ] g) (i : Fin m) (a b : Fin (m + 1)) :
    exchangeMatrix V i * rateFamily V t a b * exchangeMatrix V i =
      rateFamily V t (pairSwap i a) (pairSwap i b) := by
  rw [rateFamily, mul_smul_comm, smul_mul_assoc, exchangeMatrix, ← map_mul, ← map_mul,
    exchange_mul_chord (n := m + 1), mul_assoc (chord V t _ _),
    exchange_mul_exchange (n := m + 1), mul_one]
  rfl

/-- The matrix of the coefficient along a half-turn is that of the family. -/
theorem halfTurnRate_rateFamily {m : ℕ} (t : g ⊗[ℂ] g) (i : Fin m) (s : ℝ) :
    halfTurnRate (rateFamily (n := m + 1) V t) i s =
      mat _ (rate V t (halfTurn (n := m + 1) i) s) := by
  rw [halfTurnRate, rate, connection, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rateFamily, map_smul, chord_eq_pairMap t p.2.ne, smul_comm]

/-- The operator of a half-turn expansion is the formal transport. -/
theorem isFormalTransport_expansion {m : ℕ} {i : Fin m} {F : ℕ → ℝ → PowerMatrix V (m + 1)}
    (hF : IsHalfTurnExpansion (rateFamily V t) i F) :
    IsFormalTransport t (halfTurn (n := m + 1) i)
      ((endSeries V (m + 1)).symm (PowerSeries.mk fun k => F k 1)) := by
  obtain ⟨h0, hz, hd⟩ := hF
  refine ⟨fun k s => (mat _).symm (F k s), fun s => by simp [h0], fun k => by simp [hz],
    fun k s hs => ?_, fun k v => ?_⟩
  · intro v φ
    have e : (1 / (2 * Real.pi * I : ℂ)) •
        (connection V t (halfTurn (n := m + 1) i) s * (mat _).symm (F k s)) =
          rate V t (halfTurn (n := m + 1) i) s * (mat _).symm (F k s) := by
      rw [rate, smul_mul_assoc]
    rw [e]
    refine (hasWeakDeriv_iff.2 ?_ : LinearExpansion.HasWeakDeriv _ _ s) v φ
    simp only [AlgEquiv.apply_symm_apply, map_mul, ← halfTurnRate_rateFamily]
    exact hd k s hs
  · have := congrArg (fun A => (mat _).symm (PowerSeries.coeff k A))
      ((endSeries V (m + 1)).apply_symm_apply (PowerSeries.mk fun k => F k 1))
    simp only [coeff_endSeries, AlgEquiv.symm_apply_apply, PowerSeries.coeff_mk] at this
    rw [← endCoeff_apply, this]

/-- The series of a generator is invertible. -/
theorem isUnit_halfTurnSeries {m : ℕ} {i : Fin m} {F : ℕ → ℝ → PowerMatrix V (m + 1)}
    (hF : ∀ s, F 0 s = 1) : IsUnit (halfTurnSeries (exchangeMatrix V i) F) := by
  refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, halfTurnSeries, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk, hF, mul_one]
  exact IsUnit.of_mul_eq_one _ (exchangeMatrix_mul_self i)

/-- Far apart series of generators commute. -/
theorem halfTurnSeries_rateFamily_comm (ht : IsQuasitriangularTensor t) {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ j) {F G : ℕ → ℝ → PowerMatrix V (m + 1)}
    (hF : IsHalfTurnExpansion (rateFamily V t) i F)
    (hG : IsHalfTurnExpansion (rateFamily V t) j G) :
    halfTurnSeries (exchangeMatrix V i) F * halfTurnSeries (exchangeMatrix V j) G =
      halfTurnSeries (exchangeMatrix V j) G * halfTurnSeries (exchangeMatrix V i) F := by
  obtain _ | k := m
  · exact i.elim0
  have hc : exchangeMatrix V i * exchangeMatrix V j = exchangeMatrix V j * exchangeMatrix V i :=
    (map_mul (mat _) _ _).symm.trans
      ((congrArg (mat _) (exchange_comm (n := k + 2) h)).trans (map_mul (mat _) _ _))
  exact halfTurnSeries_comm (isInfinitesimalBraidFamily_rateFamily ht) h
    (exchangeMatrix_mul_self i) (exchangeMatrix_mul_self j) hc
    (exchangeMatrix_rateFamily t i) (exchangeMatrix_rateFamily t j) hF hG

/-- Neighbouring series of generators satisfy the braid relation. -/
theorem halfTurnSeries_rateFamily_braid (ht : IsQuasitriangularTensor t) {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 1 = j) {F G : ℕ → ℝ → PowerMatrix V (m + 1)}
    (hF : IsHalfTurnExpansion (rateFamily V t) i F)
    (hG : IsHalfTurnExpansion (rateFamily V t) j G) :
    halfTurnSeries (exchangeMatrix V i) F * halfTurnSeries (exchangeMatrix V j) G *
        halfTurnSeries (exchangeMatrix V i) F =
      halfTurnSeries (exchangeMatrix V j) G * halfTurnSeries (exchangeMatrix V i) F *
        halfTurnSeries (exchangeMatrix V j) G := by
  obtain _ | k := m
  · exact i.elim0
  have hc : exchangeMatrix V i * exchangeMatrix V j * exchangeMatrix V i =
      exchangeMatrix V j * exchangeMatrix V i * exchangeMatrix V j := by
    simp only [exchangeMatrix, ← map_mul]
    exact congrArg (mat _) (exchange_braid (n := k + 2) h)
  obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i'.castSucc = i :=
    ⟨⟨i, by have := j.isLt; omega⟩, rfl⟩
  obtain rfl : i'.succ = j := Fin.ext (by simpa using h)
  exact halfTurnSeries_braid (isInfinitesimalBraidFamily_rateFamily ht) i'
    (exchangeMatrix_mul_self _) (exchangeMatrix_mul_self _) hc
    (exchangeMatrix_rateFamily t _) (exchangeMatrix_rateFamily t _) hF hG

/-- The operator of the series of a generator is the exchange after the transport. -/
theorem endSeries_symm_halfTurnSeries {m : ℕ} (i : Fin m)
    (F : ℕ → ℝ → PowerMatrix V (m + 1)) :
    (endSeries V (m + 1)).symm (halfTurnSeries (exchangeMatrix V i) F) =
      (exchange V (n := m + 1) i).baseChange (PowerSeries ℂ) *
        (endSeries V (m + 1)).symm (PowerSeries.mk fun k => F k 1) := by
  apply (endSeries V (m + 1)).injective
  rw [map_mul, endSeries_baseChange, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    halfTurnSeries, exchangeMatrix]

/-- The monodromy representation at a formal parameter exists. -/
theorem exists_isFormalMonodromy (ht : IsQuasitriangularTensor t) (n : ℕ) :
    ∃ ρ : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ,
      IsFormalMonodromy t ρ := by
  obtain _ | m := n
  · exact ⟨1, fun i => Fin.elim0 i⟩
  choose F hF using fun i : Fin m => exists_isHalfTurnExpansion (rateFamily (n := m + 1) V t) i
  let S : Fin m → (PowerSeries (PowerMatrix V (m + 1)))ˣ := fun i =>
    (isUnit_halfTurnSeries (i := i) (hF i).1).unit
  let S' : Fin m → (Module.End (PowerSeries ℂ)
      (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin (m + 1), V)))ˣ := fun i =>
    Units.map (endSeries V (m + 1)).symm.toRingHom.toMonoidHom (S i)
  have hcomm : ∀ i j : Fin m, (i : ℕ) + 2 ≤ j → S i * S j = S j * S i := fun i j h =>
    Units.ext (halfTurnSeries_rateFamily_comm ht h (hF i) (hF j))
  have hbraid : ∀ i j : Fin m, (i : ℕ) + 1 = j → S i * S j * S i = S j * S i * S j := fun i j h =>
    Units.ext (halfTurnSeries_rateFamily_braid ht h (hF i) (hF j))
  refine ⟨BraidGroup.lift S'
    (fun i j h => by simp only [S', ← map_mul, hcomm i j h])
    (fun i j h => by simp only [S', ← map_mul, hbraid i j h]),
    fun i => ⟨_, isFormalTransport_expansion (hF i), ?_⟩⟩
  rw [BraidGroup.lift_σ]
  exact endSeries_symm_halfTurnSeries i (F i)

end Family

end Canon.FiniteType.KZ
