import Canon.Other.Proofs.Lemmas.Analysis.Jet.Toeplitz
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.BraidRelation
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexConjugator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exchanged half-turns at a formal parameter

The iterated integrals of the coefficient along a half-turn are the coefficients of a series; with
the exchange in front it is the value of a formal monodromy on a generator. In every algebra of
triangular matrices it is an exchanged transport, so these series satisfy the braid relations and
are conjugated to the bracketed crossings by the Taylor series of the left conjugator.

## Main results

* `Canon.NilpotentODE.exists_expansion`: the iterated integrals.
* `Canon.NilpotentODE.halfTurnSeries_comm`, `Canon.NilpotentODE.halfTurnSeries_braid`: the braid
  relations.
* `Canon.NilpotentODE.halfTurnSeries_conj`: the conjugation to the bracketed crossings.
-/

noncomputable section

open Set Filter Topology NormedSpace
open Complex (I)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

namespace Canon.NilpotentODE

open Canon.Jet (shift strictUpper toeplitz jet)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The iterated integrals of a coefficient that is continuous on the unit interval. -/
theorem exists_expansion {ω : ℝ → 𝔸} (hω : ContinuousOn ω (Icc 0 1)) :
    ∃ F : ℕ → ℝ → 𝔸, (∀ s, F 0 s = 1) ∧ (∀ m, F (m + 1) 0 = 0) ∧
      ∀ m, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (F (m + 1)) (ω s * F m s) (Icc 0 1) s := by
  set ω' : ℝ → 𝔸 := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict ω)
  have hc : Continuous ω' := hω.domRestrict.Icc_extend' (h := zero_le_one)
  let F : ℕ → ℝ → 𝔸 := fun m =>
    Nat.rec (fun _ => (1 : 𝔸)) (fun _ G s => ∫ u in (0 : ℝ)..s, ω' u * G u) m
  have hd : ∀ m, Continuous (F m) → ∀ s, HasDerivAt (F (m + 1)) (ω' s * F m s) s := fun m hF s =>
    (hc.mul hF).integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have hF : ∀ m, Continuous (F m) := fun m => by
    induction m with
    | zero => exact continuous_const
    | succ m ih => exact continuous_iff_continuousAt.2 fun s => (hd m ih s).continuousAt
  refine ⟨F, fun _ => rfl, fun m => intervalIntegral.integral_same, fun m s hs => ?_⟩
  have := (hd m (hF m) s).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  rwa [show ω' s = ω s by simp [ω', IccExtend_of_mem _ _ hs, domRestrict_apply]] at this

omit [CompleteSpace 𝔸] in
/-- The coefficient along a half-turn is continuous on the unit interval. -/
theorem continuousOn_halfTurnRate (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) :
    ContinuousOn (halfTurnRate T i) (Icc 0 1) :=
  continuousOn_finsetSum _ fun p _ =>
    (FiniteType.KZ.continuousOn_logVelocity_halfTurn (n := n + 1) i p.2.ne).smul
      continuousOn_const

omit [CompleteSpace 𝔸] in
/-- A linear map commutes with the coefficient along a half-turn. -/
theorem map_halfTurnRate {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] (L : 𝔸 →ₗ[ℂ] 𝔹)
    (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) (s : ℝ) :
    halfTurnRate (fun a b => L (T a b)) i s = L (halfTurnRate T i s) := by
  simp [halfTurnRate, map_sum]

/-- `F` are the iterated integrals of the coefficient along the half-turn of the pair `i`. -/
def IsHalfTurnExpansion (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) (F : ℕ → ℝ → 𝔸) : Prop :=
  (∀ s, F 0 s = 1) ∧ (∀ m, F (m + 1) 0 = 0) ∧ ∀ m, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (F (m + 1)) (halfTurnRate T i s * F m s) (Icc 0 1) s

/-- Half-turn expansions exist. -/
theorem exists_isHalfTurnExpansion (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) :
    ∃ F, IsHalfTurnExpansion T i F :=
  exists_expansion (continuousOn_halfTurnRate T i)

/-- The series of an exchanged half-turn. -/
def halfTurnSeries (e : 𝔸) (F : ℕ → ℝ → 𝔸) : PowerSeries 𝔸 :=
  PowerSeries.C e * PowerSeries.mk fun m => F m 1

variable {T : Fin (n + 1) → Fin (n + 1) → 𝔸}

omit [CompleteSpace 𝔸] in
/-- In triangular matrices the series solves the equation of the shifted family. -/
theorem exists_transport_toeplitz (N : ℕ) {i : Fin n} {F : ℕ → ℝ → 𝔸}
    (hF : IsHalfTurnExpansion T i F) :
    ∃ P : ℝ → Matrix (Fin N) (Fin N) 𝔸, P 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P
        (halfTurnRate (fun a b => shift N (T a b)) i s * P s) (Icc 0 1) s) ∧
      ∀ e, toeplitz N (halfTurnSeries e F) = Matrix.diagonal (fun _ => e) * P 1 := by
  obtain ⟨h0, hz, hd⟩ := hF
  refine ⟨fun s => toeplitz N (PowerSeries.mk fun m => F m s), ?_, fun s hs => ?_, fun e => ?_⟩
  · rw [← map_one (toeplitz (𝔸 := 𝔸) N)]
    refine congrArg _ (PowerSeries.ext fun m => ?_)
    rcases m with _ | m <;> simp [h0, hz, PowerSeries.coeff_one]
  · set L : 𝔸 →ₗ[ℂ] Matrix (Fin N) (Fin N) 𝔸 :=
      ⟨⟨shift N, Jet.shift_add⟩, fun c y => Jet.shift_smul c y⟩
    rw [show halfTurnRate (fun a b => shift N (T a b)) i s = shift N (halfTurnRate T i s) from
      map_halfTurnRate L T i s, Jet.shift_mul_toeplitz]
    have hcoef : HasDerivWithinAt (fun u => fun m : Fin N => F (m : ℕ) u)
        (fun m : Fin N => PowerSeries.coeff (m : ℕ)
          (PowerSeries.C (halfTurnRate T i s) * PowerSeries.X *
            PowerSeries.mk fun k => F k s)) (Icc 0 1) s := by
      refine hasDerivWithinAt_pi.2 fun m => ?_
      obtain ⟨m, hm⟩ := m
      rcases m with _ | m
      · simp only [h0, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
        exact hasDerivWithinAt_const _ _ _
      · simpa [mul_assoc, PowerSeries.coeff_succ_X_mul] using hd m s hs
    have := (((Jet.toeplitzCLM (𝔸 := 𝔸) N).restrictScalars ℝ).hasFDerivAt
      (x := fun m : Fin N => F (m : ℕ) s)).comp_hasDerivWithinAt s hcoef
    simp only [← Jet.toeplitzCLM_apply, PowerSeries.coeff_mk]
    exact this
  · rw [halfTurnSeries, map_mul, Jet.toeplitz_C]

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
/-- A diagonal matrix conjugates a shifted element entrywise. -/
theorem diagonal_mul_shift_mul (N : ℕ) (e x : 𝔸) :
    Matrix.diagonal (fun _ : Fin N => e) * shift N x * Matrix.diagonal (fun _ => e) =
      shift N (e * x * e) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Jet.shift_apply]
  split_ifs <;> simp

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
/-- The diagonal matrix of an exchange exchanges the shifted family. -/
theorem exchange_diagonal {N : ℕ} {i : Fin n} {e : 𝔸} (he1 : e * e = 1)
    (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b)) :
    (Matrix.diagonal (fun _ : Fin N => e) * Matrix.diagonal (fun _ => e) = 1) ∧
      ∀ a b, Matrix.diagonal (fun _ : Fin N => e) * shift N (T a b) * Matrix.diagonal (fun _ => e) =
        shift N (T (pairSwap i a) (pairSwap i b)) :=
  ⟨by simp [Matrix.diagonal_mul_diagonal, he1], fun a b => by rw [diagonal_mul_shift_mul, he]⟩

/-- The series of exchanged half-turns of disjoint pairs commute. -/
theorem halfTurnSeries_comm {T : Fin (n + 2) → Fin (n + 2) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j) {e f : 𝔸}
    (he1 : e * e = 1) (hf1 : f * f = 1) (hef : e * f = f * e)
    (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b))
    (hf : ∀ a b, f * T a b * f = T (pairSwap j a) (pairSwap j b))
    {F G : ℕ → ℝ → 𝔸} (hF : IsHalfTurnExpansion T i F) (hG : IsHalfTurnExpansion T j G) :
    halfTurnSeries e F * halfTurnSeries f G = halfTurnSeries f G * halfTurnSeries e F := by
  refine Jet.toeplitz_ext fun N => ?_
  obtain ⟨P, hP0, hP, eP⟩ := exists_transport_toeplitz N hF
  obtain ⟨Q, hQ0, hQ, eQ⟩ := exists_transport_toeplitz N hG
  obtain ⟨hd₁, hd₂⟩ := exchange_diagonal (N := N) he1 he
  obtain ⟨hd₃, hd₄⟩ := exchange_diagonal (N := N) hf1 hf
  simp only [map_mul, eP, eQ]
  exact transport_comm Jet.isNilpotentSpace_strictUpper (Jet.isInfinitesimalBraidFamily_shift hT)
    (fun a b => Jet.shift_mem _) hij hd₁ hd₃ (by simp [Matrix.diagonal_mul_diagonal, hef]) hd₂ hd₄
    hP0 hP hQ0 hQ

/-- The series of exchanged half-turns of overlapping pairs satisfy the braid relation. -/
theorem halfTurnSeries_braid {T : Fin (n + 2) → Fin (n + 2) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (i : Fin n) {e f : 𝔸}
    (he1 : e * e = 1) (hf1 : f * f = 1) (hef : e * f * e = f * e * f)
    (he : ∀ a b, e * T a b * e = T (pairSwap i.castSucc a) (pairSwap i.castSucc b))
    (hf : ∀ a b, f * T a b * f = T (pairSwap i.succ a) (pairSwap i.succ b))
    {F G : ℕ → ℝ → 𝔸} (hF : IsHalfTurnExpansion T i.castSucc F)
    (hG : IsHalfTurnExpansion T i.succ G) :
    halfTurnSeries e F * halfTurnSeries f G * halfTurnSeries e F =
      halfTurnSeries f G * halfTurnSeries e F * halfTurnSeries f G := by
  refine Jet.toeplitz_ext fun N => ?_
  obtain ⟨P, hP0, hP, eP⟩ := exists_transport_toeplitz N hF
  obtain ⟨Q, hQ0, hQ, eQ⟩ := exists_transport_toeplitz N hG
  obtain ⟨hd₁, hd₂⟩ := exchange_diagonal (N := N) he1 he
  obtain ⟨hd₃, hd₄⟩ := exchange_diagonal (N := N) hf1 hf
  simp only [map_mul, eP, eQ]
  exact transport_braid Jet.isNilpotentSpace_strictUpper (Jet.isInfinitesimalBraidFamily_shift hT)
    (fun a b => Jet.shift_mem _) i hd₁ hd₃ (by simp [Matrix.diagonal_mul_diagonal, hef]) hd₂ hd₄
    hP0 hP hQ0 hQ

/-- The bracketed crossing at a complex parameter. -/
def crossingAt (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (e : 𝔸) (i : Fin n) (z : ℂ) : 𝔸 :=
  SimplePole.complexPhi (z • pairChord i T) (z • leftBlock T i) *
      (e * exp (z • (Real.pi * I : ℂ) • pairChord i T)) *
    SimplePole.complexPhi (z • leftBlock T i) (z • pairChord i T)

/-- The jet of the bracketed crossing is that of the shifted family. -/
theorem jet_crossingAt (N : ℕ) (e : 𝔸) (i : Fin n) :
    jet N (crossingAt T e i) =
      leftCrossing (fun a b => shift N (T a b)) (Matrix.diagonal fun _ => e) i := by
  have hblock : leftBlock (fun a b => shift N (T a b)) i = shift N (leftBlock T i) :=
    (map_sum (⟨⟨shift N, Jet.shift_add⟩, fun c y => Jet.shift_smul c y⟩ :
      𝔸 →ₗ[ℂ] Matrix (Fin N) (Fin N) 𝔸) _ _).symm
  have he := (SimplePole.differentiable_exp_smul
    ((Real.pi * I : ℂ) • pairChord i T)).analyticAt 0
  have hΦ₁ := SimplePole.analyticAt_complexPhi_smul (pairChord i T) (leftBlock T i)
  have hΦ₂ := SimplePole.analyticAt_complexPhi_smul (leftBlock T i) (pairChord i T)
  have hE : AnalyticAt ℂ (fun z : ℂ => e * exp (z • (Real.pi * I : ℂ) • pairChord i T)) 0 :=
    analyticAt_const.fun_mul he
  unfold crossingAt
  rw [Jet.jet_mul (hΦ₁.fun_mul hE) hΦ₂, Jet.jet_mul hΦ₁ hE,
    Jet.jet_mul (f := fun _ : ℂ => e) analyticAt_const he, SimplePole.jet_complexPhi,
    SimplePole.jet_complexPhi, Jet.jet_const, Jet.jet_exp_id_smul, Jet.shift_smul, leftCrossing,
    hblock]
  rfl

/-- The series of an exchanged half-turn is conjugated to the Taylor series of the bracketed
crossing by that of the left conjugator. -/
theorem halfTurnSeries_conj (hT : IsInfinitesimalBraidFamily T) (i : Fin n) {e : 𝔸}
    (he1 : e * e = 1) (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b))
    {F : ℕ → ℝ → 𝔸} (hF : IsHalfTurnExpansion T i F) :
    halfTurnSeries e F * PowerSeries.mk (Jet.taylor fun z : ℂ =>
        leftConjugator n (fun a b => z • T a b) fun k => ((k : ℕ) : ℝ)) =
      PowerSeries.mk (Jet.taylor fun z : ℂ =>
          leftConjugator n (fun a b => z • T a b) fun k => ((k : ℕ) : ℝ)) *
        PowerSeries.mk (Jet.taylor (crossingAt T e i)) := by
  refine Jet.toeplitz_ext fun N => ?_
  obtain ⟨P, hP0, hP, eP⟩ := exists_transport_toeplitz N hF
  obtain ⟨hd₁, hd₂⟩ := exchange_diagonal (N := N) he1 he
  simp only [map_mul, eP, Jet.toeplitz_mk_taylor,
    jet_leftConjugator N T (natVal_mem_orderedConfigs (n + 1)), jet_crossingAt]
  exact transport_leftConjugator Jet.isNilpotentSpace_strictUpper
    (Jet.isInfinitesimalBraidFamily_shift hT) (fun a b => Jet.shift_mem _) i hd₁ hd₂ hP0 hP

end Canon.NilpotentODE
