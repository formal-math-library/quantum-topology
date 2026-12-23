/-
The regulator of the flattenings read off logarithms of the coordinates of four cosets.
-/
import Canon.Lemmas.ExtendedBloch.RegulatorPath
import Canon.Lemmas.Ptolemy.BlochCycle
import Canon.Lemmas.Ptolemy.GenericConnected
import Canon.Lemmas.Ptolemy.DecorationIndependenceFiveTerm

/-!
# The regulator of logarithms of coordinates

Logarithms of the coordinates of four generic cosets give a flattening of each subsimplex. The sum
of their regulators is the regulator of the class of the cosets for the principal logarithms, and
along a path of logarithms it changes by the integral of half the alternating pairing of the
entries of the flattenings with their derivatives.

## Main definitions

* `Ptolemy.logRegulator`: the sum of the regulators.

## Main results

* `Ptolemy.logRegulator_log`: its value at the principal logarithms.
* `Ptolemy.logRegulator_sub_logRegulator`: its change along a path.
-/

noncomputable section

open Finset Matrix
open scoped Real

namespace Ptolemy

variable {n : ℕ}

/-- The point `α + eᵢ + eⱼ` of a subsimplex, written with unit tuples. -/
theorem SubsimplexIndex.point_val (α : SubsimplexIndex n) (i j : Fin 4) (h : i ≠ j) :
    (α.point i j h).1 = (fun k => (α.1 k : ℕ)) + Pi.single i 1 + Pi.single j 1 := by
  funext k
  simp [SubsimplexIndex.point, Pi.single_apply]

/-- Logarithms of the coordinates of four cosets give flattenings. -/
theorem IsCosetLog.isFlat {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    {ℓ : Index n → ℂ} (hℓ : IsCosetLog q ℓ) (α : SubsimplexIndex n) :
    IsFlat (flatFst ℓ α, flatSnd ℓ α) := by
  have h01 := α.point_val 0 1 (by decide)
  have h := cosetDet_ptolemy (q := q) (α := fun k => (α.1 k : ℕ)) α.2
    (by rw [← h01, ← hℓ]; exact Complex.exp_ne_zero _)
  rw [← α.point_val 0 3 (by decide), ← α.point_val 1 2 (by decide), ← h01,
    ← α.point_val 2 3 (by decide), ← α.point_val 0 2 (by decide),
    ← α.point_val 1 3 (by decide), ← hℓ, ← hℓ, ← hℓ, ← hℓ, ← hℓ, ← hℓ] at h
  simp only [IsFlat, flatFst, flatSnd, Complex.exp_sub, Complex.exp_add]
  field_simp
  linear_combination h

/-- The sum of the regulators of the flattenings read off the logarithms `ℓ`. -/
def logRegulator (ℓ : Index n → ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  ∑ α : SubsimplexIndex n, ExtendedBloch.regulatorHom (flatClass (flatFst ℓ α, flatSnd ℓ α))

/-- At the principal logarithms the sum is the regulator of the class of the cosets. -/
theorem logRegulator_log (hn : 2 ≤ n)
    (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    logRegulator (fun p : Index n => Complex.log (cosetDet q p.1)) =
      ExtendedBloch.regulatorHom (cosetClass q) := by
  rw [cosetClass, map_sum, logRegulator]
  refine Finset.sum_bij (fun α _ k => (α.1 k : ℕ)) (fun α _ => ?_) (fun α _ β _ hαβ => ?_)
    (fun β hβ => ?_) fun α _ => ?_
  · rw [Finset.Nat.mem_antidiagonalTuple]
    have := α.2
    omega
  · exact Subtype.ext (funext fun k => Fin.ext (congrFun hαβ k))
  · rw [Finset.Nat.mem_antidiagonalTuple] at hβ
    refine ⟨⟨fun k => ⟨β k, ?_⟩, by simp only; omega⟩, Finset.mem_univ _, rfl⟩
    have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  · simp [pointFlattening, pairFlattening, pairValue, flatFst, flatSnd,
      SubsimplexIndex.point_val]

/-- At logarithms of coordinates the regulator of a flattening is the value on the curve. -/
theorem IsCosetLog.regulatorHom_flatClass
    {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} {ℓ : Index n → ℂ}
    (hℓ : IsCosetLog q ℓ) (α : SubsimplexIndex n) :
    ExtendedBloch.regulatorHom (flatClass (flatFst ℓ α, flatSnd ℓ α)) =
      RogersSheets.value (flatFst ℓ α, flatSnd ℓ α) := by
  rw [flatClass_eq (hℓ.isFlat α), ExtendedBloch.regulatorHom_mk,
    Finsupp.sum_single_index (zero_zsmul _), one_zsmul, ExtendedBloch.regulator_eq_value]

/-- **The change along a path**: the integral of half the alternating pairing of the entries of the
flattenings with their derivatives. -/
theorem logRegulator_sub_logRegulator
    {q : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    {L L' : ℝ → Index n → ℂ} (hL : ∀ u, IsCosetLog (q u) (L u))
    (hderiv : ∀ p u, HasDerivAt (fun v => L v p) (L' u p) u)
    (hcont : ∀ p, Continuous fun u => L' u p) :
    logRegulator (L 1) - logRegulator (L 0) =
      QuotientAddGroup.mk (∫ u in (0 : ℝ)..1, ∑ α : SubsimplexIndex n,
        (flatFst (L u) α * flatSnd (L' u) α - flatSnd (L u) α * flatFst (L' u) α) / 2) := by
  have hcL : ∀ p, Continuous fun u => L u p := fun p =>
    continuous_iff_continuousAt.2 fun u => (hderiv p u).continuousAt
  rw [intervalIntegral.integral_finsetSum fun α _ => Continuous.intervalIntegrable
      (by unfold flatFst flatSnd; fun_prop) _ _,
    ← QuotientAddGroup.mk'_apply (AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)), map_sum,
    logRegulator, logRegulator, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [(hL 1).regulatorHom_flatClass, (hL 0).regulatorHom_flatClass]
  exact RogersSheets.value_sub_value
    (a := fun u => flatFst (L u) α) (b := fun u => flatSnd (L u) α)
    (fun u => (((hderiv _ u).add (hderiv _ u)).sub (hderiv _ u)).sub (hderiv _ u))
    (fun u => (((hderiv _ u).add (hderiv _ u)).sub (hderiv _ u)).sub (hderiv _ u))
    (by unfold flatFst; fun_prop) (by unfold flatSnd; fun_prop) fun u => (hL u).isFlat α

end Ptolemy

end
