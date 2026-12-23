import Canon.Quantum.Stabilizer
import Mathlib.Data.Nat.Dist
import Mathlib.Data.ZMod.ValMinAbs

/-!
# From the grid to the torus

Reducing the coordinates of the grid modulo `L` embeds it in the torus `(ZMod L) ^ D` and does not
increase distances, so a code that is local on the grid is local on the torus with the same
constants. A lower bound on the distance bounds the weight of every nontrivial logical operator.
-/

namespace Quantum.ProtectedGate

/-- The least representative of the class of an integer is at most its absolute value. -/
theorem natAbs_valMinAbs_intCast_le (L : ℕ) (x : ℤ) :
    (x : ZMod L).valMinAbs.natAbs ≤ x.natAbs := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact le_rfl
  · have : NeZero L := ⟨hL.ne'⟩
    exact ZMod.natAbs_min_of_le_div_two L _ x (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)

/-- The cyclic distance of two integers is at most their distance. -/
theorem natAbs_valMinAbs_intCast_sub_le (L : ℕ) (a b : ℤ) :
    ((a : ZMod L) - (b : ZMod L)).valMinAbs.natAbs ≤ (a - b).natAbs := by
  simpa using natAbs_valMinAbs_intCast_le L (a - b)

/-- The cyclic distance of two natural numbers is at most their distance. -/
theorem natAbs_valMinAbs_natCast_sub_le (L a b : ℕ) :
    ((a : ZMod L) - (b : ZMod L)).valMinAbs.natAbs ≤ Nat.dist a b := by
  refine (le_of_eq_of_le (by simp) (natAbs_valMinAbs_intCast_sub_le L a b)).trans ?_
  rw [Nat.dist]
  omega

/-- Reduction modulo `L` embeds the grid `Fin L` in every dimension in the torus. -/
theorem natCast_fin_injective (D L : ℕ) :
    Function.Injective fun (a : Fin D → Fin L) (i : Fin D) => ((a i : ℕ) : ZMod L) := by
  intro a b h
  funext i
  have := congrFun h i
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (a i).2, Nat.mod_eq_of_lt (b i).2] at this
  exact Fin.ext this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}

/-- A lower bound on the distance bounds the weight of every nontrivial logical operator. -/
theorem le_weight_of_le_stabilizerDistance {d : ℕ} (h : (d : ℕ∞) ≤ stabilizerDistance S)
    {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : IsNontrivialLogical S P) :
    d ≤ weight (P : QubitSpace ι →L[ℂ] QubitSpace ι) :=
  Nat.cast_le.mp (h.trans (iInf₂_le P hP))

end Quantum.ProtectedGate
