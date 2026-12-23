/-
The commutation relations of the skein algebra of the torus through toroidal closed braids.
-/
import Canon.Lemmas.SkeinStructure.SlopeRelations.BasicRelation
import Canon.Lemmas.SkeinStructure.SlopeRelations.DoubledRelation
import Canon.Lemmas.SkeinStructure.TorusLoops.OneStrand
import Canon.Lemmas.SkeinStructure.TorusLoops.StackInstances
import Canon.Lemmas.SkeinStructure.TorusLoops.Switch
import Canon.Lemmas.SkeinStructure.TorusSkein.Brackets

/-!
# The brackets of the elements `P_x`

The toroidal closures of braids round an axis satisfy what the two basic brackets ask of them, so
all brackets of the elements `P_x` hold.

## Main results

* `SkeinStructure.TorusLoops.value_strands_eq_decorate`: braids of the strands along a curve of
  class `(0, 1)`.
* `SkeinStructure.TorusLoops.exists_bracketFamily_torus`: all the brackets.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Matrix Homfly Homfly.TorusAlgebra Braid Garside EllipticHall

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A braid of the strands decorates any curve of class `(0, 1)` with its closure. -/
theorem value_strands_eq_decorate {γ : SpecialLinearGroup (Fin 2) ℤ} (h₀ : γ 0 0 = 0)
    (h₁ : γ 1 0 = 1) (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    value a z δ n (strands n (BraidGroup.mk (n + 1) (FreeGroup.mk w))) =
      decorate a z δ γ (FramedAnnulus.closure a z δ w) := by
  let γ' : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  rw [decorate_eq_of_firstColumn a z δ (γ := γ) (γ' := γ') (by simp [γ', h₀]) (by simp [γ', h₁]),
    decorate_closure_eq_value_strands a z δ (γ := γ') rfl n w]

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The strand turning backwards as the element `P_(-1,1)`. -/
theorem isSlopePowerSum_value_turn_inv (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) :
    IsSlopePowerSum v s (-1, 1) (value _ _ _ 0 (turn 0)⁻¹) := by
  obtain ⟨P, hP, -⟩ := existsUnique_isSlopePowerSum v s (x := (-1, 1)) (by simp)
    fun j hj _ => pow_two_mul_ne_one hs j hj
  exact eq_value_turn_inv_of_isSlopePowerSum v s hP ▸ hP

/-- The strand turning forwards as the element `P_(1,1)`. -/
theorem isSlopePowerSum_value_turn (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) :
    IsSlopePowerSum v s (1, 1) (value _ _ _ 0 (turn 0)) := by
  obtain ⟨P, hP, -⟩ := existsUnique_isSlopePowerSum v s (x := (1, 1)) (by simp)
    fun j hj _ => pow_two_mul_ne_one hs j hj
  exact eq_value_turn_of_isSlopePowerSum v s hP ▸ hP

/-- **All brackets of the elements `P_x`.** -/
theorem exists_bracketFamily_torus {v s : Kˣ} (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) :
    ∃ W : ℤ × ℤ → TorusAlgebra v s, W 0 = 0 ∧ (∀ x, x ≠ 0 → IsSlopePowerSum v s x (W x)) ∧
      (∀ x Q, IsSlopePowerSum v s x Q → Q = W x) ∧
      ∀ x y, W x * W y - W y * W x = qDiff s (EllipticHall.det x y) • W (x + y) := by
  refine exists_bracketFamily hs (fun k hk P Q S hP hQ hS => ?_) (fun P Q S hP hQ hS => ?_)
  · exact SlopeRelations.slope_bracket_neg_one hs strands turn
      (fun n => value _ _ _ n) (fun n => value_mul_comm _ _ _ n)
      (fun n => turn_strands_turn_strands (Nat.succ_pos n))
      (fun n i => turn_mul_strands) (fun n i hi => value_switch _ _ _ hi)
      (isSlopePowerSum_value_turn_inv v s hs)
      (fun γ h₀ h₁ => value_strands_eq_decorate _ _ _ h₀ h₁)
      (fun n P₀ h₀ => eq_value_one_of_isSlopePowerSum v s h₀ ▸ still_backward _ _ _ n)
      (fun n P₁ h₁ => eq_value_turn_of_isSlopePowerSum v s h₁ ▸ turn_backward _ _ _ n)
      hk hP hQ hS
  · exact SlopeRelations.slope_bracket_doubled hs strands turn
      (fun n => value _ _ _ n) (fun n => value_mul_comm _ _ _ n)
      (fun n i => turn_mul_strands) (fun n i hi => value_switch _ _ _ hi)
      (isSlopePowerSum_value_turn v s hs)
      (fun γ h₀ h₁ => value_strands_eq_decorate _ _ _ h₀ h₁)
      (fun n P₀ h₀ => eq_value_one_of_isSlopePowerSum v s h₀ ▸ still_forward _ _ _ n)
      (fun P₁ h₁ => eq_value_turn_of_isSlopePowerSum v s h₁ ▸ turn_doubled _ _ _) hP hQ hS

end SkeinStructure.TorusLoops
