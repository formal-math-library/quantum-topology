import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.MeetingSystem
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.SqueezedTwist

/-!
# Conjugation of the first handle

A squeezed twist conjugates the first handle by a function of its commutator. In a gauge system
such a conjugation of one map changes only the gauge of that map, and conjugates its commutator.

## Main definitions

* `Canon.CassonHeegaard.conjHandle`
* `Canon.CassonHeegaard.negOne`

## Main results

* `Canon.CassonHeegaard.squeezedTwist_eq_conjHandle`
* `Canon.CassonHeegaard.commutator_eq_of_gaugeSystem`
-/

noncomputable section

open Matrix
open scoped commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {i₀ : Fin g}

/-- The tuple with the members of the first handle conjugated by `k`. -/
def conjHandle (k : SUTwoGroup) (x : SUTwoTuple (Fin g × Fin 2)) (j : Fin g × Fin 2) :
    SUTwoGroup :=
  if (j.1 : ℕ) = 0 then k * x j * k⁻¹ else x j

@[simp]
theorem conjHandle_one (x : SUTwoTuple (Fin g × Fin 2)) : conjHandle 1 x = x := by
  funext j
  simp [conjHandle]

theorem commutator_conjHandle (hi₀ : (i₀ : ℕ) = 0) (k : SUTwoGroup)
    (x : SUTwoTuple (Fin g × Fin 2)) :
    ⁅conjHandle k x (i₀, 0), conjHandle k x (i₀, 1)⁆ = k * ⁅x (i₀, 0), x (i₀, 1)⁆ * k⁻¹ := by
  simp only [conjHandle, hi₀, if_true, commutatorElement_def]
  group

/-- The squeezed twist conjugates the first handle by the squeeze of its commutator. -/
theorem squeezedTwist_eq_conjHandle {d : ℝ} {hd : 0 < d ∧ d ≤ 1} (hi₀ : (i₀ : ℕ) = 0) (s : ℝ)
    (x : SUTwoTuple (Fin g × Fin 2)) :
    squeezedTwist d hd s x = conjHandle (squeeze d hd s ⁅x (i₀, 0), x (i₀, 1)⁆) x := by
  funext j
  unfold squeezedTwist conjHandle
  split_ifs with hj
  · rw [show j.1 = i₀ from Fin.ext (hj.trans hi₀.symm)]
  · rfl

theorem IsSmoothFamily.conjHandle {κ : Type*} [Fintype κ] {κ' : ℝ → SUTwoTuple κ → SUTwoGroup}
    {φ : ℝ → SUTwoTuple κ → SUTwoTuple (Fin g × Fin 2)} (hk : IsSmoothValue κ')
    (hφ : IsSmoothFamily φ) : IsSmoothFamily fun t u => conjHandle (κ' t u) (φ t u) := by
  intro j
  by_cases hj : (j.1 : ℕ) = 0
  · simpa [CassonHeegaard.conjHandle, hj] using (hk.mul (hφ j)).mul hk.inv
  · simpa [CassonHeegaard.conjHandle, hj] using hφ j

/-- Where two maps into the relation agree off the first handle their commutators there agree. -/
theorem commutator_eq_of_gaugeSystem
    {F H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hi₀ : (i₀ : ℕ) = 0)
    {z : SUTwoTuple (Fin g × Fin 2)} (hF : relatorValue (F z) = 1) (hH : relatorValue (H z) = 1)
    (hz : ∀ j : Fin g × Fin 2, (j.1 : ℕ) ≠ 0 → (H z j)⁻¹ * F z j = 1) :
    ⁅F z (i₀, 0), F z (i₀, 1)⁆ = ⁅H z (i₀, 0), H z (i₀, 1)⁆ := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by have := i₀.isLt; omega⟩
  obtain rfl : i₀ = 0 := Fin.ext hi₀
  have e : ∀ i : Fin m, ∀ b, F z (i.succ, b) = H z (i.succ, b) := fun i b =>
    (inv_mul_eq_one.1 (hz (i.succ, b) (by simp))).symm
  simp [relatorValue, SurfaceWord.orientableWord, map_list_prod, Function.comp_def,
    map_commutatorElement, List.ofFn_succ] at hF hH
  simp only [e] at hF
  exact mul_right_cancel (hF.trans hH.symm)

/-- The element `-1` of `SU(2)`. -/
def negOne : SUTwoGroup := ofRow (-1) 0 (by simp)

theorem coe_negOne : (negOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [negOne, ofRow]

theorem commute_negOne (C : SUTwoGroup) : Commute negOne C :=
  Subtype.ext (by simp [coe_negOne])

theorem negOne_mul_negOne : negOne * negOne = 1 := Subtype.ext (by simp [coe_negOne])

end Canon.CassonHeegaard

end
