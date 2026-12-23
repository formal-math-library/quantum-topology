import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple.Differential
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign

/-!
# A meeting in gauge as the equation of a square system

Pairs of tuples of `g` members are read as tuples on the slots of the surface, the first at the
positions below `g`. Two maps `F`, `H` to the tuples of the surface meet with first handle in gauge
exactly where their gauges and, on the other handles, their differences are trivial. The gauge
factors through the map which keeps the first handle of `F` and takes differences elsewhere.

## Main definitions

* `Canon.CassonHeegaard.pairTuple`, `Canon.CassonHeegaard.leftTuple`,
  `Canon.CassonHeegaard.rightTuple`
* `Canon.CassonHeegaard.gaugeSystem`, `Canon.CassonHeegaard.differenceMap`
* `Canon.CassonHeegaard.handleMap`, `Canon.CassonHeegaard.differenceWord`
-/

noncomputable section

open Matrix
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The tuple at the positions below `g`. -/
def leftTuple (z : SUTwoTuple (Fin g × Fin 2)) (i : Fin g) : SUTwoGroup :=
  z (slot i (by omega))

/-- The tuple at the positions from `g` on. -/
def rightTuple (z : SUTwoTuple (Fin g × Fin 2)) (i : Fin g) : SUTwoGroup :=
  z (slot (g + i) (by omega))

/-- Two tuples on the slots of the surface, by position. -/
def pairTuple (u v : SUTwoTuple (Fin g)) (j : Fin g × Fin 2) : SUTwoGroup :=
  if h : 2 * (j.1 : ℕ) + j.2 < g then u ⟨2 * (j.1 : ℕ) + j.2, h⟩
  else v ⟨2 * (j.1 : ℕ) + j.2 - g, by omega⟩

@[simp]
theorem leftTuple_pairTuple (u v : SUTwoTuple (Fin g)) : leftTuple (pairTuple u v) = u := by
  funext i
  have h := position_slot (g := g) (i : ℕ) (by omega) 0
  simp only [position] at h
  simp [leftTuple, pairTuple, h]

@[simp]
theorem rightTuple_pairTuple (u v : SUTwoTuple (Fin g)) : rightTuple (pairTuple u v) = v := by
  funext i
  have h := position_slot (g := g) (g + i : ℕ) (by omega) 0
  simp only [position] at h
  simp [rightTuple, pairTuple, h]

theorem pairTuple_leftTuple_rightTuple (z : SUTwoTuple (Fin g × Fin 2)) :
    pairTuple (leftTuple z) (rightTuple z) = z := by
  funext ⟨i, b⟩
  unfold pairTuple leftTuple rightTuple
  dsimp only
  split_ifs with h <;> refine congrArg z ?_ <;> ext <;> simp [slot] <;> omega

/-- The gauges of the first handles of `F` and `H`, and on the others their differences. -/
def gaugeSystem (F H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
    (z : SUTwoTuple (Fin g × Fin 2)) (j : Fin g × Fin 2) : SUTwoGroup :=
  if (j.1 : ℕ) = 0 then
    ![gauge (F z (j.1, 0)) (F z (j.1, 1)), gauge (H z (j.1, 0)) (H z (j.1, 1))] j.2
  else (H z j)⁻¹ * F z j

/-- The first handle of `F`, and on the others the differences of `F` and `H`. -/
def differenceMap (F H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
    (z : SUTwoTuple (Fin g × Fin 2)) (j : Fin g × Fin 2) : SUTwoGroup :=
  if (j.1 : ℕ) = 0 then F z j else (H z j)⁻¹ * F z j

/-- The gauge and the commutator of the first handle, with the other members. -/
def handleMap (x : SUTwoTuple (Fin g × Fin 2)) (j : Fin g × Fin 2) : SUTwoGroup :=
  if (j.1 : ℕ) = 0 then ![gauge (x (j.1, 0)) (x (j.1, 1)), ⁅x (j.1, 0), x (j.1, 1)⁆] j.2
  else x j

/-- The words of the difference of two families, in the generators at their positions. -/
def differenceWord (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) (j : Fin g × Fin 2) :
    FreeGroup (Fin g × Fin 2) :=
  if (j.1 : ℕ) = 0 then FreeGroup.map (fun i : Fin g => slot (i : ℕ) (by omega)) (wU j)
  else (FreeGroup.map (fun i : Fin g => slot (g + (i : ℕ)) (by omega)) (wV j))⁻¹ *
    FreeGroup.map (fun i : Fin g => slot (i : ℕ) (by omega)) (wU j)

/-- The words of the difference give the difference of the restrictions. -/
theorem wordMap_differenceWord (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    wordMap (differenceWord wU wV) =
      differenceMap (fun z => restriction wU (leftTuple z))
        fun z => restriction wV (rightTuple z) := by
  have key : ∀ (e : Fin g → Fin g × Fin 2) (z : SUTwoTuple (Fin g × Fin 2))
      (w : FreeGroup (Fin g)),
      FreeGroup.lift z (FreeGroup.map e w) = FreeGroup.lift (fun i => z (e i)) w := fun e z w => by
    have h : (FreeGroup.lift z).comp (FreeGroup.map e) = FreeGroup.lift fun i => z (e i) :=
      FreeGroup.ext_hom _ _ fun i => by simp
    rw [← h, MonoidHom.comp_apply]
  funext z j
  unfold wordMap differenceWord differenceMap
  split_ifs <;> simp only [map_mul, map_inv, key] <;> rfl

theorem isSmoothFamily_leftTuple : IsSmoothFamily fun _ => leftTuple (g := g) := fun i =>
  isSmoothValue_apply (slot (i : ℕ) (by omega))

theorem isSmoothFamily_rightTuple : IsSmoothFamily fun _ => rightTuple (g := g) := fun i =>
  isSmoothValue_apply (slot (g + (i : ℕ)) (by omega))

variable {F H : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

theorem IsSmoothFamily.gaugeSystem (hF : IsSmoothFamily F) (hH : IsSmoothFamily H) :
    IsSmoothFamily fun t => gaugeSystem (F t) (H t) := by
  intro j
  obtain ⟨i, b⟩ := j
  by_cases hi : (i : ℕ) = 0
  · fin_cases b
    · simpa [CassonHeegaard.gaugeSystem, hi] using (hF (i, 0)).gauge (hF (i, 1))
    · simpa [CassonHeegaard.gaugeSystem, hi] using (hH (i, 0)).gauge (hH (i, 1))
  · simpa [CassonHeegaard.gaugeSystem, hi] using (hH (i, b)).inv.mul (hF (i, b))

theorem IsSmoothFamily.differenceMap (hF : IsSmoothFamily F) (hH : IsSmoothFamily H) :
    IsSmoothFamily fun t => differenceMap (F t) (H t) := by
  intro j
  by_cases hj : (j.1 : ℕ) = 0
  · simpa [CassonHeegaard.differenceMap, hj] using hF j
  · simpa [CassonHeegaard.differenceMap, hj] using (hH j).inv.mul (hF j)

theorem isSmoothFamily_handleMap : IsSmoothFamily fun _ => handleMap (g := g) := by
  intro j
  obtain ⟨i, b⟩ := j
  have h := fun k => isSmoothValue_apply (κ := Fin g × Fin 2) k
  by_cases hi : (i : ℕ) = 0
  · fin_cases b
    · simpa [handleMap, hi] using (h (i, 0)).gauge (h (i, 1))
    · simpa [handleMap, hi, commutatorElement_def] using
        (((h (i, 0)).mul (h (i, 1))).mul (h (i, 0)).inv).mul (h (i, 1)).inv
  · simpa [handleMap, hi] using h (i, b)

end Canon.CassonHeegaard

end
