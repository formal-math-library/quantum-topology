import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedSteps
import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# Added steps and tuples of steps

A step with an added one is a pair of steps, and with two added ones a triple.  So the convolution
of added steps is that of tuples of steps.

## Main definitions and results

* `SatakeTheory.pairAdded`: a step and an added one as two steps.
* `SatakeTheory.exists_threeAdded`: a step and two added ones as three steps.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {X Y : FactorisationOperad.{w}}

theorem firstSteps_eq : firstSteps.{w} 1 = positionMap (steps 2) (0 : Fin 2) :=
  selectSteps_eq_positionMap _

theorem lastSteps_eq : lastSteps.{w} 1 = positionMap (steps 2) (1 : Fin 2) :=
  selectSteps_eq_positionMap _

/-- Operations to two steps are equal when their parts are. -/
theorem pair_hom_ext {f g : X ⟶ steps 2} (h : f ≫ firstSteps 1 = g ≫ firstSteps 1)
    (h' : f ≫ lastSteps 1 = g ≫ lastSteps 1) : f = g := by
  rw [firstSteps_eq] at h
  rw [lastSteps_eq] at h'
  exact hom_ext_positionMap fun b : Fin 2 => match b with | 0 => h | 1 => h'

/-- A family of steps no two of which use a common input is an operation. -/
theorem exists_toSteps {p : ℕ} (f : Fin p → (X ⟶ steps 1)) (hf : ∀ a b b',
    (f b).index a = some (0 : Fin 1) → (f b').index a = some (0 : Fin 1) → b = b') :
    ∃ k : X ⟶ steps p, ∀ b, k ≫ singleStep b = f b := by
  obtain ⟨k, hk⟩ := exists_ofParts (Y := steps p) f hf
  have key : ∀ i : Fin p, singleStep.{w} i = positionMap (steps p) i := fun i =>
    selectSteps_eq_positionMap _
  exact ⟨k, fun b => (key b).symm ▸ hk b⟩

/-- The added step is not one of the others. -/
theorem forgetStep_ne {a : Fin (addStep X).index.card} {b : Fin X.index.card}
    (h : (forgetStep X).index a = some b) : (addedStep X).index a ≠ some (0 : Fin 1) := fun h' =>
  Fin.succ_ne_zero _ ((eq_keptStep h).symm.trans (index_positionMap.1 h'))

theorem exists_pairAdded : ∃ k : addStep (steps.{w} 1) ⟶ steps 2,
    k ≫ firstSteps 1 = forgetStep (steps 1) ∧ k ≫ lastSteps 1 = addedStep (steps 1) := by
  obtain ⟨k, hk⟩ := exists_toSteps ![forgetStep (steps.{w} 1), addedStep (steps 1)]
    fun a b b' => match b, b' with
      | 0, 0 => fun _ _ => rfl
      | 0, 1 => fun h₁ h₂ => absurd h₂ (forgetStep_ne h₁)
      | 1, 0 => fun h₁ h₂ => absurd h₁ (forgetStep_ne h₂)
      | 1, 1 => fun _ _ => rfl
  exact ⟨k, firstSteps_one ▸ hk 0, lastSteps_one ▸ hk 1⟩

/-- A step and an added one as two steps. -/
def pairAdded : addStep (steps.{w} 1) ⟶ steps 2 := exists_pairAdded.choose

@[reassoc]
theorem pairAdded_firstSteps : pairAdded.{w} ≫ firstSteps 1 = forgetStep (steps 1) :=
  exists_pairAdded.choose_spec.1

@[reassoc]
theorem pairAdded_lastSteps : pairAdded.{w} ≫ lastSteps 1 = addedStep (steps 1) :=
  exists_pairAdded.choose_spec.2

/-- The convolution of a step and an added one. -/
@[reassoc]
theorem pairAdded_convolveSteps : pairAdded.{w} ≫ convolveSteps 1 = joinAdded := by
  have h₀ : ∀ {a}, pairAdded.{w}.index a = some (0 : Fin 2) →
      a = keptStep (steps.{w} 1) (0 : Fin 1) := fun h =>
    eq_keptStep (pairAdded_firstSteps ▸ firstSteps_eq ▸ index_comp_positionMap.2 h)
  have h₁ : ∀ {a}, pairAdded.{w}.index a = some (1 : Fin 2) → a = newStep (steps.{w} 1) :=
    fun {a} h => by
      have h : (pairAdded.{w} ≫ lastSteps 1).index a = some (0 : Fin 1) := by
        rw [lastSteps_eq]
        exact index_comp_positionMap.2 h
      rw [pairAdded_lastSteps] at h
      exact index_positionMap.1 h
  have key : ∀ a i, ∃ b, Sends pairAdded.{w} a i b (0 : Fin 1) := Fin.cases (fun i => ⟨(1 : Fin 2),
      .of_comp_positionMap (c := 0) (lastSteps_eq ▸ pairAdded_lastSteps ▸
        ⟨index_positionMap.2 rfl, Subsingleton.elim (α := Fin 1) _ _⟩)⟩)
    fun a i => by
      obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
      obtain rfl := Subsingleton.elim (α := Fin 1) 0 i
      exact ⟨(0 : Fin 2), .of_comp_positionMap (c := 0) (firstSteps_eq ▸ pairAdded_firstSteps ▸
        sends_forgetStep (X := steps 1) (0 : Fin 1) (0 : Fin 1))⟩
  refine hom_ext_of_sends (fun a i => ⟨(0 : Fin 1), (0 : Fin 1),
    (key a i).choose_spec.comp ⟨rfl, rfl⟩, rfl, Subsingleton.elim (α := Fin 1) _ _⟩)
      (fun a : Fin 2 => 1 - a) ?_ ?_
  · refine (followsRank_of_injective (fun a a' b h h' => ?_) _).comp (p := fun a : Fin 2 => a.val)
      (fun _ _ _ _ h => h.2.2) fun a a' (b b' : Fin 2) h h' hlt => ?_
    · change Fin 2 at b
      match b with
      | 0 => exact (h₀ h).trans (h₀ h').symm
      | 1 => exact (h₁ h).trans (h₁ h').symm
    · match b, b' with
      | 0, 0 => exact absurd hlt (lt_irrefl _)
      | 0, 1 =>
        rw [h₀ h, h₁ h']
        exact Nat.zero_lt_one
      | 1, 0 => exact absurd hlt (by decide)
      | 1, 1 => exact absurd hlt (lt_irrefl _)
  · exact fun _ _ a a' h => (show ∀ a a' : Fin 2, (Equiv.swap (0 : Fin 2) 1 a).val <
      (Equiv.swap (0 : Fin 2) 1 a').val → 1 - a.val < 1 - a'.val by decide) a a' h.2.2

/-- A step and two added ones as three steps. -/
theorem exists_threeAdded : ∃ k : addStep (addStep (steps.{w} 1)) ⟶ steps 3,
    k ≫ firstSteps 2 = forgetStep _ ≫ pairAdded ∧
      k ≫ lastSteps 2 = mapStep (addedStep (steps 1)) ≫ pairAdded ∧
        k ≫ stepsMap joinFirst surjective_joinFirst = mapStep joinAdded ≫ pairAdded ∧
          k ≫ stepsMap joinLast surjective_joinLast = convolveAdded (steps 1) ≫ pairAdded := by
  let u : addStep (addStep (steps.{w} 1)) ⟶ steps 1 := forgetStep _ ≫ forgetStep (steps 1)
  let v : addStep (addStep (steps.{w} 1)) ⟶ steps 1 := forgetStep _ ≫ addedStep (steps 1)
  obtain ⟨k, hk⟩ := exists_toSteps ![u, v, addedStep _] fun a b b' h h' => by
    have key : ∀ b : Fin 3, (![u, v, addedStep _] b).index a = some (0 : Fin 1) →
        a.val = 2 - b.val := fun b => match b with
      | 0 => fun h => by
        obtain ⟨x, hx, h⟩ := exists_of_comp_eq_some h
        rw [eq_keptStep hx, eq_keptStep h]
        rfl
      | 1 => fun h => by
        obtain ⟨x, hx, h⟩ := exists_of_comp_eq_some h
        rw [eq_keptStep hx, index_positionMap.1 h]
        rfl
      | 2 => fun h => by
        rw [index_positionMap.1 h]
        rfl
    have := (key b h).symm.trans (key b' h')
    omega
  have h₀ : k ≫ firstSteps 2 ≫ firstSteps 1 = u := by
    rw [firstSteps_one, selectSteps_singleStep]
    exact hk 0
  have h₁ : k ≫ firstSteps 2 ≫ lastSteps 1 = v := by
    rw [lastSteps_one, selectSteps_singleStep]
    exact hk 1
  have h₁' : k ≫ lastSteps 2 ≫ firstSteps 1 = v := by
    rw [firstSteps_one, selectSteps_singleStep]
    exact hk 1
  have h₂ : k ≫ lastSteps 2 ≫ lastSteps 1 = addedStep _ := by
    rw [lastSteps_one, selectSteps_singleStep]
    exact hk 2
  have hf : k ≫ firstSteps 2 = forgetStep _ ≫ pairAdded := pair_hom_ext
    (by simp [h₀, u, pairAdded_firstSteps]) (by simp [h₁, v, pairAdded_lastSteps])
  have hl : k ≫ lastSteps 2 = mapStep (addedStep (steps 1)) ≫ pairAdded := pair_hom_ext
    (by
      rw [Category.assoc, h₁', Category.assoc, pairAdded_firstSteps]
      exact (mapStep_forgetStep (addedStep (steps 1))).symm)
    (by
      rw [Category.assoc, h₂, Category.assoc, pairAdded_lastSteps]
      exact (mapStep_addedStep (addedStep (steps 1))).symm)
  refine ⟨k, hf, hl, pair_hom_ext ?_ ?_, pair_hom_ext ?_ ?_⟩
  · rw [Category.assoc, joinFirst_firstSteps, reassoc_of% hf, pairAdded_convolveSteps,
      Category.assoc, pairAdded_firstSteps, mapStep_forgetStep]
  · rw [Category.assoc, joinFirst_lastSteps, h₂, Category.assoc, pairAdded_lastSteps,
      mapStep_addedStep]
  · rw [Category.assoc, joinLast_firstSteps, h₀, Category.assoc, pairAdded_firstSteps,
      convolveAdded_forgetStep]
  · rw [Category.assoc, joinLast_lastSteps, reassoc_of% hl, pairAdded_convolveSteps,
      Category.assoc, pairAdded_lastSteps]
    exact (convolveAdded_addedStep _).symm

end SatakeTheory
