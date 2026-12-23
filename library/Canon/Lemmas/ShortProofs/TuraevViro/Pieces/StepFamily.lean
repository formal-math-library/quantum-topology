/-
Families of maps built from commuting steps on the subsets of a finite set.
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Card

/-!
# Families built from commuting steps

A module for every finite subset of a type and a linear step for every element added to a subset,
such that two steps can be taken in either order, give one family of maps from the module of the
empty set that is compatible with all steps.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.HasCommutingSteps`: steps that commute.
* `ShortProofs.TuraevViroExtended.Pieces.IsStepFamily`: a family compatible with the steps.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsStepFamily.eq`: **there is one family at most.**
* `ShortProofs.TuraevViroExtended.Pieces.exists_isStepFamily`: **commuting steps give a family.**
* `ShortProofs.TuraevViroExtended.Pieces.IsStepFamily.comp_eq`: maps that commute with the steps
  intertwine the families.
-/

namespace ShortProofs.TuraevViroExtended.Pieces

variable {R : Type*} [Semiring R] {J : Type*} [DecidableEq J] {M : Finset J → Type*}
  [∀ S, AddCommMonoid (M S)] [∀ S, Module R (M S)]

variable (step : ∀ {S T : Finset J} (j : J), j ∉ S → T = insert j S → (M S →ₗ[R] M T))

/-- Two steps have one composite in either order. -/
def HasCommutingSteps : Prop :=
  ∀ {S S₁ S₂ T : Finset J} (i j : J) (hi : i ∉ S) (hj : j ∉ S) (_ : i ≠ j)
    (h₁ : S₁ = insert i S) (h₂ : S₂ = insert j S) (hj₁ : j ∉ S₁) (hi₂ : i ∉ S₂)
    (hT₁ : T = insert j S₁) (hT₂ : T = insert i S₂),
    step j hj₁ hT₁ ∘ₗ step i hi h₁ = step i hi₂ hT₂ ∘ₗ step j hj h₂

/-- A family of maps from the module of the empty set compatible with all steps. -/
structure IsStepFamily (F : ∀ S, M ∅ →ₗ[R] M S) : Prop where
  empty : F ∅ = LinearMap.id
  step_comp : ∀ {S T : Finset J} (j : J) (hj : j ∉ S) (hT : T = insert j S),
    F T = step j hj hT ∘ₗ F S

variable {step}

/-- **There is one family at most.** -/
theorem IsStepFamily.eq {F F' : ∀ S, M ∅ →ₗ[R] M S} (h : IsStepFamily step F)
    (h' : IsStepFamily step F') : F = F' := by
  funext S
  induction S using Finset.induction_on with
  | empty => rw [h.empty, h'.empty]
  | insert j S hj ih => rw [h.step_comp j hj rfl, h'.step_comp j hj rfl, ih]

/-- **Commuting steps give a family.** -/
theorem exists_isStepFamily (hc : HasCommutingSteps step) :
    ∃ F : ∀ S, M ∅ →ₗ[R] M S, IsStepFamily step F := by
  classical
  let F : ∀ S, M ∅ →ₗ[R] M S := Finset.strongInduction fun S ih =>
    if h : S.Nonempty then
      step h.choose (Finset.notMem_erase _ S) (Finset.insert_erase h.choose_spec).symm ∘ₗ
        ih _ (Finset.erase_ssubset h.choose_spec)
    else (Finset.not_nonempty_iff_eq_empty.1 h).symm ▸ LinearMap.id
  have hF : ∀ S (h : S.Nonempty), F S =
      step h.choose (Finset.notMem_erase _ S) (Finset.insert_erase h.choose_spec).symm ∘ₗ
        F (S.erase h.choose) := fun S h =>
    (Finset.strongInduction_eq _ S).trans (dif_pos h)
  refine ⟨F, (Finset.strongInduction_eq _ _).trans (dif_neg (by simp)), fun {S T} j hj hT => ?_⟩
  induction S using Finset.strongInduction generalizing j T with
  | H S ih =>
    have hne : T.Nonempty := ⟨j, hT ▸ Finset.mem_insert_self j S⟩
    suffices key : ∀ i (hi : i ∈ T),
        step i (Finset.notMem_erase i T) (Finset.insert_erase hi).symm ∘ₗ F (T.erase i) =
          step j hj hT ∘ₗ F S from (hF T hne).trans (key _ hne.choose_spec)
    intro i hi
    by_cases hij : i = j
    · subst hij
      obtain rfl : S = T.erase i := by rw [hT, Finset.erase_insert hj]
      rfl
    have hiS : i ∈ S := (Finset.mem_insert.1 (hT ▸ hi)).resolve_left hij
    have hjS : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have e : T.erase i = insert j (S.erase i) := by
      rw [hT, Finset.erase_insert_of_ne (Ne.symm hij)]
    rw [ih _ (Finset.erase_ssubset hiS) j hjS e, ih _ (Finset.erase_ssubset hiS) i
      (Finset.notMem_erase i S) (Finset.insert_erase hiS).symm, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ F (S.erase i)) (hc j i hjS (Finset.notMem_erase i S) (Ne.symm hij) e
      (Finset.insert_erase hiS).symm _ hj _ hT)

/-- **Maps that commute with the steps intertwine the families.** -/
theorem IsStepFamily.comp_eq {J' : Type*} [DecidableEq J'] {M' : Finset J' → Type*}
    [∀ S, AddCommMonoid (M' S)] [∀ S, Module R (M' S)]
    {step' : ∀ {S T : Finset J'} (j : J'), j ∉ S → T = insert j S → (M' S →ₗ[R] M' T)}
    {F : ∀ S, M ∅ →ₗ[R] M S} {F' : ∀ S, M' ∅ →ₗ[R] M' S} (h : IsStepFamily step F)
    (h' : IsStepFamily step' F') {e : Finset J → Finset J'} {f : J → J'}
    (hnot : ∀ {S j}, j ∉ S → f j ∉ e S) (he : ∀ S j, e (insert j S) = insert (f j) (e S))
    (φ : ∀ S, M S →ₗ[R] M' (e S)) {ψ : M ∅ →ₗ[R] M' ∅} (h₀ : φ ∅ = F' (e ∅) ∘ₗ ψ)
    (hstep : ∀ S j (hj : j ∉ S),
      φ (insert j S) ∘ₗ step j hj rfl = step' (f j) (hnot hj) (he S j) ∘ₗ φ S)
    (S : Finset J) : φ S ∘ₗ F S = F' (e S) ∘ₗ ψ := by
  induction S using Finset.induction_on with
  | empty => rw [h.empty, LinearMap.comp_id, h₀]
  | insert j S hj ih =>
    rw [h.step_comp j hj rfl, h'.step_comp (f j) (hnot hj) (he S j), ← LinearMap.comp_assoc,
      hstep S j hj, LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

end ShortProofs.TuraevViroExtended.Pieces
