import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations

/-!
# The operations at which the sign of an exchange is seen

Two steps join over two labels in two orders.  The parts of the joins are the steps, the common
output and, where the labels are apart, one operation for both orders; with the labels brought
together one of the orders is convolution and the other one convolution of the exchanged steps.

## Main definitions

* `SatakeTheory.join i`: the joins.
* `SatakeTheory.joinToStep`, `SatakeTheory.joinToTwo`: the parts of a join.
* `SatakeTheory.apartToJoin`, `SatakeTheory.convolveToJoin`: operations with a join as part.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- An operation at one of its outputs. -/
abbrev partAt {U V : FactorisationOperad.{w}} (φ : U ⟶ V) (b : Fin V.index.card) :
    FactorisationOperation.{w} := ⟨U, V, φ, b⟩

theorem swapSteps_swapSteps : swapSteps.{w} ≫ swapSteps = 𝟙 (steps 2) := by
  have key : ∀ a b : Fin 2, (swapSteps.{w} ≫ swapSteps).index a = some b ↔ a = b := by
    refine fun a b => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, h₁, h₂⟩ := exists_of_comp_eq_some h
      have h₃ : Equiv.swap (0 : Fin 2) 1 a = c := Option.some_injective _ h₁
      have h₄ : Equiv.swap (0 : Fin 2) 1 c = b := Option.some_injective _ h₂
      rw [← h₄, ← h₃, Equiv.swap_apply_self]
    · exact comp_eq_some (b := Equiv.swap (0 : Fin 2) 1 a) rfl
        (congrArg some ((Equiv.swap_apply_self _ _ a).trans h))
  exact hom_ext_of_injective (fun a a' b h h' => ((key a b).1 h).trans ((key a' b).1 h').symm)
    (fun a b => (key a b).trans (Option.some_inj (a := a)).symm)
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The exchange of two steps, or their identity. -/
def reorder : Fin 2 → (steps.{w} 2 ⟶ steps 2)
  | 0 => 𝟙 _
  | 1 => swapSteps

/-- The join of two steps in one of the orders. -/
def join : Fin 2 → (steps.{w} 2 ⟶ single twoLabels)
  | 0 => joinSteps 1 (Equiv.refl _)
  | 1 => joinSteps 1 (Equiv.swap 0 1)

/-- The join to labels apart. -/
abbrev joinApart : steps.{w} 2 ⟶ single apartLabels := join 0 ≫ separateLabels 1

theorem join_separateLabels (i : Fin 2) : join.{w} i ≫ separateLabels 1 = joinApart := by
  match i with
  | 0 => rfl
  | 1 => exact joinSteps_separateLabels _ _

/-- Reordered steps are joined to their convolution. -/
theorem reorder_join_mergeLabels (i : Fin 2) :
    reorder.{w} i ≫ join i ≫ mergeLabels 1 = convolveSteps 1 := by
  match i with
  | 0 => exact (Category.id_comp _).trans joinSteps_mergeLabels
  | 1 =>
    refine (congrArg (swapSteps ≫ ·) joinSteps_swap_mergeLabels).trans ?_
    rw [← Category.assoc, swapSteps_swapSteps, Category.id_comp]

theorem index_join (i a : Fin 2) : (join.{w} i).index a = some (0 : Fin 1) := by
  match i with
  | 0 => rfl
  | 1 => rfl

/-- A step of a join. -/
def joinToStep (i a : Fin 2) : partAt (join.{w} i) (0 : Fin 1) ⟶ partAt (𝟙 (steps 2)) a :=
  ⟨𝟙 _, join i, (Category.id_comp _).trans (Category.id_comp _), index_join i a⟩

/-- The output of a join. -/
def joinToTwo (i : Fin 2) :
    partAt (join.{w} i) (0 : Fin 1) ⟶ partAt (𝟙 (single twoLabels)) (0 : Fin 1) :=
  ⟨join i, 𝟙 _, (congrArg _ (Category.comp_id _)).trans (Category.comp_id _), rfl⟩

/-- One of two steps as the other one. -/
def stepSwap (a : Fin 2) :
    partAt (𝟙 (steps.{w} 2)) a ⟶ partAt (𝟙 (steps 2)) (Equiv.swap (0 : Fin 2) 1 a) :=
  ⟨swapSteps, swapSteps, (congrArg _ (Category.id_comp _)).trans swapSteps_swapSteps,
    congrArg some (Equiv.swap_apply_self _ _ a)⟩

/-- Joined to labels apart the steps are joined in each order. -/
def apartToJoin (i : Fin 2) : partAt joinApart.{w} (0 : Fin 1) ⟶ partAt (join i) (0 : Fin 1) :=
  ⟨𝟙 _, separateLabels 1, (Category.id_comp _).trans (join_separateLabels i), rfl⟩

/-- The joined steps, with their labels apart. -/
def apartToSeparate (i : Fin 2) :
    partAt joinApart.{w} (0 : Fin 1) ⟶ partAt (separateLabels 1) (0 : Fin 1) :=
  ⟨join i, 𝟙 _, (congrArg _ (Category.comp_id _)).trans (join_separateLabels i), rfl⟩

/-- The labels of a step, apart, as labels that may meet. -/
def separateToTwo : partAt (separateLabels.{w} 1) (0 : Fin 1) ⟶
    partAt (𝟙 (single twoLabels)) (0 : Fin 1) :=
  ⟨𝟙 _, separateLabels 1, (Category.id_comp _).trans (Category.id_comp _), rfl⟩

/-- The output with labels apart. -/
def separateToApart : partAt (separateLabels.{w} 1) (0 : Fin 1) ⟶
    partAt (𝟙 (single apartLabels)) (0 : Fin 1) :=
  ⟨separateLabels 1, 𝟙 _, (congrArg _ (Category.comp_id _)).trans (Category.comp_id _), rfl⟩

/-- The convolution of two steps joins them in each order, after reordering. -/
def convolveToJoin (i : Fin 2) :
    partAt (convolveSteps.{w} 1) (0 : Fin 1) ⟶ partAt (join i) (0 : Fin 1) :=
  ⟨reorder i, mergeLabels 1, reorder_join_mergeLabels i, rfl⟩

/-- The joined steps, with their labels brought together. -/
def convolveToMerge (i : Fin 2) :
    partAt (convolveSteps.{w} 1) (0 : Fin 1) ⟶ partAt (mergeLabels 1) (0 : Fin 1) :=
  ⟨reorder i ≫ join i, 𝟙 _, by
    rw [Category.comp_id, Category.assoc, reorder_join_mergeLabels], rfl⟩

/-- One label as two labels that may meet. -/
def mergeToTwo : partAt (mergeLabels.{w} 1) (0 : Fin 1) ⟶
    partAt (𝟙 (single twoLabels)) (0 : Fin 1) :=
  ⟨𝟙 _, mergeLabels 1, (Category.id_comp _).trans (Category.id_comp _), rfl⟩

/-- The output with one label. -/
def mergeToOne : partAt (mergeLabels.{w} 1) (0 : Fin 1) ⟶ partAt (𝟙 (steps 1)) (0 : Fin 1) :=
  ⟨mergeLabels 1, 𝟙 _, (congrArg _ (Category.comp_id _)).trans (Category.comp_id _), rfl⟩

end SatakeTheory
