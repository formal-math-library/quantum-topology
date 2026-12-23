import Canon.Other.Proofs.Lemmas.HigherCategory.Semilattice.Quasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Gamma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Prod.Lex

/-!
# Ordered monoids as symmetric monoidal quasicategories

The nerves of the powers of an ordered commutative monoid form a symmetric monoidal quasicategory
with addition as tensor product. Joins in a semilattice, an addition on `ℕ ∪ {omega, top}` which is
discontinuous at `omega`, and the group with two elements are examples.
-/

open CategoryTheory Opposite Simplicial Limits

universe u

namespace Canon.OrderedMonoid

/-- Tuples of elements of an ordered set, compared entry by entry. -/
def Tuples (M : Type u) (m : ℕ) : Type u := Fin m → M

instance (M : Type u) [Preorder M] (m : ℕ) : Preorder (Tuples M m) :=
  inferInstanceAs (Preorder (Fin m → M))

instance (M : Type u) [PartialOrder M] (m : ℕ) : PartialOrder (Tuples M m) where
  toPreorder := inferInstance
  le_antisymm _ _ h h' := funext fun i ↦ (h i).antisymm (h' i)

instance (M : Type u) [Preorder M] (m : ℕ) : Preorder (Tuples M m) :=
  inferInstanceAs (Preorder (Fin m → M))

section Diagram

variable (M : Type u) [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]

/-- Summing over fibres is monotone. -/
theorem monotone_fibreSum {a b : SegalGamma} (f : a ⟶ b) :
    Monotone fun g : Tuples M a.card ↦ (fibreSum f g : Tuples M b.card) :=
  fun _ _ h j ↦ Finset.sum_le_sum fun i _ ↦ by
    split_ifs
    · exact h i
    · exact le_rfl

/-- Summing over fibres, as a functor. -/
def pushTuples {a b : SegalGamma} (f : a ⟶ b) : Tuples M a.card ⥤ Tuples M b.card :=
  (monotone_fibreSum M f).functor

/-- The diagram of nerves of tuples in an ordered commutative monoid. -/
def orderedDiagram : SegalGamma ⥤ SSet.{u} where
  obj a := nerve (Tuples M a.card)
  map f := nerveMap (pushTuples M f)
  map_id a := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    nerve.ext_of_isThin (C := Tuples M a.card) (funext fun _ ↦ fibreSum_id _)
  map_comp f g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    nerve.ext_of_isThin (funext fun _ ↦ fibreSum_comp f g _)

omit [Preorder M] [IsOrderedAddMonoid M] in
/-- The `β`-th projection of a tuple. -/
theorem fibreSum_proj {m : ℕ} (β : Fin m) (g : Fin m → M) (j : Fin 1) :
    fibreSum (SegalGamma.proj m β) g j = g β := by
  refine (Finset.sum_eq_single β (fun i _ hi ↦ ?_) (by simp)).trans ?_
  · simp [SegalGamma.proj, hi]
  · simp [SegalGamma.proj, Subsingleton.elim j 0]

/-- Tuples in an ordered monoid split into their entries. -/
theorem isIso_segal_orderedDiagram (m : ℕ) :
    IsIso (Pi.lift fun β : Fin m ↦ (orderedDiagram M).map (SegalGamma.proj m β)) := by
  let P := ∏ᶜ fun _ : Fin m ↦ (orderedDiagram M).obj (SegalGamma.mk 1)
  let π : Fin m → (P ⟶ nerve (Tuples M 1)) := fun β ↦
    Pi.π (fun _ : Fin m ↦ (orderedDiagram M).obj (SegalGamma.mk 1)) β
  let ψ : P ⟶ nerve (Tuples M m) :=
    { app := fun k ↦ ↾fun x ↦ Monotone.functor
        (f := fun i β ↦ (show ComposableArrows (Tuples M 1) k.unop.len from (π β).app k x).obj i 0)
        fun i j h β ↦ leOfHom
          ((show ComposableArrows (Tuples M 1) k.unop.len from (π β).app k x).map (homOfLE h)) 0
      naturality := fun k l g ↦ by
        ext x : 3
        refine nerve.ext_of_isThin (C := Tuples M m) (funext fun i ↦ funext fun β ↦ ?_)
        exact congrArg (fun s : ComposableArrows (Tuples M 1) l.unop.len ↦ s.obj i 0)
          (NatTrans.naturality_apply (π β) g x) }
  have key : ∀ β (k : SimplexCategoryᵒᵖ) (g : ComposableArrows (Tuples M m) k.unop.len) i,
      (show ComposableArrows (Tuples M 1) k.unop.len from (π β).app k
        ((Pi.lift fun β : Fin m ↦ (orderedDiagram M).map (SegalGamma.proj m β)).app k g)).obj i =
      fun j ↦ g.obj i β := fun β k g i ↦ by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π
      (fun β : Fin m ↦ (orderedDiagram M).map (SegalGamma.proj m β)) β) k) g
    exact (congrArg (fun s : ComposableArrows (Tuples M 1) k.unop.len ↦ s.obj i) e).trans
      (funext fun j ↦ fibreSum_proj M β (g.obj i) j)
  refine ⟨ψ, SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun g ↦ ?_,
    Pi.hom_ext _ _ fun β ↦ SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
  · exact nerve.ext_of_isThin (C := Tuples M m) (funext fun i ↦ funext fun β ↦
      congrFun (key β k g i) 0)
  · refine nerve.ext_of_isThin (C := Tuples M 1) (funext fun i ↦ funext fun (j : Fin 1) ↦ ?_)
    refine (congrFun (key β k (ψ.app k x) i) j).trans ?_
    rw [Subsingleton.elim j 0]
    rfl

/-- An ordered commutative monoid is a symmetric monoidal quasicategory. -/
def orderedMonoidal : SymmetricMonoidalQuasicategory.{u} where
  diagram := orderedDiagram M
  isQuasicategory _ := Nerve.quasicategory
  segal m := by
    have := isIso_segal_orderedDiagram M m
    exact SSet.isCategoricalEquivalence_of_isIso _

end Diagram

section Examples

/-- A join semilattice, added by taking joins. -/
@[ext]
structure Joined (α : Type u) : Type u where
  /-- The element. -/
  val : α

variable {α : Type u} [SemilatticeSup α] [OrderBot α]

instance : PartialOrder (Joined α) := PartialOrder.lift Joined.val fun _ _ ↦ Joined.ext

instance : Zero (Joined α) := ⟨⟨⊥⟩⟩

instance : Add (Joined α) := ⟨fun a b ↦ ⟨a.val ⊔ b.val⟩⟩

instance : AddCommMonoid (Joined α) where
  add_assoc _ _ _ := Joined.ext (sup_assoc _ _ _)
  zero_add _ := Joined.ext (bot_sup_eq _)
  add_zero _ := Joined.ext (sup_bot_eq _)
  add_comm _ _ := Joined.ext (sup_comm _ _)
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Joined α) where
  add_le_add_left _ _ h c := sup_le_sup_right h c.val

/-- The natural numbers with two further elements `omega < top` above them, added by joins except
that a sum of two non-zero elements is `top` once one of them is infinite. -/
inductive Jump : Type 1
  /-- A natural number. -/
  | fin (n : ℕ)
  /-- The first infinite element. -/
  | omega
  /-- The greatest element. -/
  | top
deriving DecidableEq

/-- The place of an element of `Jump`. -/
def Jump.place : Jump → ℕ ×ₗ ℕ
  | .fin n => toLex (0, n)
  | .omega => toLex (1, 0)
  | .top => toLex (2, 0)

theorem Jump.place_injective : Function.Injective Jump.place := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [Jump.place]

noncomputable instance : LinearOrder Jump := LinearOrder.lift' Jump.place Jump.place_injective

theorem Jump.le_iff {a b : Jump} : a ≤ b ↔ a.place ≤ b.place := Iff.rfl

/-- The sum in `Jump`. -/
def Jump.add : Jump → Jump → Jump
  | .fin 0, b => b
  | a, .fin 0 => a
  | .fin (m + 1), .fin (n + 1) => .fin (max m n + 1)
  | _, _ => .top

instance : Zero Jump := ⟨.fin 0⟩

instance : Add Jump := ⟨Jump.add⟩

theorem Jump.add_def (a b : Jump) : a + b = Jump.add a b := rfl

instance : AddCommMonoid Jump where
  add_assoc := by
    rintro ((_ | _) | _ | _) ((_ | _) | _ | _) ((_ | _) | _ | _) <;>
      first
        | rfl
        | exact congrArg (fun n ↦ Jump.fin (n + 1)) (max_assoc _ _ _)
  zero_add _ := rfl
  add_zero := by rintro ((_ | _) | _ | _) <;> rfl
  add_comm := by
    rintro ((_ | _) | _ | _) ((_ | _) | _ | _) <;>
      first
        | rfl
        | exact congrArg (fun n ↦ Jump.fin (n + 1)) (max_comm _ _)
  nsmul := nsmulRec

instance : IsOrderedAddMonoid Jump where
  add_le_add_left := by
    rintro ((_ | _) | _ | _) ((_ | _) | _ | _) h ((_ | _) | _ | _) <;>
      simp_all [Jump.le_iff, Jump.place, Jump.add_def, Jump.add, Prod.Lex.toLex_le_toLex] <;> omega

/-- Two elements, added modulo two and comparable only when equal. -/
inductive Parity : Type 1
  /-- The neutral element. -/
  | even
  /-- The other element. -/
  | odd
deriving DecidableEq

instance : PartialOrder Parity where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance : Zero Parity := ⟨.even⟩

instance : Add Parity := ⟨fun a b ↦ if a = b then .even else .odd⟩

instance : AddCommMonoid Parity where
  add_assoc := by rintro (_ | _) (_ | _) (_ | _) <;> rfl
  zero_add := by rintro (_ | _) <;> rfl
  add_zero := by rintro (_ | _) <;> rfl
  add_comm := by rintro (_ | _) (_ | _) <;> rfl
  nsmul := nsmulRec

instance : IsOrderedAddMonoid Parity where
  add_le_add_left _ _ h c := congrArg (· + c) h

end Examples

end Canon.OrderedMonoid
