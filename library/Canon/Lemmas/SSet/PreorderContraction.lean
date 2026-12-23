import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.SSet.FilteredContractible

/-!
# Preorders in which finite sets contract

If every finite subset of a preorder lies in a subset whose inclusion is joined to a constant map by
a chain of comparable monotone maps, the nerve of the preorder is weakly contractible.

## Main results

* `SSet.isContractible_nerve_of_finite`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace SSet

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Monotone maps joined by a chain of comparable ones have homotopic nerves. -/
theorem homotopyClass_nerveMap_eq_of_eqvGen {f g : Q →o P} (h : Relation.EqvGen (· ≤ ·) f g) :
    HomotopyClass.mk (nerveMap f.monotone.functor) =
      HomotopyClass.mk (nerveMap g.monotone.functor) := by
  induction h with
  | rel f g h =>
    exact homotopyClass_nerveMap_eq
      { app := fun x => homOfLE (h x), naturality := fun _ _ _ => Subsingleton.elim _ _ }
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A preorder in which finite sets contract has a weakly contractible nerve.** -/
theorem isContractible_nerve_of_finite
    (h : ∀ A : Set P, A.Finite → ∃ (B : Set P) (b : P), A ⊆ B ∧
      Relation.EqvGen (· ≤ ·) (OrderHom.Subtype.val (· ∈ B)) (OrderHom.const B b)) :
    (nerve P).IsContractible := by
  refine isContractible_of_finite_eqvGen_homotopy fun S _ s => ?_
  obtain ⟨B, b, hB, hb⟩ := h _ (Set.finite_range fun v : S _⦋0⦌ =>
    (s.app _ v : ComposableArrows P 0).obj 0)
  have hs (k) (x : S.obj k) (j) : (s.app k x : ComposableArrows P k.unop.len).obj j ∈ B := by
    refine hB ⟨S.map (SimplexCategory.const ⦋0⦌ k.unop j).op x, ?_⟩
    beta_reduce
    rw [NatTrans.naturality_apply]
    rfl
  let t : S ⟶ nerve B :=
    { app := fun k => ↾fun x => Monotone.functor
        (f := fun j => (⟨(s.app k x : ComposableArrows P k.unop.len).obj j, hs k x j⟩ : B))
        fun _ _ hij => leOfHom ((s.app k x : ComposableArrows P k.unop.len).map (homOfLE hij))
      naturality := fun k l θ => by
        ext x j
        exact congrArg (fun c : ComposableArrows P l.unop.len => c.obj j)
          (NatTrans.naturality_apply s θ x) }
  have ht : t ≫ nerveMap (OrderHom.Subtype.val (· ∈ B)).monotone.functor = s := rfl
  refine ⟨ComposableArrows.mk₀ b, HomotopyClass.mk_eq_mk_iff.1 ?_⟩
  rw [← ht, HomotopyClass.mk_comp_congr_right t (homotopyClass_nerveMap_eq_of_eqvGen hb)]
  rfl

end SSet
