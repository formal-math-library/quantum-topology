import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Categorical equivalences and nerves of partial orders

Isomorphisms of simplicial sets are categorical equivalences and composing with one preserves
categorical equivalences. In the nerve of a partial order the only equivalences are the identities
and a simplex is known by its vertices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {X Y Z : SSet.{u}}

/-- The constant homotopy. -/
noncomputable def Homotopy.constant (f : X ⟶ Y) : Homotopy f f where
  h := fst _ _ ≫ f
  rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
  h₀ := by ext; rfl
  h₁ := by ext; rfl

/-- The constant homotopy is invertible. -/
theorem Homotopy.isInvertible_constant (f : X ⟶ Y) : (Homotopy.constant f).IsInvertible :=
  fun x ↦ isEquivalenceEdge_of_edge_eq (e := (Edge.id x).map f) rfl
    (isEquivalenceEdge_of_edge_eq (congrArg Edge.edge (Edge.map_id x f).symm)
      ⟨Edge.InvStruct.invStructId _⟩)

/-- An isomorphism of simplicial sets is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isIso (f : X ⟶ Y) [IsIso f] : IsCategoricalEquivalence_o f := by
  refine ⟨inv f, ?_, ?_⟩
  · rw [IsIso.hom_inv_id]
    exact ⟨Homotopy.constant _, Homotopy.isInvertible_constant _⟩
  · rw [IsIso.inv_hom_id]
    exact ⟨Homotopy.constant _, Homotopy.isInvertible_constant _⟩

/-- Composing a categorical equivalence with an isomorphism gives a categorical equivalence. -/
theorem IsCategoricalEquivalence_o.comp_isIso {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f)
    (e : Y ⟶ Z) [IsIso e] : IsCategoricalEquivalence_o (f ≫ e) := by
  obtain ⟨g, ⟨η, hη⟩, ε, hε⟩ := hf
  refine ⟨inv e ≫ g, ?_, ?_⟩
  · rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact ⟨η, hη⟩
  let ε' : Homotopy ((inv e ≫ g) ≫ f ≫ e) (𝟙 Z) :=
    { h := (inv e ▷ Δ[1]) ≫ ε.h ≫ e
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by rw [ι₀_comp_assoc, reassoc_of% ε.h₀]; simp
      h₁ := by rw [ι₁_comp_assoc, reassoc_of% ε.h₁]; simp }
  refine ⟨ε', fun z ↦ isEquivalenceEdge_of_edge_eq (e := (ε.track ((inv e).app _ z)).map e)
    ?_ ((hε _).map fun I ↦ I.map e)⟩
  refine congrArg (fun p ↦ e.app (op ⦋1⦌) (ε.h.app (op ⦋1⦌) p)) (Prod.ext ?_ rfl)
  exact (congrArg Edge.edge (Edge.map_id z (inv e))).symm

/-- In the nerve of a preorder a simplex is an equivalence edge exactly when it can be
reversed. -/
theorem isEquivalenceEdge_nerve_preorder_iff {α : Type u} [Preorder α]
    (s : ComposableArrows α 1) :
    IsEquivalenceEdge_o (X := nerve α) (Edge.mk' s) ↔ s.obj 1 ≤ s.obj 0 := by
  constructor
  · rintro ⟨I⟩
    exact leOfHom (nerve.homEquiv I.inv)
  · intro h
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective s
    refine isEquivalenceEdge_of_edge_eq (e := nerve.edgeMk f)
      ((nerve.edgeMk_edge f).trans (Edge.mk'_edge (X := nerve α) _).symm) ⟨?_⟩
    exact
      { inv := nerve.edgeMk (homOfLE h)
        homInvId := ((nerve.nonempty_compStruct_iff f (homOfLE h) (𝟙 x)).2
          (Subsingleton.elim _ _)).some.ofEq rfl rfl (nerve.ext_of_isThin (funext fun i ↦ by
            fin_cases i <;> rfl))
        invHomId := ((nerve.nonempty_compStruct_iff (homOfLE h) f (𝟙 y)).2
          (Subsingleton.elim _ _)).some.ofEq rfl rfl (nerve.ext_of_isThin (funext fun i ↦ by
            fin_cases i <;> rfl)) }

/-- In the nerve of a partial order a simplex is an equivalence edge exactly when its vertices
agree. -/
theorem isEquivalenceEdge_nerve_order_iff {α : Type u} [PartialOrder α]
    (s : ComposableArrows α 1) :
    IsEquivalenceEdge_o (X := nerve α) (Edge.mk' s) ↔ s.obj 0 = s.obj 1 := by
  constructor
  · rintro ⟨I⟩
    have h := leOfHom (nerve.homEquiv I.inv)
    exact (leOfHom (s.map' 0 1)).antisymm h
  · intro h
    refine isEquivalenceEdge_of_edge_eq (e := Edge.id (X := nerve α)
        (ComposableArrows.mk₀ (s.obj 0)))
      (nerve.ext_of_isThin (funext fun i ↦ ?_)) ⟨Edge.InvStruct.invStructId _⟩
    match i with
    | 0 => rfl
    | 1 => exact h

end SSet
