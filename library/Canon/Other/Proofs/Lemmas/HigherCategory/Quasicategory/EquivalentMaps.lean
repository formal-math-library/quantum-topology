import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Maps joined by invertible homotopies

Two maps are equivalent when a zigzag of invertible homotopies joins them. This is stable under
composition and pairing into finite products, and a categorical equivalence reflects it and lifts
maps up to it.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {W X Y Z : SSet.{u}} {f g h : X ⟶ Y}

/-- Two maps are equivalent when a zigzag of invertible homotopies joins them. -/
def AreEquivalentMaps (f g : X ⟶ Y) : Prop :=
  Relation.EqvGen (fun f g : X ⟶ Y ↦ ∃ H : Homotopy f g, H.IsInvertible) f g

namespace AreEquivalentMaps

theorem refl (f : X ⟶ Y) : AreEquivalentMaps f f :=
  Relation.EqvGen.refl f

theorem symm (H : AreEquivalentMaps f g) : AreEquivalentMaps g f :=
  Relation.EqvGen.symm f g H

theorem trans (H : AreEquivalentMaps f g) (H' : AreEquivalentMaps g h) : AreEquivalentMaps f h :=
  Relation.EqvGen.trans f g h H H'

theorem of_eq (e : f = g) : AreEquivalentMaps f g :=
  e ▸ refl f

theorem of_homotopy (H : Homotopy f g) (hH : H.IsInvertible) : AreEquivalentMaps f g :=
  Relation.EqvGen.rel f g ⟨H, hH⟩

/-- Equivalent maps stay so after composing with a map into their source. -/
theorem precomp (H : AreEquivalentMaps f g) (k : W ⟶ X) :
    AreEquivalentMaps (k ≫ f) (k ≫ g) := by
  induction H with
  | rel f g hfg =>
    obtain ⟨H, hH⟩ := hfg
    let H' : Homotopy (k ≫ f) (k ≫ g) :=
      { h := k ▷ Δ[1] ≫ H.h
        rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
        h₀ := by rw [ι₀_comp_assoc, H.h₀]; rfl
        h₁ := by rw [ι₁_comp_assoc, H.h₁]; rfl }
    refine of_homotopy H' fun x ↦ isEquivalenceEdge_of_edge_eq ?_ (hH (k.app _ x))
    exact congrArg (fun p ↦ H.h.app (op ⦋1⦌) p)
      (Prod.ext (congrArg Edge.edge (Edge.map_id x k)).symm rfl)
  | refl f => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Equivalent maps stay so after composing with a map out of their target. -/
theorem postcomp (H : AreEquivalentMaps f g) (k : Y ⟶ Z) :
    AreEquivalentMaps (f ≫ k) (g ≫ k) := by
  induction H with
  | rel f g hfg =>
    obtain ⟨H, hH⟩ := hfg
    let H' : Homotopy (f ≫ k) (g ≫ k) :=
      { h := H.h ≫ k
        rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
        h₀ := H.h₀_assoc k
        h₁ := H.h₁_assoc k }
    exact of_homotopy H' fun x ↦
      isEquivalenceEdge_of_edge_eq (e := (H.track x).map k) rfl ((hH x).map fun I ↦ I.map k)
  | refl f => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A categorical equivalence reflects equivalence of maps. -/
theorem of_postcomp {e : Y ⟶ Z} (he : IsCategoricalEquivalence_o e)
    (H : AreEquivalentMaps (f ≫ e) (g ≫ e)) : AreEquivalentMaps f g := by
  obtain ⟨r, ⟨η, hη⟩, -⟩ := he
  have key : ∀ t : X ⟶ Y, AreEquivalentMaps t ((t ≫ e) ≫ r) := fun t ↦ by
    simpa using (of_homotopy η hη).precomp t
  exact (key f).trans ((H.postcomp r).trans (key g).symm)

end AreEquivalentMaps

/-- Maps into the target of a categorical equivalence lift to its source up to equivalence. -/
theorem IsCategoricalEquivalence_o.exists_areEquivalentMaps {e : Y ⟶ Z}
    (he : IsCategoricalEquivalence_o e) (t : X ⟶ Z) :
    ∃ s : X ⟶ Y, AreEquivalentMaps (s ≫ e) t := by
  obtain ⟨r, -, ε, hε⟩ := he
  exact ⟨t ≫ r, by simpa using (AreEquivalentMaps.of_homotopy ε hε).precomp t⟩

section Product

variable {ι : Type} {A : ι → SSet.{u}}

/-- Simplices of a product agree when their projections do. -/
theorem piObj_ext {m : SimplexCategoryᵒᵖ} {s t : (∏ᶜ A).obj m}
    (h : ∀ i, (Pi.π A i).app m s = (Pi.π A i).app m t) : s = t :=
  yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i ↦ by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h i])

/-- Simplices of the factors give one of the product. -/
theorem exists_piObj {m : SimplexCategory} (s : ∀ i, (A i).obj (op m)) :
    ∃ t : (∏ᶜ A).obj (op m), ∀ i, (Pi.π A i).app _ t = s i := by
  refine ⟨yonedaEquiv (Pi.lift fun i ↦ yonedaEquiv.symm (s i)), fun i ↦ ?_⟩
  rw [← yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]

/-- An edge of a product is an equivalence if all its projections are. -/
theorem isEquivalenceEdge_pi {x y : (∏ᶜ A) _⦋0⦌} (e : Edge x y)
    (h : ∀ i, IsEquivalenceEdge_o (e.map (Pi.π A i))) : IsEquivalenceEdge_o e := by
  let I := fun i ↦ (h i).some
  obtain ⟨v, hv⟩ := exists_piObj (A := A) (m := ⦋1⦌) fun i ↦ (I i).inv.edge
  obtain ⟨a, ha⟩ := exists_piObj (A := A) (m := ⦋2⦌) fun i ↦ (I i).homInvId.simplex
  obtain ⟨b, hb⟩ := exists_piObj (A := A) (m := ⦋2⦌) fun i ↦ (I i).invHomId.simplex
  have face : ∀ (s : (∏ᶜ A) _⦋2⦌) (j : Fin 3) i,
      (Pi.π A i).app _ ((∏ᶜ A).δ j s) = (A i).δ j ((Pi.π A i).app _ s) :=
    fun s j i ↦ (δ_naturality_apply (Pi.π A i) j s)
  refine ⟨{ inv := Edge.mk v ?_ ?_, homInvId := Edge.CompStruct.mk a ?_ ?_ ?_,
            invHomId := Edge.CompStruct.mk b ?_ ?_ ?_ }⟩
  · exact piObj_ext fun i ↦ by
      rw [δ_naturality_apply, hv, (I i).inv.src_eq]
  · exact piObj_ext fun i ↦ by
      rw [δ_naturality_apply, hv, (I i).inv.tgt_eq]
  · exact piObj_ext fun i ↦ by rw [face, ha, Edge.CompStruct.d₂]; rfl
  · exact piObj_ext fun i ↦ by rw [face, ha, Edge.CompStruct.d₀]; exact (hv i).symm
  · exact piObj_ext fun i ↦ by
      rw [face, ha, Edge.CompStruct.d₁]; exact congrArg Edge.edge (Edge.map_id x (Pi.π A i)).symm
  · exact piObj_ext fun i ↦ by rw [face, hb, Edge.CompStruct.d₂]; exact (hv i).symm
  · exact piObj_ext fun i ↦ by rw [face, hb, Edge.CompStruct.d₀]; rfl
  · exact piObj_ext fun i ↦ by
      rw [face, hb, Edge.CompStruct.d₁]; exact congrArg Edge.edge (Edge.map_id y (Pi.π A i)).symm

/-- Maps into a finite product are equivalent if their components are. -/
theorem AreEquivalentMaps.pi [Finite ι] {p q : X ⟶ ∏ᶜ A}
    (h : ∀ i, AreEquivalentMaps (p ≫ Pi.π A i) (q ≫ Pi.π A i)) : AreEquivalentMaps p q := by
  classical
  have step : ∀ (c : ∀ i, X ⟶ A i) (i : ι) (a b : X ⟶ A i), AreEquivalentMaps a b →
      AreEquivalentMaps (Pi.lift (Function.update c i a)) (Pi.lift (Function.update c i b)) := by
    intro c i a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨H, hH⟩ := hab
      let K : ∀ j, X ⊗ Δ[1] ⟶ A j := Function.update (fun j ↦ fst _ _ ≫ c j) i H.h
      have K₀ : ∀ j, ι₀ ≫ K j = Function.update c i a j := fun j ↦ by
        by_cases e : j = i
        · subst e; simp [K]
        · simp [K, e]
      have K₁ : ∀ j, ι₁ ≫ K j = Function.update c i b j := fun j ↦ by
        by_cases e : j = i
        · subst e; simp [K]
        · simp [K, e]
      let L : Homotopy (Pi.lift (Function.update c i a)) (Pi.lift (Function.update c i b)) :=
        { h := Pi.lift K
          rel := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.elim
          h₀ := Pi.hom_ext _ _ fun j ↦ by simpa using K₀ j
          h₁ := Pi.hom_ext _ _ fun j ↦ by simpa using K₁ j }
      refine of_homotopy L fun x ↦ isEquivalenceEdge_pi _ fun j ↦ ?_
      have hj : ((L.track x).map (Pi.π A j)).edge =
          (K j).app (op ⦋1⦌) ((Edge.id x).edge, stdSimplex.objMk₁ 1) := by
        exact congrArg (fun t : X ⊗ Δ[1] ⟶ A j ↦ t.app (op ⦋1⦌)
          ((Edge.id x).edge, stdSimplex.objMk₁ 1)) (Pi.lift_π K j)
      by_cases e : j = i
      · subst e
        refine isEquivalenceEdge_of_edge_eq (Eq.trans ?_ hj.symm) (hH x)
        simp only [K, Function.update_self]
        rfl
      · refine isEquivalenceEdge_of_edge_eq (Eq.trans ?_ hj.symm)
          (Homotopy.isInvertible_constant (c j) x)
        simp only [K, Function.update_of_ne e]
        rfl
    | refl a => exact refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  cases nonempty_fintype ι
  have main : ∀ S : Finset ι, AreEquivalentMaps p
      (Pi.lift fun i ↦ if i ∈ S then q ≫ Pi.π A i else p ≫ Pi.π A i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact of_eq (Pi.hom_ext _ _ fun i ↦ by simp)
    | insert i S hi ih =>
      refine ih.trans ?_
      have := step (fun j ↦ if j ∈ S then q ≫ Pi.π A j else p ≫ Pi.π A j) i _ _ (h i)
      convert this using 2
      · funext j; by_cases e : j = i
        · subst e; simp [hi]
        · simp [e]
      · funext j; by_cases e : j = i
        · subst e; simp
        · simp [e]
  exact (main Finset.univ).trans (of_eq (Pi.hom_ext _ _ fun i ↦ by simp))

end Product

end SSet
