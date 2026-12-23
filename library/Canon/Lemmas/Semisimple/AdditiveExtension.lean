import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Natural transformations between additive functors on decomposed objects

Let `C` be a preadditive category in which every object is a finite direct sum of members of
a family `X : I → C` (`CategoryTheory.Semisimple.Decomposition`), and let `P Q : C ⥤ E` be
additive functors to a preadditive category.  This is the one-variable companion of
`Canon.Lemmas.Semisimple.BiadditiveExtension`.

* `Decomposition.hom_ext_of_map_ι`: a morphism out of `P Z` is determined by its composites
  with the images of the inclusions of the summands of `Z`.
* `natTrans_ext_of_additive`: a natural transformation `P ⟶ Q` is determined by its
  components at the members of the family.
* `exists_natTrans_of_additive`: a family of morphisms `P (X i) ⟶ Q (X i)` that is natural
  with respect to the morphisms between members of the family is the restriction of a natural
  transformation `P ⟶ Q`.
* `exists_natIso_of_additive`: the same for families of isomorphisms and natural
  isomorphisms.
-/

namespace CategoryTheory.Semisimple

open Limits

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E]
  {I : Type w} {X : I → C}

namespace Decomposition

/-- The identity of the value of an additive functor at a decomposed object is the sum of the
images of the projections to the summands followed by the images of the inclusions. -/
theorem sum_map_π_comp_map_ι (P : C ⥤ E) [P.Additive] {Z : C} (D : Decomposition X Z) :
    ∑ j, P.map (D.π j) ≫ P.map (D.ι j) = 𝟙 (P.obj Z) := by
  rw [← P.map_id, ← D.total, P.map_sum]
  exact Finset.sum_congr rfl fun j _ => (P.map_comp _ _).symm

/-- A morphism out of the value of an additive functor at a decomposed object is determined by
its composites with the images of the inclusions of the summands. -/
theorem hom_ext_of_map_ι {P : C ⥤ E} [P.Additive] {Z : C} (D : Decomposition X Z) {W : E}
    {φ ψ : P.obj Z ⟶ W} (h : ∀ j, P.map (D.ι j) ≫ φ = P.map (D.ι j) ≫ ψ) : φ = ψ := by
  have key : ∀ χ : P.obj Z ⟶ W, χ = ∑ j, P.map (D.π j) ≫ P.map (D.ι j) ≫ χ := by
    intro χ
    conv_lhs => rw [← Category.id_comp χ, ← D.sum_map_π_comp_map_ι P]
    simp only [Preadditive.sum_comp, Category.assoc]
  rw [key φ, key ψ]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

end Decomposition

variable {P Q : C ⥤ E}

/-- Two natural transformations out of an additive functor are equal as soon as they have the
same components at the members of a family of which every object is a finite direct sum. -/
theorem natTrans_ext_of_additive (hX : ∀ Z : C, Nonempty (Decomposition X Z)) [P.Additive]
    {τ τ' : P ⟶ Q} (h : ∀ i, τ.app (X i) = τ'.app (X i)) : τ = τ' := by
  ext Z
  obtain ⟨D⟩ := hX Z
  refine D.hom_ext_of_map_ι fun j => ?_
  rw [τ.naturality, τ'.naturality, h]

/-- **Extension of natural families.** Let every object of `C` be a finite direct sum of
members of the family `X`, and let `P` and `Q` be additive functors on `C`. A family of
morphisms `t i : P (X i) ⟶ Q (X i)` that is natural with respect to the morphisms between
members of the family consists of the components of a natural transformation `P ⟶ Q`. -/
theorem exists_natTrans_of_additive (hX : ∀ Z : C, Nonempty (Decomposition X Z))
    (P Q : C ⥤ E) [P.Additive] [Q.Additive] (t : ∀ i, P.obj (X i) ⟶ Q.obj (X i))
    (ht : ∀ {i i' : I} (u : X i ⟶ X i'), P.map u ≫ t i' = t i ≫ Q.map u) :
    ∃ τ : P ⟶ Q, ∀ i, τ.app (X i) = t i := by
  let D : ∀ Z : C, Decomposition X Z := fun Z => (hX Z).some
  let app : ∀ Z : C, P.obj Z ⟶ Q.obj Z := fun Z =>
    ∑ j, P.map ((D Z).π j) ≫ t _ ≫ Q.map ((D Z).ι j)
  have key : ∀ (Z : C) {i : I} (u : X i ⟶ Z), P.map u ≫ app Z = t i ≫ Q.map u := by
    intro Z i u
    calc P.map u ≫ app Z
        = ∑ j, t i ≫ Q.map ((u ≫ (D Z).π j) ≫ (D Z).ι j) := by
          simp only [app, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Category.assoc, ← P.map_comp, ← Category.assoc, ht, Category.assoc,
            ← Q.map_comp]
      _ = t i ≫ Q.map u := by
          rw [← Preadditive.comp_sum, ← Q.map_sum, (D Z).comp_total]
  refine ⟨{ app := app, naturality := ?_ }, fun i => ?_⟩
  · intro Z Z' f
    refine (D Z).hom_ext_of_map_ι fun j => ?_
    rw [← Category.assoc, ← P.map_comp, key, ← Category.assoc, key, Category.assoc,
      ← Q.map_comp]
  · have h := key (X i) (𝟙 (X i))
    rwa [P.map_id, Q.map_id, Category.id_comp, Category.comp_id] at h

/-- **Extension of natural families of isomorphisms.** Let every object of `C` be a finite
direct sum of members of the family `X`, and let `P` and `Q` be additive functors on `C`. A
family of isomorphisms `t i : P (X i) ≅ Q (X i)` that is natural with respect to the
morphisms between members of the family consists of the components of a natural isomorphism
`P ≅ Q`. -/
theorem exists_natIso_of_additive (hX : ∀ Z : C, Nonempty (Decomposition X Z))
    (P Q : C ⥤ E) [P.Additive] [Q.Additive] (t : ∀ i, P.obj (X i) ≅ Q.obj (X i))
    (ht : ∀ {i i' : I} (u : X i ⟶ X i'), P.map u ≫ (t i').hom = (t i).hom ≫ Q.map u) :
    ∃ τ : P ≅ Q, ∀ i, τ.hom.app (X i) = (t i).hom := by
  obtain ⟨τ, hτ⟩ := exists_natTrans_of_additive hX P Q (fun i => (t i).hom) ht
  obtain ⟨τ', hτ'⟩ := exists_natTrans_of_additive hX Q P (fun i => (t i).inv)
    fun {i i'} u => by
      rw [← cancel_epi (t i).hom, ← Category.assoc, ← ht, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Iso.hom_inv_id_assoc]
  refine ⟨⟨τ, τ', ?_, ?_⟩, hτ⟩
  · refine natTrans_ext_of_additive hX fun i => ?_
    rw [NatTrans.comp_app, hτ, hτ', Iso.hom_inv_id, NatTrans.id_app]
  · refine natTrans_ext_of_additive hX fun i => ?_
    rw [NatTrans.comp_app, hτ, hτ', Iso.inv_hom_id, NatTrans.id_app]

end CategoryTheory.Semisimple
