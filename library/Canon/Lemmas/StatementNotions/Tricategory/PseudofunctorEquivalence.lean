/-
Pseudofunctors that are locally equivalences, as trifunctors.
-/
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.StatementNotions.Tricategory.OfPseudofunctor

/-!
# Equivalences of categories and of bicategories, as trifunctors

* `StatementNotions.isEquivalence_mapFunctor_iff`: a functor is an equivalence on the morphisms of two
  objects, as a pseudofunctor, if and only if it is bijective on them.
* `StatementNotions.isEquivalence_toPseudofunctor_iff`: the functors that are equivalences of
  bicategories are the equivalences of categories.
* `StatementNotions.isEquivalence_value_iff`: the trifunctor of a pseudofunctor `Φ` is an equivalence
  on the arrows from `a` to `b` if and only if the functor `Φ.mapFunctor a b` is one.
-/

universe w v u w' v' u' v₁ u₁ v₂ u₂

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

section Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- On the morphisms between two objects, a functor is an equivalence as a pseudofunctor if and only
if it is bijective. -/
theorem isEquivalence_mapFunctor_iff (F : C ⥤ D) (a b : C) :
    (F.toPseudofunctor.mapFunctor ⟨a⟩ ⟨b⟩).IsEquivalence ↔
      Function.Bijective (F.map : (a ⟶ b) → _) := by
  constructor
  · intro h
    exact ⟨fun f g hfg => congrArg Discrete.as (LocallyDiscrete.eq_of_hom
        ((F.toPseudofunctor.mapFunctor ⟨a⟩ ⟨b⟩).preimage (X := ⟨f⟩) (Y := ⟨g⟩)
          (eqToHom (congrArg Discrete.mk hfg)))),
      fun f => ⟨_, congrArg Discrete.as (LocallyDiscrete.eq_of_hom
        ((F.toPseudofunctor.mapFunctor ⟨a⟩ ⟨b⟩).objObjPreimageIso ⟨f⟩).hom)⟩⟩
  · intro h
    exact ⟨⟨fun _ => Subsingleton.elim _ _⟩,
      ⟨fun {f g} η => ⟨eqToHom (Discrete.ext (h.1
        (congrArg Discrete.as (LocallyDiscrete.eq_of_hom η)))), Subsingleton.elim _ _⟩⟩,
      ⟨fun f => (h.2 f.as).imp' Discrete.mk fun _ hg => ⟨eqToIso (congrArg Discrete.mk hg)⟩⟩⟩

/-- The functors that are equivalences of bicategories are the equivalences of categories. -/
theorem isEquivalence_toPseudofunctor_iff (F : C ⥤ D) :
    F.toPseudofunctor.IsEquivalence ↔ F.IsEquivalence := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h.isBiequivalence
    have h₂ a b := (isEquivalence_mapFunctor_iff F a b).1 (h₂ ⟨a⟩ ⟨b⟩)
    refine ⟨⟨fun h => (h₂ _ _).1 h⟩, ⟨(h₂ _ _).2⟩, ⟨fun d => ?_⟩⟩
    obtain ⟨c, ⟨e⟩⟩ := h₁ ⟨d⟩
    exact ⟨c.as, equivalent_locallyDiscrete_iff.1 ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩⟩
  · intro h
    exact Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _
      (fun d => ⟨⟨F.objPreimage d.as⟩, equivalent_locallyDiscrete_iff.2 ⟨F.objObjPreimageIso d.as⟩⟩)
      fun a b => (isEquivalence_mapFunctor_iff F a.as b.as).2 (Functor.FullyFaithful.map_bijective
        (.ofFullyFaithful F) _ _)

end Functor

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u'} [Bicategory.{w', v'} B]

/-- On the arrows between two objects, a pseudofunctor is an equivalence as a trifunctor if and only
if it is one as a pseudofunctor. -/
theorem isEquivalence_value_iff (Φ : A ⥤ᵖ B) (a b : A) :
    (Trifunctor.OfPseudofunctor.value Φ (LabelledSimplex.pair a b) (i := 0) (j := 1)
      (Fin.zero_le 1)).IsEquivalence ↔ (Φ.mapFunctor a b).IsEquivalence :=
  let E : NerveSimplex ![a, b] ⥤ (a ⟶ b) :=
    NerveSimplex.edge ![a, b] (i := 0) (j := 1) (Fin.zero_le 1)
  have : E.IsEquivalence := inferInstanceAs (NerveSimplex.edge ![a, b] _).IsEquivalence
  (isEquivalence_toPseudofunctor_iff (E ⋙ Φ.mapFunctor a b)).trans
    ⟨fun _ => Functor.isEquivalence_of_comp_left E _, fun _ => inferInstance⟩

end StatementNotions
