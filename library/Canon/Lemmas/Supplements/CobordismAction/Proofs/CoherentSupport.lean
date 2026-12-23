/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Arrows
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases

/-!
# Coherent transformations have countable support

A homotopy coherent transformation out of a countable diagram is a countable family of maps of
simplicial sets with countably many equations.  So it, and the equality of two of them, is seen on a
countable part of the target.

## Main definition

* `CobordismLurie.AnyUniverse.coherentFunctor A`: coherent transformations out of `A`.

## Main result

* `CobordismLurie.AnyUniverse.isCountablySupportedSpace_coherentFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory

noncomputable section

namespace CobordismLurie.AnyUniverse

section Family

variable {D : Type} [SmallCategory D] {ι : Type} {G : ι → (D ⥤ SSet.{u}) ⥤ Type u}

/-- The families of elements of constructions, one of each. -/
def familyFunctor (G : ι → (D ⥤ SSet.{u}) ⥤ Type u) : (D ⥤ SSet.{u}) ⥤ Type u where
  obj X := ∀ i, (G i).obj X
  map f := ↾fun a i => (G i).map f (a i)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun a => funext fun i => ?_
    exact Functor.map_id_apply (G i) X (a i)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun a => funext fun i => ?_
    exact Functor.map_comp_apply (G i) f g (a i)

/-- Countable families of elements have countable support. -/
theorem IsCountablySupported.family [Countable ι] (hG : ∀ i, IsCountablySupported (G i)) :
    IsCountablySupported (familyFunctor G) where
  exists_preimage X a := by
    choose W f b hW hb using fun i => (hG i).exists_preimage X (a i)
    obtain ⟨S, g, hS, hg⟩ := exists_common_cover hW f
    refine ⟨S.diagram, S.incl, fun i => (G i).map (g i) (b i), hS, funext fun i => ?_⟩
    change (G i).map S.incl ((G i).map (g i) (b i)) = a i
    rw [← Functor.map_comp_apply, hg, hb]
  exists_map_eq f hW a b h := by
    obtain ⟨W', g, f', hW', hg, h'⟩ :=
      IsCountablySupported.exists_map_eq_forall hG f hW a b (congrFun h)
    exact ⟨W', g, f', hW', hg, funext h'⟩

end Family

variable {J K : Type} [SmallCategory J] [SmallCategory K]

/-- Coherent transformations out of a diagram, as a construction from their target. -/
def coherentFunctor (A : K ⥤ SSet.{u}) : (K ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj G := coherentNat A G
  map β := coherentNat.postcomp A β
  map_id _ := coherentNat.postcomp_id ..
  map_comp _ _ := coherentNat.postcomp_comp ..

/-- **Coherent transformations out of a countable diagram have countable support.** -/
theorem isCountablySupportedSpace_coherentFunctor [CountableCategory J] [CountableCategory K]
    (e : K ⥤ J) {A : K ⥤ SSet.{u}} (hA : IsCountableDiagram A) :
    IsCountablySupportedSpace ((Functor.whiskeringLeft K J SSet.{u}).obj e ⋙ coherentFunctor A) :=
    fun m => by
  have hK (n : ℕ) : Countable (ComposableArrows K n) :=
    InfinityCat.countable_nerve_obj (op ⦋n⦌)
  let G (d : K) (n : ℕ) (c : K) : (J ⥤ SSet.{u}) ⥤ Type u :=
    (evaluation J SSet.{u}).obj (e.obj c) ⋙
      coyoneda.obj (op (A.obj d ⊗ Δ[n] ⊗ SSet.stdSimplex.obj m.unop))
  have hG (d : K) (n : ℕ) (c : K) : IsCountablySupported (G d n c) :=
    IsCountablySupportedSpace.hom (isCountablySupportedSpace_evaluation (e.obj c)) _ fun l => by
      have := hA d l
      have := countable_stdSimplex_obj.{u} ⦋n⦌ l
      have := countable_stdSimplex_obj.{u} m.unop l
      exact inferInstanceAs (Countable ((A.obj d).obj l ×
        (Δ[n] : SSet.{u}).obj l × (SSet.stdSimplex.obj m.unop : SSet.{u}).obj l))
  refine IsCountablySupported.of_injective
    (IsCountablySupported.family (ι := Σ n, ComposableArrows K n)
      (G := fun p => G p.2.left p.1 p.2.right) fun p => hG _ _ _)
    { app := fun X => ↾fun φ p => φ.1 p.1 p.2 } (fun X φ ψ h => ?_)
    (P := fun X a => CoherentFamily.IsCoherent (F := A) (G := e ⋙ X) fun n σ => a ⟨n, σ⟩) ?_
    fun X a => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, ?_⟩
  · exact Subtype.ext (funext fun n => funext fun σ => congrFun h ⟨n, σ⟩)
  · refine IsSupportedPred.forall_ fun k => IsSupportedPred.forall_ fun n =>
      IsSupportedPred.forall_ fun θ => IsSupportedPred.forall_ fun σ => ?_
    refine IsSupportedPred.eq (hG σ.left k σ.right) _ _ (fun f a => ?_) fun f a => ?_
    · change _ ≫ (a ⟨k, _⟩ ≫ f.app _) ≫ _ = (_ ≫ a ⟨k, _⟩ ≫ _) ≫ f.app _
      simp only [Category.assoc]
      exact congrArg (fun z => _ ≫ a _ ≫ z) (f.naturality _).symm
    · exact (Category.assoc ..).symm
  · rintro ⟨φ, rfl⟩
    exact φ.2

end CobordismLurie.AnyUniverse

end
