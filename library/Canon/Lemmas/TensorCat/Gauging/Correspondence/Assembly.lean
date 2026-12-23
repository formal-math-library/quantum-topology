/-
The inverse 2-equivalences from local equivalences and essential surjectivity.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.TensorCat.Gauging.Correspondence
import Canon.CategoryTheory.Bicategory.Transformation

/-!
# Assembling the inverse 2-equivalences

A pseudofunctor from braided `G`-crossed fusion categories to braided fusion categories containing
`Rep(G)` that is an equivalence on categories of 1-morphisms and sends the
de-equivariantization of each `Y` to an object equivalent to `Y` has a quasi-inverse that is the
de-equivariantization on objects.
-/

noncomputable section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Bicategory

universe w v u v' u'

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G]

/-- A quasi-inverse that takes prescribed values on objects, up to the criterion of Whitehead. -/
theorem exists_quasiInverse [Finite G]
    (Φ : BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ BraidedFusionContainingRep.{w, v', u'} k G)
    (hloc : ∀ X X', (Φ.mapFunctor X X').IsEquivalence)
    (hsurj : ∀ Y, ∃ X : BraidedGCrossedFusion.{w, w, v, u} k G,
      X.IsDeEquivariantizationOf Y ∧ Bicategory.Equivalent _ (Φ.obj X) Y) :
    ∃ Ψ : BraidedFusionContainingRep.{w, v', u'} k G ⥤ᵖ BraidedGCrossedFusion.{w, w, v, u} k G,
      (∀ Y, (Ψ.obj Y).IsDeEquivariantizationOf Y) ∧
        Φ.IsEquivalence ∧
          Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _) (Φ.comp Ψ) ∧
            Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _) (Ψ.comp Φ) := by
  choose g hg f hf using hsurj
  choose j hu hc using hf
  let e : ∀ Y, Φ.obj (g Y) ≌ Y := fun Y =>
    Bicategory.Equivalence.mkOfAdjointifyCounit (hu Y).some (hc Y).some
  have h₁ : Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _)
      ((Pseudofunctor.Whitehead.inverse Φ g e).comp Φ) :=
    Pseudofunctor.equivalent_symm' (Pseudofunctor.StrongTrans.equivalent_of_app
      (Pseudofunctor.Whitehead.counitTrans Φ g e) fun Y => ⟨j Y, hu Y, ⟨(e Y).counit⟩⟩)
  have h₂ : Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _)
      (Φ.comp (Pseudofunctor.Whitehead.inverse Φ g e)) :=
    Pseudofunctor.equivalent_symm' (Pseudofunctor.StrongTrans.equivalent_of_app
      (Pseudofunctor.Whitehead.unitTrans Φ g e)
      (Pseudofunctor.Whitehead.isEquivalence_unitApp Φ g e))
  exact ⟨Pseudofunctor.Whitehead.inverse Φ g e, hg, ⟨_, h₁, h₂⟩, h₂, h₁⟩

/-- A functor of categories of 1-morphisms is an equivalence when it is bijective on 2-morphisms
and essentially surjective. -/
theorem isEquivalence_mapFunctor {B : Type u} [Bicategory.{w, v} B] {C : Type u'}
    [Bicategory.{w, v'} C] (Φ : B ⥤ᵖ C) {X X' : B}
    (hinj : ∀ {F F' : X ⟶ X'} (τ τ' : F ⟶ F'), Φ.map₂ τ = Φ.map₂ τ' → τ = τ')
    (hfull : ∀ {F F' : X ⟶ X'} (σ : Φ.map F ⟶ Φ.map F'), ∃ τ, Φ.map₂ τ = σ)
    (hess : ∀ H : Φ.obj X ⟶ Φ.obj X', ∃ F, Nonempty (Φ.map F ≅ H)) :
    (Φ.mapFunctor X X').IsEquivalence :=
  have : (Φ.mapFunctor X X').Faithful := ⟨fun h => hinj _ _ h⟩
  have : (Φ.mapFunctor X X').Full := ⟨fun σ => hfull σ⟩
  have : (Φ.mapFunctor X X').EssSurj := ⟨hess⟩
  { }

end TensorCat.Gauging
