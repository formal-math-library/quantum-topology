/-
Bimodules with a marked element that are companions of isomorphisms of algebras.
-/
import Canon.Lemmas.Morita.NameStructure
import Canon.Morita.AlgTransport
import Canon.Morita.StructureCells

/-!
# Marked companions

A bimodule with a single named generator that is a companion of an isomorphism of algebras, by an
isomorphism carrying the generator to `1`, is described by that isomorphism alone: composites and
tensor products of such bimodules are of the same kind, and two of them along equal isomorphisms
of algebras are isomorphic by a unique map that carries generator to generator.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct CategoryTheory.Prod

noncomputable section

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C A' B' : Alg2.{u} k}

/-- A bimodule with a single name that is a companion of an isomorphism of algebras. -/
class CompanionRep (M : A ⟶ B) [Names M] [Unique (Names.Name M)] where
  /-- The isomorphism of algebras. -/
  equiv : A.carrier ≃ₐ[k] B.carrier
  /-- The isomorphism with the companion. -/
  iso : M ≅ companion equiv
  iso_gen : iso.hom (Names.gen default) = (1 : A.carrier)

@[reducible]
instance namesCompanion (e : A.carrier ≃ₐ[k] B.carrier) : Names (companion e) :=
  Names.marked (1 : A.carrier) fun x => ⟨x, @mul_one A.carrier _ x⟩

instance unique_nameCompanion (e : A.carrier ≃ₐ[k] B.carrier) :
    Unique (Names.Name (companion e)) :=
  inferInstanceAs (Unique PUnit)

instance nameIsoTransportUnit (e : A.carrier ≃ₐ[k] B.carrier) : NameIso (transportUnit e) :=
  NameIso.ofMarked _ (Preserves.transportUnit e).map_base

instance nameIsoTransportCounit (e : A.carrier ≃ₐ[k] B.carrier) : NameIso (transportCounit e) :=
  NameIso.ofMarked _ (Preserves.transportCounit e).map_base

instance companionRepCompanion (e : A.carrier ≃ₐ[k] B.carrier) : CompanionRep (companion e) where
  equiv := e
  iso := Iso.refl _
  iso_gen := rfl

instance companionRepId (A : Alg2.{u} k) : CompanionRep (𝟙 A) where
  equiv := AlgEquiv.refl
  iso := idIsoCompanionRefl A
  iso_gen := rfl

instance companionRepComp (M : A ⟶ B) (N : B ⟶ C) [Names M] [Names N]
    [Unique (Names.Name M)] [Unique (Names.Name N)] [CompanionRep M] [CompanionRep N] :
    CompanionRep (M ≫ N) where
  equiv := (CompanionRep.equiv M).trans (CompanionRep.equiv N)
  iso := whiskerRightIso CompanionRep.iso N ≪≫ whiskerLeftIso _ CompanionRep.iso ≪≫
    companionComp _ _
  iso_gen := by
    show (companionComp (CompanionRep.equiv M) (CompanionRep.equiv N)).hom
      ((_ ◁ (CompanionRep.iso (M := N)).hom)
      (((CompanionRep.iso (M := M)).hom ▷ N) (tmul M.str N.str (Names.gen default)
        (Names.gen default)))) = _
    rw [whiskerRight_tmul, whiskerLeft_tmul, CompanionRep.iso_gen, CompanionRep.iso_gen]
    exact (congrArg (HMul.hMul (1 : A.carrier)) (map_one (CompanionRep.equiv M).symm)).trans
      (@mul_one A.carrier _ 1)

instance companionRepTensor (M : A ⟶ B) (M' : A' ⟶ B') [Names M] [Names M']
    [Unique (Names.Name M)] [Unique (Names.Name M')] [CompanionRep M] [CompanionRep M'] :
    CompanionRep ((tensor k).map (M ×ₘ M')) where
  equiv := Algebra.TensorProduct.congr (CompanionRep.equiv M) (CompanionRep.equiv M')
  iso := (tensor k).map₂Iso (CategoryTheory.Iso.prod CompanionRep.iso CompanionRep.iso) ≪≫
    BimoduleCat.isoMk (LinearEquiv.refl k (A.carrier ⊗[k] A'.carrier))
      (companionTensor_isHom (CompanionRep.equiv M) (CompanionRep.equiv M'))
  iso_gen := (congrArg₂ (fun (x : A.carrier) (y : A'.carrier) => x ⊗ₜ[k] y) CompanionRep.iso_gen
    CompanionRep.iso_gen).trans Algebra.TensorProduct.one_def.symm

/-- A marked bimodule with a right action through `e` on a free generator is a companion. -/
@[reducible]
def CompanionRep.ofIso {M : A ⟶ B} [Names M] [Unique (Names.Name M)]
    (e : A.carrier ≃ₐ[k] B.carrier) (θ : M ≅ companion e)
    (h : θ.hom (Names.gen default) = (1 : A.carrier)) : CompanionRep M :=
  ⟨e, θ, h⟩

/-- The cell between two marked companions of equal isomorphisms of algebras. -/
def markedCell {M N : A ⟶ B} [Names M] [Names N] [Unique (Names.Name M)]
    [Unique (Names.Name N)] [CompanionRep M] [CompanionRep N]
    (h : CompanionRep.equiv M = CompanionRep.equiv N) : M ≅ N :=
  CompanionRep.iso ≪≫ eqToIso (congrArg companion h) ≪≫ CompanionRep.iso.symm

theorem markedCell_gen {M N : A ⟶ B} [Names M] [Names N] [Unique (Names.Name M)]
    [Unique (Names.Name N)] [CompanionRep M] [CompanionRep N]
    (h : CompanionRep.equiv M = CompanionRep.equiv N) :
    (markedCell h).hom (Names.gen default) = Names.gen default := by
  have key : ∀ {e e' : A.carrier ≃ₐ[k] B.carrier} (p : e = e'),
      (eqToIso (congrArg companion p)).hom (1 : A.carrier) = (1 : A.carrier) := by
    rintro e e' rfl
    rfl
  show (CompanionRep.iso (M := N)).inv ((eqToIso (congrArg companion h)).hom
    ((CompanionRep.iso (M := M)).hom (Names.gen default))) = _
  rw [CompanionRep.iso_gen, key h,
    ← CompanionRep.iso_gen (M := N)]
  exact hom_inv_apply _ _

instance nameIsoMarkedCell {M N : A ⟶ B} [Names M] [Names N] [Unique (Names.Name M)]
    [Unique (Names.Name N)] [CompanionRep M] [CompanionRep N]
    (h : CompanionRep.equiv M = CompanionRep.equiv N) : NameIso (markedCell h) :=
  NameIso.ofMarked _ (markedCell_gen h)

end Alg2

end Morita
