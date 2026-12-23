import Canon.Other.Proofs.Lemmas.AlgebraicGroup.Powers

/-!
# Monodromy data on functors out of representations

A monodromy datum for a group `Γ` on a functor `F` out of the representations of a group functor
`G` lets a finite family of elements of `Γ` act on the value of `F` at the diagonal restriction of
a representation of the power of `G`, one element for each factor, compatibly with maps of index
types. The datum of a cocone on the disc algebra of `G` over a space is of this form, with `Γ`
the fundamental group: the points of a finite family move along loops.
-/

open CategoryTheory

noncomputable section

namespace Canon

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {E : Type w}
  [Category.{v} E]

/-- An action of the finite powers of `Γ` on the diagonal restrictions followed by `F`, compatible
with maps of index types. -/
structure RepMonodromy (Γ : Type u) [Group Γ] (F : AlgebraicRep G ⥤ E) where
  /-- The action of a family of elements, one for each index. -/
  hom (I : Type u) [Finite I] : (I → Γ) →* Aut (restrict (powerDiag G I) ⋙ F)
  /-- Families pulled back along a map of index types act on the pulled back representation. -/
  hom_comp {I J : Type u} [Finite I] [Finite J] (f : I → J) (δ : J → Γ)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (hom I (δ ∘ f)).hom.app W = (hom J δ).hom.app ((restrict (groupFunctorPiMap G f)).obj W)

namespace RepMonodromy

variable {Γ : Type u} [Group Γ] {F F' : AlgebraicRep G ⥤ E}

/-- A transformation commutes with two monodromy data if it intertwines all their actions. -/
def Intertwines (θ : RepMonodromy Γ F) (θ' : RepMonodromy Γ F') (e : F ⟶ F') : Prop :=
  ∀ (I : Type u) [Finite I] (γ : I → Γ) (W : AlgebraicRep (groupFunctorPi k G I)),
    (θ.hom I γ).hom.app W ≫ e.app ((restrict (powerDiag G I)).obj W) =
      e.app ((restrict (powerDiag G I)).obj W) ≫ (θ'.hom I γ).hom.app W

end RepMonodromy

end Canon

end
