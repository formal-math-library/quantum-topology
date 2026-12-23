import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity

/-!
# Unitors and associators for composites of central algebras

Composites of central algebras are only given up to equivalence. We say when a central algebra is
a composite with an identity in the canonical way, and when two ways of forming a triple composite
are matched by the associativity of the products.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebraComposition

/-- The composite of the identity of `A` with `C` is `C` in the canonical way: the projection
restricts to the identity on `C` and to the central functor on `A`.


-/
def IsLeftUnitor {C : CentralAlgebra A B}
    (γ : CentralAlgebraComposition (CentralAlgebra.id A) C C) : Prop :=
  ∃ (ι : inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ γ.proj ≅ 𝟭 C.carrier)
    (_ : NatTrans.IsMonoidal ι.hom),
    (∀ a : A.carrier,
      γ.middle.hom.app a ≫ ι.hom.app ((C.central.left.obj a).1) = γ.leftIso.inv.app a) ∧
    ∀ b : B.carrier, γ.rightIso.hom.app b ≫ ι.hom.app ((C.central.right.obj b).1) = 𝟙 _

/-- The composite of `C` with the identity of `B` is `C` in the canonical way: the projection
restricts to the identity on `C` and to the central functor on `B`.


-/
def IsRightUnitor {C : CentralAlgebra A B}
    (γ : CentralAlgebraComposition C (CentralAlgebra.id B) C) : Prop :=
  ∃ (ι : inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ γ.proj ≅ 𝟭 C.carrier)
    (_ : NatTrans.IsMonoidal ι.hom),
    (∀ b : B.carrier,
      γ.middle.hom.app b = ι.hom.app ((C.central.right.obj b).1) ≫ γ.rightIso.hom.app b) ∧
    ∀ a : A.carrier, γ.leftIso.hom.app a ≫ ι.hom.app ((C.central.left.obj a).1) = 𝟙 _

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}

/-- The isomorphisms `α` between the two ways of projecting triples to `T` are natural, monoidal,
and compatible with the outer central structures and with both middle isomorphisms.


-/
structure IsAssociativity (γP : CentralAlgebraComposition C D P)
    (γT : CentralAlgebraComposition P G T) (γQ : CentralAlgebraComposition D G Q)
    (γT' : CentralAlgebraComposition C Q T)
    (α : ∀ (c : C.carrier) (d : D.carrier) (g : G.carrier),
      γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))) : Prop where
  naturality {c c' : C.carrier} (f₁ : c ⟶ c') {d d' : D.carrier} (f₂ : d ⟶ d') {g g' : G.carrier}
      (f₃ : g ⟶ g') :
    γT.proj.map (γP.proj.map (f₁ ×ₘ f₂) ×ₘ f₃) ≫ (α c' d' g').hom =
      (α c d g).hom ≫ γT'.proj.map (f₁ ×ₘ γQ.proj.map (f₂ ×ₘ f₃))
  tensor (c c' : C.carrier) (d d' : D.carrier) (g g' : G.carrier) :
    μ γT.proj (γP.proj.obj (c, d), g) (γP.proj.obj (c', d'), g') ≫
        γT.proj.map (μ γP.proj (c, d) (c', d') ×ₘ 𝟙 (g ⊗ g')) ≫
          (α (c ⊗ c') (d ⊗ d') (g ⊗ g')).hom =
      ((α c d g).hom ⊗ₘ (α c' d' g').hom) ≫
        μ γT'.proj (c, γQ.proj.obj (d, g)) (c', γQ.proj.obj (d', g')) ≫
          γT'.proj.map (𝟙 (c ⊗ c') ×ₘ μ γQ.proj (d, g) (d', g'))
  unit :
    ε γT.proj ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 (𝟙_ G.carrier)) ≫ (α _ _ _).hom =
      ε γT'.proj ≫ γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε γQ.proj)
  leftIso (a : A.carrier) :
    γT.leftIso.hom.app a ≫ γT.proj.map (γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
        (α _ _ _).hom =
      γT'.leftIso.hom.app a ≫ γT'.proj.map (𝟙 (C.central.left.obj a).1 ×ₘ ε γQ.proj)
  rightIso (x : F.carrier) :
    γT.rightIso.hom.app x ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 (G.central.right.obj x).1) ≫
        (α _ _ _).hom =
      γT'.rightIso.hom.app x ≫ γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x)
  middle_fst (b : B.carrier) :
    γT.proj.map (γP.middle.hom.app b ×ₘ 𝟙 (𝟙_ G.carrier)) ≫ (α _ _ _).hom =
      (α _ _ _).hom ≫ γT'.proj.map (𝟙 (C.central.right.obj b).1 ×ₘ η γQ.proj) ≫
        γT'.middle.hom.app b ≫ γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b)
  middle_snd (e : E.carrier) :
    γT.proj.map (γP.rightIso.hom.app e ×ₘ 𝟙 (𝟙_ G.carrier)) ≫ (α _ _ _).hom ≫
        γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.middle.hom.app e) =
      γT.middle.hom.app e ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 (G.central.left.obj e).1) ≫
        (α _ _ _).hom

/-- The two ways of forming the composite of `C`, `D` and `G` in `T` are matched by
associativity: some natural monoidal isomorphisms between the two projections of triples carry
each structure to the other.


-/
def AreAssociated (γP : CentralAlgebraComposition C D P)
    (γT : CentralAlgebraComposition P G T) (γQ : CentralAlgebraComposition D G Q)
    (γT' : CentralAlgebraComposition C Q T) : Prop :=
  ∃ α, IsAssociativity γP γT γQ γT' α

end CentralAlgebraComposition

end Canon
