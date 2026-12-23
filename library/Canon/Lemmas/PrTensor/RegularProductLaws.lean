/-
The laws of a product of central algebras for the regular central algebras of a Deligne–Kelly
product of braided tensor categories, with the inverse tensorator as the isomorphism of
central functors.
-/
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.RegularFunctorLaws

/-!
# The product of regular central algebras: the laws

* `PrTensorLemmas.regularProduct PX`, `PrTensorLemmas.regularCentralIso PX p p'`: for a
  presentation `PX` of the braided tensor category `XX` as `X ⊠ X'`, the presentation of the
  tensor category of the regular central algebra of `XX` as a product, and the inverse
  tensorator of `PX` between the central functors.
* `PrTensorLemmas.regularCentralIso_naturality`, `regularCentralIso_tensor`,
  `regularCentralIso_unit`, `regularCentralIso_halfBraiding`: the four laws for
  `regularCentralIso PX`, from the laws for a monoidal functor of two variables between
  plain braided monoidal categories.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section Laws

variable {k : Type u} [Field k] {X X' XX : BrTensCat k} (PX : BrTensCat.Product X X' XX)

/-- A presentation of the braided tensor category `XX` as `X ⊠ X'`, as a presentation of
the tensor category of the regular central algebra of `XX` as the product of those of `X`
and `X'`: the same functor with the same monoidal structure. -/
noncomputable def regularProduct :
    TensCat.Product (regularCentralAlg X).toTensCat (regularCentralAlg X').toTensCat
      (regularCentralAlg XX).toTensCat where
  functor := PX.functor
  monoidal := PX.monoidal
  isDeligneKellyProduct := PX.isDeligneKellyProduct

/-- The inverse tensorator `(x ⊗ y) ⊠ (x' ⊗ y') ≅ (x ⊠ x') ⊗ (y ⊠ y')` of a presentation
`PX` of `XX` as `X ⊠ X'`, as an isomorphism from the product of the regular central
functors of `X` and `X'` to the regular central functor of `XX`. -/
noncomputable def regularCentralIso (p : X.carrier × X.bop.carrier)
    (p' : X'.carrier × X'.bop.carrier) :
    (regularProduct PX).functor.obj (((regularCentralAlg X).functor.obj p).1,
        ((regularCentralAlg X').functor.obj p').1) ≅
      ((regularCentralAlg XX).functor.obj
        (PX.functor.obj (p.1, p'.1), PX.functor.obj (p.2, p'.2))).1 :=
  (Functor.Monoidal.μIso PX.functor (p.1, p'.1) (p.2, p'.2)).symm

/-- The isomorphisms `regularCentralIso PX` are natural in both pairs. -/
theorem regularCentralIso_naturality {p q : X.carrier × X.bop.carrier}
    {p' q' : X'.carrier × X'.bop.carrier} (f : p ⟶ q) (f' : p' ⟶ q') :
    (regularProduct PX).functor.map (Prod.mkHom ((regularCentralAlg X).functor.map f).f
          ((regularCentralAlg X').functor.map f').f) ≫
        (regularCentralIso PX q q').hom =
      (regularCentralIso PX p p').hom ≫
        ((regularCentralAlg XX).functor.map (Prod.mkHom (PX.functor.map (Prod.mkHom f.1 f'.1))
          (PX.functor.map (Prod.mkHom f.2 f'.2)))).f :=
  map_regularFunctor_map_comp_δ PX.functor f f'

/-- The isomorphisms `regularCentralIso PX` are compatible with the tensorators of the
three regular central functors and of the presentation `PX`. -/
theorem regularCentralIso_tensor (p q : X.carrier × X.bop.carrier)
    (p' q' : X'.carrier × X'.bop.carrier) :
    μ (regularProduct PX).functor (((regularCentralAlg X).functor.obj p).1,
            ((regularCentralAlg X').functor.obj p').1)
          (((regularCentralAlg X).functor.obj q).1,
            ((regularCentralAlg X').functor.obj q').1) ≫
        (regularProduct PX).functor.map (Prod.mkHom (μ (regularCentralAlg X).functor p q).f
            (μ (regularCentralAlg X').functor p' q').f) ≫
          (regularCentralIso PX (p ⊗ q) (p' ⊗ q')).hom =
      ((regularCentralIso PX p p').hom ⊗ₘ (regularCentralIso PX q q').hom) ≫
        (μ (regularCentralAlg XX).functor
            (PX.functor.obj (p.1, p'.1), PX.functor.obj (p.2, p'.2))
            (PX.functor.obj (q.1, q'.1), PX.functor.obj (q.2, q'.2))).f ≫
          ((regularCentralAlg XX).functor.map
            (Prod.mkHom (μ PX.functor (p.1, p'.1) (q.1, q'.1))
              (μ PX.functor (p.2, p'.2) (q.2, q'.2)))).f :=
  μ_comp_map_regularFunctor_μ_comp_δ PX.isProdBraided p q p' q'

/-- The isomorphism `regularCentralIso PX` at the unit objects is compatible with the unit
maps of the three regular central functors and of the presentation `PX`. -/
theorem regularCentralIso_unit :
    ε (regularProduct PX).functor ≫
        (regularProduct PX).functor.map (Prod.mkHom (ε (regularCentralAlg X).functor).f
            (ε (regularCentralAlg X').functor).f) ≫
          (regularCentralIso PX (𝟙_ (X.carrier × X.bop.carrier))
            (𝟙_ (X'.carrier × X'.bop.carrier))).hom =
      (ε (regularCentralAlg XX).functor).f ≫
        ((regularCentralAlg XX).functor.map (Prod.mkHom (ε PX.functor) (ε PX.functor))).f :=
  ε_comp_map_regularFunctor_ε_comp_δ PX.functor

/-- Under `regularCentralIso PX`, the half-braiding of the regular central functor of `XX`
at `(x ⊠ x', y ⊠ y')` with `c ⊠ c'` is the pair of the half-braidings of the regular
central functors of `X` at `(x, y)` with `c` and of `X'` at `(x', y')` with `c'`. -/
theorem regularCentralIso_halfBraiding (p : X.carrier × X.bop.carrier)
    (p' : X'.carrier × X'.bop.carrier) (c : (regularCentralAlg X).carrier)
    (c' : (regularCentralAlg X').carrier) :
    ((regularCentralIso PX p p').hom ▷ (regularProduct PX).functor.obj (c, c')) ≫
        (((regularCentralAlg XX).functor.obj
          (PX.functor.obj (p.1, p'.1), PX.functor.obj (p.2, p'.2))).2.β
            ((regularProduct PX).functor.obj (c, c'))).hom =
      μ (regularProduct PX).functor (((regularCentralAlg X).functor.obj p).1,
          ((regularCentralAlg X').functor.obj p').1) (c, c') ≫
        (regularProduct PX).functor.map
            (Prod.mkHom (((regularCentralAlg X).functor.obj p).2.β c).hom
              (((regularCentralAlg X').functor.obj p').2.β c').hom) ≫
          δ (regularProduct PX).functor (c, c') (((regularCentralAlg X).functor.obj p).1,
              ((regularCentralAlg X').functor.obj p').1) ≫
            ((regularProduct PX).functor.obj (c, c') ◁ (regularCentralIso PX p p').hom) :=
  δ_whiskerRight_comp_regularFunctor_β PX.isProdBraided p p' c c'

end Laws

end PrTensorLemmas
