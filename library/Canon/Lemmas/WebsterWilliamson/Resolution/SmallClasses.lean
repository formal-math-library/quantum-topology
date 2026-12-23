import Canon.Lemmas.CategoryTheory.Abelian.ExtExactFunctor
import Canon.Lemmas.EtaleDuality.Engine.Vanishing
import Canon.Lemmas.EtaleDuality.Noetherian.FreeSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.SmallExtensions
import Canon.Lemmas.WebsterWilliamson.Resolution.YonedaSection
import Canon.Lemmas.WeightDuality.InverseImage

/-!
# Classes of sheaves on a quotient stack and on small étale sites

The classes of a sheaf on a quotient stack on an affine étale scheme `d` over an affine scheme `p`
over the stack are the classes of its restriction to the small étale site of `p`.

## Main definitions

* `WebsterWilliamson.Resolution.smallUnit p d`: the universal map from the free sheaf of `d`.

## Main results

* `WebsterWilliamson.Resolution.bijective_smallUnit_comp`
-/

universe w w'

open CategoryTheory Limits Opposite AlgebraicGeometry Abelian WeightDuality EtaleDuality

noncomputable section

namespace WebsterWilliamson.Resolution

open QuotientStack LisseEtale

/-- The free sheaf of an object of the lisse-étale site. -/
abbrev lisseFree {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
    [Algebra.IsSeparable k F] (R : Type) [CommRing R] (q : LisseEtale S F) :
    Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  (CategoryTheory.freeSheaf (lisseEtaleTopology S F) R).obj (yoneda.obj q)

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (p : LisseEtale S F)

/-- The restriction of injective sheaves to small étale sites is injective. -/
instance [IsAlgClosure k F] : (lisseToSmall p R).PreservesInjectiveObjects := by
  let E := Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  have adj : E.inverse ⋙ smallExtension R p ⊣ lisseToSmall p R :=
    E.symm.toAdjunction.comp ((smallToLisse p).sheafAdjunctionContinuous _ _ _)
  have : PreservesFiniteLimits (E.inverse ⋙ smallExtension R p) := inferInstance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

variable {p}

variable (R) in
/-- The map from the free sheaf of an affine étale scheme over `p` that is given by the universal
section over this scheme. -/
def smallUnit (d : p.spectrum.AffineEtale) :
    EtaleDuality.freeSheaf R ((Scheme.AffineEtale.Spec _).obj d) ⟶
      (lisseToSmall p R).obj (lisseFree R ((smallToLisse p).obj d)) :=
  sectionHom ((affineSection (smallSheaf p _) d).hom (yonedaSection _ _ _))

theorem smallUnit_comp_map_app (d : p.spectrum.AffineEtale)
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (g : lisseFree R ((smallToLisse p).obj d) ⟶ V) :
    (smallUnit R d ≫ (lisseToSmall p R).map g).hom.app _ (freeSection _) =
      (affineSection (smallSheaf p V) d).hom (g.hom.app _ (yonedaSection _ _ _)) := by
  let E := Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  let φ := (siteRestriction (Scheme.AffineEtale.topology p.spectrum) _ (smallToLisse p) R).map g
  have h₁ : (smallUnit R d).hom.app _ (freeSection _) = _ := sectionHom_app_freeSection _
  have h₂ := congr(($(E.unitIso.hom.naturality φ)).hom.app (op d) (yonedaSection _ R _))
  exact (congrArg (((lisseToSmall p R).map g).hom.app _) h₁).trans h₂.symm

/-- The maps from the free sheaf of an affine étale scheme over `p` to a sheaf are the maps from the
free sheaf on the small étale site. -/
theorem bijective_smallUnit_comp_map (d : p.spectrum.AffineEtale)
    (V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) :
    Function.Bijective fun g : lisseFree R ((smallToLisse p).obj d) ⟶ V ↦
      smallUnit R d ≫ (lisseToSmall p R).map g := by
  let a := affineSection (smallSheaf p V) d
  have ha := ConcreteCategory.bijective_of_isIso a.hom
  have hy := bijective_app_yonedaSection (R := R) ((smallToLisse p).obj d) V
  refine ⟨fun g g' h ↦ hy.1 (ha.1 ((smallUnit_comp_map_app d g).symm.trans
    ((congrArg (fun f ↦ f.hom.app _ (freeSection _)) h).trans (smallUnit_comp_map_app d g')))),
      fun f ↦ ?_⟩
  · obtain ⟨s, hs⟩ := ha.2 (f.hom.app _ (freeSection _))
    obtain ⟨g, rfl⟩ := hy.2 s
    exact ⟨g, freeSheaf_hom_ext ((smallUnit_comp_map_app d g).trans hs)⟩

variable [IsAlgClosure k F] [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  [HasExt.{w'} (EtaleSheaf R p.spectrum)]

/-- The classes of a sheaf on an affine étale scheme over `p` are the classes of its restriction to
the small étale site of `p`. -/
theorem bijective_smallUnit_comp (d : p.spectrum.AffineEtale)
    (V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) (n : ℕ) :
    Function.Bijective fun x : Ext (lisseFree R ((smallToLisse p).obj d)) V n ↦
      (Ext.mk₀ (smallUnit R d)).comp (x.mapExactFunctor (lisseToSmall p R)) (zero_add n) :=
  bijective_precomp_mapExtAddHom (lisseToSmall p R) (bijective_smallUnit_comp_map d)
    (fun I _ _ x ↦ have := (lisseToSmall p R).injective_obj I; x.eq_zero_of_injective) V n

end WebsterWilliamson.Resolution
