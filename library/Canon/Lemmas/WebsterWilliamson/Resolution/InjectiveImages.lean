import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.WebsterWilliamson.Resolution.SmallClasses

/-!
# Inverse images of injective sheaves on quotient stacks

The restriction of the inverse image of a sheaf under a smooth map to the small étale site of a
scheme is the restriction of the sheaf. So the inverse images of injective sheaves have no higher
cohomology on schemes.

## Main results

* `WebsterWilliamson.Resolution.ext_sheafInverseImage_eq_zero`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Abelian WeightDuality EtaleDuality

noncomputable section

universe w

namespace WebsterWilliamson.Resolution

open QuotientStack LisseEtale FurtherNotions.WebsterWilliamson

/-- A class is zero, if its inverse image under an isomorphism is. -/
theorem eq_zero_of_mk₀_comp_eq_zero {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A]
    {T T' V : A} (i : T' ⟶ T) [IsIso i] {n : ℕ} {x : Ext T V n}
    (h : (Ext.mk₀ i).comp x (zero_add n) = 0) : x = 0 := by
  have h' := congrArg ((Ext.mk₀ (inv i)).comp · (zero_add n)) h
  simpa using h'

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) (p : LisseEtale S F)

/-- An étale scheme over `p`, as an étale scheme over the image of `p` under a smooth map. -/
def smallMapHom (U : p.spectrum.AffineEtale) : (lisseMap F hφ).obj ((smallToLisse p).obj U) ⟶
      (smallToLisse ((lisseMap F hφ).obj p)).obj U :=
  .mk (p := (lisseMap F hφ).obj ((smallToLisse p).obj U))
    (q := (smallToLisse ((lisseMap F hφ).obj p)).obj U) (.id k ((smallToLisse p).obj U).ring)
    rfl 1 ((one_smul _ _).trans
      ((φ.onPoints_mapPoint (LisseEtale.Hom.algHom ((ofSmall p).obj U).hom) p.point).trans
        (mapPoint_id _).symm))

instance (U : p.spectrum.AffineEtale) : IsIso (smallMapHom hφ p U) :=
  isIso_of_bijective _ Function.bijective_id

theorem smallMapHom_naturality {U V : p.spectrum.AffineEtale} (g : U ⟶ V) :
    (lisseMap F hφ).map ((smallToLisse p).map g) ≫ smallMapHom hφ p V =
      smallMapHom hφ p U ≫ (smallToLisse ((lisseMap F hφ).obj p)).map g :=
  Hom.ext rfl <|
    ((congrArg (· * _) (map_one _)).trans ((one_mul _).trans (map_one (φ.onGroup _)))).trans
      ((mul_one _).trans (map_one _)).symm

variable {R : Type} [CommRing R]

/-- The restriction of the inverse image of a sheaf to a small étale site is the restriction of the
sheaf. -/
def smallSheafIso (V : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)) :
    smallSheaf ((lisseMap F hφ).obj p) V ≅ smallSheaf p ((Weil.sheafInverseImage F hφ R).obj V) :=
  (fullyFaithfulSheafToPresheaf (Scheme.AffineEtale.topology p.spectrum) _).preimageIso
    (NatIso.ofComponents (fun U ↦ V.obj.mapIso (asIso (smallMapHom hφ p U.unop)).op) fun {U U'} f ↦
      (V.obj.map_comp ((smallToLisse ((lisseMap F hφ).obj p)).map f.unop).op
        (smallMapHom hφ p U'.unop).op).symm.trans ((congrArg (fun g ↦ V.obj.map g.op)
        (smallMapHom_naturality hφ p f.unop).symm).trans
          (V.obj.map_comp (smallMapHom hφ p U.unop).op
            ((lisseMap F hφ).map ((smallToLisse p).map f.unop)).op)))

variable [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  [∀ p : LisseEtale S F, (lisseToSmall p R).PreservesInjectiveObjects]

variable {p} in
/-- A sheaf whose restriction to the small étale site of `p` is injective has no classes on `p`. -/
theorem ext_lisseFree_eq_zero_of_injective {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (h : Injective ((lisseToSmall p R).obj V)) {n : ℕ} (x : Ext (lisseFree R p) V (n + 1)) :
    x = 0 := by
  have := HasExt.standard (EtaleSheaf R p.spectrum)
  obtain ⟨U, ⟨i⟩⟩ := exists_iso_ofSmall (Y := Over.mk (𝟙 p)) LisseEtale.IsEtale.id
  let f := (CategoryTheory.freeSheaf (lisseEtaleTopology S F) R).map
    (yoneda.map ((Over.forget p).map i.inv))
  refine eq_zero_of_mk₀_comp_eq_zero f ((bijective_precomp_mapExtAddHom (lisseToSmall p R)
    (bijective_smallUnit_comp_map U) (fun I _ _ x ↦ ?_) V (n + 1)).1 ?_)
  · have := (lisseToSmall p R).injective_obj I
    exact x.eq_zero_of_injective
  · exact (Ext.eq_zero_of_injective _).trans (Ext.eq_zero_of_injective _).symm

/-- The inverse images of injective sheaves under a smooth map have no higher cohomology. -/
theorem ext_sheafInverseImage_eq_zero
    [∀ p : LisseEtale T F, (lisseToSmall p R).PreservesInjectiveObjects]
    (I : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)) [Injective I] {n : ℕ}
    (x : Ext (lisseFree R p) ((Weil.sheafInverseImage F hφ R).obj I) (n + 1)) : x = 0 :=
  ext_lisseFree_eq_zero_of_injective (Injective.of_iso
    ((Scheme.AffineEtale.sheafEquiv p.spectrum _).functor.mapIso (smallSheafIso hφ p I))
      ((lisseToSmall ((lisseMap F hφ).obj p) R).injective_obj I)) x

end WebsterWilliamson.Resolution
