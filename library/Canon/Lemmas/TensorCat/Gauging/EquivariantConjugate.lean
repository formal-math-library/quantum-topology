/-
Equivariantizations of conjugate equivariant functors.
-/
import Canon.Lemmas.TensorCat.Gauging.CrossedFunctor

/-!
# Conjugating an equivariant functor by equivalences

Let `Φ : C ⥤ M`, `K : M ⥤ M'` be equivariant monoidal functors and `E : C' ≌ M'` an equivariant
monoidal equivalence, and let functors `W`, `W'` into the equivariant objects of `M` and `M'`
agree with those of `Φ` and `E`, `H` being a functor between the sources with `H ⋙ W' ≅ W ⋙ K`.
Then the equivariantization of `Φ ⋙ K ⋙ E⁻¹` is `H`, by a monoidal isomorphism.

## Main definitions

* `TensorCat.Equivariant.conjugateComparison`: the isomorphisms of `Φ ⋙ K ⋙ E⁻¹`.
* `TensorCat.Equivariant.conjugateIso`: the isomorphism with `H`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace TensorCat.Equivariant

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]
  {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
  {M' : Type u₄} [Category.{v₄} M'] [MonoidalCategory M']
  {a : GroupAction G C} {b : GroupAction G M} {a' : GroupAction G C'} {b' : GroupAction G M'}
  {Φ : C ⥤ M} {eΦ : ∀ g : G, a.F g ⋙ Φ ≅ Φ ⋙ b.F g}
  {K : M ⥤ M'} {eK : ∀ g : G, b.F g ⋙ K ≅ K ⋙ b'.F g}
  {E : C' ≌ M'} {eE : ∀ g : G, a'.F g ⋙ E.functor ≅ E.functor ⋙ b'.F g}

/-- The isomorphisms of `Φ ⋙ K ⋙ E⁻¹`. -/
def conjugateComparison (eΦ : ∀ g : G, a.F g ⋙ Φ ≅ Φ ⋙ b.F g)
    (eK : ∀ g : G, b.F g ⋙ K ≅ K ⋙ b'.F g)
    (eE : ∀ g : G, a'.F g ⋙ E.functor ≅ E.functor ⋙ b'.F g) (g : G) :
    a.F g ⋙ ((Φ ⋙ K) ⋙ E.inverse) ≅ ((Φ ⋙ K) ⋙ E.inverse) ⋙ a'.F g :=
  compComparison (compComparison eΦ eK) (inverseComparison E eE) g

/-- The composite `Φ ⋙ K ⋙ E⁻¹` is equivariant. -/
theorem CompatibleWithγ.conjugate (hΦ : CompatibleWithγ Φ eΦ) (hK : CompatibleWithγ K eK)
    (hE : CompatibleWithγ E.functor eE) :
    CompatibleWithγ ((Φ ⋙ K) ⋙ E.inverse) (conjugateComparison eΦ eK eE) :=
  (hΦ.comp hK).comp hE.inverse

variable (hΦ : CompatibleWithγ Φ eΦ) (hK : CompatibleWithγ K eK)
  (hE : CompatibleWithγ E.functor eE)

/-- The unit of an equivariant equivalence on equivariant objects. -/
def mapUnitNatIso :
    mapFunctor (compatibleWithγ_id (T := a')) ≅ mapFunctor (hE.comp hE.inverse) :=
  NatIso.ofComponents
    (fun X => isoMk (X := mapObj (compatibleWithγ_id (T := a')) X)
      (Y := mapObj (hE.comp hE.inverse) X) (E.unitIso.app X.obj)
      (isHom_app compatibleWithγ_id (hE.comp hE.inverse) (compatibleWithAction_unit E eE) X))
    fun f => hom_ext (E.unit.naturality f.1)

/-- An equivariant equivalence followed by its inverse gives the identity on equivariant
objects. -/
def mapFunctorUnitIso :
    mapFunctor hE ⋙ mapFunctor hE.inverse ≅ 𝟭 (Equivariant a') :=
  (mapFunctorComp hE hE.inverse).symm ≪≫
    (mapUnitNatIso hE).symm ≪≫ mapFunctorId

variable {W : Equivariant a ⥤ Equivariant b} {W' : Equivariant a' ⥤ Equivariant b'}
  {H : Equivariant a ⥤ Equivariant a'}
  (i : mapFunctor hΦ ≅ W) (i' : mapFunctor hE ≅ W')
  (j : H ⋙ W' ≅ W ⋙ mapFunctor hK)

/-- The equivariantization of `Φ ⋙ K ⋙ E⁻¹` is `H`. -/
def conjugateIso : mapFunctor (CompatibleWithγ.conjugate hΦ hK hE) ≅ H :=
  mapFunctorComp (hΦ.comp hK) hE.inverse ≪≫
    Functor.isoWhiskerRight (mapFunctorComp hΦ hK ≪≫ Functor.isoWhiskerRight i (mapFunctor hK) ≪≫
      j.symm ≪≫ Functor.isoWhiskerLeft H i'.symm) (mapFunctor hE.inverse) ≪≫
    Functor.associator H (mapFunctor hE) (mapFunctor hE.inverse) ≪≫
    Functor.isoWhiskerLeft H (mapFunctorUnitIso hE) ≪≫ H.rightUnitor

variable [Φ.Monoidal] [∀ g, NatTrans.IsMonoidal (eΦ g).hom] [K.Monoidal]
  [∀ g, NatTrans.IsMonoidal (eK g).hom] [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal]
  [∀ g, NatTrans.IsMonoidal (eE g).hom]

/-- An equivariant monoidal equivalence followed by its inverse is monoidally the identity on
equivariant objects. -/
theorem isMonoidal_mapFunctorUnitIso : NatTrans.IsMonoidal (mapFunctorUnitIso hE).hom := by
  have := mapFunctorComp_isMonoidal hE hE.inverse
  have := mapFunctorId_isMonoidal (T := a')
  have : NatTrans.IsMonoidal (mapUnitNatIso hE).hom :=
    mapNatTrans_isMonoidal compatibleWithγ_id (hE.comp hE.inverse)
      (compatibleWithAction_unit E eE)
  dsimp only [mapFunctorUnitIso, Iso.trans_hom, Iso.symm_hom]
  infer_instance

variable [W.Monoidal] [W'.Monoidal] [H.Monoidal] [NatTrans.IsMonoidal i.hom]
  [NatTrans.IsMonoidal i'.hom] [NatTrans.IsMonoidal j.hom]

/-- The isomorphism with `H` is monoidal. -/
theorem isMonoidal_conjugateIso :
    letI : ∀ g, NatTrans.IsMonoidal (conjugateComparison eΦ eK eE g).hom := fun g =>
      compComparison_isMonoidal (e := compComparison eΦ eK) (e' := inverseComparison E eE) g
    NatTrans.IsMonoidal (conjugateIso hΦ hK hE i i' j).hom := by
  have := mapFunctorComp_isMonoidal (hΦ.comp hK) hE.inverse
  have := mapFunctorComp_isMonoidal hΦ hK
  have := isMonoidal_mapFunctorUnitIso (hE := hE)
  change NatTrans.IsMonoidal ((mapFunctorComp (hΦ.comp hK) hE.inverse).hom ≫
    Functor.whiskerRight ((mapFunctorComp hΦ hK).hom ≫ Functor.whiskerRight i.hom (mapFunctor hK) ≫
      j.inv ≫ Functor.whiskerLeft H i'.inv) (mapFunctor hE.inverse) ≫
    (Functor.associator H (mapFunctor hE) (mapFunctor hE.inverse)).hom ≫
    Functor.whiskerLeft H (mapFunctorUnitIso hE).hom ≫ H.rightUnitor.hom)
  infer_instance

end TensorCat.Equivariant
