import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.EquivariantDescent
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.UniversalComplexes
import Canon.Lemmas.WebsterWilliamson.GeneratedComplexes

/-!
# Constructible complexes on a quotient stack and equivariant complexes

Let an algebraic group `G` act on a variety `X` over a finite field. The constructible complexes of
`ℓ`-adic sheaves on the quotient stack `[X / G]` are the same as the objects of the bounded
equivariant derived category of `X`, which are complexes on the simplicial scheme `(G ^ n × X)_n`.

## Main definitions

* `WebsterWilliamson.Adic.restrictComplex S E`: the restriction to the simplicial scheme.
* `WebsterWilliamson.Adic.equivariantEquivalence S E F`: the equivalence of triangulated categories.

## Main results

* `WebsterWilliamson.Adic.generatedComplex_torsionFreeEquivariantSheaf`: generators of the
  equivariant derived category.
* `WebsterWilliamson.Adic.isEquivalence_restrictComplex`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack SimplicialEtale

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] {ℓ : ℕ}
  [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

variable {S E} in
/-- The restriction of a constructible `ℓ`-adic sheaf without torsion to the simplicial scheme. -/
theorem torsionFreeEquivariantSheaf_restrictModule {K : BaseModule S (IntegerRing E) ℓ}
    (hK : torsionFreeBaseSheaf S E K) :
    torsionFreeEquivariantSheaf S E ((restrictModule S E).obj K) :=
  (torsionFreeBaseSheaf_iff (cechModuleIso hK).symm).1 hK

instance : (torsionFreeEquivariantSheaf S E).Nonempty :=
  ObjectProperty.nonempty_of_prop
    (torsionFreeEquivariantSheaf_restrictModule (torsionFreeBaseSheaf S E).prop_arbitrary)

variable [FiniteDimensional ℚ_[ℓ] E] [NeZero (ℓ : k)]

/-- The constructible equivariant `ℓ`-adic sheaves without torsion generate the equivariant derived
category. -/
theorem generatedComplex_torsionFreeEquivariantSheaf :
    generatedComplex (torsionFreeEquivariantSheaf S E) = equivariantComplex S E := by
  obtain ⟨_, _⟩ := full_and_faithful_mapDerivedPlus_pullbackSheaf S.atlasLifts
    (lisseEtaleTopology S k) (IntegerRing E) ℓ
  let adj := (CechSite.proj S.atlasLifts).sheafAdjunctionCocontinuous
    (ModuleCat.{0} (IntegerRing E)) (cechTopology S) (lisseEtaleTopology S k)
  have := adj.right_adjoint_additive
  have := (LisseEtale.isSchemeSite S k).isClosedUnderIsomorphisms_isConstructibleSheaf
    (R := IntegerRing E)
  have := (isSchemeSite S.simplicialScheme).isClosedUnderIsomorphisms_isConstructibleSheaf
    (R := IntegerRing E)
  exact generatedComplex_eq_adicComplex (cechAdjunction S (IntegerRing E))
    (powerSystemAdjunction ℓ adj) (map_isConstructibleSheaf_eq S (IntegerRing E))
      (map_torsionFreeBaseSheaf_eq S E) (constructibleBaseComplex_eq_adicComplex S E)
        fun _ hV ↦ hasUniversalTransitions_of_isTorsionFree
          (fun _ hx ↦ (smul_eq_zero.1 hx).resolve_left (Fact.out : ℓ.Prime).ne_zero)
            (fun m ↦ (hV.1 m).2) hV.2 0

/-- The restriction of constructible complexes on a quotient stack to the simplicial scheme. -/
def restrictComplex :
    (constructibleBaseComplex S E).FullSubcategory ⥤ (equivariantComplex S E).FullSubcategory :=
  (equivariantComplex S E).lift
    ((constructibleBaseComplex S E).ι ⋙ (restrictModule S E).mapDerivedPlus) fun K ↦
      (generatedComplex_torsionFreeEquivariantSheaf S E).le _ (generatedComplex_mapDerivedPlus
        (fun _ h ↦ torsionFreeEquivariantSheaf_restrictModule h) K.property)

/-- The constructible complexes on a quotient stack `[X / G]` are the same as the objects of the
equivariant derived category of `X`. -/
instance isEquivalence_restrictComplex : (restrictComplex S E).IsEquivalence := by
  obtain ⟨_, _⟩ := full_and_faithful_mapDerivedPlus_pullbackSheaf S.atlasLifts
    (lisseEtaleTopology S k) (IntegerRing E) ℓ
  let adj := (CechSite.proj S.atlasLifts).sheafAdjunctionCocontinuous
    (ModuleCat.{0} (IntegerRing E)) (cechTopology S) (lisseEtaleTopology S k)
  have := adj.right_adjoint_additive
  have key {Q : ObjectProperty (DerivedCategory.Plus (EquivariantModule S E))}
      (h : generatedComplex (torsionFreeEquivariantSheaf S E) = Q) (h') :
      (Q.lift ((constructibleBaseComplex S E).ι ⋙ (restrictModule S E).mapDerivedPlus)
        h').IsEquivalence := by
    subst h
    exact isEquivalence_generatedComplex_lift (powerSystemAdjunction ℓ adj)
      (powerSystemAdjunction ℓ (cechAdjunction S (IntegerRing E))) (Iso.refl _)
        (map_torsionFreeBaseSheaf_eq S E) _
  exact key (generatedComplex_torsionFreeEquivariantSheaf S E) _

instance : (equivariantComplex S E).IsTriangulated :=
  generatedComplex_torsionFreeEquivariantSheaf S E ▸ inferInstance

instance : (restrictComplex S E).CommShift ℤ :=
  inferInstanceAs (((equivariantComplex S E).lift _ _).CommShift ℤ)

instance : (restrictComplex S E).IsTriangulated :=
  inferInstanceAs ((equivariantComplex S E).lift _ _).IsTriangulated

variable (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]

instance equivariantExtendShift : (extendComplex S E F).CommShift ℤ :=
  inferInstanceAs (((constructibleComplex S F E).lift _ _).CommShift ℤ)

instance isTriangulated_equivariantExtend : (extendComplex S E F).IsTriangulated :=
  inferInstanceAs ((constructibleComplex S F E).lift _ _).IsTriangulated

/-- The constructible complexes on a quotient stack `[X / G]` are the same as the objects of the
equivariant derived category of `X`. -/
def equivariantEquivalence : (constructibleComplex S F E).FullSubcategory ≌
    (equivariantComplex S E).FullSubcategory :=
  (extendComplex S E F).asEquivalence.symm.trans (restrictComplex S E).asEquivalence

/-- The inverse of the inverse image is its right adjoint. -/
def extendComplexAdjunction : extendComplex S E F ⊣ (extendComplex S E F).inv :=
  (extendComplex S E F).asEquivalence.toAdjunction

instance equivariantExtendInvShift : (extendComplex S E F).inv.CommShift ℤ :=
  (extendComplexAdjunction S E F).rightAdjointCommShift ℤ

instance isTriangulated_equivariantExtend_inv : (extendComplex S E F).inv.IsTriangulated :=
  have : (extendComplexAdjunction S E F).CommShift ℤ :=
    (extendComplexAdjunction S E F).commShift_of_leftAdjoint ℤ
  (extendComplexAdjunction S E F).isTriangulated_rightAdjoint

instance : (equivariantEquivalence S E F).functor.CommShift ℤ :=
  inferInstanceAs (((extendComplex S E F).inv ⋙ restrictComplex S E).CommShift ℤ)

/-- The equivalence is one of triangulated categories. -/
instance : (equivariantEquivalence S E F).functor.IsTriangulated :=
  inferInstanceAs ((extendComplex S E F).inv ⋙ restrictComplex S E).IsTriangulated

end WebsterWilliamson.Adic
