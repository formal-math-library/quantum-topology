import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ConstructibleModules
import Canon.Lemmas.WebsterWilliamson.GeneratedComplexes
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Galois descent for constructible complexes

Let `k` be a finite field with algebraic closure `F`. The constructible complexes of Weil sheaves
with integral coefficients are the same as the constructible complexes of `ℓ`-adic sheaves over `k`:
the inverse image is an equivalence of these triangulated categories.

## Main definitions

* `WebsterWilliamson.Adic.constructibleBaseComplex S E`: the constructible complexes over `k`.
* `WebsterWilliamson.Adic.extendComplex S E F`: the inverse image of these complexes.

## Main results

* `WebsterWilliamson.Adic.map_constructibleBaseComplex`: all complexes are inverse images.
* `WebsterWilliamson.Adic.isEquivalence_extendComplex`
-/

open CategoryTheory Limits Opposite ZeroObject FurtherNotions.WebsterWilliamson
  Supplements.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack LisseEtale Charts

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The constructible `ℓ`-adic sheaves over `k` without torsion. -/
def torsionFreeBaseSheaf : ObjectProperty (BaseModule S (IntegerRing E) ℓ) := fun K ↦
  Weil.IsConstructible ℓ K.obj ∧ ∀ (m : ℕ) (q : (LisseEtale S k)ᵒᵖ)
    (s : (K.obj.obj (op (m + 1))).obj.obj q), ℓ • s = 0 →
      (K.obj.map (homOfLE m.le_succ).op).hom.app q s = 0

/-- The constructible complexes of sheaves over the finite field `k`, with coefficients in the ring
of integers of `E`: the triangulated subcategory that the constructible `ℓ`-adic sheaves over `k`
without torsion generate. -/
def constructibleBaseComplex :
    ObjectProperty (DerivedCategory.Plus (BaseModule S (IntegerRing E) ℓ)) :=
  generatedComplex (torsionFreeBaseSheaf S E)

variable [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]

instance : (torsionFreeSheaf S F E).IsClosedUnderIsomorphisms where
  of_iso {V V'} e h := by
    let i := (ObjectProperty.ι _ ⋙ forgetSystem S F (IntegerRing E)).mapIso e
    refine ⟨ObjectProperty.prop_of_iso _ i h.1, fun m p s hs ↦ ?_⟩
    have h₁ : (i.inv.app (op m)).hom.app p
        ((V'.obj.obj.a.map (homOfLE m.le_succ).op).hom.app p s) = 0 :=
      (congr(($(i.inv.naturality (homOfLE m.le_succ).op)).hom.app p s)).trans (h.2 m p _
        ((map_nsmul ((i.inv.app (op (m + 1))).hom.app p).hom ℓ s).symm.trans
          ((congrArg _ hs).trans (map_zero _))))
    exact congr((($(i.inv_hom_id)).app (op m)).hom.app p _).symm.trans
      ((congrArg ((i.hom.app (op m)).hom.app p) h₁).trans (map_zero _))

/-- The inverse image of the modules over the rings `O / ℓ ^ m`, for the ring `O` of integers of an
extension `E` of the field of `ℓ`-adic numbers. -/
abbrev extendModuleSystem : BaseModule S (IntegerRing E) ℓ ⥤ ModuleSystem S F E :=
  extendModule S F (IntegerRing E) ℓ

variable {S E F} in
/-- A sheaf over `k` is constructible without torsion if and only if its inverse image is. -/
theorem torsionFreeSheaf_extendModuleSystem_iff {K : BaseModule S (IntegerRing E) ℓ} :
    torsionFreeSheaf S F E ((extendModuleSystem S E F).obj K) ↔ torsionFreeBaseSheaf S E K :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  and_congr (isConstructible_toWeilSheaf_iff (F := F))
    (forall_congr' fun m ↦ forall_levelSystem_map_eq_zero_iff m ℓ)

instance : (torsionFreeBaseSheaf S E).Nonempty :=
  ⟨0, (torsionFreeSheaf_extendModuleSystem_iff (F := AlgebraicClosure k)).1
    (ObjectProperty.prop_of_isZero _ ((extendModuleSystem S E _).map_isZero (isZero_zero _)))⟩

instance : (constructibleBaseComplex S E).IsTriangulated :=
  inferInstanceAs (generatedComplex _).IsTriangulated

/-- The constructible Weil sheaves without torsion are the inverse images of the constructible
sheaves over `k` without torsion. -/
theorem map_torsionFreeBaseSheaf :
    (torsionFreeBaseSheaf S E).map (extendModuleSystem S E F) = torsionFreeSheaf S F E := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine funext fun V ↦ propext ⟨?_, fun hV ↦ ?_⟩
  · rintro ⟨K, hK, ⟨e⟩⟩
    exact ObjectProperty.prop_of_iso _ e (torsionFreeSheaf_extendModuleSystem_iff.2 hK)
  · obtain ⟨K, -, ⟨e⟩⟩ := exists_extendModule_iso hV.1
    exact ⟨K, torsionFreeSheaf_extendModuleSystem_iff.1 (ObjectProperty.prop_of_iso _ e.symm hV),
      ⟨e⟩⟩

variable [FiniteDimensional ℚ_[ℓ] E] [NeZero (ℓ : k)]

/-- The constructible complexes of Weil sheaves are the inverse images of the constructible
complexes over `k`. -/
theorem map_constructibleBaseComplex :
    (constructibleBaseComplex S E).map (extendModuleSystem S E F).mapDerivedPlus =
      constructibleComplex S F E := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let G := extendModuleSystem S E F
  obtain ⟨_, _⟩ : G.mapDerivedPlus.Full ∧ G.mapDerivedPlus.Faithful :=
    full_and_faithful_extendModule (Fact.out : ℓ.Prime).pos
  let adj : G ⊣ fixedModule S F (IntegerRing E) ℓ := extendModuleAdjunction S F (IntegerRing E) ℓ
  exact (adj.map_generatedComplex _).trans congr(generatedComplex $(map_torsionFreeBaseSheaf S E F))

/-- The inverse image of the constructible complexes over `k`. -/
def extendComplex :
    (constructibleBaseComplex S E).FullSubcategory ⥤ (constructibleComplex S F E).FullSubcategory :=
  (constructibleComplex S F E).lift
    ((constructibleBaseComplex S E).ι ⋙ (extendModuleSystem S E F).mapDerivedPlus) fun K ↦
      (map_constructibleBaseComplex S E F).le _ (ObjectProperty.prop_map_obj _ _ K.property)

/-- The constructible complexes of Weil sheaves are the same as the constructible complexes over
`k`. -/
instance isEquivalence_extendComplex : (extendComplex S E F).IsEquivalence := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let L := (extendModuleSystem S E F).mapDerivedPlus
  obtain ⟨_, _⟩ : L.Full ∧ L.Faithful := full_and_faithful_extendModule (Fact.out : ℓ.Prime).pos
  have : (extendComplex S E F ⋙ (constructibleComplex S F E).ι).Full :=
    inferInstanceAs ((constructibleBaseComplex S E).ι ⋙ L).Full
  have : (extendComplex S E F ⋙ (constructibleComplex S F E).ι).Faithful :=
    inferInstanceAs ((constructibleBaseComplex S E).ι ⋙ L).Faithful
  have : (extendComplex S E F).Full := .of_comp_faithful _ (constructibleComplex S F E).ι
  have : (extendComplex S E F).Faithful := .of_comp _ (constructibleComplex S F E).ι
  refine { essSurj := ⟨fun K ↦ ?_⟩ }
  obtain ⟨K', hK', ⟨e⟩⟩ := (map_constructibleBaseComplex S E F).ge _ K.property
  exact ⟨⟨K', hK'⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end WebsterWilliamson.Adic
