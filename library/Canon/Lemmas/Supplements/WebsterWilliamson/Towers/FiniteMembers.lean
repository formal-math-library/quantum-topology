import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.Supplements.WebsterWilliamson.GeneratedComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FiniteMaps
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ModuleLevels
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.QuotientModules

/-!
# Finite groups of maps between the members of constructible complexes

The members of a complex of modules over the rings `O / ℓ ^ m` are complexes of Weil sheaves of
modules over `O / ℓ ^ m`. If there are finitely many maps between the shifts of constructible Weil
sheaves, then there are finitely many maps between the members of constructible complexes.

## Main definitions

* `WebsterWilliamson.Adic.ReducedRing E m`: the ring `O / ℓ ^ m`.
* `WebsterWilliamson.Adic.level S F E m`: the `m`-th member of a complex.

## Main result

* `WebsterWilliamson.Adic.finite_level`
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson.Adic

open Supplements Supplements.WebsterWilliamson WeilModule

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (m : ℕ)

/-- The ring `O / ℓ ^ m`. -/
abbrev ReducedRing : Type := IntegerRing E ⧸ Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}

/-- The Weil sheaves of modules over the ring `O / ℓ ^ m`, as those of modules over `O` that `ℓ ^ m`
kills. -/
def ofReducedRing : WeilModule S F (ReducedRing E m) ⥤ (reducedSheaf S F E m).FullSubcategory :=
  (reducedSheaf S F E m).lift (restrictScalars S F (Ideal.Quotient.mk _)) fun V ↦ by
    refine hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_)))
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : V.obj.a.obj.obj U) ↦ ?_)
    change ℓ ^ m • x = 0
    rw [← Nat.cast_smul_eq_nsmul (ReducedRing E m), ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_smul]

instance : (ofReducedRing S F E m).Additive where

/-- The inclusion in the Weil sheaves of modules over `O`. -/
def ofReducedRingCompι : ofReducedRing S F E m ⋙ ObjectProperty.ι _ ≅
    restrictScalars S F (Ideal.Quotient.mk (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)})) :=
  Iso.refl _

instance : (ofReducedRing S F E m).IsEquivalence where
  full :=
    have := full_restrictScalars S F (φ := Ideal.Quotient.mk
      (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)})) Ideal.Quotient.mk_surjective
    .of_comp_faithful_iso (ofReducedRingCompι S F E m)
  faithful := .of_comp_iso (ofReducedRingCompι S F E m)
  essSurj := ⟨fun V ↦ by
    obtain ⟨W, ⟨i⟩⟩ := essImage_restrictScalars S F (c := ℓ ^ m) V.property
    exact ⟨W, ⟨ObjectProperty.isoMk _ i⟩⟩⟩

instance (R : Type) [CommRing R] : HasDerivedCategory (WeilModule S F R) := .standard _

instance : HasDerivedCategory (reducedSheaf S F E m).FullSubcategory := .standard _

/-- The `m`-th member of a complex of systems of modules. -/
abbrev level : Plus (ModuleSystem S F E) ⥤ DerivedCategory (reducedSheaf S F E m).FullSubcategory :=
  Plus.ι ⋙ (Towers.towerMember (moduleSystemEquivalence S F E) m).mapDerivedCategory

variable {S F E m}

/-- An equivalence of abelian categories is bijective on the maps between the shifts of objects. -/
theorem finite_of_isEquivalence {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (L : A ⥤ B) [L.IsEquivalence] [L.Additive]
    {V W : A} {V' W' : B} (e : L.obj V ≅ V') (e' : L.obj W ≅ W') {i : ℤ}
    (h : Finite ((singleFunctor A 0).obj V ⟶ ((singleFunctor A 0).obj W)⟦i⟧)) :
    Finite ((singleFunctor B 0).obj V' ⟶ ((singleFunctor B 0).obj W')⟦i⟧) := by
  let a : L.mapDerivedCategory.obj ((singleFunctor A 0).obj V) ≅ (singleFunctor B 0).obj V' :=
    (L.mapDerivedCategorySingleFunctor 0).app V ≪≫ (singleFunctor B 0).mapIso e
  let b : L.mapDerivedCategory.obj (((singleFunctor A 0).obj W)⟦i⟧) ≅
      ((singleFunctor B 0).obj W')⟦i⟧ :=
    (L.mapDerivedCategory.commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso
      ((L.mapDerivedCategorySingleFunctor 0).app W ≪≫ (singleFunctor B 0).mapIso e')
  exact .of_equiv _ ((Functor.FullyFaithful.ofFullyFaithful L.mapDerivedCategory).homEquiv.trans
    (a.homCongr b))

/-- If there are finitely many maps between the shifts of constructible Weil sheaves of modules over
`O / ℓ ^ m`, then there are finitely many maps between the `m`-th members of constructible
complexes. -/
theorem finite_level [FiniteDimensional ℚ_[ℓ] E] (H : ∀ V W : WeilModule S F (ReducedRing E m),
      constructibleSheaf S F _ V.obj.a → constructibleSheaf S F _ W.obj.a →
        ∀ i : ℤ, Finite ((singleFunctor _ 0).obj V ⟶ ((singleFunctor _ 0).obj W)⟦i⟧))
    {K L : Plus (ModuleSystem S F E)}
    (hK : ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope K)
    (hL : ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope L) :
    Finite ((level S F E m).obj K ⟶ (level S F E m).obj L) := by
  refine (((shiftFunctorZero (DerivedCategory (reducedSheaf S F E m).FullSubcategory) ℤ).app
    _).homToEquiv.finite_iff).1 (Towers.finite_of_triangEnvelope (level S F E m) ?_ hK hL 0)
  rintro _ _ ⟨V, hV, ⟨e⟩⟩ ⟨W, hW, ⟨e'⟩⟩ i
  let M := Towers.towerMember (moduleSystemEquivalence S F E) m
  have key {V : ModuleSystem S F E} (hV : torsionFreeSheaf S F E V) :
      ∃ V' : WeilModule S F (ReducedRing E m), constructibleSheaf S F _ V'.obj.a ∧
        Nonempty ((ofReducedRing S F E m).obj V' ≅ M.obj V) := by
    let a := (ofReducedRing S F E m).objObjPreimageIso (M.obj V)
    exact ⟨_, constructibleSheaf_of_restrictSheaf S F Ideal.Quotient.mk_surjective
      ((constructibleSheaf S F _).prop_of_iso ((ObjectProperty.ι _ ⋙ forget S F _).mapIso a.symm)
        ((isConstructible_iff.1 hV.1).1 (op m))), ⟨a⟩⟩
  obtain ⟨V', hV', ⟨a⟩⟩ := key hV
  obtain ⟨W', hW', ⟨a'⟩⟩ := key hW
  have := finite_of_isEquivalence (ofReducedRing S F E m) a a' (H V' W' hV' hW' i)
  let b : (singleFunctor _ 0).obj (M.obj V) ≅ (level S F E m).obj _ :=
    (M.mapDerivedCategorySingleFunctor 0).symm.app V ≪≫ (level S F E m).mapIso e
  let b' : (singleFunctor _ 0).obj (M.obj W) ≅ (level S F E m).obj _ :=
    (M.mapDerivedCategorySingleFunctor 0).symm.app W ≪≫ (level S F E m).mapIso e'
  exact .of_equiv _ (b.homCongr ((shiftFunctor _ i).mapIso b'))

end WebsterWilliamson.Adic
