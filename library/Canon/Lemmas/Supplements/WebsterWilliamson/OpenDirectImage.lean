import Canon.Lemmas.Supplements.WebsterWilliamson.AdicFlatSystems
import Canon.Lemmas.Supplements.WebsterWilliamson.GeneratedComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.OpenSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CellExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LetterMaps

/-!
# Derived direct images from complements of hypersurfaces

Let `c` be a semi-invariant, and `j` the inclusion of the open substack where it does not vanish.
The cohomology of `j_* j^*` at an `ℓ`-adic sheaf that comes from a sheaf on the charts is the
derived functor of the sections on the open parts of the charts.

## Main definition

* `Supplements.WebsterWilliamson.scalarSystem S F E`: the Weil system that belongs to a sheaf on
  the charts.

## Main results

* `Supplements.WebsterWilliamson.nonempty_homology_adicExtension_iso`: the cohomology.
* `Supplements.WebsterWilliamson.leftOrthogonal_adicExtension`: there are no maps to complexes
  whose cohomology is zero in the sense of Artin and Rees, if the cohomology is one adic system of
  flat modules in degree zero.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson FurtherNotions.WebsterWilliamson
open Charts QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- The Weil system of modules over `O` that belongs to a sheaf of modules over the `ℓ`-adic
integers on the charts. -/
abbrev scalarSystem : WeilSheaf S F ℤ_[ℓ] ⥤ WeilSystem S F (IntegerRing E) :=
  scalarExtension S F ℤ_[ℓ] (IntegerRing E) ⋙ toSystem S F (IntegerRing E)

variable (S F E) in
/-- The extension of scalars twisted by one. -/
def twistedExtensionOneIso :
    twistedExtension S F ℤ_[ℓ] (1 : (IntegerRing E)ˣ) ≅ scalarExtension S F ℤ_[ℓ] (IntegerRing E) :=
  isoWhiskerLeft _ (unitTwistOne S F) ≪≫ rightUnitor _

/-- The derived direct image is computed on the charts. -/
theorem nonempty_adicExtension_scalarSystem_iso (c : SemiInvariant S) {X : Adic.ModuleSystem S F E}
    {Y : WeilSheaf S F ℤ_[ℓ]} (e : X.obj ≅ (scalarSystem S F E).obj Y) :
    Nonempty ((adicι S F E).mapDerivedPlus.obj
        ((adicExtension F E c.openPart true).obj ((Plus.singleFunctor _ 0).obj X)) ≅
      (scalarSystem S F E).mapDerivedPlus.obj
        ((openSections S F c).rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj Y))) := by
  obtain ⟨e₁⟩ := nonempty_adicExtension_iso F E c.openPart true
  obtain ⟨e₂⟩ := nonempty_extension_toSystem_iso F (IntegerRing E) c.openPart true
  obtain ⟨e₃⟩ := nonempty_extension_twistedExtension_iso F ℤ_[ℓ] (1 : (IntegerRing E)ˣ) c true
  let T := toSystem S F (IntegerRing E)
  let V := scalarExtension S F ℤ_[ℓ] (IntegerRing E)
  let V' := twistedExtension S F ℤ_[ℓ] (1 : (IntegerRing E)ˣ)
  let W := (Weil.restriction F c.openPart (IntegerRing E)).mapDerivedPlus ⋙
    Weil.extension F (IntegerRing E) c.openPart true
  let i := twistedExtensionOneIso S F E
  let r : extension F ℤ_[ℓ] c.openPart true ≅ (openSections S F c).rightDerivedFunctorPlus :=
    derivedMapIso (isoWhiskerLeft _ ((restrictionAdjunction F ℤ_[ℓ] c.openPart).rightAdjointUniq
      (awaySectionsAdjunction F c ℤ_[ℓ])))
  exact ⟨e₁.app _ ≪≫ W.mapIso ((singlePlusIso (adicι S F E)).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso (e ≪≫ T.mapIso (i.symm.app Y)) ≪≫
      ((singlePlusIso T).app _).symm) ≪≫ e₂.symm.app _ ≪≫ T.mapDerivedPlus.mapIso
        ((extension F _ c.openPart true).mapIso ((singlePlusIso V').app _).symm ≪≫ e₃.symm.app _ ≪≫
          (NatIso.mapDerivedPlus i).app _ ≪≫ V.mapDerivedPlus.mapIso (r.app _)) ≪≫
            (mapDerivedPlusComp V T).symm.app _⟩

/-- The cohomology of the derived direct image. -/
theorem nonempty_homology_adicExtension_iso (c : SemiInvariant S) {X : Adic.ModuleSystem S F E}
    {Y : WeilSheaf S F ℤ_[ℓ]} (e : X.obj ≅ (scalarSystem S F E).obj Y) (i : ℤ) :
    Nonempty (((Plus.homologyFunctor _ i).obj
        ((adicExtension F E c.openPart true).obj ((Plus.singleFunctor _ 0).obj X))).obj ≅
      (scalarSystem S F E).obj ((derivedFunctor (openSections S F c) i).obj Y)) := by
  obtain ⟨e⟩ := nonempty_adicExtension_scalarSystem_iso c e
  exact ⟨((adicι S F E).mapDerivedPlusHomologyIso i).symm.app _ ≪≫
    (Plus.homologyFunctor _ i).mapIso e ≪≫ ((scalarSystem S F E).mapDerivedPlusHomologyIso i).app _⟩

/-- A complex with cohomology in degree zero alone. -/
theorem nonempty_iso_singleFunctor {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K : Plus A} (h : ∀ i : ℤ, i ≠ 0 → IsZero ((Plus.homologyFunctor A i).obj K)) :
    Nonempty (K ≅ (Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A 0).obj K)) := by
  have : (Plus.ι.obj K).IsLE 0 := (isLE_iff _ _).2 fun i hi ↦ h i hi.ne'
  have : (Plus.ι.obj K).IsGE 0 := (isGE_iff _ _).2 fun i hi ↦ h i hi.ne
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj K) 0
  let e : K ≅ (Plus.singleFunctor A 0).obj W := Plus.ι.preimageIso e
  exact ⟨e ≪≫ (Plus.singleFunctor A 0).mapIso
    (((singleFunctorCompHomologyFunctorIso A 0).app W).symm ≪≫
      (Plus.homologyFunctor A 0).mapIso e.symm)⟩

/-- A derived direct image that is an adic system of flat modules in degree zero has no maps to
complexes whose cohomology is zero in the sense of Artin and Rees. -/
theorem leftOrthogonal_adicExtension (c : SemiInvariant S) {X : Adic.ModuleSystem S F E}
    {Y : WeilSheaf S F ℤ_[ℓ]} (e : X.obj ≅ (scalarSystem S F E).obj Y)
    (h : ∀ i : ℤ, i ≠ 0 → IsZero ((derivedFunctor (openSections S F c) i).obj Y))
    (h' : IsAdicFlat ℓ ((scalarSystem S F E).obj ((openSections S F c).obj Y)).obj.a) :
    (nullComplex S F E).leftOrthogonal
      ((adicExtension F E c.openPart true).obj ((Plus.singleFunctor _ 0).obj X)) := by
  have hK := nonempty_homology_adicExtension_iso c e
  obtain ⟨i⟩ := nonempty_iso_singleFunctor (K := (adicExtension F E c.openPart true).obj
    ((Plus.singleFunctor _ 0).obj X)) fun i hi ↦ by
      obtain ⟨i'⟩ := hK i
      exact (IsZero.iff_id_eq_zero _).2 ((adicι S F E).map_injective
        ((((scalarSystem S F E).map_isZero (h i hi)).of_iso i').eq_of_src _ _))
  obtain ⟨i'⟩ := hK 0
  have h := h'.of_iso ((forgetSystem S F _).mapIso
    ((scalarSystem S F E).mapIso ((derivedFunctorZeroIso _).app Y) ≪≫ i'.symm))
  exact (nullComplex S F E).leftOrthogonal.prop_of_iso i.symm (leftOrthogonal_of_flatModule h.1 h.2)

end Supplements.WebsterWilliamson
