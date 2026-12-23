import Canon.Lemmas.ComplementaryLemmas.MixedStratification.ClosedPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Degrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family

/-!
# Presheaves of maps between complexes in degrees at most and at least zero

Let `E X` be exact functors that depend on an object `X` of a category. The presheaf of the maps
from the complexes `E X K`, for a complex `K` in degrees at most zero, to a complex in degrees at
least zero is that of the maps between two objects.

## Main results

* `WebsterWilliamson.exists_mapsPresheaf_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite Triangulated

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] {D : Type*} [Category* D]
  [Preadditive D] [Linear R D] [LocallySmall.{0} D] {F : C ⥤ D ⥤ D} {K K' L L' : D}

/-- The maps from objects that differ by a map which does not change the maps to `L`. -/
theorem nonempty_mapsPresheaf_source_iso (f : K ⟶ K')
    (h : ∀ X, Function.Bijective fun x : (F.obj X).obj K' ⟶ L ↦ (F.obj X).map f ≫ x) :
    Nonempty (((mapsPresheaf R F).obj L).obj (op K') ≅ ((mapsPresheaf R F).obj L).obj (op K)) :=
  have (X : Cᵒᵖ) : IsIso ((((mapsPresheaf R F).obj L).map f.op).app X) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ((mapsToEquiv R).bijective.comp ((h X.unop).comp (mapsToEquiv R).symm.bijective))
  have := NatIso.isIso_of_isIso_app (((mapsPresheaf R F).obj L).map f.op)
  ⟨asIso (((mapsPresheaf R F).obj L).map f.op)⟩

/-- The maps to objects that differ by a map which does not change the maps from `K`. -/
theorem nonempty_mapsPresheaf_target_iso (f : L ⟶ L')
    (h : ∀ X, Function.Bijective fun x : (F.obj X).obj K ⟶ L ↦ x ≫ f) :
    Nonempty (((mapsPresheaf R F).obj L).obj (op K) ≅ ((mapsPresheaf R F).obj L').obj (op K)) :=
  have (X : Cᵒᵖ) : IsIso ((((mapsPresheaf R F).map f).app (op K)).app X) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ((mapsToEquiv R).bijective.comp ((h X.unop).comp (mapsToEquiv R).symm.bijective))
  have := NatIso.isIso_of_isIso_app (((mapsPresheaf R F).map f).app (op K))
  ⟨asIso (((mapsPresheaf R F).map f).app (op K))⟩

end

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

theorem exists_iso_single {K : Plus A} (h : K.IsLE 0) (h' : K.IsGE 0) :
    ∃ V, Nonempty (K ≅ (Plus.singleFunctor A 0).obj V) := by
  obtain ⟨V, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj K) 0
  exact ⟨V, ⟨Plus.ι.preimageIso (e ≪≫ ((Plus.singleFunctorιIso A 0).app V).symm)⟩⟩

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] [Linear R A]
  [LocallySmall.{0} A] [LocallySmall.{0} (Plus A)] {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]

/-- The presheaf of the maps from a complex in degrees at most zero to a complex in degrees at least
zero is that of the maps between two objects. -/
theorem exists_mapsPresheaf_iso {K L : Plus A} (hK : K.IsLE 0) (hL : L.IsGE 0) :
    ∃ V W : A, Nonempty (((mapsPresheaf R (derivedFamily E)).obj L).obj (op K) ≅
      ((mapsPresheaf R E).obj W).obj (op V)) := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  let K₁ := (t.truncGE 0).obj K
  let L₁ := (t.truncLT 1).obj L
  have hK₁ : K₁.IsLE 0 := inferInstanceAs (t.IsLE ((t.truncGE 0).obj K) 0)
  have hL₁ : L₁.IsLE 0 := t.isLE_truncLT_obj L 1 0
  obtain ⟨i₁⟩ := nonempty_mapsPresheaf_source_iso (R := R) (F := derivedFamily E) (L := L)
    ((t.truncGEπ 0).app K) fun X ↦ by
      let T := (t.triangleLTGE 0).obj K
      have hT : t.IsLE ((E.obj X).mapDerivedPlus.mapTriangle.obj T).obj₁ (-1) :=
        isLE_mapDerivedPlus (E.obj X) (t.isLE_truncLT_obj K 0 (-1))
      exact ComplementaryLemmas.bijective_mor₂_comp ((E.obj X).mapDerivedPlus.map_distinguished T
        (t.triangleLTGE_distinguished 0 K)) (X := L)
        (fun f ↦ t.zero_of_isLE_of_isGE f (-1) 0 (by decide) hT hL)
        (fun f ↦ t.zero_of_isLE_of_isGE f (-2) 0 (by decide) (t.isLE_shift _ (-1) 1 (-2)) hL)
  obtain ⟨i₂⟩ := nonempty_mapsPresheaf_target_iso (R := R) (F := derivedFamily E) (K := K₁)
    ((t.truncLTι 1).app L) fun X ↦ by
      have hX : t.IsLE (((derivedFamily E).obj X).obj K₁) 0 := isLE_mapDerivedPlus (E.obj X) hK₁
      have : t.IsLE (((derivedFamily E).obj X).obj K₁) (1 - 1) := by rwa [sub_self]
      exact ⟨fun x y h ↦ t.to_truncLT_obj_ext h, fun x ↦
        ⟨t.liftTruncLT x 0 1 rfl, t.liftTruncLT_ι x 0 1 rfl⟩⟩
  obtain ⟨V, ⟨v⟩⟩ := exists_iso_single hK₁ (t.isGE_truncGE_obj K 0 0)
  obtain ⟨W, ⟨w⟩⟩ := exists_iso_single hL₁ (inferInstanceAs (t.IsGE ((t.truncLT 1).obj L) 0))
  let M := mapsPresheaf R (derivedFamily E)
  exact ⟨V, W, ⟨i₁.symm ≪≫ i₂.symm ≪≫ (M.obj L₁).mapIso v.symm.op ≪≫ (M.mapIso w).app _ ≪≫
    Functor.isoWhiskerRight (NatIso.op ((derivedFamilySingleIso E).app V)).symm
      ((mapsTo R).obj _) ≪≫ Functor.isoWhiskerLeft (E.flip.obj V).op
        (mapsToFullyFaithful R (Plus.singleFunctor A 0) W)⟩⟩

end WebsterWilliamson
