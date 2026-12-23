import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family

/-!
# Sheaves of maps from objects in degree zero

Let `E X` be exact functors that depend on an object `X` of a site. For an object `K` in degree
zero, the sheaf of the maps from the objects `E X K` to a complex depends only on these objects. If
they are the values of an exact left adjoint on other objects, then its derived right adjoint can be
applied to the complex instead.

## Main definitions and results

* `WebsterWilliamson.mapsSheafSingleIso`, `WebsterWilliamson.nonempty_mapsSheaf_adjunction_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  {R : Type} [CommRing R] {D : Type*} [Category* D] [Preadditive D] [Linear R D]
  [LocallySmall.{0} D] {F : C ⥤ D ⥤ D} {K : D} {P : C ⥤ D}

/-- The sheaves of the maps from the objects `F X K`. -/
def mapsSheafObjIso (e : F.flip.obj K ≅ P) : (mapsSheaf J R F).flip.obj (op K) ≅
    (mapsTo R ⋙ (Functor.whiskeringLeft _ _ _).obj P.op) ⋙ presheafToSheaf J _ :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (mapsTo R)
    ((Functor.whiskeringLeft _ _ _).mapIso (NatIso.op e.symm))) (presheafToSheaf J _)

end

variable {C : Type 1} [Category.{0} C] {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (E : C ⥤ A ⥤ A) [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] (K : A) {R : Type} [CommRing R] [Linear R A]
  [LocallySmall.{0} (Plus A)] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)

/-- The sheaves of the maps from the values of exact functors on an object in degree zero. -/
def mapsSheafSingleIso :
    (mapsSheaf J R (derivedFamily E)).flip.obj (op ((Plus.singleFunctor _ 0).obj K)) ≅
      (mapsTo R ⋙ (Functor.whiskeringLeft _ _ _).obj (E.flip.obj K ⋙ Plus.singleFunctor _ 0).op) ⋙
        presheafToSheaf J _ :=
  mapsSheafObjIso J ((derivedFamilySingleIso E).app K)

variable {E K} [EnoughInjectives A] {K' : A} {G H : A ⥤ A} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [H.Additive] [H.Linear R] (M : Plus A)

/-- Let the values of exact functors on an object be those of an exact left adjoint on other
objects. Then the derived right adjoint can be applied to the complex. -/
theorem nonempty_mapsSheaf_adjunction_iso (adj : G ⊣ H) (e : E.flip.obj K ⋙ G ≅ E.flip.obj K') :
    Nonempty (((mapsSheaf J R (derivedFamily E)).obj M).obj (op ((Plus.singleFunctor _ 0).obj K')) ≅
      ((mapsSheaf J R (derivedFamily E)).obj (H.rightDerivedFunctorPlus.obj M)).obj
        (op ((Plus.singleFunctor _ 0).obj K))) := by
  let e' : (E.flip.obj K ⋙ Plus.singleFunctor _ 0) ⋙ G.mapDerivedPlus ≅
      E.flip.obj K' ⋙ Plus.singleFunctor _ 0 :=
    Functor.isoWhiskerLeft (E.flip.obj K) (singlePlusIso G) ≪≫
      Functor.isoWhiskerRight e (Plus.singleFunctor _ 0)
  exact ⟨(mapsSheafSingleIso E K' J).app M ≪≫ (presheafToSheaf J _).mapIso
    (Functor.isoWhiskerRight (NatIso.op e') ((mapsTo R).obj M) ≪≫
      Functor.isoWhiskerLeft (E.flip.obj K ⋙ Plus.singleFunctor _ 0).op
        (mapsToIso (linearHomEquiv adj.derivedPlus R · M)
          fun f x ↦ adj.derivedPlus.homEquiv_naturality_left f x)) ≪≫
          ((mapsSheafSingleIso E K J).app (H.rightDerivedFunctorPlus.obj M)).symm⟩

/-- The same for the composite of several exact left adjoints. -/
theorem nonempty_mapsSheaf_foldl_iso {ι : Type*} {K : List ι → A} {G H : ι → A ⥤ A}
    [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]
    [∀ i, (H i).Additive] [∀ i, (H i).Linear R] (adj : ∀ i, G i ⊣ H i)
    (e : ∀ i l, E.flip.obj (K l) ⋙ G i ≅ E.flip.obj (K (i :: l))) (l : List ι) (M : Plus A) :
    Nonempty (((mapsSheaf J R (derivedFamily E)).obj M).obj
        (op ((Plus.singleFunctor _ 0).obj (K l))) ≅
      ((mapsSheaf J R (derivedFamily E)).obj
        (l.foldl (fun M i ↦ (H i).rightDerivedFunctorPlus.obj M) M)).obj
          (op ((Plus.singleFunctor _ 0).obj (K [])))) := by
  induction l generalizing M with
  | nil => exact ⟨Iso.refl _⟩
  | cons i l h =>
    obtain ⟨e₁⟩ := nonempty_mapsSheaf_adjunction_iso (R := R) J M (adj i) (e i l)
    obtain ⟨e₂⟩ := h ((H i).rightDerivedFunctorPlus.obj M)
    exact ⟨e₁ ≪≫ e₂⟩

end WebsterWilliamson
