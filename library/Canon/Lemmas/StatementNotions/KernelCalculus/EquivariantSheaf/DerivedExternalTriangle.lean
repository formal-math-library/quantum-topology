/-
The external product with a fixed complex as a totalisation.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive

/-!
# The external product with a fixed complex

With one variable fixed, the total external product of complexes is the totalisation of the
functor which takes a module to its external product with the fixed complex.  Hence it induces a
triangulated functor of derived categories.

## Main definitions

* `GradedRingDiagram.externalRight`, `GradedRingDiagram.externalLeft`: the two functors.
* `GradedRingDiagram.externalRightIso`, `GradedRingDiagram.externalLeftIso`: the comparisons.
* `GradedRingDiagram.derivedExternalProductLeftIso`, `derivedExternalProductRightIso`: the same
  for derived categories.
-/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.HomologicalComplex₂

open _root_.HomologicalComplex₂

section Rows

variable {A₁ A₂ B : Type*} [Category* A₁] [Preadditive A₁] [Category* A₂] [Preadditive A₂]
  [Category* B] [Preadditive B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {F : A₁ ⥤ A₂ ⥤ B} [F.Additive] [∀ M : A₁, (F.obj M).Additive]

/-- The totalisation of a functor to complexes that is a bifunctor with the second complex fixed,
row by row. -/
def totalisationRightIso {L : CochainComplex A₂ ℤ} {Φ : A₁ ⥤ CochainComplex B ℤ}
    [Φ.PreservesZeroMorphisms] (c : ∀ M j, (Φ.obj M).X j ≅ (F.obj M).obj (L.X j))
    (hd : ∀ M i j, (c M i).hom ≫ (F.obj M).map (L.d i j) = (Φ.obj M).d i j ≫ (c M j).hom)
    (hc : ∀ {M M' : A₁} (f : M ⟶ M') (j : ℤ),
      (Φ.map f).f j ≫ (c M' j).hom = (c M j).hom ≫ (F.map f).app (L.X j)) :
    totalisation Φ ≅ (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj (totalFunctor B (up ℤ) (up ℤ) (up ℤ))).flip.obj L :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents
      (fun K => HomologicalComplex.Hom.isoOfComponents
        (fun i => HomologicalComplex.Hom.isoOfComponents (fun j => c (K.X i) j)
          fun j j' _ => hd (K.X i) j j')
        fun i j _ => HomologicalComplex.hom_ext _ _ fun q => (hc (K.d i j) q).symm)
      (fun f => HomologicalComplex.hom_ext _ _ fun i => HomologicalComplex.hom_ext _ _ fun j =>
        hc (f.f i) j) :
      Φ.mapHomologicalComplex (up ℤ) ≅
        (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).flip.obj L)
    (totalFunctor B (up ℤ) (up ℤ) (up ℤ))

/-- The totalisation of a flipped bicomplex is that of the bicomplex. -/
def totalFlipNatIso :
    HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ) ⋙ totalFunctor B (up ℤ) (up ℤ) (up ℤ) ≅
      totalFunctor B (up ℤ) (up ℤ) (up ℤ) :=
  NatIso.ofComponents (fun K => K.totalFlipIso (up ℤ)) fun {K L} f =>
    HomologicalComplex.hom_ext _ _ fun n => total.hom_ext _ fun p q h => by
      dsimp
      erw [ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom, ιTotal_totalFlipIso_f_hom_assoc,
        Linear.comp_units_smul, Linear.units_smul_comp, ιTotal_map]
      rfl

/-- The totalisation of a functor to complexes that is a bifunctor with the first complex fixed,
row by row. -/
def totalisationLeftIso {K : CochainComplex A₁ ℤ} {Φ : A₂ ⥤ CochainComplex B ℤ}
    [Φ.PreservesZeroMorphisms] (c : ∀ N i, (Φ.obj N).X i ≅ (F.obj (K.X i)).obj N)
    (hd : ∀ N i j, (c N i).hom ≫ (F.map (K.d i j)).app N = (Φ.obj N).d i j ≫ (c N j).hom)
    (hc : ∀ {N N' : A₂} (f : N ⟶ N') (i : ℤ),
      (Φ.map f).f i ≫ (c N' i).hom = (c N i).hom ≫ (F.obj (K.X i)).map f) :
    totalisation Φ ≅ (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj (totalFunctor B (up ℤ) (up ℤ) (up ℤ))).obj K :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents
      (fun L => HomologicalComplex.Hom.isoOfComponents
        (fun i => HomologicalComplex.Hom.isoOfComponents (fun j => c (L.X i) j)
          fun j j' _ => hd (L.X i) j j')
        fun i j _ => HomologicalComplex.hom_ext _ _ fun q => (hc (L.d i j) q).symm)
      (fun f => HomologicalComplex.hom_ext _ _ fun i => HomologicalComplex.hom_ext _ _ fun j =>
        hc (f.f i) j) :
      Φ.mapHomologicalComplex (up ℤ) ≅
        (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K ⋙
          HomologicalComplex₂.flipFunctor _ _ _)
    (totalFunctor B (up ℤ) (up ℤ) (up ℤ)) ≪≫
    Functor.isoWhiskerLeft ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K)
      totalFlipNatIso

end Rows

end KernelCalculus.HomologicalComplex₂

namespace KernelCalculus.CategoryTheory.MorphismProperty.IsInvertedBy₂

open _root_.CategoryTheory.MorphismProperty

variable {C₁ C₂ E : Type*} [Category* C₁] [Category* C₂] [Category* E] {W₁ : MorphismProperty C₁}
  {W₂ : MorphismProperty C₂} {F : C₁ ⥤ C₂ ⥤ E} (h : IsInvertedBy₂ W₁ W₂ F)

include h

/-- With the first object fixed. -/
theorem obj [W₁.ContainsIdentities] (K : C₁) : W₂.IsInvertedBy (F.obj K) := fun L L' ψ hψ => by
  simpa using h ((Prod.mkHom (𝟙 K) ψ) : (K, L) ⟶ (K, L')) ⟨W₁.id_mem K, hψ⟩

/-- With the second object fixed. -/
theorem flip_obj [W₂.ContainsIdentities] (L : C₂) : W₁.IsInvertedBy (F.flip.obj L) :=
  fun K K' φ hφ => by
    simpa using h ((Prod.mkHom φ (𝟙 L)) : (K, L) ⟶ (K', L)) ⟨hφ, W₂.id_mem L⟩

end KernelCalculus.CategoryTheory.MorphismProperty.IsInvertedBy₂

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The external products of a module with the terms of a fixed complex on the second factor. -/
def externalRight (L : CochainComplex Y.Modules ℤ) :
    X.Modules ⥤ CochainComplex (X.prod Y).Modules ℤ where
  obj M := (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ)).obj L
  map f := (NatTrans.mapHomologicalComplex ((externalProduct X Y).map f) (up ℤ)).app L
  map_id M := HomologicalComplex.hom_ext _ _ fun i => by simp
  map_comp f g := HomologicalComplex.hom_ext _ _ fun i => by simp

instance (L : CochainComplex Y.Modules ℤ) : (externalRight (X := X) L).Additive where
  map_add {M N f g} := HomologicalComplex.hom_ext _ _ fun i => by simp [externalRight]; rfl

instance (L : CochainComplex Y.Modules ℤ) :
    (externalRight (X := X) L).PreservesZeroMorphisms :=
  inferInstance

/-- The external products of the terms of a fixed complex on the first factor with a module. -/
def externalLeft (K : CochainComplex X.Modules ℤ) :
    Y.Modules ⥤ CochainComplex (X.prod Y).Modules ℤ where
  obj N := (((externalProduct X Y).flip.obj N).mapHomologicalComplex (up ℤ)).obj K
  map f := (NatTrans.mapHomologicalComplex ((externalProduct X Y).flip.map f) (up ℤ)).app K
  map_id M := HomologicalComplex.hom_ext _ _ fun i => by simp
  map_comp f g := HomologicalComplex.hom_ext _ _ fun i => by simp

instance (K : CochainComplex X.Modules ℤ) : (externalLeft (Y := Y) K).Additive where
  map_add {M N f g} := HomologicalComplex.hom_ext _ _ fun i => by simp [externalLeft]; rfl

instance (K : CochainComplex X.Modules ℤ) :
    (externalLeft (Y := Y) K).PreservesZeroMorphisms :=
  inferInstance

/-- The totalisation of the external products with a fixed second complex is the external
product. -/
def externalRightIso (L : CochainComplex Y.Modules ℤ) :
    HomologicalComplex₂.totalisation (externalRight (X := X) L) ≅
      (externalTotal X Y).flip.obj L :=
  HomologicalComplex₂.totalisationRightIso (F := externalProduct X Y) (fun _ _ => Iso.refl _)
    (fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)
    fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- The totalisation of the external products with a fixed first complex is the external
product. -/
def externalLeftIso (K : CochainComplex X.Modules ℤ) :
    HomologicalComplex₂.totalisation (externalLeft (Y := Y) K) ≅ (externalTotal X Y).obj K :=
  HomologicalComplex₂.totalisationLeftIso (F := externalProduct X Y) (fun _ _ => Iso.refl _)
    (fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)
    fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

variable (X Y)

/-- With the first complex fixed the totalised external products invert quasi-isomorphisms. -/
theorem isInvertedBy_externalLeft (K : CochainComplex X.Modules ℤ) :
    (HomologicalComplex.quasiIso Y.Modules (up ℤ)).IsInvertedBy
      (HomologicalComplex₂.totalisation (externalLeft K) ⋙ DerivedCategory.Q) := fun L L' ψ hψ => by
  rw [NatIso.isIso_map_iff (Functor.isoWhiskerRight (externalLeftIso K) DerivedCategory.Q)]
  exact (isInvertedBy₂_externalTotal X Y).obj K ψ hψ

/-- With the second complex fixed the totalised external products invert quasi-isomorphisms. -/
theorem isInvertedBy_externalRight (L : CochainComplex Y.Modules ℤ) :
    (HomologicalComplex.quasiIso X.Modules (up ℤ)).IsInvertedBy
      (HomologicalComplex₂.totalisation (externalRight L) ⋙ DerivedCategory.Q) := fun K K' φ
        hφ => by
  rw [NatIso.isIso_map_iff (Functor.isoWhiskerRight (externalRightIso L) DerivedCategory.Q)]
  exact (isInvertedBy₂_externalTotal X Y).flip_obj L φ hφ

/-- The total external product of complexes induces the derived one. -/
@[implicit_reducible]
def liftingExternalTotal : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (derivedExternalProduct X Y) :=
  Localization.instLifting₂Lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
    DerivedCategory.Q

attribute [local instance] liftingExternalTotal

/-- With the first object fixed the derived external product is a derived totalisation. -/
def derivedExternalProductLeftIso (A : DerivedCategory X.Modules) :
    HomologicalComplex₂.derivedTotalisation (externalLeft (DerivedCategory.Q.objPreimage A))
        (isInvertedBy_externalLeft X Y (DerivedCategory.Q.objPreimage A)) ≅
      (derivedExternalProduct X Y).obj A :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      ((externalTotal X Y).obj (DerivedCategory.Q.objPreimage A) ⋙ DerivedCategory.Q)
      ((derivedExternalProduct X Y).obj
        (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage A))) :=
    Localization.Lifting₂.fst DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) _
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) _ _
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (HomologicalComplex₂.totalisation (externalLeft (DerivedCategory.Q.objPreimage A)) ⋙
        DerivedCategory.Q)
      ((externalTotal X Y).obj (DerivedCategory.Q.objPreimage A) ⋙ DerivedCategory.Q) _ _
      (Functor.isoWhiskerRight (externalLeftIso _) DerivedCategory.Q) ≪≫
    (derivedExternalProduct X Y).mapIso (DerivedCategory.Q.objObjPreimageIso A)

/-- With the second object fixed the derived external product is a derived totalisation. -/
def derivedExternalProductRightIso (B : DerivedCategory Y.Modules) :
    HomologicalComplex₂.derivedTotalisation (externalRight (DerivedCategory.Q.objPreimage B))
        (isInvertedBy_externalRight X Y (DerivedCategory.Q.objPreimage B)) ≅
      (derivedExternalProduct X Y).flip.obj B :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
      ((externalTotal X Y).flip.obj (DerivedCategory.Q.objPreimage B) ⋙ DerivedCategory.Q)
      ((derivedExternalProduct X Y).flip.obj
        (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage B))) :=
    Localization.Lifting₂.snd DerivedCategory.Q DerivedCategory.Q _
      (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) _ _
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
      (HomologicalComplex₂.totalisation (externalRight (DerivedCategory.Q.objPreimage B)) ⋙
        DerivedCategory.Q)
      ((externalTotal X Y).flip.obj (DerivedCategory.Q.objPreimage B) ⋙ DerivedCategory.Q) _ _
      (Functor.isoWhiskerRight (externalRightIso _) DerivedCategory.Q) ≪≫
    (derivedExternalProduct X Y).flip.mapIso (DerivedCategory.Q.objObjPreimageIso B)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
