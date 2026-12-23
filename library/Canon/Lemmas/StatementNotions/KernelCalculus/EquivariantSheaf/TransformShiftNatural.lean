/-
Shifts and twists of the object of a transform, naturally in the kernel.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPushforward
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TwistDerivedTensor
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Shifts and twists of the object of a transform, naturally in the kernel

The transform of a kernel commutes with a shift and a twist of the object, naturally in the object
and in the kernel.  In particular the transform of a morphism of kernels respects these
isomorphisms, which is what compares natural morphisms `𝟭 ⟶ [s] ∘ {m}` across the transforms of the
maps in the triangle of a crossing.

## Main definitions

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedExternalProductShiftLeftIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.fourierMukaiObjectShiftIso`,
  `AlgebraicGeometry.GradedRingDiagram.fourierMukaiObjectTwistIso`,
  `AlgebraicGeometry.GradedRingDiagram.fourierMukaiObjectTwistShiftIso`
-/

open CategoryTheory KernelCalculus.CategoryTheory ComplexShape Limits

noncomputable section

namespace KernelCalculus.CategoryTheory.Functor

open _root_.CategoryTheory.Functor

variable {A C D E : Type*} [Category* A] [Category* C] [Category* D] [Category* E]
  (B : C ⥤ C ⥤ D) {P : A ⥤ C} {Φ : D ⥤ E} {S₁ : A ⥤ A} {S₂ : C ⥤ C} {S₃ : D ⥤ D} {S₄ : E ⥤ E}

/-- An endofunctor that passes through `P`, the first variable of `B` and `Φ` passes through
`K ↦ P ⋙ B(-, K) ⋙ Φ`, naturally in `K`. -/
def transformCommIso (p : S₁ ⋙ P ≅ P ⋙ S₂) (t : S₂ ⋙ B ≅ B ⋙ (whiskeringRight _ _ _).obj S₃)
    (q : S₃ ⋙ Φ ≅ Φ ⋙ S₄) :
    (B.flip ⋙ (whiskeringLeft _ _ _).obj P ⋙ (whiskeringRight _ _ _).obj Φ) ⋙
        (whiskeringLeft _ _ _).obj S₁ ≅
      (B.flip ⋙ (whiskeringLeft _ _ _).obj P ⋙ (whiskeringRight _ _ _).obj Φ) ⋙
        (whiskeringRight _ _ _).obj S₄ :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun X => Φ.mapIso ((B.mapIso (p.app X)).app K ≪≫ (t.app (P.obj X)).app K) ≪≫
        q.app ((B.obj (P.obj X)).obj K))
      fun {X Y} f => by
        have h₁ := congrArg (fun u => (B.map u).app K) (p.hom.naturality f)
        have h₂ := NatTrans.congr_app (t.hom.naturality (P.map f)) K
        have h₃ := q.hom.naturality ((B.map (P.map f)).app K)
        dsimp at h₁ h₂ h₃ ⊢
        simp only [Functor.map_comp, NatTrans.comp_app] at h₁
        simp only [← Φ.map_comp_assoc]
        rw [reassoc_of% h₁, h₂, Φ.map_comp, Φ.map_comp, Category.assoc, Category.assoc, h₃]
        simp)
    fun {K L} g => by
      ext X
      have h₁ := (B.map (p.hom.app X)).naturality g
      have h₂ := (t.hom.app (P.obj X)).naturality g
      have h₃ := q.hom.naturality ((B.obj (P.obj X)).map g)
      dsimp at h₁ h₂ h₃ ⊢
      simp only [← Φ.map_comp_assoc]
      rw [reassoc_of% h₁, h₂, Φ.map_comp, Φ.map_comp, Category.assoc, Category.assoc, h₃]
      simp

section Lift

variable {A A' B₁ B₁' D₁ D₁' : Type*} [Category* A] [Category* A'] [Category* B₁] [Category* B₁']
  [Category* D₁] [Category* D₁'] {Q₁ : A ⥤ A'} {Q₂ : B₁ ⥤ B₁'} {Q₃ : D₁ ⥤ D₁'} {S : A ⥤ A}
  {S' : A' ⥤ A'} {T : D₁ ⥤ D₁} {T' : D₁' ⥤ D₁'} {G : A ⥤ B₁ ⥤ D₁} {G' : A' ⥤ B₁' ⥤ D₁'}

/-- A bifunctor lifted along three functors commutes with endofunctors that they respect, on the
objects in their images. -/
def whiskeringLeft₂CommIso (a : S ⋙ Q₁ ≅ Q₁ ⋙ S')
    (l : (((whiskeringLeft₂ D₁').obj Q₁).obj Q₂).obj G' ≅ G ⋙ (whiskeringRight _ _ _).obj Q₃)
    (e : S ⋙ G ≅ G ⋙ (whiskeringRight _ _ _).obj T) (b : T ⋙ Q₃ ≅ Q₃ ⋙ T') :
    (((whiskeringLeft₂ D₁').obj Q₁).obj Q₂).obj (S' ⋙ G') ≅
      (((whiskeringLeft₂ D₁').obj Q₁).obj Q₂).obj (G' ⋙ (whiskeringRight _ _ _).obj T') :=
  isoWhiskerRight a.symm (G' ⋙ (whiskeringLeft _ _ _).obj Q₂) ≪≫ isoWhiskerLeft S l ≪≫
    isoWhiskerRight e ((whiskeringRight _ _ _).obj Q₃) ≪≫
    isoWhiskerLeft G ((whiskeringRight _ _ _).mapIso b) ≪≫
    isoWhiskerRight l.symm ((whiskeringRight _ _ _).obj T')

end Lift

section Bifunctor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁ : C₁, (F.obj X₁).Additive] (x : ℤ)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The bicomplexes of a bifunctor at a shifted first complex. -/
def mapBifunctorHomologicalComplexShiftLeftIso :
    shiftFunctor (CochainComplex C₁ ℤ) x ⋙ F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ≅
      F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        (shiftFunctor (CochainComplex (CochainComplex D ℤ) ℤ) x) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => CochainComplex.mapBifunctorHomologicalComplexShift₁Iso K L F x)
      fun g => by
        ext p q
        dsimp
        simp)
    fun f => by
      ext L p q
      dsimp
      simp

/-- **The total complexes of a bifunctor at a shifted first complex.** -/
def mapBifunctorTotalShiftLeftIso [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)] :
    shiftFunctor (CochainComplex C₁ ℤ) x ⋙
        (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ≅
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex D ℤ) x) :=
  isoWhiskerRight (mapBifunctorHomologicalComplexShiftLeftIso F x) ((whiskeringRight _ _ _).obj
      (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ≪≫
    isoWhiskerLeft (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ))
      ((whiskeringRight _ _ _).mapIso (HomologicalComplex₂.totalFunctorShiftIso x))

end Bifunctor

end KernelCalculus.CategoryTheory.Functor

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)
  (s m : ℤ)

/-- The total external product of a shifted complex. -/
def externalTotalShiftLeftIso :
    shiftFunctor (CochainComplex X.Modules ℤ) s ⋙ externalTotal X Y ≅
      externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ s) :=
  Functor.mapBifunctorTotalShiftLeftIso (externalProduct X Y) s

/-- The external product of a shifted object, on the classes of complexes. -/
def derivedExternalProductShiftLeftLiftIso :
    (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (shiftFunctor (DerivedCategory X.Modules) s ⋙ derivedExternalProduct X Y) ≅
      (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (derivedExternalProduct X Y ⋙
          (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ s)) :=
  Functor.whiskeringLeft₂CommIso ((DerivedCategory.Q (C := X.Modules)).commShiftIso s)
    (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y))
    (externalTotalShiftLeftIso X Y s)
    ((DerivedCategory.Q (C := (X.prod Y).Modules)).commShiftIso s)

/-- **The derived external product of a shifted object**, natural in both variables. -/
def derivedExternalProductShiftLeftIso :
    shiftFunctor (DerivedCategory X.Modules) s ⋙ derivedExternalProduct X Y ≅
      derivedExternalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ s) :=
  let F := (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
    (derivedExternalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ s))
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (shiftFunctor (DerivedCategory X.Modules) s ⋙ derivedExternalProduct X Y) :=
    ⟨derivedExternalProductShiftLeftLiftIso X Y s⟩
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ s)) :=
    ⟨Iso.refl _⟩
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    F F _ _ (Iso.refl F)

/-- The derived tensor product of a shifted object, natural in both variables. -/
def derivedTensorShiftLeftIso :
    shiftFunctor (DerivedCategory X.Modules) s ⋙ derivedTensor X ≅
      derivedTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ s) :=
  Functor.isoWhiskerRight (derivedExternalProductShiftLeftIso X X s)
      ((Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.diagonal X))) ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct X X) ((Functor.whiskeringRight _ _ _).mapIso
      ((derivedPullback (Map.diagonal X)).commShiftIso s))

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- A shift of the object comes out of a transform, naturally in the kernel and the object. -/
def fourierMukaiObjectShiftIso :
    fourierMukai X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (shiftFunctor _ s) ≅
      fourierMukai X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ s) :=
  Functor.transformCommIso (derivedTensor (X.prod Y))
    ((derivedPullback (Map.fst X Y)).commShiftIso s) (derivedTensorShiftLeftIso (X.prod Y) s)
    ((derivedPushforwardSnd X Y).commShiftIso s)

/-- A twist of the object comes out of a transform, naturally in the kernel and the object. -/
def fourierMukaiObjectTwistIso :
    fourierMukai X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (X.derivedTwist m) ≅
      fourierMukai X Y ⋙ (Functor.whiskeringRight _ _ _).obj (Y.derivedTwist m) :=
  Functor.transformCommIso (derivedTensor (X.prod Y)) (derivedTwistPullbackIso (Map.fst X Y) m)
    (derivedTensorTwistLeftIso (X.prod Y) m) (derivedTwistPushforwardSndIso m X Y)

/-- **A twist and a shift of the object come out of a transform**, naturally in the kernel and
the object: the shift first, then the twist, shifted. -/
def fourierMukaiObjectTwistShiftIso :
    fourierMukai X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (X.derivedTwist m ⋙ shiftFunctor _ s) ≅
      fourierMukai X Y ⋙
        (Functor.whiskeringRight _ _ _).obj (Y.derivedTwist m ⋙ shiftFunctor _ s) :=
  NatIso.ofComponents
    (fun K => Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((fourierMukaiObjectShiftIso s X Y).app K) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((fourierMukaiObjectTwistIso m X Y).app K) _ ≪≫
      Functor.associator _ _ _)
    fun {K L} g => by
      ext A
      have h₁ := NatTrans.congr_app ((fourierMukaiObjectShiftIso s X Y).hom.naturality g)
        ((X.derivedTwist m).obj A)
      have h₂ := congrArg (shiftFunctor (DerivedCategory Y.Modules) s).map
        (NatTrans.congr_app ((fourierMukaiObjectTwistIso m X Y).hom.naturality g) A)
      dsimp at h₁ h₂ ⊢
      simp only [Functor.map_comp] at h₂
      simp only [Category.id_comp, Category.comp_id, Category.assoc]
      rw [reassoc_of% h₁, h₂]

/-- The isomorphism of a twist and a shift at an object: that of the shift, then that of the
twist, shifted. -/
theorem fourierMukaiObjectTwistShiftIso_hom_app_app (K : DerivedCategory (X.prod Y).Modules)
    (A : DerivedCategory X.Modules) :
    ((fourierMukaiObjectTwistShiftIso s m X Y).hom.app K).app A =
      ((fourierMukaiObjectShiftIso s X Y).hom.app K).app ((X.derivedTwist m).obj A) ≫
        (((fourierMukaiObjectTwistIso m X Y).hom.app K).app A)⟦s⟧' := by
  simp [fourierMukaiObjectTwistShiftIso]

end Transform

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
