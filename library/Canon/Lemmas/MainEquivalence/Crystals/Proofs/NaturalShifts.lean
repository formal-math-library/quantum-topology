/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShortExactSquares
import Canon.Lemmas.MainEquivalence.Crystals.TwoVariableShifts

/-!
# Localisations of complexes commute with translates

A complex, the cone of its identity and its translate form a short exact sequence, naturally in the
complex. A localisation of complexes at quasi-isomorphisms takes these sequences to suspension
squares. So it commutes with translates, as a functor to the homotopy category of a stable
infinity-category.

See more: Lurie, *Higher algebra*, 1.3.5.

## Main results

* `SatakeTheory.StableHomotopy.nonempty_family_shift_iso`: families of suspension squares.
* `SatakeTheory.StableHomotopy.nonempty_ofNerveMap_shift_iso`: localisations of complexes.
* `SatakeTheory.StableHomotopy.nonempty_commShift_of_isLocalizationAt`: derived categories.
-/

universe w' w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory ZeroObject InfinityCat InfinityFoundations InfinityCat.DerivedHo

noncomputable section

namespace SatakeTheory.StableHomotopy

/-- A family of suspension squares is a map to the suspension squares. -/
theorem exists_suspensionFamily {X C : SSet.{u}} (B : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ X ⟶ C)
    (h : ∀ x : X _⦋0⦌, diagramVertex (lift (𝟙 _) (SSet.const x) ≫ B) ∈
      (suspensionDiagrams C).obj (op ⦋0⦌)) :
    ∃ Z : X ⟶ (suspensionDiagrams C : SSet.{u}), ∀ q,
      Z ≫ (suspensionDiagrams C).ι ≫ evalAt C q = lift (SSet.const q) (𝟙 _) ≫ B := by
  have hsq : ∀ x, (MonoidalClosed.curry B).app _ x =
      diagramVertex (lift (𝟙 _) (SSet.const x) ≫ B) := fun x => by
    rw [← diagramVertex_homOfVertex_eq ((MonoidalClosed.curry B).app _ x), homOfVertex_app_eq,
      MonoidalClosed.uncurry_curry]
  have hrange : Subcomplex.range (MonoidalClosed.curry B) ≤ suspensionDiagrams C :=
    range_le_fullSubcomplex (P := {v | IsCoexactTriangle C v ∧
        IsZeroVertex C (squareCorner C v 1 0)}) (MonoidalClosed.curry B) fun x => by
      have h := h x
      rwa [← hsq, suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at h
  refine ⟨Subcomplex.lift _ hrange, fun q => ?_⟩
  rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]

/-- The last corners of a family of suspension squares are the translates of the first ones. -/
theorem nonempty_family_shift_iso {X C : SSet.{u}} (hC : IsStableCategory C)
    {B : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ X ⟶ C}
    (h : ∀ x : X _⦋0⦌, diagramVertex (lift (𝟙 _) (SSet.const x) ≫ B) ∈
      (suspensionDiagrams C).obj (op ⦋0⦌)) {F : Fin 2 → (X ⟶ C)}
    (hF : ∀ i, lift (SSet.const (unitSquareVertex i i)) (𝟙 _) ≫ B = F i) :
    Nonempty ((hoFunctor.map (F 0)).toFunctor ⋙ shiftFunctor (StableHomotopy hC) (1 : ℤ) ≅
      (hoFunctor.map (F 1)).toFunctor) := by
  obtain ⟨Z, hZ⟩ := exists_suspensionFamily B h
  have hi (i) : (hoFunctor.map Z).toFunctor ⋙ suspensionCorner hC i =
      (hoFunctor.map (F i)).toFunctor := by
    rw [← hF, ← hZ]
    exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp Z _).symm
  rw [← hi, ← hi]
  exact ⟨Functor.isoWhiskerLeft (hoFunctor.map Z).toFunctor (suspensionCornerIso hC)⟩

end SatakeTheory.StableHomotopy

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {B D : Type u} [Category.{v} B] [Category.{v} D] (Φ : Fin 2 × Fin 2 ⥤ B ⥤ D)

/-- A commutative square of functors, as a family of squares of the nerve. -/
def squareFamily : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) ⊗ nerve B ⟶ nerve D where
  app _ := ↾fun p => Functor.prod' (squareVertices p.1).monotone.functor p.2 ⋙
    Functor.uncurry.obj Φ
  naturality _ _ _ := rfl

/-- The square at an object is the square of the values. -/
theorem const_squareFamily (b : (nerve B) _⦋0⦌) :
    lift (𝟙 _) (SSet.const b) ≫ squareFamily Φ = squareNerveMap (Φ.flip.obj (nerveEquiv b)) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
  exact (congrArg (_ ≫ ·) ((congrArg (Φ.obj _).map (b.map_id 0)).trans ((Φ.obj _).map_id _))).trans
    (Category.comp_id _)

/-- A corner of the family is the functor there. -/
theorem squareFamily_corner (i j : Fin 2) :
    lift (SSet.const (unitSquareVertex i j)) (𝟙 _) ≫ squareFamily Φ = nerveMap (Φ.obj (i, j)) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
  exact (congrArg (· ≫ _) (congrArg (fun η => NatTrans.app η _) (Φ.map_id _))).trans
    (Category.id_comp _)

end CoherentNerve

namespace InfinityCat.DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Objects whose complexes are zero in the derived category are zero objects. -/
theorem isZeroVertex_of_isZero_Q [HasDerivedCategory.{w'} A]
    {x : (derivedInfinityCategory A) _⦋0⦌} (hx : IsZero (DerivedCategory.Q.obj (complexOf x))) :
    IsZeroVertex (derivedInfinityCategory A) x := by
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨o, ho⟩ := (isStableCategory_derivedInfinityCategory A).exists_zero
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_derived_iso ((isZero_Q_obj_complexOf ho).iso hx)
  exact isZeroVertex_of_iso i ho

variable (A)

/-- The inclusions of complexes in the cones of their identities. -/
def toCone : 𝟭 (CochainComplex A ℤ) ⟶ coneFunctor (𝟙 (𝟭 (CochainComplex A ℤ))) where
  app K := CochainComplex.mappingCone.inr (𝟙 K)
  naturality K L f :=
    (CochainComplex.mappingCone.triangleMap (𝟙 K) (𝟙 L) f f (by simp)).comm₂.symm

/-- The projections of the cones of identities to the translates. -/
def fromCone : coneFunctor (𝟙 (𝟭 (CochainComplex A ℤ))) ⟶ shiftFunctor _ (1 : ℤ) where
  app K := (CochainComplex.mappingCone.triangle (𝟙 K)).mor₃
  naturality K L f :=
    (CochainComplex.mappingCone.triangleMap (𝟙 K) (𝟙 L) f f (by simp)).comm₃.symm

/-- The composite is zero. -/
theorem toCone_fromCone : toCone A ≫ fromCone A =
    (0 : _ ⟶ (Functor.const _).obj (0 : CochainComplex A ℤ)) ≫ 0 := by
  ext K : 2
  exact (CochainComplex.mappingCone.inr_triangleδ (𝟙 K)).trans zero_comp.symm

section Squares

attribute [local instance 2000] Preorder.smallCategory

/-- The squares of complexes, the cones of their identities and their translates. -/
abbrev coneSquare : Fin 2 × Fin 2 ⥤ CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
  CoherentNerve.squareOf (toCone_fromCone A)

variable {A} {R : CochainComplex A ℤ ⥤ (IsFibrantComplex A).FullSubcategory}
  {η : 𝟭 _ ⟶ R ⋙ (IsFibrantComplex A).ι ⋙ (ChainComplex.cochainComplexEquivalence A).functor}
  (hη : ∀ K, QuasiIso (η.app K))

include hη

/-- A fibrant replacement takes these squares to suspension squares. -/
theorem coneSquare_mem (K : CochainComplex A ℤ) :
    diagramVertex (CoherentNerve.squareNerveMap ((coneSquare A).flip.obj K) ≫ nerveMap R ≫
      derivedOfFibrant A) ∈ (suspensionDiagrams (derivedInfinityCategory A)).obj (op ⦋0⦌) := by
  have := quasicategory_derivedInfinityCategory A
  have := HasDerivedCategory.standard A
  have hzero (L : CochainComplex A ℤ) (hL : IsZero (DerivedCategory.Q.obj L)) : IsZeroVertex
      (derivedInfinityCategory A)
        ((nerveMap R ≫ derivedOfFibrant A).app _ (nerveEquiv.symm L)) := by
    refine isZeroVertex_of_isZero_Q (hL.of_iso ?_)
    have := hη L
    exact (asIso (DerivedCategory.Q.map (η.app L))).symm
  have hS {X Y Z : CochainComplex A ℤ} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g')
      {w : f ≫ g = 0} {w' : f' ≫ g' = 0} (h : (ShortComplex.mk f' g' w').ShortExact) :
      (ShortComplex.mk f g w).ShortExact := by
    subst hf hg
    exact h
  have h₁ := congrArg (fun τ => NatTrans.app τ K)
    (CoherentNerve.squareOf_first (toCone_fromCone A) (by decide))
  have h₂ := congrArg (fun τ => NatTrans.app τ K)
    (CoherentNerve.squareOf_third (toCone_fromCone A) (by decide))
  have hv := CoherentNerve.squareNerveMap_vertex ((coneSquare A).flip.obj K)
  rw [mem_suspensionDiagrams_iff, homOfVertex_diagramVertex_eq]
  refine ⟨⟨?_, isPushoutSquare_replacement hη _ (isZero_zero _) ((congrArg₂ (· ≫ ·) h₁ h₂).trans
    (CochainComplex.mappingCone.inr_triangleδ (𝟙 K)))
    (hS h₁ h₂ (CochainComplex.mappingCone.shortExact_coneShortComplex (𝟙 K)))⟩, ?_⟩
  · exact (congrArg ((nerveMap R ≫ derivedOfFibrant A).app _) (hv 0 1)).symm ▸
      hzero 0 (DerivedCategory.Q.map_isZero (isZero_zero _))
  · exact (congrArg ((nerveMap R ≫ derivedOfFibrant A).app _) (hv 1 0)).symm ▸
      hzero _ (DerivedCategory.isZero_Q_obj_mappingCone_id K)

/-- A fibrant replacement commutes with translates. -/
theorem nonempty_replacement_shift_iso :
    Nonempty ((hoFunctor.map (nerveMap R ≫ derivedOfFibrant A)).toFunctor ⋙ shiftFunctor
        (SatakeTheory.StableHomotopy (isStableCategory_derivedInfinityCategory A)) (1 : ℤ) ≅
      (hoFunctor.map (nerveMap (shiftFunctor (CochainComplex A ℤ) (1 : ℤ)) ≫ nerveMap R ≫
        derivedOfFibrant A)).toFunctor) :=
  SatakeTheory.StableHomotopy.nonempty_family_shift_iso
    (isStableCategory_derivedInfinityCategory A)
    (B := CoherentNerve.squareFamily (coneSquare A) ≫ nerveMap R ≫ derivedOfFibrant A)
    (fun x => by
      rw [← Category.assoc, CoherentNerve.const_squareFamily]
      exact coneSquare_mem hη _)
    (F := fun i => nerveMap ((coneSquare A).obj (i, i)) ≫ nerveMap R ≫ derivedOfFibrant A)
    (fun i => by rw [← Category.assoc, CoherentNerve.squareFamily_corner])

end Squares

end InfinityCat.DerivedHo

namespace SatakeTheory.StableHomotopy

open CobordismGeneral.Localisation

variable {A : Type u} [Category.{v} A] {C : SSet.{max u v}} (hC : IsStableCategory C)

/-- The functor to the homotopy category given by a map of the nerve. -/
abbrev ofNerveMap (L : nerve A ⟶ C) : A ⥤ StableHomotopy hC :=
  nerveToHo ⋙ (hoFunctor.map L).toFunctor

variable [Abelian A] [IsGrothendieckAbelian.{w} A] {L : nerve (CochainComplex A ℤ) ⟶ C}
  (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)

include hL

/-- **A localisation of complexes commutes with translates.** -/
theorem nonempty_ofNerveMap_shift_iso :
    Nonempty (shiftFunctor (CochainComplex A ℤ) (1 : ℤ) ⋙ ofNerveMap hC L ≅
      ofNerveMap hC L ⋙ shiftFunctor _ (1 : ℤ)) := by
  have := hC.quasicategory
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨R, η, hη, hq⟩ := exists_fibrantReplacement.{w} A
  obtain ⟨a⟩ := nonempty_replacement_shift_iso hη
  obtain ⟨T, hT, h⟩ := exists_isEquivalence_of_isLocalizationAt hq hL
  obtain ⟨i⟩ := (areNaturallyEquivalent_of_natEquiv h).nonempty_iso_hoFunctor
  let D := isStableCategory_derivedInfinityCategory A
  obtain ⟨_, -⟩ := exists_isTriangulated_map (hC := D) (hD := hC) hT.preservesSmallColimits
  let q := nerveMap R ≫ derivedOfFibrant A
  let S := shiftFunctor (CochainComplex A ℤ) (1 : ℤ)
  let j : ofNerveMap hC L ≅ ofNerveMap D q ⋙ map D hC T := Functor.isoWhiskerLeft nerveToHo
    (i.symm ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp q T)))
  have hS : S ⋙ ofNerveMap D q = ofNerveMap D (nerveMap S ≫ q) := by
    have h := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (nerveMap S) q)
    rw [Cat.Hom.comp_toFunctor] at h
    exact (congrArg (· ⋙ (hoFunctor.map q).toFunctor) (nerveToHo_comp_nerveMap S).symm).trans
      ((Functor.assoc _ _ _).trans (congrArg (nerveToHo ⋙ ·) h.symm))
  exact ⟨Functor.isoWhiskerLeft S j ≪≫ Functor.isoWhiskerRight (eqToIso hS ≪≫
      Functor.isoWhiskerLeft nerveToHo a.symm) (map D hC T) ≪≫
    Functor.isoWhiskerLeft (ofNerveMap D q) ((map D hC T).commShiftIso (1 : ℤ)) ≪≫
    Functor.isoWhiskerRight j.symm (shiftFunctor _ (1 : ℤ))⟩

/-- **The derived category of a localisation of complexes** commutes with translates. -/
theorem nonempty_commShift_of_isLocalizationAt [HasDerivedCategory.{w'} A]
    {E : DerivedCategory A ⥤ StableHomotopy hC} (e : DerivedCategory.Q ⋙ E ≅ ofNerveMap hC L) :
    Nonempty (E.CommShift ℤ) := by
  obtain ⟨s⟩ := nonempty_ofNerveMap_shift_iso.{w} hC hL
  exact ⟨Functor.CommShift.ofOne (Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ shiftFunctor _ (1 : ℤ) ⋙ E)
    (DerivedCategory.Q ⋙ E ⋙ shiftFunctor _ (1 : ℤ)) _ _
    (Functor.isoWhiskerRight (DerivedCategory.Q.commShiftIso (1 : ℤ)).symm E ≪≫
      Functor.isoWhiskerLeft (shiftFunctor _ (1 : ℤ)) e ≪≫ s ≪≫ Functor.isoWhiskerRight e.symm _))⟩

end SatakeTheory.StableHomotopy

end
