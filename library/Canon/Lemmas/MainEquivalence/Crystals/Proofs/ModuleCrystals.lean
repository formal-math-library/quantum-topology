import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CrystalMultiples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Crystals of complexes of modules, their shifts and their multiples

On a smooth affine scheme complexes of modules over the operators are crystals, by an equivalence
under which derived inverse image is pullback.  It can be chosen compatible with shifts, and with
the multiples of the maps out of the free module.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.moduleCrystal`: the equivalence.
* `SatakeTheory.CoarseFunctor.Joint.isCrystalFunctor_moduleCrystal`: it is the functor of the
  crystals of complexes.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_moduleCrystal_shift_iso`: shifts.
* `SatakeTheory.CoarseFunctor.Joint.moduleCrystal_map_smul`: multiples.
* `SatakeTheory.CoarseFunctor.Joint.derivedPullbackCompModuleCrystal`: pullback.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.SmoothCrystals
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory.CoarseFunctor.Joint

/-- The equivalence of a localisation of complexes commutes with shifts. -/
theorem nonempty_shift_iso_of_isLocalizationAt {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    [IsGrothendieckAbelian.{u} A] [HasDerivedCategory.{u} A] {C : SSet.{u + 1}}
    (hC : IsStableCategory C) {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    {E : DerivedCategory A ⥤ hoFunctor.obj C}
    (hE : Nonempty (DerivedCategory.Q ⋙ E ≅
      nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map L)))
    (K : DerivedCategory A) (n : ℤ) :
    Nonempty (E.obj (K⟦n⟧) ≅ (shiftFunctor (StableHomotopy hC) n).obj (E.obj K)) := by
  obtain ⟨e⟩ := hE
  let := suspensionHasShift hC
  let K₀ := DerivedCategory.Q.objPreimage K
  let i : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
  let j : DerivedCategory.Q.obj (K₀⟦n⟧) ≅ (DerivedCategory.Q.obj K₀)⟦n⟧ :=
    (DerivedCategory.Q.commShiftIso n).app K₀
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n _ _).1
    (isShift_app_of_derived_iso.{u, u} hC hL j)
  exact ⟨E.mapIso ((shiftFunctor _ n).mapIso i.symm ≪≫ j.symm) ≪≫ e.app _ ≪≫ a.symm ≪≫
    (shiftFunctor (hoFunctor.obj C) n).mapIso ((e.app K₀).symm ≪≫ E.mapIso i)⟩

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable [CharZero k]

section Local

attribute [local instance] functionsModule

variable {A B R : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- A functor on the derived category of modules over the operators given by the crystals of
complexes. -/
def IsCrystalFunctor (E : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
    AlgSheaves (deRhamSpec k) R) : Prop :=
  ∃ c : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
      Prestack.QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))),
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) c ∧
    AreNaturallyEquivalent
      (c ≫ restrictSchemeDeRham (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))))
      (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
        restrictFiniteType k R) ∧
    Nonempty (DerivedCategory.Q ⋙ E ≅
      nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map c))

/-- In coordinates such equivalences exist. -/
theorem exists_isCrystalFunctor {n : ℕ} (c : CoordinateSystem k R (Fin n)) :
    ∃ E : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      AlgSheaves (deRhamSpec k) R, IsCrystalFunctor E ∧ E.IsEquivalence := by
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  let p := 𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))
  have hT := isEquivalence_toAnimated k
  obtain ⟨c, hc, hcr⟩ := exists_crystals_localisation_schemeDeRham σ p hT
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (Prestack.QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k R)))) : SSet.{u + 1}) :=
    (isEquivalence_underlyingMap_restrictTo (isCoCartesianFibration_moduleFamilyProj k) _
      (whiskerRight_schemeDeRhamPoints_algebra p)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham p hT)).1
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} (differentialOperators k R))
    (ComplexShape.up ℤ)
  let L := nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map c)
  have : L.IsLocalization W := isLocalization_nerveToHo_comp hc
  exact ⟨(Localization.uniq DerivedCategory.Q L W).functor,
    ⟨c, hc, hcr, ⟨Localization.compUniqFunctor DerivedCategory.Q L W⟩⟩,
    (Localization.uniq DerivedCategory.Q L W).isEquivalence_functor⟩

namespace IsCrystalFunctor

variable {E E' : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
  AlgSheaves (deRhamSpec k) R}

/-- Being such a functor is invariant under isomorphisms. -/
theorem of_iso (h : IsCrystalFunctor E) (e : E ≅ E') : IsCrystalFunctor E' := by
  obtain ⟨c, hc, hcr, ⟨i⟩⟩ := h
  exact ⟨c, hc, hcr, ⟨Functor.isoWhiskerLeft DerivedCategory.Q e.symm ≪≫ i⟩⟩

/-- They commute with shifts. -/
theorem nonempty_shift_iso (h : IsCrystalFunctor E) (K : DerivedCategory _) (m : ℤ) :
    Nonempty (E.obj (K⟦m⟧) ≅ (shiftFunctor (StableHomotopy (Prestack.isStableCategory_qcoh _))
      m).obj (E.obj K)) := by
  obtain ⟨c, hc, -, hQ⟩ := h
  exact nonempty_shift_iso_of_isLocalizationAt _ hc hQ K m

/-- In coordinates they take multiples of maps out of the free module to multiples of sheaves. -/
theorem map_smul (h : IsCrystalFunctor E) {n : ℕ} (c : CoordinateSystem k R (Fin n))
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (f : DerivedCategory.freeObject (differentialOperators k R) ⟶ K) (a : k) :
    E.map (a • f) = E.map f ≫ sectionScalar _ a := by
  obtain ⟨b, -, hb, hQ⟩ := h
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  exact map_smul_freeObject σ (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))))
    (isEquivalence_toAnimated k) hb hQ f a

/-- Derived inverse image is pullback. -/
theorem nonempty_square {f : A →ₐ[k] B}
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))} (hG : IsInverseImageAlong f G)
    {EA : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      AlgSheaves (deRhamSpec k) A} (hA : IsCrystalFunctor EA)
    {EB : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
      AlgSheaves (deRhamSpec k) B} (hB : IsCrystalFunctor EB) :
    Nonempty (G ⋙ EB ≅ EA ⋙ algHomPullback (deRhamSpec k) f) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨a, -, ha, ⟨ea⟩⟩ := hA
  obtain ⟨b, -, hb, ⟨eb⟩⟩ := hB
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k B)
  have := isSeparated_algSpec (CommAlgCat.of k B)
  obtain ⟨G', -, -, -, -, -, h', ⟨e⟩⟩ := exists_inverseImage_crystals
    (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)))) (𝟙 _)
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (structureMap k A B)).op)
    ((Category.id_comp _).trans (Category.comp_id _).symm) (isEquivalence_toAnimated k) ha ea hb eb
  obtain ⟨i⟩ := hG.nonempty_iso (f := f) h'
  exact ⟨Functor.isoWhiskerRight i EB ≪≫ e⟩

end IsCrystalFunctor

end Local

/-- Every smooth algebra is a retract of one with coordinates: a functor given by the crystals of
complexes over the latter. -/
def IsRetractCrystalFunctor {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (F : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      AlgSheaves (deRhamSpec k) R) : Prop :=
  ∃ (n : ℕ) (V : Type u) (_ : CommRing V) (_ : Algebra k V) (_ : Algebra.Smooth k V)
    (_ : CoordinateSystem k V (Fin n)) (i : R →ₐ[k] V) (r : V →ₐ[k] R)
    (G : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k V)))
    (E : DerivedCategory (ModuleCat.{u} (differentialOperators k V)) ⥤
      AlgSheaves (deRhamSpec k) V),
    r.comp i = AlgHom.id k R ∧ IsInverseImageAlong i G ∧ IsCrystalFunctor E ∧ E.IsEquivalence ∧
      Nonempty (F ≅ G ⋙ E ⋙ algHomPullback (deRhamSpec k) r)

namespace IsRetractCrystalFunctor

variable {A B R : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  {F : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ AlgSheaves (deRhamSpec k) R}

variable (k R) in
/-- They exist. -/
theorem exists_isRetractCrystalFunctor :
    ∃ F : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      AlgSheaves (deRhamSpec k) R, IsRetractCrystalFunctor F := by
  obtain ⟨n, V, _, _, _, i, r, hir, ⟨c⟩⟩ := exists_coordinateSystem_retraction k R
  obtain ⟨G, hG⟩ := exists_isInverseImageAlong i
  obtain ⟨E, hE, hE'⟩ := exists_isCrystalFunctor c
  exact ⟨_, n, V, _, _, ‹_›, c, i, r, G, E, hir, hG, hE, hE', ⟨Iso.refl _⟩⟩

/-- They are equivalences. -/
theorem isEquivalence (hF : IsRetractCrystalFunctor F) : F.IsEquivalence := by
  obtain ⟨n, V, _, _, _, c, i, r, Gi, E, hir, hGi, hE, _, ⟨e⟩⟩ := hF
  obtain ⟨Gr, hGr⟩ := exists_isInverseImageAlong r
  obtain ⟨Gε, hGε⟩ := exists_isInverseImageAlong (i.comp r)
  obtain ⟨eε⟩ := hE.nonempty_square hGε hE
  obtain ⟨Gid, hGid⟩ := exists_isInverseImageAlong (AlgHom.id k R)
  obtain ⟨a₁⟩ := hGi.nonempty_comp_iso hir.symm hGr hGid
  obtain ⟨a₂⟩ := hGid.nonempty_id_iso
  obtain ⟨b⟩ : Nonempty (Gr ⋙ Gi ≅ Gε) := hGr.nonempty_comp_iso rfl hGi hGε
  have := isEquivalence_of_retract (a₁ ≪≫ a₂)
    (eqToIso (algHomPullback_retraction (deRhamSpec k) hir)) E
    (Functor.isoWhiskerRight b E ≪≫ eε ≪≫
      Functor.isoWhiskerLeft E (eqToIso (algHomPullback_comp (deRhamSpec k) r i)))
  exact Functor.isEquivalence_of_iso e.symm

/-- Derived inverse image is pullback. -/
theorem nonempty_square {f : A →ₐ[k] B}
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))} (h : IsInverseImageAlong f G)
    {FA : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      AlgSheaves (deRhamSpec k) A} (hA : IsRetractCrystalFunctor FA)
    {FB : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
      AlgSheaves (deRhamSpec k) B} (hB : IsRetractCrystalFunctor FB) :
    Nonempty (G ⋙ FB ≅ FA ⋙ algHomPullback (deRhamSpec k) f) := by
  obtain ⟨n, V, _, _, _, c, i, r, Gi, E, hir, hGi, hE, _, ⟨e⟩⟩ := hA
  obtain ⟨d, W, _, _, _, c', j, s, Gj, E', hjs, hGj, hE', _, ⟨e'⟩⟩ := hB
  let φ : V →ₐ[k] W := (j.comp f).comp r
  obtain ⟨Gφ, hGφ⟩ := exists_isInverseImageAlong φ
  obtain ⟨eφ⟩ := hE.nonempty_square hGφ hE'
  obtain ⟨H, hH⟩ := exists_isInverseImageAlong (j.comp f)
  obtain ⟨a⟩ := h.nonempty_comp_iso rfl hGj hH
  obtain ⟨b⟩ := hGi.nonempty_comp_iso (g := φ)
    (by rw [AlgHom.comp_assoc, hir, AlgHom.comp_id]) hGφ hH
  have hφ : algHomPullback (deRhamSpec k) φ ⋙ algHomPullback (deRhamSpec k) s =
      algHomPullback (deRhamSpec k) r ⋙ algHomPullback (deRhamSpec k) f :=
    algHomPullback_comm _ (by
      rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hjs, AlgHom.id_comp])
  obtain ⟨t⟩ := nonempty_square_of_retract (a ≪≫ b.symm) eφ (eqToIso hφ)
  exact ⟨Functor.isoWhiskerLeft G e' ≪≫ t ≪≫
    Functor.isoWhiskerRight e.symm (algHomPullback (deRhamSpec k) f)⟩

/-- They commute with shifts. -/
theorem nonempty_shift_iso (hF : IsRetractCrystalFunctor F) (K : DerivedCategory _) (m : ℤ) :
    Nonempty (F.obj (K⟦m⟧) ≅ (shiftFunctor (StableHomotopy (Prestack.isStableCategory_qcoh _))
      m).obj (F.obj K)) := by
  obtain ⟨n, V, _, _, _, c, i, r, Gi, E, -, hGi, hE, _, ⟨e⟩⟩ := hF
  obtain ⟨a⟩ := hGi.nonempty_shift_iso K m
  obtain ⟨b⟩ := hE.nonempty_shift_iso (Gi.obj K) m
  let f := (deRhamSpec k).map (CommAlgCat.ofHom r).op
  let P := StableHomotopy.map (Prestack.isStableCategory_qcoh _)
    (Prestack.isStableCategory_qcoh _) (Prestack.underlyingPullback f)
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := Prestack.isStableCategory_qcoh _) (hD := Prestack.isStableCategory_qcoh _)
    (Prestack.preservesSmallColimits_underlyingPullback_field f)
  exact ⟨e.app _ ≪≫ P.mapIso (E.mapIso a ≪≫ b) ≪≫ (P.commShiftIso m).app _ ≪≫
    (CategoryTheory.shiftFunctor (StableHomotopy (Prestack.isStableCategory_qcoh _)) m).mapIso
      (e.app K).symm⟩

/-- In coordinates they are given by the crystals of complexes. -/
theorem isCrystalFunctor (hF : IsRetractCrystalFunctor F) {n : ℕ}
    (c : CoordinateSystem k R (Fin n)) : IsCrystalFunctor F := by
  obtain ⟨n, V, _, _, _, c', i, r, Gi, E, hir, hGi, hE, _, ⟨e⟩⟩ := hF
  obtain ⟨E', hE', -⟩ := exists_isCrystalFunctor c
  obtain ⟨e'⟩ := hE'.nonempty_square hGi hE
  obtain ⟨θ⟩ := nonempty_iso_of_retraction e e' (algHomPullback_retraction (deRhamSpec k) hir)
  exact hE'.of_iso θ

end IsRetractCrystalFunctor

section Crystal

variable (k) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- **The crystal of a complex of modules over the operators** of a smooth algebra. -/
def moduleCrystal : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
    AlgSheaves (deRhamSpec k) R :=
  (IsRetractCrystalFunctor.exists_isRetractCrystalFunctor k R).choose

theorem isRetractCrystalFunctor_moduleCrystal : IsRetractCrystalFunctor (moduleCrystal k R) :=
  (IsRetractCrystalFunctor.exists_isRetractCrystalFunctor k R).choose_spec

/-- It is an equivalence. -/
instance isEquivalence_moduleCrystal : (moduleCrystal k R).IsEquivalence :=
  (isRetractCrystalFunctor_moduleCrystal k R).isEquivalence

/-- It commutes with shifts. -/
theorem nonempty_moduleCrystal_shift_iso
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (n : ℤ) :
    Nonempty ((moduleCrystal k R).obj (K⟦n⟧) ≅ (shiftFunctor (StableHomotopy
      (Prestack.isStableCategory_qcoh _)) n).obj ((moduleCrystal k R).obj K)) :=
  (isRetractCrystalFunctor_moduleCrystal k R).nonempty_shift_iso K n

/-- **In coordinates it is given by the crystals of complexes.** -/
theorem isCrystalFunctor_moduleCrystal {n : ℕ} (c : CoordinateSystem k R (Fin n)) :
    IsCrystalFunctor (moduleCrystal k R) :=
  (isRetractCrystalFunctor_moduleCrystal k R).isCrystalFunctor c

/-- In coordinates it takes multiples of maps out of the free module to multiples of sheaves. -/
theorem moduleCrystal_map_smul {n : ℕ} (c : CoordinateSystem k R (Fin n))
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (f : DerivedCategory.freeObject (differentialOperators k R) ⟶ K) (a : k) :
    (moduleCrystal k R).map (a • f) = (moduleCrystal k R).map f ≫ sectionScalar _ a :=
  (isCrystalFunctor_moduleCrystal k R c).map_smul c f a

variable {k} {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B]
  [Algebra k B] [Algebra.Smooth k B] (f : A →ₐ[k] B)

/-- **Pullback of crystals is the derived inverse image.** -/
def derivedPullbackCompModuleCrystal :
    derivedPullback f ⋙ moduleCrystal k B ≅ moduleCrystal k A ⋙ algHomPullback (deRhamSpec k) f :=
  (IsRetractCrystalFunctor.nonempty_square (isInverseImageAlong_derivedPullback f)
    (isRetractCrystalFunctor_moduleCrystal k A) (isRetractCrystalFunctor_moduleCrystal k B)).some

end Crystal

end SatakeTheory.CoarseFunctor.Joint

end
