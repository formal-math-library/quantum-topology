import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullbackScalar
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointDuality
import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.StarPullbackShift

/-!
# Poincaré duality from the operations on holonomic complexes

On a smooth proper scheme over an algebraically closed field of characteristic zero, the
operations on holonomic complexes make restriction from de Rham cohomology to compactly supported
de Rham cohomology of the whole space bijective on holonomic modules, given that `f_! ≅ f_*` for
the projections from the line and that duality commutes with the derived inverse image along the
map to the point.

The point of the operations and the point of `ClassicalLanglands.Point` agree by definition; facts
are carried from the second to the first along this equality, not by unfolding.

## Main results

* `LanglandsStatement.hasNatDuality_structureModuleOfDim_of_operations`,
  `LanglandsStatement.hasNatDuality_structureModule_of_operations`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands DerivedCategory ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison Opposite

universe u w

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

open SatakePackage

section FullSubcategory

variable {R : Type*} [Semiring R] {D : Type*} [Category D] [Preadditive D] [Linear R D]
  {Q : ObjectProperty D} {A : Q.FullSubcategory}

theorem exists_eq_smul_id_fullSubcategory (h : ∀ g : A.obj ⟶ A.obj, ∃ c : R, g = c • 𝟙 A.obj)
    (f : A ⟶ A) : ∃ c : R, f = c • 𝟙 A :=
  (h f.hom).imp fun _ hc => ObjectProperty.hom_ext _ hc

omit [Semiring R] [Linear R D] in
theorem id_ne_zero_fullSubcategory (h : 𝟙 A.obj ≠ 0) : 𝟙 A ≠ 0 :=
  fun e => h (congrArg (fun g => g.hom) e)

omit [Semiring R] [Linear R D] [Preadditive D] in
theorem subsingleton_hom_shift_fullSubcategory [HasShift D ℤ] [Q.IsStableUnderShift ℤ] {m : ℤ}
    (h : Subsingleton (A.obj ⟶ A.obj⟦m⟧)) : Subsingleton (A ⟶ A⟦m⟧) :=
  ⟨fun _ _ => Q.ι.map_injective (((Q.ι.commShiftIso m).app A).cancel_iso_hom_right _ _ |>.1
    (@Subsingleton.elim _ h _ _))⟩

omit [Semiring R] [Linear R D] [Preadditive D] in
/-- An isomorphism of functors on a full subcategory, at an object equal to `V`. -/
theorem nonempty_iso_obj_fullSubcategory {E : Type*} [Category E] {S T : D ⥤ E}
    (e : Q.ι ⋙ S ≅ Q.ι ⋙ T) {V : D} (hV : A.obj = V) : Nonempty (S.obj V ≅ T.obj V) := by
  subst hV
  exact ⟨e.app A⟩

/-- A natural duality on a full subcategory, given with its naturality, is one on the ambient
category. -/
theorem hasNatDuality_of_exists_fullSubcategory {k : Type*} [CommRing k] [Linear k D]
    {B : Q.FullSubcategory}
    (h : ∃ Φ : ∀ M, (A ⟶ M) → Module.Dual k (M ⟶ B), (∀ M, Function.Bijective (Φ M)) ∧
      ∀ ⦃M M'⦄ (x : A ⟶ M) (f : M ⟶ M') (y : M' ⟶ B), Φ M' (x ≫ f) y = Φ M x (f ≫ y)) :
    HasNatDuality Q k A.obj B.obj :=
  h.elim fun Φ h => HasNatDuality.of_fullSubcategory Φ h.1 h.2

end FullSubcategory

section Transport

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  (hY : Y = Point.point k)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include hY

/-- `O` of a point has only scalar endomorphisms. -/
theorem exists_eq_smul_id_structureModule
    (g : (singleFunctor _ 0).obj (structureModule Y) ⟶
      (singleFunctor _ 0).obj (structureModule Y)) :
    ∃ c : k, g = c • 𝟙 _ := by
  subst hY
  exact Point.exists_eq_smul_id_single g

/-- `O` of a point is not zero. -/
theorem id_structureModule_ne_zero : 𝟙 ((singleFunctor _ 0).obj (structureModule Y)) ≠ 0 := by
  subst hY
  exact Point.id_single_ne_zero

/-- `O` of a point has no maps into its other shifts. -/
theorem subsingleton_structureModule_hom_shift {m : ℤ} (hm : m ≠ 0) :
    Subsingleton ((singleFunctor _ 0).obj (structureModule Y) ⟶
      ((singleFunctor _ 0).obj (structureModule Y))⟦m⟧) := by
  subst hY
  exact Point.subsingleton_hom_shift hm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] (f : X ⟶ Y)

/-- The extraordinary inverse image from a point carries scalars to scalars. -/
theorem shriekPullback_map_smul_id_of_eq (c : k) :
    (shriekPullback f).map (c • 𝟙 ((singleFunctor _ 0).obj (structureModule Y))) =
      c • 𝟙 ((shriekPullback f).obj ((singleFunctor _ 0).obj (structureModule Y))) := by
  subst hY
  exact Point.shriekPullback_map_smul_id f c

variable [CharZero k]

/-- A natural duality between the inverse images of `O` of a point, shifted by the dimension and
back, gives one between the parts `O_n` and `O_n⟦2n⟧`. -/
theorem hasNatDuality_of_pairing
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (eA : A ≅ (shiftedInverseImage f).obj ((singleFunctor _ 0).obj (structureModule Y)))
    (hA : holonomicComplexes X A)
    (hd : HasNatDuality (holonomicComplexes X) k A
      ((shriekPullback f).obj ((singleFunctor _ 0).obj (structureModule Y)))) (n : ℕ) :
    HasNatDuality (holonomicComplexes X) k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  subst hY
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have h : (-fun q : ℕ × ℕ => (q.1 : ℤ) - q.2) = fun q => (q.2 : ℤ) - q.1 :=
    funext fun q => neg_sub _ _
  exact hasNatDuality_structureModuleOfDim f
    (eA ≪≫ (componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
        (iSup_dimensionPairLocus f) (-fun q : ℕ × ℕ => (q.1 : ℤ) - q.2)).mapIso
        (Point.derivedInverseImageStructureIso f) ≪≫
      eqToIso (congrArg (shiftedStructureModule f) h))
    (shriekPullbackStructureIso f) hA hd n

/-- A natural duality between `f^* U` and `f^! U`, for a complex `U` equal to `O` of a point, gives
one between the parts `O_n` and `O_n⟦2n⟧`, where `f^*` is a shift of the derived inverse image. -/
theorem hasNatDuality_of_starPullback {U : (holonomicComplexes Y).FullSubcategory}
    (hU : U.obj = (singleFunctor _ 0).obj (structureModule Y))
    (e : (holonomicComplexes Y).ι ⋙ starPullback f ≅
      (holonomicComplexes Y).ι ⋙ shiftedInverseImage f)
    (hf : ∀ V, holonomicComplexes Y V → holonomicComplexes X ((starPullback f).obj V))
    (hd : HasNatDuality (holonomicComplexes X) k ((starPullback f).obj U.obj)
      ((shriekPullback f).obj U.obj)) (n : ℕ) :
    HasNatDuality (holonomicComplexes X) k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  obtain ⟨e'⟩ := nonempty_iso_obj_fullSubcategory e hU
  obtain ⟨U, hU'⟩ := U
  obtain rfl : U = _ := hU
  exact hasNatDuality_of_pairing hY f e' (hf _ hU') hd n

end Transport

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (X : SmoothVariety k)

/-- Duality commutes with the derived inverse image along the map to the point. -/
abbrev PointDualCommutes : Type _ :=
  (holonomicComplexes (point (k := k)).obj).ι.op ⋙ (derivedInverseImage (toPoint X).hom).op ⋙
      duality X.obj ≅
    (holonomicComplexes (point (k := k)).obj).ι.op ⋙ duality (point (k := k)).obj ⋙
      derivedInverseImage (toPoint X).hom

variable [IsAlgClosed k] [IsProper X.obj.hom] (I : HolonomicInputs P)
  (hline : ∀ Y : SmoothVariety k, Nonempty
    (P.holBang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
      P.holPush (pullbackSnd (toPoint lineVariety) (toPoint Y))))
  (hcomm : PointDualCommutes X)

include I hline

/-- Over the map `p` to the point, `p^* O` and `p^! O` are in natural duality. -/
theorem hasNatDuality_toPoint :
    HasNatDuality (holonomicComplexes X.obj) k
      ((starPullback (toPoint X).hom).obj (holUnit (k := k)).obj)
      ((shriekPullback (toPoint X).hom).obj (holUnit (k := k)).obj) := by
  have : IsProper (toSchemeHom (toPoint X)) := ‹IsProper X.obj.hom›
  have hY : (point (k := k)).obj = Point.point k := rfl
  exact hasNatDuality_of_exists_fullSubcategory (Q := holonomicComplexes X.obj)
    (I.operations.exists_natBijective_of_isProper (k := k) hline
      (exists_eq_smul_id_fullSubcategory (A := holUnit) (exists_eq_smul_id_structureModule hY))
      (id_ne_zero_fullSubcategory (A := holUnit) (id_structureModule_ne_zero hY))
      (fun m hm => subsingleton_hom_shift_fullSubcategory (A := holUnit)
        (subsingleton_structureModule_hom_shift hY hm)) X
      fun r => ObjectProperty.hom_ext _ (shriekPullback_map_smul_id_of_eq hY (toPoint X).hom r))

include hcomm

/-- **Poincaré duality.** On a smooth proper scheme the maps `O_n ⟶ M` are, naturally in a bounded
complex `M` with holonomic cohomology, the functionals on the maps `M ⟶ O_n⟦2n⟧`. -/
theorem hasNatDuality_structureModuleOfDim_of_operations (n : ℕ) :
    HasNatDuality (holonomicComplexes X.obj) k
      ((singleFunctor _ 0).obj (structureModuleOfDim X.obj n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X.obj n))⟦((2 * n : ℕ) : ℤ)⟧) :=
  hasNatDuality_of_starPullback obj_point (toPoint X).hom (U := holUnit) rfl
    (starPullbackShiftIso (toPoint X).hom (P.dual point) hcomm) (P.star (toPoint X))
    (hasNatDuality_toPoint P X I hline) n

end SatakePackage.LanglandsStatement
