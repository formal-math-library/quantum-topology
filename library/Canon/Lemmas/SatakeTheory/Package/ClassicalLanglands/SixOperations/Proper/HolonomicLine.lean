import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HomotopyInvariance
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.AffineLineExt
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ProjectionTwist
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicClauses
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicLineShift

/-!
# The comparison along the projective line for holonomic complexes

The inverse image of the point's unit object to the affine line is the functions in one degree,
whose maps to their shifts are the scalars. So homotopy invariance holds on holonomic complexes,
and with it `f_! ≅ f_*` for the projections from products with the projective line and for every
proper map, given the facts about closed immersions and that duality commutes with inverse
images along projections.

## Main results

* `ClassicalLanglands.ProperComparison.nonempty_holonomicInputs`
* `ClassicalLanglands.ProperComparison.HolonomicInputs.nonempty_bang_iso_push_line`
-/

universe v w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry TopologicalSpace DerivedCategory
  Opposite

noncomputable section

namespace SatakePackage.ClassicalLanglands.ProperComparison

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

namespace Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

/-- For a map to the point with a section the inverse image is bijective on the maps between the
shifts of the unit object, if the image has no maps into its other shifts and its non-zero
endomorphisms are invertible. -/
theorem bijective_star_map_unit {X : SmoothVariety k} (f : X ⟶ point) {s : point ⟶ X}
    (hs : s ≫ f = 𝟙 point) (hU : ¬ IsZero O.unitObject)
    (hend : ∀ h : (O.star f).obj O.unitObject ⟶ (O.star f).obj O.unitObject, h ≠ 0 → IsIso h)
    (hzero : ∀ m : ℤ, m ≠ 0 →
      ∀ h : ((O.star f).obj O.unitObject)⟦m⟧ ⟶ (O.star f).obj O.unitObject, h = 0) (m : ℤ) :
    Function.Bijective
      (fun g : O.unitObject⟦m⟧ ⟶ O.unitObject => (O.star f).map g) := by
  let i : O.star f ⋙ O.star s ≅ 𝟭 _ :=
    (O.starComp s f).some ≪≫ eqToIso (congrArg O.star hs) ≪≫ (O.star_id _).some
  refine ⟨fun g g' h => ?_, fun h => ?_⟩
  · have h' : (O.star f ⋙ O.star s).map g = (O.star f ⋙ O.star s).map g' :=
      congrArg (O.star s).map h
    rw [← cancel_epi (i.hom.app _)]
    exact ((i.hom.naturality g).symm.trans
      ((congrArg (· ≫ i.hom.app _) h').trans (i.hom.naturality g')))
  · by_cases hm : m = 0
    · subst hm
      let z : O.unitObject⟦(0 : ℤ)⟧ ≅ O.unitObject :=
        (shiftFunctorZero (H point) ℤ).app O.unitObject
      let h' : (O.star f).obj O.unitObject ⟶ (O.star f).obj O.unitObject :=
        (O.star f).map z.inv ≫ h
      let g : O.unitObject ⟶ O.unitObject :=
        i.inv.app O.unitObject ≫ (O.star s).map h' ≫ i.hom.app O.unitObject
      refine ⟨z.hom ≫ g, ?_⟩
      have hg : (O.star s).map ((O.star f).map g) = (O.star s).map h' := by
        rw [← cancel_mono (i.hom.app O.unitObject)]
        refine (i.hom.naturality g).trans ?_
        exact i.hom_inv_id_app_assoc _ _
      have key : (O.star f).map g = h' := by
        by_contra hne
        have := hend _ (sub_ne_zero.2 hne)
        have h0 : (O.star s).map ((O.star f).map g - h') = 0 := by
          rw [Functor.map_sub, hg, sub_self]
        have hz : IsZero ((O.star s).obj ((O.star f).obj O.unitObject)) := by
          refine (IsZero.iff_id_eq_zero _).2
            ((cancel_epi ((O.star s).map ((O.star f).map g - h'))).1 ?_)
          rw [Category.comp_id, comp_zero]
          exact h0
        exact hU (hz.of_iso (i.app O.unitObject).symm)
      dsimp only
      rw [Functor.map_comp, key, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id,
        Category.id_comp]
    · refine ⟨0, ?_⟩
      dsimp only
      rw [Functor.map_zero, ← cancel_epi ((((O.star f).commShiftIso m).app O.unitObject).inv),
        comp_zero]
      exact (hzero m hm _).symm

end Operations

/-- The affine line has a rational point. -/
theorem exists_point_affineLine {k : Type u} [Field k] :
    ∃ s : point ⟶ affineLineVariety (k := k), s ≫ toPoint affineLineVariety = 𝟙 point :=
  ⟨ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => (0 : k)))) (by
      refine (Spec.map_comp _ _).symm.trans ?_
      rw [show CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)) ≫
        CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => (0 : k)) = 𝟙 (CommRingCat.of k) from
          CommRingCat.hom_ext (RingHom.ext fun a => MvPolynomial.eval_C a)]
      exact Spec.map_id _)), hom_ext_point _ _⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

/-- **The inputs of the formal properties** from the adjunctions and duality along closed
immersions and projections. -/
theorem nonempty_holonomicInputs
    (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
      ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit)
    (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
      Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y))
    (starAdj : ∀ X Y : SmoothVariety k,
      Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
        P.holPush (pullbackSnd (toPoint X) (toPoint Y))))
    (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
      IsClosedImmersion (toSchemeHom g) →
      Nonempty (P.holPush g ⋙ P.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
        P.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))
    (hcomm : ∀ X Y : SmoothVariety k,
      Nonempty (HolonomicPreservation.ProjectionDual.{w} X Y)) :
    Nonempty (HolonomicInputs P) := by
  obtain ⟨twist, h₁, h₂, h₃⟩ := P.exists_projectionTwist hcomm starAdj
  exact ⟨⟨closedAdj, closedDual, starAdj, graphComp, twist, h₁, h₂, h₃⟩⟩

/-- The unit object of `Hol(pt)` has no maps into its non-zero shifts. -/
theorem eq_zero_holUnit_shift {m : ℤ} (hm : m ≠ 0)
    (g : (holUnit (k := k)) ⟶ (holUnit (k := k))⟦m⟧) : g = 0 := by
  let j := (holonomicComplexes (point (k := k)).obj).ι
  refine j.map_injective ?_
  rw [Functor.map_zero, ← cancel_mono ((j.commShiftIso m).app holUnit).hom, zero_comp]
  have h := subsingleton_hom_shift_single (obj_point (k := k)) hm
  exact h.elim _ _

/-- The unit object of `Hol(pt)` is not zero. -/
theorem not_isZero_holUnit : ¬ IsZero (holUnit (k := k)) := fun h => by
  have := id_single_ne_zero (obj_point (k := k))
  exact this
    ((IsZero.iff_id_eq_zero _).1 ((holonomicComplexes (point (k := k)).obj).ι.map_isZero h))

omit [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
theorem obj_affineLineVariety : (affineLineVariety (k := k)).obj = affineLineOver k := rfl

/-- A non-zero endomorphism of the functions of the affine line is invertible. -/
theorem isIso_of_ne_zero_lineFunctions {X : Over (Spec (CommRingCat.of k))}
    (hX : X = affineLineOver k)
    (h : (singleFunctor _ 0).obj (structureModule X) ⟶
      (singleFunctor _ 0).obj (structureModule X)) (hh : h ≠ 0) : IsIso h := by
  subst hX
  obtain ⟨g, rfl⟩ := (singleFunctor _ 0).map_surjective h
  obtain ⟨c, hc⟩ := (SixOperations.AffineLineExt.bijective_smul_id k).2 g
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hh (by rw [show g = 0 from hc.symm.trans (zero_smul k _), Functor.map_zero])
  have : IsIso g := isIso_of_eq_smul_id hc.symm hc0
  infer_instance

/-- The functions of the affine line have no maps into their non-zero shifts. -/
theorem eq_zero_of_shift_lineFunctions {X : Over (Spec (CommRingCat.of k))}
    (hX : X = affineLineOver k) (m : ℤ) (hm : m ≠ 0)
    (h : ((singleFunctor _ 0).obj (structureModule X))⟦m⟧ ⟶
      (singleFunctor _ 0).obj (structureModule X)) : h = 0 := by
  subst hX
  let S := (singleFunctor _ 0).obj (structureModule (affineLineOver k))
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, ((q + 1 : ℕ) : ℤ) = -m := ⟨(-m - 1).toNat, by omega⟩
    let := HasExt.standard (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))
    have := SixOperations.AffineLineExt.subsingleton_ext k q
    have : Subsingleton (S ⟶ S⟦((q + 1 : ℕ) : ℤ)⟧) :=
      (Abelian.Ext.homEquiv (n := q + 1)).symm.injective.subsingleton
    let c : (S⟦m⟧)⟦((q + 1 : ℕ) : ℤ)⟧ ≅ S :=
      (shiftFunctorCompIsoId _ m ((q + 1 : ℕ) : ℤ) (by omega)).app S
    refine (shiftFunctor _ ((q + 1 : ℕ) : ℤ)).map_injective ?_
    rw [Functor.map_zero, ← cancel_epi c.inv, comp_zero]
    exact Subsingleton.elim _ _
  · have : (S⟦m⟧).IsLE (-m) :=
      (TStructure.t (C := SheafOfModules.{u}
        (differentialOperatorSheaf (affineLineOver k)))).isLE_shift S 0 m (-m) (by omega)
    exact TStructure.t.zero_of_isLE_of_isGE h (-m) 0 (by omega) this inferInstance

/-- `a^* 1` is the functions, for a map `a` to the point. -/
def derivedInverseImageUnitIso {P' X : Over (Spec (CommRingCat.of k))} (hP : P' = Point.point k)
    (p : X ⟶ P') : (derivedInverseImage p).obj ((singleFunctor _ 0).obj (structureModule P')) ≅
      (singleFunctor _ 0).obj (structureModule X) := by
  subst hP
  exact Point.derivedInverseImageStructureIso p

/-- `a^! 1` is the shifted functions, for the map `a` from the affine line to the point. -/
def holPullUnitIso : (shriekPullback (toPoint (affineLineVariety (k := k))).hom).obj
      (holUnit (k := k)).obj ≅
    ((singleFunctor _ 0).obj
      (structureModule (affineLineVariety (k := k)).obj))⟦(1 : ℤ)⟧ :=
  haveI : CompactSpace (affineLineVariety (k := k)).obj.left := compactSpace_of_quasiCompact _
  letI (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
    (dimensionPairLocus (toPoint (affineLineVariety (k := k))).hom p)
      (differentialOperatorSheaf (affineLineVariety (k := k)).obj)))
  let a := (toPoint (affineLineVariety (k := k))).hom
  let e : shriekPullback.{w, w} a ≅ derivedInverseImage a ⋙ shiftFunctor _ (1 : ℤ) :=
    Functor.isoWhiskerLeft (derivedInverseImage a)
      (componentShiftCongr (pairwise_disjoint_dimensionPairLocus a) (iSup_dimensionPairLocus a)
        (e := fun _ => (1 : ℤ)) (fun p hp => by
          obtain ⟨x, hx₁, hx₂⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
          have h₁ : p.1 = 1 := dimensionLocus_unique hx₁
            ((dimensionLocus_eq_top_of_smoothOfRelativeDimension
              (X := (affineLineVariety (k := k)).obj) 1).ge trivial)
          have : SmoothOfRelativeDimension 0 (point (k := k)).obj.hom :=
            inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
          have h₂ : p.2 = 0 := dimensionLocus_unique hx₂
            ((dimensionLocus_eq_top_of_smoothOfRelativeDimension
              (X := (point (k := k)).obj) 0).ge trivial)
          omega) ≪≫ componentShiftConstIso _ _ _)
  e.app (holUnit (k := k)).obj ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (derivedInverseImageUnitIso obj_point a)

section Transport

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  {T : ObjectProperty C} [T.IsStableUnderShift ℤ]
  {S : C} {j : ℤ} {A : T.FullSubcategory}

omit [T.IsStableUnderShift ℤ] in
theorem isIso_of_ne_zero_of_iso_shift (e : A.obj ≅ S⟦j⟧)
    (hS : ∀ g : S ⟶ S, g ≠ 0 → IsIso g) (h : A ⟶ A) (hh : h ≠ 0) : IsIso h := by
  obtain ⟨g, hg⟩ := (shiftFunctor C j).map_surjective (e.inv ≫ h.hom ≫ e.hom)
  have h0 : g ≠ 0 := by
    rintro rfl
    refine hh (T.ι.map_injective ?_)
    rw [Functor.map_zero] at hg ⊢
    rw [← cancel_epi e.inv, ← cancel_mono e.hom]
    simpa using hg.symm
  have := hS g h0
  have h₁ : IsIso (e.inv ≫ h.hom ≫ e.hom) := hg ▸ inferInstance
  have : IsIso (h.hom ≫ e.hom) := IsIso.of_isIso_comp_left e.inv _
  have : IsIso (T.ι.map h) := IsIso.of_isIso_comp_right h.hom e.hom
  exact isIso_of_reflects_iso h T.ι

theorem eq_zero_of_shift_of_iso_shift (e : A.obj ≅ S⟦j⟧) {m : ℤ}
    (hS : ∀ g : S⟦m⟧ ⟶ S, g = 0) (h : A⟦m⟧ ⟶ A) : h = 0 := by
  let c : (A⟦m⟧).obj ≅ (S⟦m⟧)⟦j⟧ :=
    (T.ι.commShiftIso m).app A ≪≫ (shiftFunctor C m).mapIso e ≪≫ (shiftFunctorComm C j m).app S
  obtain ⟨g, hg⟩ := (shiftFunctor C j).map_surjective (c.inv ≫ h.hom ≫ e.hom)
  rw [hS g, Functor.map_zero] at hg
  refine T.ι.map_injective ?_
  rw [Functor.map_zero, ← cancel_epi c.inv, ← cancel_mono e.hom]
  simpa using hg.symm

end Transport

namespace HolonomicInputs

variable [IsAlgClosed k] (I : HolonomicInputs P)

variable (e₀ : shiftFunctor (Hol.{w} (point (k := k))) (2 : ℤ) ⋙
    P.holStar (toPoint affineLineVariety) ≅ P.holPull (toPoint affineLineVariety))

include e₀ in
omit [IsAlgClosed k] in
/-- The inverse image of the unit to the affine line is the functions in degree one. -/
theorem nonempty_star_unit_iso :
    Nonempty (((P.holStar (toPoint affineLineVariety)).obj holUnit).obj ≅
      ((singleFunctor _ 0).obj
        (structureModule (affineLineVariety (k := k)).obj))⟦(-1 : ℤ)⟧) := by
  let a := toPoint (affineLineVariety (k := k))
  let i : (P.holStar a).obj holUnit ≅ ((P.holPull a).obj holUnit)⟦(-2 : ℤ)⟧ :=
    (P.holStar a).mapIso
        ((shiftFunctorCompIsoId _ (-2 : ℤ) 2 (by omega)).app holUnit).symm ≪≫
      e₀.app _ ≪≫ ((P.holPull a).commShiftIso (-2 : ℤ)).app holUnit
  exact ⟨(holonomicComplexes (affineLineVariety (k := k)).obj).ι.mapIso i ≪≫
    ((holonomicComplexes (affineLineVariety (k := k)).obj).ι.commShiftIso (-2 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-2 : ℤ)).mapIso holPullUnitIso ≪≫
    ((shiftFunctorAdd' _ (1 : ℤ) (-2) (-1) (by omega)).app _).symm⟩

include I e₀ in
theorem isIso_of_ne_zero_star_unit
    (h : (I.operations.star (toPoint affineLineVariety)).obj I.operations.unitObject ⟶
      (I.operations.star (toPoint affineLineVariety)).obj I.operations.unitObject)
    (hh : h ≠ 0) : IsIso h :=
  isIso_of_ne_zero_of_iso_shift
    (T := holonomicComplexes (affineLineVariety (k := k)).obj)
    (S := (singleFunctor _ 0).obj (structureModule (affineLineVariety (k := k)).obj))
    (A := (P.holStar (toPoint affineLineVariety)).obj holUnit)
    (nonempty_star_unit_iso e₀).some
    (fun g hg => isIso_of_ne_zero_lineFunctions obj_affineLineVariety g hg) h hh

include I e₀ in
theorem eq_zero_of_shift_star_unit (m : ℤ) (hm : m ≠ 0)
    (h : ((I.operations.star (toPoint affineLineVariety)).obj I.operations.unitObject)⟦m⟧ ⟶
      (I.operations.star (toPoint affineLineVariety)).obj I.operations.unitObject) : h = 0 :=
  eq_zero_of_shift_of_iso_shift
    (T := holonomicComplexes (affineLineVariety (k := k)).obj)
    (S := (singleFunctor _ 0).obj (structureModule (affineLineVariety (k := k)).obj))
    (A := (P.holStar (toPoint affineLineVariety)).obj holUnit)
    (nonempty_star_unit_iso e₀).some
    (fun g => eq_zero_of_shift_lineFunctions obj_affineLineVariety m hm g) h

omit e₀ in
include I in
/-- **`f_! ≅ f_*` along the projections from products with the projective line.** -/
theorem nonempty_bang_iso_push_line
    (hcomm : ∀ X Y : SmoothVariety k,
      Nonempty (HolonomicPreservation.ProjectionDual.{w} X Y)) (V : SmoothVariety k) :
    Nonempty (I.operations.bang (pullbackSnd (toPoint lineVariety) (toPoint V)) ≅
      I.operations.push (pullbackSnd (toPoint lineVariety) (toPoint V))) := by
  obtain ⟨s, hs⟩ := exists_point_affineLine (k := k)
  obtain ⟨e₀⟩ := I.operations.nonempty_shift_star_iso_pull_toPoint affineLineVariety
    (P.nonempty_shift_holStar_iso_holPull affineLineVariety point 1 (hcomm _ _)).some
  have hbij := I.operations.bijective_star_map_unit (toPoint affineLineVariety) hs
    not_isZero_holUnit (I.isIso_of_ne_zero_star_unit e₀) (I.eq_zero_of_shift_star_unit e₀)
  exact I.operations.nonempty_bang_iso_push_line_of_point
    (fun M hM => IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      (isZero_of_shriekPullback_at_points M.property fun x =>
        (holonomicComplexes (point (k := k)).obj).ι.map_isZero (hM x)))
    (fun m hm g => eq_zero_holUnit_shift hm g) (n := 2) (by omega)
    (fun Y => P.nonempty_shift_holStar_iso_holPull lineVariety Y 1 (hcomm _ _))
    (fun Y => P.nonempty_shift_holStar_iso_holPull affineLineVariety Y 1 (hcomm _ _)) e₀ hbij V

include I in
/-- **Proper maps: `f_! ≅ f_*` on holonomic complexes**, with no hypothesis on the line. -/
theorem nonempty_exceptional_iso_of_projectionDual
    (hcomm : ∀ X Y : SmoothVariety k,
      Nonempty (HolonomicPreservation.ProjectionDual.{w} X Y))
    {Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
    [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom] (f : Y ⟶ Y') [IsProper f.left] :
    Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
      (holonomicComplexes Y).ι ⋙ directImage f) :=
  I.nonempty_exceptional_iso_of_isProper f (I.nonempty_bang_iso_push_line hcomm)

end HolonomicInputs

end SatakePackage.ClassicalLanglands.ProperComparison
