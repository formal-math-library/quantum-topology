import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ProjectionStarAdjunction

/-!
# Inverse images along projections with a factor of pure dimension

For `X` of pure dimension `n` and the projection `p : X × Y → Y`, where duality commutes with
`Lp^*`, the functor `p^!` is `p^*[2n]` on holonomic complexes; so it is for the map from the
affine line to the point.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_shift_holStar_iso_holPull`
* `ClassicalLanglands.ProperComparison.Operations.nonempty_shift_star_iso_pull_toPoint`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry TopologicalSpace

noncomputable section

namespace SatakePackage.ClassicalLanglands.ProperComparison

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

variable {k : Type u} [Field k]

instance : SmoothOfRelativeDimension 1 (lineVariety (k := k)).obj.hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (projectiveLine k).hom)

instance : SmoothOfRelativeDimension 1 (affineLineVariety (k := k)).obj.hom :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))).2
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      (projectiveLine.isStandardSmooth_algebraMap k))

variable [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

namespace HolonomicPreservation

/-- **`p^! ≅ p^*[2n]`** for a factor of pure dimension `n`. -/
theorem nonempty_shift_holStar_iso_holPull (X Y : SmoothVariety k) (n : ℕ)
    [SmoothOfRelativeDimension n X.obj.hom] (hcomm : Nonempty (ProjectionDual.{w} X Y)) :
    Nonempty (shiftFunctor (Hol.{w} Y) (2 * n : ℤ) ⋙
        P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ≅
      P.holPull (pullbackSnd (toPoint X) (toPoint Y))) := by
  obtain ⟨e⟩ := P.nonempty_starProjectionIso hcomm
  have : CompactSpace (pullbackVariety (toPoint X) (toPoint Y)).obj.left :=
    compactSpace_of_quasiCompact _
  let : ∀ i, HasDerivedCategory (SheafOfModules.{u} (restrictSheafRing (fstDimensionLocus X Y i)
      (differentialOperatorSheaf (pullbackVariety (toPoint X) (toPoint Y)).obj))) :=
    fun _ => HasDerivedCategory.standard _
  let L := derivedInverseImage.{w, w} (pullbackSnd (toPoint X) (toPoint Y)).hom
  let c : ∀ d : ℕ → ℤ, fstShift X Y d ≅ shiftFunctor _ (d n) := fun d =>
    componentShiftCongr _ _ (e := fun _ => d n) (fun i hi => by
      obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hi
      rw [dimensionLocus_unique hx
        ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := X.obj) n).ge trivial)]) ≪≫
      componentShiftConstIso _ _ _
  let j := (holonomicComplexes Y.obj).ι
  exact ⟨((holonomicComplexes _).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (shiftFunctor (Hol.{w} Y) (2 * n : ℤ))
      (e ≪≫ Functor.isoWhiskerLeft j (Functor.isoWhiskerLeft L (c fun i => -(i : ℤ)))) ≪≫
    Functor.isoWhiskerRight (j.commShiftIso (2 * n : ℤ)) (L ⋙ shiftFunctor _ (-(n : ℤ))) ≪≫
    Functor.isoWhiskerLeft j
      (Functor.isoWhiskerRight (L.commShiftIso (2 * n : ℤ)) (shiftFunctor _ (-(n : ℤ))) ≪≫
        Functor.isoWhiskerLeft L
          ((shiftFunctorAdd' _ (2 * n : ℤ) (-(n : ℤ)) (n : ℤ) (by ring)).symm ≪≫
            (c fun i => (i : ℤ)).symm) ≪≫
        (shriekProjectionIso X Y).symm))⟩

end HolonomicPreservation

end SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.ClassicalLanglands.ProperComparison.Operations

open _root_.ClassicalLanglands.ProperComparison

universe v

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

/-- What holds for the projection `X × pt → pt` holds for the map to the point. -/
theorem nonempty_shift_star_iso_pull_toPoint (X : SmoothVariety k) {n : ℤ}
    (e : shiftFunctor (H point) n ⋙ O.star (pullbackSnd (toPoint X) (toPoint point)) ≅
      O.pull (pullbackSnd (toPoint X) (toPoint point))) :
    Nonempty (shiftFunctor (H point) n ⋙ O.star (toPoint X) ≅ O.pull (toPoint X)) := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_lift (toPoint X) (toPoint (point (k := k))) (𝟙 X) (toPoint X)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  have : IsIso (toSchemeHom (toPoint (point (k := k)))) := inferInstanceAs (IsIso (𝟙 _))
  let q := toSchemeHom (pullbackFst (toPoint X) (toPoint (point (k := k))))
  have : IsIso q := (isPullback_pullbackVariety (toPoint X) (toPoint point)).isIso_fst_of_isIso
  have hc : toSchemeHom c ≫ q = 𝟙 _ := congrArg toSchemeHom hc₁
  have : IsIso (toSchemeHom c ≫ q) := by rw [hc]; infer_instance
  have : IsIso (toSchemeHom c) := IsIso.of_isIso_comp_right (toSchemeHom c) q
  obtain ⟨o⟩ := O.nonempty_star_iso_pull c
  obtain ⟨s⟩ := O.starComp c (pullbackSnd (toPoint X) (toPoint point))
  obtain ⟨t⟩ := O.pullComp c (pullbackSnd (toPoint X) (toPoint point))
  rw [← hc₂]
  exact ⟨Functor.isoWhiskerLeft _ s.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e _ ≪≫ Functor.isoWhiskerLeft _ o ≪≫ t⟩

end SatakePackage.ClassicalLanglands.ProperComparison.Operations
