import Canon.Lemmas.LanglandsSatake.ExternalProduct.PointPushforward
import Canon.Lemmas.LanglandsSatake.Fibre.RetractionClass
import Canon.Lemmas.SatakeTheory.DModuleFunctors.LineOrigin

/-!
# The derived inverse image of a module supported at the origin of the line

The derived inverse image keeps complexes bounded above. Along a closed immersion of codimension
`c` the derived inverse image of the pushforward of a module `M` is `M` in degree `-c`. So along
the origin of the affine line the derived inverse image of the delta module is the ground field in
degree `-1`, where it is a `Tor`, and the inverse image in degree zero vanishes.

## Main results

* `SatakeTheory.DModuleFunctors.isLE_derivedInverseImage`
* `SatakeTheory.DModuleFunctors.nonempty_derivedInverseImage_pushforwardDModule_iso`
* `SatakeTheory.DModuleFunctors.nonempty_derivedInverseImage_delta_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsSatake

namespace SatakeTheory.DModuleFunctors

section Bounded

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The derived inverse image keeps upper bounds of complexes. -/
theorem isLE_derivedInverseImage (f : X ⟶ Y)
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))) (n : ℤ) [M.IsLE n] :
    ((derivedInverseImage f).obj M).IsLE n := by
  obtain ⟨K, hK, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isLE n
  refine (isLE_iff _ n).2 fun i hi => IsZero.of_iso ?_ ((homologyFunctor _ i).mapIso
    ((derivedInverseImage f).mapIso e ≪≫
      (RelativeBimodule.derivedTensorFactors (constantsHom Y) (transferBimodule f)).app K))
  refine IsZero.of_iso ?_ ((homologyFunctorFactors _ i).app _)
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (HomologicalComplex.ExactAt.of_isZero ((IsZero.iff_id_eq_zero _).2
      (HomologicalComplex₂.total.hom_ext _ fun p q h => ?_)))
  refine IsZero.eq_of_src ?_ _ _
  by_cases hp : n < p
  · exact (HomologicalComplex.eval _ _ q).map_isZero
      ((RelativeBimodule.tensorResolution (constantsHom Y) (transferBimodule f)).map_isZero
        (K.isZero_of_isStrictlyLE n p hp))
  · exact DerivedTensor.isZero_extendedResolution (constantsHom Y) (transferBimodule f) q
      (by have h' : p + q = i := h; omega) _

end Bounded

/-- A retraction of a functor `push` by `pull`, read in the categories over which the two lie. -/
def isoOfRetraction {H H' D D' : Type*} [Category* H] [Category* H'] [Category* D] [Category* D']
    {ι : H ⥤ D} {ι' : H' ⥤ D'} {push : H ⥤ H'} {pull : H' ⥤ H} {dir : D ⥤ D'} {shr : D' ⥤ D}
    (hpush : push ⋙ ι' ≅ ι ⋙ dir) (hpull : pull ⋙ ι ≅ ι' ⋙ shr) (u : push ⋙ pull ≅ 𝟭 H) :
    ι ⋙ dir ⋙ shr ≅ ι :=
  Functor.isoWhiskerRight hpush.symm shr ≪≫ Functor.isoWhiskerLeft push hpull.symm ≪≫
    Functor.isoWhiskerRight u ι

variable {k : Type u} [Field k]

/-- The parts of the origin of the line have dimension zero, in the part of dimension one. -/
theorem dimension_lineOrigin (p : ℕ × ℕ) (hp : dimensionPairLocus (lineOrigin k) p ≠ ⊥) :
    (p.1 : ℤ) - p.2 = -1 := by
  obtain ⟨x, hx₁, hx₂⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
  have := smoothOfRelativeDimension_affineLineOver (k := k)
  have : SmoothOfRelativeDimension 0 (Point.point k).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  rw [dimensionLocus_unique hx₁
      ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := Point.point k) 0).ge trivial),
    dimensionLocus_unique hx₂
      ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := affineLineOver k) 1).ge trivial)]
  rfl

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom]
  [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]

/-- Along a closed immersion `g` the extraordinary inverse image of the direct image of a holonomic
complex is the complex. -/
theorem nonempty_directImage_shriekPullback_iso (g : X ⟶ Y) [IsClosedImmersion g.left] :
    Nonempty ((holonomicComplexes X).ι ⋙ directImage g ⋙ shriekPullback g ≅
      (holonomicComplexes X).ι) := by
  let X' : SmoothVariety k := ⟨X, ‹_›, ‹_›, ‹_›⟩
  let Y' : SmoothVariety k := ⟨Y, ‹_›, ‹_›, ‹_›⟩
  let g' : X' ⟶ Y' := ObjectProperty.homMk g
  have : IsClosedImmersion (toSchemeHom g') := ‹IsClosedImmersion g.left›
  let P : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨u⟩ := nonempty_pull_push_iso P I g'
  exact ⟨isoOfRetraction (push := P.holPush g') (pull := P.holPull g')
    (ObjectProperty.liftCompιIso _ _ _) (ObjectProperty.liftCompιIso _ _ _) u⟩

/-- **Along a closed immersion of codimension `c` the derived inverse image of the pushforward of a
module is the module in degree `-c`.** -/
theorem nonempty_derivedInverseImage_pushforwardDModule_iso (g : X ⟶ Y) [IsClosedImmersion g.left]
    (c : ℤ) (h : ∀ p : ℕ × ℕ, dimensionPairLocus g p ≠ ⊥ → (p.1 : ℤ) - p.2 = -c)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    Nonempty ((derivedInverseImage g).obj ((singleFunctor _ 0).obj ((pushforwardDModule g).obj M)) ≅
      ((singleFunctor _ 0).obj M)⟦c⟧) := by
  obtain ⟨u⟩ := nonempty_directImage_shriekPullback_iso g
  obtain ⟨σ⟩ := nonempty_shriekPullback_iso_of_difference g (-c) h
  obtain ⟨ε⟩ := nonempty_directImage_single_iso g
  let L := (derivedInverseImage g).obj ((singleFunctor _ 0).obj ((pushforwardDModule g).obj M))
  let e : L⟦-c⟧ ≅ (singleFunctor _ 0).obj M :=
    (σ.app _).symm ≪≫ (shriekPullback g).mapIso (ε.app M).symm ≪≫
      u.app ⟨(singleFunctor _ 0).obj M, holonomicComplexes_single _ hM⟩
  exact ⟨(shiftFunctorCompIsoId _ (-c) c (neg_add_cancel c)).symm.app L ≪≫
    (shiftFunctor _ c).mapIso e⟩

/-- **The derived inverse image of the delta module at the origin of the line is the ground field in
degree `-1`.** -/
theorem nonempty_derivedInverseImage_delta_iso :
    Nonempty ((derivedInverseImage (lineOrigin k)).obj ((singleFunctor _ 0).obj
        ((pushforwardDModule (lineOrigin k)).obj (structureModule (Point.point k)))) ≅
      ((singleFunctor _ 0).obj (structureModule (Point.point k)))⟦(1 : ℤ)⟧) :=
  have : IsSeparated (Point.point k).hom := inferInstanceAs (IsSeparated (𝟙 _))
  have : QuasiCompact (Point.point k).hom := inferInstanceAs (QuasiCompact (𝟙 _))
  have : IsSeparated (affineLineOver k).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have : QuasiCompact (affineLineOver k).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  nonempty_derivedInverseImage_pushforwardDModule_iso (lineOrigin k) 1 dimension_lineOrigin
    isHolonomicDModule_structureModule

/-- The homology of the derived inverse image of the delta module in degree `-1` is the ground
field: a `Tor`. -/
theorem nonempty_homology_derivedInverseImage_delta_iso :
    Nonempty ((homologyFunctor _ (-1)).obj ((derivedInverseImage (lineOrigin k)).obj
        ((singleFunctor _ 0).obj
          ((pushforwardDModule (lineOrigin k)).obj (structureModule (Point.point k))))) ≅
      structureModule (Point.point k)) := by
  obtain ⟨e⟩ := nonempty_derivedInverseImage_delta_iso.{w} (k := k)
  let s : shiftFunctor _ (1 : ℤ) ⋙ homologyFunctor
      (SheafOfModules.{u} (differentialOperatorSheaf (Point.point k))) (-1) ≅ homologyFunctor _ 0 :=
    (homologyFunctor _ 0).shiftIso 1 (-1) 0 (by lia)
  exact ⟨(homologyFunctor _ (-1)).mapIso e ≪≫ s.app _ ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _⟩

/-- The homology of the derived inverse image of the delta module vanishes outside degree `-1`. -/
theorem isZero_homology_derivedInverseImage_delta (i : ℤ) (hi : i ≠ -1) :
    IsZero ((homologyFunctor _ i).obj ((derivedInverseImage (lineOrigin k)).obj
      ((singleFunctor _ 0).obj
        ((pushforwardDModule (lineOrigin k)).obj (structureModule (Point.point k)))))) := by
  obtain ⟨e⟩ := nonempty_derivedInverseImage_delta_iso.{w} (k := k)
  refine IsZero.of_iso ?_ ((homologyFunctor _ i).mapIso e ≪≫
    ((homologyFunctor _ 0).shiftIso 1 i (i + 1) (add_comm _ _)).app _)
  rcases lt_or_gt_of_ne (show i + 1 ≠ 0 by lia) with h | h
  · exact isZero_of_isGE _ 0 _ h
  · exact isZero_of_isLE _ 0 _ h

end SatakeTheory.DModuleFunctors

end
