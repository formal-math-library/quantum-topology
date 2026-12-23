import Canon.Lemmas.MainEquivalence.Families.Proofs.GraphSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections

/-!
# Direct images from the affine of a point of a product

Let `v` be a point of `S × Y` and `z` its image in `Y`. The affines of `v` and `z` agree, so the
structure sheaf of the affine of `v` has the same direct image on `Y` as that of the affine of `z`.
Functions on `S` act on it through their values at `v`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_image_iso`
* `SatakeTheory.CoarseFunctor.exists_sliceEquivalence`: an affine prestack over `Y` is the affine of
  the image of its universal point.
* `SatakeTheory.CoarseFunctor.bijective_mapUnit`: fully faithful functors on functions.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

/-- Right adjoints along a square of equivalences, one of them a composite. -/
theorem exists_iso_of_triangle {C C' D D' D'' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] [Category* D''] {E : C ⥤ D} [E.IsEquivalence] {E' : C' ⥤ D'} [E'.IsEquivalence]
    {P : D' ⥤ D''} [P.IsEquivalence] {p : C ⥤ C'} {q : C' ⥤ C} (adj : p ⊣ q) {B : D ⥤ D''}
    {Q : D'' ⥤ D} (adj' : B ⊣ Q) {b : D ⥤ D'} (s : p ⋙ E' ≅ E ⋙ b) (t : b ⋙ P ≅ B) {U : C'}
    {V : D''} (i : P.obj (E'.obj U) ≅ V) :
    ∃ κ : E.inv.obj (Q.obj V) ≅ q.obj U, ∀ (f : U ⟶ U) (g : V ⟶ V),
      P.map (E'.map f) ≫ i.hom = i.hom ≫ g → E.inv.map (Q.map g) ≫ κ.hom = κ.hom ≫ q.map f :=
  CategoryTheory.Adjunction.exists_iso_of_square (E := E.asEquivalence)
    (E' := (E' ⋙ P).asEquivalence) adj adj'
    (Functor.isoWhiskerRight s P ≪≫ Functor.isoWhiskerLeft E t) i

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Monoidal] [F.Additive]

/-- A fully faithful monoidal functor is bijective on the endomorphisms of the unit. -/
theorem bijective_mapUnit [F.Full] [F.Faithful] : Function.Bijective (mapUnit F) :=
  (((Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd _).trans
    (Functor.Monoidal.εIso F).symm.conj).bijective

/-- Endomorphisms of an object isomorphic to the unit, under a monoidal functor. -/
theorem map_comp_unit {U : C} (i : U ≅ 𝟙_ C) (a : End U) :
    F.map a ≫ (F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm).hom =
      (F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm).hom ≫ mapUnit F (i.conj a) := by
  simp [mapUnit_apply, Iso.conj_apply]

end

/-- An affine prestack over `Y` is, up to an equivalence, the affine of the image of its universal
point. -/
theorem exists_sliceEquivalence {k : Type u} [CommRing k] {T Y : Prestack k} (σ : T ⟶ Y)
    {x : T.points _⦋0⦌} (hx : IsStronglyInitial x) {z : Y.points _⦋0⦌}
    (hz : (Hom.points σ).app _ x = z) :
    ∃ j : T ⟶ pointSlice Y z, j ≫ pointSlice.toBase Y z = σ ∧
      (Hom.points j).app _ x = pointSlice.identityPoint Y z ∧
      InfinityCat.IsEquivalence (Hom.points j) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  obtain ⟨f, hf, hfx⟩ := (pointSlice.leftFibrations_points Y z).exists_map_of_isStronglyInitial
    (Hom.points σ) hx (pointSlice.identityPoint Y z)
    ((pointSlice.toBase_identityPoint Y z).trans hz.symm)
  have hf' : f ≫ (pointSlice Y z).proj = T.proj := by
    rw [← Hom.points_proj (pointSlice.toBase Y z), ← Category.assoc, hf, Hom.points_proj]
  exact ⟨ObjectProperty.homMk (Over.homMk f hf'),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf), hfx,
    leftFibrations.isEquivalence_of_isStronglyInitial T.property (pointSlice Y z).property f hf' hx
      (hfx ▸ HomInitial.isStronglyInitial_identity z)⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

/-- **The direct image on `Y` of the structure sheaf of the affine of a point `v` of `S × Y`** is
that of the affine of the point below `v`, and functions on `S` act there as functions. -/
theorem exists_image_iso {S Y : Prestack k} {v : (Prestack.prod S Y).points _⦋0⦌}
    {z : Y.points _⦋0⦌} (hv : (Hom.points (Prestack.prod.snd S Y)).app _ v = z)
    {G : ColoursQCoh hm (pointSlice _ v) ⥤ ColoursQCoh hm (Prestack.prod S Y)}
    (adjG : pullbackColourMap hm (pointSlice.toBase _ v) ⊣ G)
    {F : ColoursQCoh hm (Prestack.prod S Y) ⥤ ColoursQCoh hm Y}
    (adjF : pullbackColourMap hm (Prestack.prod.snd S Y) ⊣ F)
    {Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y z)) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adjQ : hoPull (pointSlice.toBase Y z) ⊣ Q)
    {R : Type u} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))) :
    ∃ (j : pointSlice _ v ⟶ pointSlice Y z)
      (κ : (toColours hm Y).inv.obj (F.obj (G.obj (𝟙_ _))) ≅ Q.obj (unitObject _))
      (χ : R → End (unitObject (pointSlice Y z))),
      j ≫ pointSlice.toBase Y z = pointSlice.toBase _ v ≫ Prestack.prod.snd S Y ∧
      (Hom.points j).app _ (pointSlice.identityPoint _ v) = pointSlice.identityPoint Y z ∧
      ∀ r, mapUnit (pullbackColourMap hm j) (colourFunction hm _ (χ r)) =
        mapUnit (pullbackColourMap hm (pointSlice.toBase _ v ≫ Prestack.prod.fst S Y)) (ρ r) ∧
      (toColours hm Y).inv.map (F.map ((fstAction ρ Y r).app (G.obj (𝟙_ _)))) ≫ κ.hom =
        κ.hom ≫ Q.map (χ r) := by
  obtain ⟨j, hj, hjv, hE⟩ := exists_sliceEquivalence
    (pointSlice.toBase _ v ≫ Prestack.prod.snd S Y) (HomInitial.isStronglyInitial_identity v)
    (z := z) ((congrArg _ (pointSlice.toBase_identityPoint _ v)).trans hv)
  let P := pullbackColourMap hm j
  have : P.IsEquivalence := isEquivalence_pullbackColourMap hm j hE
  obtain ⟨κ, hκ⟩ := exists_iso_of_triangle (P := P) adjQ
    ((adjF.comp adjG).ofNatIsoLeft (pullbackColourMapComp hm _ _))
    (toColoursPull hm (pointSlice.toBase Y z)) (pullbackColourMapOfEq hm hj).symm
    (P.mapIso (unitColour hm _) ≪≫ (Functor.Monoidal.εIso P).symm)
  let a (r : R) := mapUnit
    (pullbackColourMap hm (pointSlice.toBase _ v ≫ Prestack.prod.fst S Y)) (ρ r)
  choose χ hχ using fun r => (bijective_mapUnit P).surjective.comp
    (colourFunction hm _).surjective (a r)
  have h (r : R) : (fstAction ρ Y r).app (G.obj (𝟙_ _)) = G.map (a r) := by
    refine (unitScalar_rightAdjoint adjG _ _).trans (congrArg G.map ?_)
    refine (congrArg (fun a => unitScalar a _) (mapUnit_mapUnit _
      (pullbackColourMapComp hm (pointSlice.toBase _ v) (prod.fst S Y)).hom (ρ r))).trans ?_
    exact (unitScalar_of_iso (Iso.refl _) _).trans (by simp [a])
  refine ⟨j, κ, χ, hj, hjv, fun r => ⟨hχ r, ?_⟩⟩
  rw [h, ← hχ]
  exact hκ _ _ (map_comp_unit P (unitColour hm _) _)

end SatakeTheory.CoarseFunctor

end
