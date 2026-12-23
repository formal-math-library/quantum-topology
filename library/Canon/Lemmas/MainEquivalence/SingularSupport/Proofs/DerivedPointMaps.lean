import Canon.Lemmas.MainEquivalence.Deformations.Proofs.AffineThickening
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ClosedPointImages
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointClasses
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ShiftModelMaps

/-!
# Classes of degree two on a derived point

Let the slice under a deformation of a point map to an affine derived scheme.  Inverse image is base
change of modules.  A class of degree two on a module then acts on the maps to the direct images of
shifts from the closed point through maps to the direct image of the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_extendScalars_iso`: inverse image as base change.
* `SatakeTheory.MainEquivalence.exists_map_shiftedClass_comp_eq`: the action of the class.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.DGModule DerivedGeometry.Prestack LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] FreeGenerators.order DivisionRing.toRatAlgebra
  quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh
  additive_shift_hoQCoh pretriangulated_hoQCoh preadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O Q : Prestack k} {q : Q ⟶ O}
  {v : (dgPoints O : SSet.{u + 1}) _⦋0⦌} {z : (dgPoints Q : SSet.{u + 1}) _⦋0⦌}
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hv : IsStronglyInitial v)
  (hR : (dgPoints.algebra O).app _ v = algebraVertex R)

include hv in
/-- **Inverse image between affine prestacks** is base change of modules. -/
theorem nonempty_extendScalars_iso (hS : (dgPoints.algebra Q).app _ z = algebraVertex S)
    {φ : R.1 ⟶ S.1} {g : SSet.Edge v ((dgPointsMap q).app _ z)}
    (hg : (dgPoints.algebra O).app _ g.edge = (algebraEdge φ).edge)
    {E : StableHomotopy (isStableCategory_moduleCategory R) ⥤ ColoursQCoh hm O}
    {E' : StableHomotopy (isStableCategory_moduleCategory S) ⥤ ColoursQCoh hm Q}
    (e : toColours hm O ≅ stableValue hR ⋙ E) (e' : toColours hm Q ≅ stableValue hS ⋙ E') :
    Nonempty (E ⋙ pullbackColourMap hm q ≅ extendScalars φ ⋙ E') := by
  have : (stableValue hR).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_pointValue hm.1 hR hv)
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh O)
    (hD := isStableCategory_moduleCategory _)
    (areNaturallyEquivalent_pointValue_pullback q hR hS g hg)
  exact nonempty_iso_of_comp (V := stableValue hR)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
      (toColoursPull hm q).symm ≪≫ Functor.isoWhiskerLeft _ e' ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫
            eqToIso (StableHomotopy.map_comp _ _)) E' ≪≫ Functor.associator _ _ _)

variable {K : CommAlgCat.{u} k} {E : StableHomotopy (isStableCategory_moduleCategory R) ⥤
  ColoursQCoh hm O} [E.CommShift ℤ]

include hv in
/-- **A class of degree two on a derived point**: maps to shifts of the closed point factor. -/
theorem exists_map_shiftedClass_comp_eq (e : toColours hm O ≅ stableValue hR ⋙ E)
    (hz : IsStronglyInitial z) (hS : (dgPoints.algebra Q).app _ z =
      algebraVertex (resolvedAlgebra (squareZeroShift k K (Fin 1 → K) 1)))
    {φ : R.1 ⟶ (resolvedAlgebra (squareZeroShift k K (Fin 1 → K) 1)).1}
    {ε : SSet.Edge v ((dgPointsMap q).app _ z)}
    (hε : (dgPoints.algebra O).app _ ε.edge = (algebraEdge φ).edge) (G : FreeGenerators R.1)
    {θ : R.1.zeroHomology →ₐ[k] K}
    {g : homCycles (differentials R.1) (DGModule.self R.1.obj) (-1)}
    (hφ : φ ≫ resolutionProj _ = G.shiftMap θ (fun _ : Fin 1 => g) fun _ => 1)
    (N : SemifreeModule R.1.obj) {Z : Prestack k} (hZ : IsPointwiseEquivalence (toPoint Z))
    {p : Z ⟶ Q} {P : ColoursQCoh hm Z ⥤ ColoursQCoh hm Q} (adj : pullbackColourMap hm p ⊣ P)
    {V : ColoursQCoh hm Z} (w : V ≅ (𝟙_ _)⟦(2 : ℤ)⟧)
    (ψ : (pullbackColourMap hm q).obj ((E.obj (stableObject N))⟦(2 : ℤ)⟧) ⟶ P.obj V) :
    ∃ (c : _ ⟶ P.obj (𝟙_ _)) (ζ : _ ⟶ _), (pullbackColourMap hm q).map
      ((shiftedClass 2 (contractAtiyah N (homClass g))).map E) ≫ ψ = c ≫ ζ := by
  obtain ⟨E', _, _, _, ⟨e₀⟩, ⟨e'⟩⟩ := exists_moduleColours hm hz hS
  obtain ⟨i⟩ := nonempty_extendScalars_iso hv hR hS hε e e'
  obtain ⟨W, ⟨b⟩⟩ := exists_heart_iso e₀ fun n hn f => eq_zero_of_hom_shift_image hZ adj hn f
  let := adj.rightAdjointCommShift ℤ
  obtain ⟨ζ, hζ⟩ := exists_connectingMap_shiftModel (k := k) (K := K) (V := Fin 1 → K)
    (ℓ := LinearMap.proj 0) (v₀ := 1) rfl (N := heartModule _ W)
    fun n hn => homologyVanishes_heartModule _ W hn
  exact exists_map_comp_eq i (hζ G θ (v := 1) rfl hφ N) b.symm
    (P.mapIso w ≪≫ (P.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso b.symm ≪≫
      ((E'.commShiftIso (2 : ℤ)).app _).symm) ψ

end SatakeTheory.MainEquivalence
