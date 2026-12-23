import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MapUnits

/-!
# The trivial bundles have compact units

Let `Y` be the classifying stack of an affine group.  Over a space of tuples with one operation the
trivial bundles at all classes of labels are a map to the space of tuples with a point of `Y` for
each class.  Up to a pointwise equivalence it is a left fibration with compact units, also where
labels meet on some of the parameters only.

## Main results

* `SatakeTheory.exists_trivialBundles_factor`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (dgPoints.algebra leftFibrations_dgPointsAlgebra Hom.points
  IsPointwiseEquivalence)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] {Y : Prestack k} {η : classifyingPoints k H ⟶ Y.obj}
  {π : Prestack.point k ⟶ Y}

/-- **The trivial bundles have compact units** over every operation: they are a pointwise
equivalence followed by a left fibration with compact units. -/
theorem exists_trivialBundles_factor (hη : IsClassifyingStack k H η)
    (hπ : IsTrivialTorsorPoint k H η π) {Z L : SSet.{u + 1}} {t : Z ⟶ (operationTuples X).left}
    {b : L ⟶ (spectralSpace X Y).left} {f : L ⟶ Z} (sq : IsPullback b f (spectralSpace X Y).hom t)
    {ω : Z ⟶ nerve FactorisationOperation.{u + 1}} (hω : t ≫ (operationTuples X).hom ≫ fst _ _ = ω)
    {a : Z ⟶ animatedAlgebras k} (ha : t ≫ operationTuples.toAlgebras X = a)
    (hZ : leftFibrations (lift ω a)) {ω' : L ⟶ nerve FactorisationOperation.{u + 1}}
    (hω' : f ≫ ω = ω') {a' : L ⟶ animatedAlgebras k} (ha' : f ≫ a = a')
    (hL : leftFibrations (lift ω' a')) {s : Z ⟶ L} (hs : s ≫ f = 𝟙 _)
    (hsb : s ≫ b = t ≫ spectralSpace.ofPoint X π) (hsω : s ≫ ω' = ω) (hsa : s ≫ a' = a)
    (ρ : FactorisationOperation.{u + 1}) :
    ∃ (Q : Prestack k) (l : operationPrestack ω a hZ ρ ⟶ Q)
      (g : Q ⟶ operationPrestack ω' a' hL ρ), IsPointwiseEquivalence l ∧
        leftFibrations (Hom.points g) ∧
        HasCompactUnits (isModuleFamily_moduleFamilyProj k)
          (dgPoints.algebra (operationPrestack ω' a' hL ρ)) (Prestack.dgPointsMap g) ∧
        l ≫ g = operationPrestackMap hsω hsa hL hZ ρ := by
  obtain ⟨j, hj, -⟩ := Prestack.exists_lift_pointSlice_trivialTorsor (isEquivalence_toAnimated k) hπ
  obtain ⟨haff, hz⟩ := isAffineMorphism_trivialTorsor hη
  let z := η.left.app _ (trivialTorsor k H)
  let φ := Prestack.pointSlice.toBase Y z
  have hφ : leftFibrations (Hom.points φ) := Prestack.pointSlice.leftFibrations_points Y z
  let L' := pullback (spectralSpace.map X φ) b
  let m : L' ⟶ L := pullback.snd _ _
  have sqm : IsPullback (pullback.fst _ _ : L' ⟶ _) m (spectralSpace.map X φ) b :=
    .of_hasPullback _ _
  have hm : leftFibrations m := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    sqm (leftFibrations_spectralSpace_map X φ hφ)
  have hL' : leftFibrations (lift (m ≫ ω') (m ≫ a')) := by
    rw [← comp_lift]
    exact leftHornInclusions.rlp.comp_mem _ _ hm hL
  let s' : Z ⟶ L' := pullback.lift (t ≫ spectralSpace.ofPoint X j) s (by
    rw [Category.assoc, spectralSpace.ofPoint_map, hj, hsb])
  have hs' : s' ≫ m = s := pullback.lift_snd _ _ _
  have hsω' : s' ≫ m ≫ ω' = ω := by rw [reassoc_of% hs', hsω]
  have hsa' : s' ≫ m ≫ a' = a := by rw [reassoc_of% hs', hsa]
  have hfω : (m ≫ f) ≫ ω = m ≫ ω' := by rw [Category.assoc, hω']
  have hfa : (m ≫ f) ≫ a = m ≫ a' := by rw [Category.assoc, ha']
  have sqf := sqm.paste_vert sq
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (operationPrestackMap hfω hfa hZ hL' ρ)) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (isPullback_operationPointsMap hfω ρ)
      (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) sqf
        (rlp_monomorphisms_spectralSpace X (rlp_monomorphisms_pointSlice_proj Y z hz)))
  refine ⟨_, operationPrestackMap hsω' hsa' hL' hZ ρ, operationPrestackMap rfl rfl hL hL' ρ,
    Prestack.isPointwiseEquivalence_of_section ?_ hr,
    leftFibrations_operationPrestackMap rfl rfl hL hL' hm ρ, ?_,
    operationPrestackMap_comp _ _ _ _ _ _ _ ρ hs' _ _⟩
  · have e : s' ≫ m ≫ f = 𝟙 Z := by rw [reassoc_of% hs', hs]
    exact (operationPrestackMap_comp _ _ _ _ _ _ _ ρ rfl (by rw [e, Category.id_comp])
      (by rw [e, Category.id_comp])).trans (operationPrestackMap_id hZ ρ e _ _)
  · let P := operationPrestack ω a hZ ρ
    let α : (Prestack.dgPoints P : SSet.{u + 1}) ⟶ Z :=
      ((Prestack.dgPoints P).ι ≫ fst _ _) ≫ pullback.snd _ _
    have sqZ := ((Prestack.isPullback_dgPointsMap
      (operationPrestackMap hω' ha' hZ hL ρ)).paste_horiz
        (isPullback_operationPointsMap hω' ρ)).paste_horiz sq
    have sqL := ((Prestack.isPullback_dgPointsMap
      (operationPrestackMap rfl rfl hL hL' ρ)).paste_horiz
        (isPullback_operationPointsMap rfl ρ)).paste_horiz sqm
    have hα : (α ≫ t) ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) := by
      rw [Category.assoc, hω]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
        ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)))
    obtain ⟨l, hl⟩ := exists_isLabelling (X := X) (t := α ≫ t) hα
    have := hl.hasCompactUnits_spectralSpace_map hφ haff (leftFibrations_dgPointsAlgebra P)
      ((Prestack.isPullback_dgPoints P).w.symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (α ≫ ·) ha.symm).trans (Category.assoc _ _ _).symm))) sqZ sqL
    rwa [Prestack.dgPointsMap_algebra] at this

end SatakeTheory

end
