import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.TorsorIsomorphisms
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FamilyImages
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FieldFamilies
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FiniteHomology
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatNeighbourhood
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearSubgroups
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FrameSchemes
import Canon.MainEquivalence.ParabolicLevel

/-!
# Values at the functions on frames

Let `G` be a connected reductive subgroup of `GL_n`.  A *frame* of a family `σ` of local systems of
`G` is a local system of `G` with an isomorphism of its vector bundle with that of `σ`.  A left
adjoint `e` on the sheaves of a stack over the local systems of `G` has the values of the structure
sheaf at all points over fields, if it has those at the functions on frames.

## Main results

* `SatakeTheory.MainEquivalence.pointImages_le_of_frames`
-/

universe u

open AlgebraicGeometry CategoryTheory Simplicial Opposite InfinityCat Pretriangulated
  DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat LanglandsStatement LanglandsSpectral
  SatakeTheory.CoarseFunctor
open MainEquivalence (IsFieldPoint IsGeneralLinear)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k H C : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG BL : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  [CommRing C] [HopfAlgebra k C] [ConnectedSpace (PrimeSpectrum C)]
  (hC : HopfAlgebra.IsReductive k C) {n : ℕ} {u : Fin n → Fin n → C}
  (hu : IsGeneralLinear (k := k) u) {φ : C →ₐc[k] H} (hφ : Function.Surjective φ)
  {ηL : classifyingPoints k C ⟶ BL.obj} (hηL : IsClassifyingStack k C ηL) {v : BG ⟶ BL}
  (hv : IsInducedClassifyingMap φ η ηL v) {Y : Prestack k} (hY : IsPerfectArtinStack Y)
  {ι : localSystems X BG ⟶ Y} {R : _ ⥤ _} (a : hoPull ι ⊣ R) {D : SSet.{u + 1}}
  {hD : SSet.IsStableCategory D} (hD' : SSet.IsCocomplete.{u} D) {c : D ⟶ QCoh Y}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy hD}
  (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh Y) c)

include hH hη hC hu hφ hηL hv hY a hD' hc adj

/-- **Values at the functions on frames.**  A left adjoint `e` on the sheaves of `Y` is bijective on
the maps from the structure sheaf to direct images from a local system of `G` over a field, if its
values at the direct images of the functions on frames are these functions. -/
theorem pointImages_le_of_frames
    (h : ∀ {Q r} (_ : IsFrameScheme v Q r) {hr : (dgPoints.algebra (localSystems X BG)).app _ r =
      algebraVertex Q} {r' : _} (_ : pointValueFunctor hr ⊣ r') (n : ℤ),
      ∃ θ : (e.obj (unitObject Y) ⟶ (e.obj (R.obj (r'.obj (freeModule Q))))⟦n⟧) ≃+
        (unitObject (localSystems X BG) ⟶ (r'.obj (freeModule Q))⟦n⟧),
        ∀ g (f : freeModule Q ⟶ freeModule Q),
          θ (g ≫ (e.map (R.map (r'.map f)))⟦n⟧' ) = θ g ≫ (r'.map f)⟦n⟧' )
    {z : (localSystems X BG).points _⦋0⦌} (hz : IsFieldPoint _ z)
    (h₀ : ∀ N, IsPointSheaf Y ((Hom.points ι).app _ z) N → (∀ g : unitObject Y ⟶ N, e.map g = 0) →
      ∀ (n : ℤ) (x : e.obj (unitObject Y) ⟶ (e.obj N)⟦n⟧), x = 0) :
    pointImages Y ((Hom.points ι).app _ z) ≤ e.homBijectiveFrom (unitObject Y) := by
  have : Algebra.Smooth k H := hH.1
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  -- the stacks
  have hM := isPerfectArtinStack_localSystems (X := X) hH hη
  have hM' := (isQuasiSmoothStack_and_atlas_localSystems X hH BG η hη).1.2.1
  have hL := (isQuasiSmoothStack_and_atlas_localSystems X hC BL ηL hηL).1.2.1
  -- frames
  have hφu := hu.isComatrix.map (i := φ)
  have hgen := hu.adjoin_eq_top hφ
  obtain ⟨ζ, hζ⟩ := _root_.MainEquivalence.exists_isAffineQuotient_fibreProduct hu hφu
    (fun _ _ => rfl) hη hηL hv
  have hs : prod.lift (fibreProduct.fst v v) (fibreProduct.snd v v) ≫ Prestack.prod.snd BG BG =
      fibreProduct.snd v v :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  have hl : SSet.leftFibrations (Hom.points (fibreProduct.snd v v)) :=
    hs ▸ MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _ hζ.leftFibrations_points
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) BG.proj BG.proj BG.2)
  have ha : IsAffineMorphism (Hom.points (fibreProduct.snd v v)) :=
    hs ▸ fun y =>
      ((_root_.MainEquivalence.isAffineMorphismWith_snd hH hφu hgen hη hζ).exists_initial y).imp
        fun _ h => h.1
  -- the family
  obtain ⟨K, hK, hz⟩ := hz
  obtain ⟨B, L, κ, σ, t, l, ε, hl', hε, hκ, hB, hB', hL', hL''⟩ :=
    exists_family_of_isField (hM'.2 0) hK hz
  have hx := AnimatedEquivalence.isStronglyInitial_dgIdentityPoint (algebraVertex B)
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_of_isPullback (isEquivalence_toAnimated k)
    (mappingFibration.leftFibrations_postcomp hl)
    (_root_.MainEquivalence.isAffineMorphism_localSystemsMap (X := X) hl ha)
    (isPullback_frames X v σ) hx
  obtain ⟨Q, hQ⟩ : ∃ Q, (dgPoints.algebra _).app _ y = algebraVertex Q :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have := finite_hom_of_isStronglyInitial (isLocallyAlmostOfFiniteType_fibreProduct _ _ hM'
    (FurtherNotions.LocallyFiniteType.isLocallyAlmostOfFiniteType_spec hB) hL) hy hQ
  have hB₀ : Algebra.FiniteType k (zeroHomology B.1) :=
    ((isAlmostFiniteType_toAnimated_iff _).1 hB).1
  obtain ⟨C, φ', χ, ψ, c, i, j, hi, hj, hφ', hψ⟩ := exists_flat_neighbour_fibreProduct hH hφu hgen
    hη hζ hx rfl (Algebra.FiniteType.isNoetherianRing k _) hy hQ
  have hr : (dgPoints.algebra (localSystems X BG)).app _ ((dgPointsMap (fibreProduct.fst
      (localSystemsMap X v) (σ ≫ localSystemsMap X v))).app _ y) = algebraVertex Q := by
    rw [← hQ, ← dgPointsMap_algebra (fibreProduct.fst _ (σ ≫ localSystemsMap X v))]
    rfl
  obtain ⟨r', adjr, -⟩ := exists_rightAdjoint_pointValue hM hr
  exact pointImages_le_of_flatFamily hY a hD' hc adj hr hi hj hl' hφ' hψ hκ hL' hL'' ε hε h₀ adjr
    (h ⟨_, σ, B, _, y, hx, rfl, hB₀, hB', hy, hQ, rfl⟩ adjr)

end SatakeTheory.MainEquivalence

end
