import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Atlas
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.EquivalenceInvariance
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothPoints.CommonRefinement

/-!
# Transfer of locality and atlases along equivalences of prestacks

An equivalence of prestacks over animated algebras is a weak equivalence on the maps from every
simplicial set over the base, so it keeps locality, hence the descent conditions of a derived
stack.  It also carries smooth atlases to smooth atlases, so it keeps Artin stacks.

The proofs rest only on the maps over the base, so the module has a small import closure; perfect
stacks are treated in `Proofs/PerfectEquivalences`.

## Main results

* `LanglandsSpectral.isLocalAlong_iff_of_isEquivalence`: locality.
* `LanglandsSpectral.isJointlySurjective_app`: surjective families along surjective maps.
* `LanglandsSpectral.isArtinStack_of_equivalence`: Artin stacks.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

/-- Jointly surjective families stay so along a map over the base that is surjective on primes. -/
theorem isJointlySurjective_app {k : Type u} [CommRing k] {B P Y : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) [Quasicategory Y] {p : P ⟶ B} {q : Y ⟶ B} (G : P ⟶ Y)
    (hG : G ≫ q = p) {ι : Type (u + 1)} {v : ι → P _⦋0⦌} (hv : IsJointlySurjective π p v)
    (h : ∀ (y : Y _⦋0⦌) (Q : PrimeSpectrum (pointRing π q y)), ∃ (x : P _⦋0⦌)
      (e : SSet.Edge y (G.app _ x)),
      Q ∈ Set.range (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom)) :
    IsJointlySurjective π q fun i => G.app _ (v i) := by
  subst hG
  intro y Q
  obtain ⟨x, e, Q', hQ⟩ := h y Q
  obtain ⟨i, z, e₁, d, hd⟩ := hv x Q'
  obtain ⟨e₂, ⟨t⟩⟩ := InfinityCat.exists_compStruct e (e₁.map G)
  exact ⟨i, G.app _ z, e₂, d.map G, mem_range_pointMap_comp π q t hQ hd⟩

section

variable {k : Type u} [CommRing k] {X Y : DerivedGeometry.Prestack k}

/-- Locality of prestacks along a map over animated algebras is invariant under equivalences. -/
theorem isLocalAlong_iff_of_isEquivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e))
    {T T' : Over (animatedAlgebras k : SSet.{u + 1})} (g : T ⟶ T') :
    IsLocalAlong g X.obj ↔ IsLocalAlong g Y.obj := by
  have := animatedAlgebras.quasicategory k
  have he' := he.isEquivalenceOver (SSet.leftFibrations.isCoCartesianFibration X.property)
    (SSet.leftFibrations.isCoCartesianFibration Y.property) (Over.w e.hom)
  have hw : ∀ {T : SSet.{u + 1}} (r : T ⟶ (animatedAlgebras k : SSet.{u + 1})),
      HigherCat.IsWeakEquivalence (mapOver.postcomp r e.hom.left (Over.w e.hom)) := fun {T} r =>
    mapOver.isWeakEquivalence_postcomp_of_fibrewise r X.property Y.property e.hom.left
      (Over.w e.hom) fun s => he'.isWeakEquivalence_onFibre (SSet.const (r.app _ s))
  have : ∀ T : SSet.{u + 1}, ∀ r : T ⟶ (animatedAlgebras k : SSet.{u + 1}),
      KanComplex (mapOver r X.obj.hom) := fun _ r => X.property.kanComplex_mapOver r
  have : ∀ T : SSet.{u + 1}, ∀ r : T ⟶ (animatedAlgebras k : SSet.{u + 1}),
      KanComplex (mapOver r Y.obj.hom) := fun _ r => Y.property.kanComplex_mapOver r
  rw [isLocalAlong_iff_isEquivalence_precomp, isLocalAlong_iff_isEquivalence_precomp,
    isEquivalence_iff_isWeakEquivalence, isEquivalence_iff_isWeakEquivalence]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HigherCat.IsWeakEquivalence.of_comp_left (hw T'.hom) ?_
    rw [mapOver.postcomp_precomp]
    exact h.comp (hw T.hom)
  · refine HigherCat.IsWeakEquivalence.of_comp_right (hw T.hom) ?_
    rw [← mapOver.postcomp_precomp]
    exact (hw T'.hom).comp h

/-- An equivalence carries smooth atlases to smooth atlases. -/
theorem isSmoothAtlas_of_equivalence (e : X ⟶ Y) (he : InfinityCat.IsEquivalence (Hom.points e))
    {ι : Type (u + 1)} {u : ι → X.points _⦋0⦌} (hu : IsSmoothAtlas X u) :
    IsSmoothAtlas Y fun i => (Hom.points e).app _ (u i) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  refine ⟨fun i => IsSmoothPoint.app_of_isEquivalence e.hom he (hu.1 i),
    isJointlySurjective_app _ (Hom.points e) (Over.w e.hom) hu.2 fun y Q => ?_⟩
  obtain ⟨x, j, hj⟩ := he.exists_invertible_edge_to y
  obtain ⟨I⟩ := hj.nonempty_invStruct
  refine ⟨x, I.inv, PrimeSpectrum.comap (pointMap _ Y.proj j).hom.toRingHom Q, ?_⟩
  have h : pointMap (animatedAlgebras.piZero k) Y.proj I.inv ≫
      pointMap (animatedAlgebras.piZero k) Y.proj j = 𝟙 _ := by
    exact (nerve.homEquiv_comp (I.invHomId.map (Y.proj ≫ animatedAlgebras.piZero k))).trans
      ((congrArg nerve.homEquiv (Edge.map_id y (Y.proj ≫ animatedAlgebras.piZero k))).trans
        (nerve.homEquiv_id _))
  apply PrimeSpectrum.ext
  ext r
  exact Iff.of_eq (congrArg (· ∈ Q.asIdeal) (DFunLike.congr_fun
    (congrArg (fun f => f.hom.toRingHom) h) r))

/-- An equivalence carries Artin stacks to Artin stacks. -/
theorem isArtinStack_of_equivalence (e : X ⟶ Y) (he : InfinityCat.IsEquivalence (Hom.points e))
    (hX : IsArtinStack X) : IsArtinStack Y := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hs, hd, ι, hι, u, hu⟩ := hX
  exact ⟨(isDerivedStack_iff Y.property).2 fun c => (isLocalAlong_iff_of_isEquivalence e he _).1
      ((isDerivedStack_iff X.property).1 hs c),
    (HasAffineDiagonal.iff_of_isEquivalence X.property Y.property (Over.w e.hom) he).1 hd,
    ι, hι, _, isSmoothAtlas_of_equivalence e he hu⟩

end

end SatakeTheory.RankOne.LanglandsSpectral

end
