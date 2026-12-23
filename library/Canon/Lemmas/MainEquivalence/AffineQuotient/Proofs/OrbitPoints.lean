import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientChartPoint
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.ClassicalInjections
import Canon.MainEquivalence.AffineQuotient
import Canon.MainEquivalence.OrbitPart

/-!
# The points of the orbit in an affine quotient

The affine scheme covers its quotient by an affine group étale locally. So an open part of the
quotient that meets the affine scheme in an open orbit is the part covered by a point of the orbit.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_covering_edge`
* `MainEquivalence.IsOpenOrbit.mem_coveredPoints_iff`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SSet Opposite Simplicial
open LanglandsSpectral SatakeTheory.AnimatedEquivalence SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations

namespace MainEquivalence

section Points

variable {k : Type u} [CommRing k] {W : SSet.{u + 1}} {q : W ⟶ animatedAlgebras k}

/-- Étale coverings are surjective on spectra. -/
theorem surjective_comap_pointMap {x y : W _⦋0⦌} (e : Edge x y)
    (he : q.app _ e.edge ∈ etaleCoverings k) :
    Function.Surjective (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) q e).hom.toRingHom) := by
  have key (π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k))
      (h : (nerve.homEquiv ((e.map q).map π)).hom.toRingHom.FaithfullyFlat) :
      (pointMap π q e).hom.toRingHom.FaithfullyFlat := h
  exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
    (key _ ((animatedAlgebras.homEquiv_map_piZero_iff
      RingHom.FaithfullyFlat.respectsIso (e.map q)).2 he.2.2))).2

/-- The primes in the image of a map, after changes of its source and target. -/
theorem mem_range_comap_of_comp_eq {A A' B B' C : CommAlgCat.{u} k} {a : A ⟶ B} {a' : A' ⟶ B'}
    {i : A ⟶ A'} {j : B ⟶ B'} (h : a ≫ j = i ≫ a') {b : A ⟶ C} {b' : A' ⟶ C} (h' : i ≫ b' = b)
    {Q : PrimeSpectrum C} (hQ : PrimeSpectrum.comap b'.hom.toRingHom Q ∈
      Set.range (PrimeSpectrum.comap a'.hom.toRingHom)) :
    PrimeSpectrum.comap b.hom.toRingHom Q ∈ Set.range (PrimeSpectrum.comap a.hom.toRingHom) := by
  obtain ⟨Q', hQ'⟩ := hQ
  subst h'
  exact ⟨PrimeSpectrum.comap j.hom.toRingHom Q',
    (congrArg (fun f => PrimeSpectrum.comap f.hom.toRingHom Q') h).trans
      (congrArg (PrimeSpectrum.comap i.hom.toRingHom) hQ')⟩

/-- Ideals carried by edges are the unit ideal at both of two points under one point if these have
the same algebra over it. -/
theorem eq_top_of_comp_iso {J : ∀ z : W _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) q z)}
    (hJ : ∀ ⦃z z' : W _⦋0⦌⦄ (e : Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) q e).hom = J z')
    {x y z : W _⦋0⦌} (a : Edge x y) (b : Edge x z)
    (i : pointRing (animatedAlgebras.piZero k) q y ≅ pointRing (animatedAlgebras.piZero k) q z)
    (h : pointMap (animatedAlgebras.piZero k) q a ≫ i.hom =
      pointMap (animatedAlgebras.piZero k) q b) (hz : J z = ⊤) : J y = ⊤ := by
  have h₁ : (J y).map i.hom.hom = J z := by
    rw [← hJ a, ← hJ b, ← h]
    exact Ideal.map_map (pointMap (animatedAlgebras.piZero k) q a).hom.toRingHom
      i.hom.hom.toRingHom
  rw [← Ideal.comap_map_of_bijective i.hom.hom (CommAlgCat.algEquivOfIso i).bijective (I := J y),
    h₁, hz, Ideal.comap_top]

end Points

section Universal

variable {k : Type u} [CommRing k] {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] (c : AffineCoaction k H R)

/-- The map from the universal point of an affine scheme to another point, in the quotient. -/
def quotientPointMap {B : CommAlgCat.{u} k} (κ : R →ₐ[k] B) :
    quotientPoint c (.of k R) (AlgHom.id k R) ⟶ quotientPoint c B κ :=
  ActedFunctor.QuotientPoint.Hom.mk (A := affineAction c) (CommAlgCat.ofHom κ) 1
    (by rw [map_one]; rfl)

variable {Z : Prestack k}
  (ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj)

/-- Its map of algebras. -/
theorem pointMap_quotientPointMap {B : CommAlgCat.{u} k} (κ : R →ₐ[k] B) :
    pointMap (animatedAlgebras.piZero k) Z.proj (imageEdge ζ (quotientPointMap c κ)) ≫
        (discreteImage ζ (quotientPoint c B κ)).ringIso.hom =
      (discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))).ringIso.hom ≫
        CommAlgCat.ofHom κ :=
  (Iso.inv_comp_eq _).1 (hom_imageEdge ζ (quotientPointMap c κ))

end Universal

variable {k : Type u} [Field k] {H R P : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing P] [HopfAlgebra k P] {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  {v : R →ₐ[k] k} {π : H →ₐc[k] P} {I : Ideal R}

/-- **The affine scheme covers its quotient**, étale locally. -/
theorem IsAffineQuotient.exists_covering_edge [CharZero k] (hζ : IsAffineQuotient η c ζ f)
    (z : Z.points _⦋0⦌) : ∃ (y : Z.points _⦋0⦌) (e : Edge z y),
      Z.proj.app _ e.edge ∈ etaleCoverings k ∧
        Nonempty (Edge (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R))) y) := by
  refine exists_covering_edge_of_locally (isEquivalence_toAnimated k) hζ.isUniversalMapTo _
    (fun t => ?_) z
  obtain ⟨⟨B, κ⟩, rfl⟩ := nerveEquiv.symm.surjective t
  exact subset_locallyIn id_mem_etaleCoverings ⟨imageEdge ζ (quotientPointMap c κ.hom)⟩

/-- A point under the universal point of the affine scheme is covered by a point of the orbit if it
misses the zeros of the ideal. -/
theorem IsOpenOrbit.mem_coveredLocus (hv : IsOpenOrbit c v π I) {y : Z.points _⦋0⦌}
    (b : Edge (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R))) y)
    {κ : R →ₐ[k] pointRing (animatedAlgebras.piZero k) Z.proj y}
    (hκ : (discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))).ringIso.hom ≫
      CommAlgCat.ofHom κ = pointMap (animatedAlgebras.piZero k) Z.proj b) (hI : I.map κ = ⊤) :
    y ∈ coveredLocus (animatedAlgebras.piZero k) Z.proj (fun _ : PUnit.{u + 2} =>
      ζ.left.app (op ⦋0⦌) (nerveEquiv.symm (quotientPoint c (.of k k) v))) := by
  refine mem_coveredLocus_of_edge Z.property b fun Q => ?_
  let L := CommAlgCat.of k H
  let d : quotientPoint c (.of k k) v ⟶ quotientPoint c L (orbitMap c v) :=
    ActedFunctor.QuotientPoint.Hom.mk (A := affineAction c)
      (CommAlgCat.ofHom (Algebra.ofId k L)) (HopfAlgebra.Points.ofAlgHom k H (AlgHom.id k H))
      (CommAlgCat.hom_ext ((translate_ofId_comp (A := L) (v := v) (AlgHom.id k H)).trans
        (AlgHom.id_comp _)))
  exact ⟨⟨⟩, _, imageEdge ζ (quotientPointMap c (B := L) (orbitMap c v)), imageEdge ζ d,
    mem_range_comap_of_comp_eq (pointMap_quotientPointMap c ζ _) hκ (hv.mem_range fun h =>
      Q.2.ne_top (top_le_iff.1 (hI ▸ Ideal.map_le_iff_le_comap.2 h)))⟩

/-- **An open part that meets the affine scheme in the orbit is the orbit.** -/
theorem IsOpenOrbit.mem_coveredPoints_iff [CharZero k] (hζ : IsAffineQuotient η c ζ f)
    (hv : IsOpenOrbit c v π I)
    {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
    (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
      (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
    (h₁ : J (imagePoint ζ (quotientPoint c (.of k k) v)) = ⊤)
    (h₂ : ∀ (B : CommAlgCat.{u} k) (κ : R →ₐ[k] B),
      J (imagePoint ζ (quotientPoint c B κ)) = ⊤ → I.map κ = ⊤) (z : Z.points _⦋0⦌) :
    z ∈ coveredPoints (D := Z) (𝟙 Z.obj) (fun _ : PUnit.{u + 2} =>
      ζ.left.app (op ⦋0⦌) (nerveEquiv.symm (quotientPoint c (.of k k) v))) ↔ J z = ⊤ := by
  constructor
  · intro hz
    by_contra hJz
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ hJz
    obtain ⟨_, w, e, d, Q, hQ⟩ := hz ⟨P, hP.isPrime⟩
    refine Q.2.ne_top (top_le_iff.1 ?_)
    rw [← Ideal.map_top (pointMap (animatedAlgebras.piZero k) Z.proj d).hom, ← h₁, hJ d, ← hJ e,
      Ideal.map_le_iff_le_comap]
    exact hJP.trans (congrArg PrimeSpectrum.asIdeal hQ).ge
  · intro hz
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations Z.property
    obtain ⟨y, e, he, ⟨b⟩⟩ := hζ.exists_covering_edge z
    let i := (discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))).ringIso
    let κ : R →ₐ[k] pointRing (animatedAlgebras.piZero k) Z.proj y :=
      (i.inv ≫ pointMap (animatedAlgebras.piZero k) Z.proj b).hom
    have hκ : i.hom ≫ CommAlgCat.ofHom κ = pointMap (animatedAlgebras.piZero k) Z.proj b :=
      Iso.hom_inv_id_assoc _ _
    exact isCoverDetected_coveredLocus.mem_of_surjective e (surjective_comap_pointMap e he)
      (hv.mem_coveredLocus b hκ (h₂ _ κ (eq_top_of_comp_iso hJ (imageEdge ζ (quotientPointMap c κ))
        b (discreteImage ζ (quotientPoint c _ κ)).ringIso
        ((pointMap_quotientPointMap c ζ κ).trans hκ) (hJ e ▸ hz ▸ Ideal.map_top _))))

end MainEquivalence

end
