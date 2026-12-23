import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields

/-!
# The open of the spectrum cut out by a Zariski open at a point

For a Zariski open `P` of a left fibration over animated algebras the open subset of the spectrum
of `π₀` at a point is determined by `P`, as every prime is seen by a point with values in a field;
so it pulls back along edges, and opens covering the points with values in fields cover the
spectrum at every point.

## Main definitions and results

* `DerivedGeometry.openAt`: the open.
* `DerivedGeometry.mem_openAt_of_edge`: pullback along an edge.
* `DerivedGeometry.exists_mem_openAt`: covers.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {W : Over (animatedAlgebras k : SSet.{u + 1})}
  {P : Set (W.left _⦋0⦌)}

/-- The open of the spectrum at `x` of the pushforwards of `x` that lie in `P`. -/
def openAt (hP : IsZariskiOpen (animatedAlgebras.piZero k) W.hom P) (x : W.left _⦋0⦌) :
    TopologicalSpace.Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x)) :=
  (hP x).choose

variable (hP : IsZariskiOpen (animatedAlgebras.piZero k) W.hom P) {x y : W.left _⦋0⦌}

/-- The pushforwards in `P`. -/
theorem mem_iff_range_subset_openAt (e : Edge x y) :
    y ∈ P ↔ Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) ⊆ (openAt hP x : Set _) :=
  (hP x).choose_spec y e

/-- A point lies in `P` exactly when the open is everything. -/
theorem mem_iff_openAt_eq_univ : x ∈ P ↔ ∀ q, q ∈ openAt hP x := by
  refine ⟨fun hx q => (mem_iff_range_subset_openAt hP (Edge.id x)).1 hx ⟨q, ?_⟩,
    fun h => (mem_iff_range_subset_openAt hP (Edge.id x)).2 fun q _ => h q⟩
  rw [show pointMap (animatedAlgebras.piZero k) W.hom (Edge.id x) = 𝟙 _ by
    rw [pointMap, Edge.map_id]; exact nerve.homEquiv_id _]
  rfl

/-- A field has a prime, read through an isomorphism of algebras. -/
theorem exists_prime_of_isField {z : DiscretePoint W.hom} (hz : IsField z.R) :
    ∃ _ : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom z.pt),
      IsField (pointRing (animatedAlgebras.piZero k) W.hom z.pt) :=
  let := hz.toField
  ⟨PrimeSpectrum.comap z.ringIso.hom.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩,
    (CommAlgCat.algEquivOfIso z.ringIso).toMulEquiv.isField hz⟩

/-- **The open is determined by `P`.** -/
theorem eq_openAt (hW : leftFibrations W.hom)
    (U : TopologicalSpace.Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x)))
    (hU : ∀ (y : W.left _⦋0⦌) (e : Edge x y), y ∈ P ↔ Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) ⊆ (U : Set _)) :
    U = openAt hP x := by
  refine TopologicalSpace.Opens.ext (Set.ext fun q => ?_)
  obtain ⟨z, e, hz, he⟩ := exists_field_point hW x q
  obtain ⟨r, -⟩ := exists_prime_of_isField hz
  have hrange : Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) = {q} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨r, he r⟩, fun _ ⟨s, hs⟩ => hs ▸ he s⟩
  have h := (hU _ e).symm.trans (mem_iff_range_subset_openAt hP e)
  rwa [hrange, Set.singleton_subset_iff, Set.singleton_subset_iff] at h

/-- The primes in the preimage of an open of the spectrum. -/
theorem mem_preimage_comap_iff {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (U : TopologicalSpace.Opens (PrimeSpectrum A))
    (hU : IsOpen (PrimeSpectrum.comap f ⁻¹' (U : Set (PrimeSpectrum A)))) (q : PrimeSpectrum B) :
    q ∈ (⟨PrimeSpectrum.comap f ⁻¹' (U : Set _), hU⟩ : TopologicalSpace.Opens (PrimeSpectrum B)) ↔
      PrimeSpectrum.comap f q ∈ U :=
  Iff.rfl

/-- **The open pulls back along edges.** -/
theorem mem_openAt_of_edge (hW : leftFibrations W.hom) (e : Edge x y)
    (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom y)) :
    q ∈ openAt hP y ↔ PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom q ∈ openAt hP x := by
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let f := (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom
  have hU := eq_openAt hP hW (x := y)
    ⟨PrimeSpectrum.comap f ⁻¹' openAt hP x,
      (openAt hP x).isOpen.preimage (PrimeSpectrum.continuous_comap f)⟩ fun z g => by
    obtain ⟨h, ⟨s⟩⟩ := InfinityCat.exists_compStruct e g
    have hc : ∀ r, PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) W.hom h).hom.toRingHom r =
          PrimeSpectrum.comap f (PrimeSpectrum.comap
            (pointMap (animatedAlgebras.piZero k) W.hom g).hom.toRingHom r) := fun r => by
      rw [← AffineOpenPoints.pointMap_comp (animatedAlgebras.piZero k) W.hom s,
        CommAlgCat.hom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]
      exact PrimeSpectrum.comap_comp_apply _ _ _
    rw [mem_iff_range_subset_openAt hP h, Set.range_subset_iff, Set.range_subset_iff]
    exact forall_congr' fun r => by
      rw [hc r, SetLike.mem_coe, SetLike.mem_coe]
      exact (mem_preimage_comap_iff f (openAt hP x) _ _).symm
  rw [← hU]
  exact mem_preimage_comap_iff f (openAt hP x) _ q

/-- **Opens covering the points with values in fields cover every spectrum.** -/
theorem exists_mem_openAt (hW : leftFibrations W.hom) {ι : Sort*} {P : ι → Set (W.left _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i))
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k) W.hom z) → ∃ i, z ∈ P i)
    (x : W.left _⦋0⦌) (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x)) :
    ∃ i, q ∈ openAt (hP i) x := by
  obtain ⟨z, e, hz, he⟩ := exists_field_point hW x q
  obtain ⟨r, hz'⟩ := exists_prime_of_isField hz
  obtain ⟨i, hi⟩ := hcov z.pt hz'
  exact ⟨i, he r ▸ (mem_openAt_of_edge (hP i) hW e r).1 ((mem_iff_openAt_eq_univ (hP i)).1 hi r)⟩

end SatakeTheory.RankOne.DerivedGeometry

end
