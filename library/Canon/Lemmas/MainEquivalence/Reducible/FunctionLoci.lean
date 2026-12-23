import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# The zeros of a function on an affine scheme

The points of the spectrum of an algebra `A` are homomorphisms out of `A`. The zeros of a function
are cut out by one equation and complementary to the points where it is invertible. The first ones
are the points of the quotient by the function, the second ones those of the localisation, and lie
in the basic open of the function.

## Main definitions

* `SatakeTheory.MainEquivalence.pointHom`: the homomorphism of a point.
* `SatakeTheory.MainEquivalence.zeros`, `SatakeTheory.MainEquivalence.units`: the two loci.

## Main results

* `SatakeTheory.MainEquivalence.cutOut_zeros`: they are complementary.
* `SatakeTheory.MainEquivalence.mem_zeros_iff_exists`,
  `SatakeTheory.MainEquivalence.mem_units_iff_exists`: the algebras of the two loci.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [CommRing k] {A A' : CommAlgCat.{u} k}

variable (A) in
/-- The points of the spectrum of an algebra. -/
abbrev spectrumPoints : ClassicalPrestack k :=
  ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op A)))

/-- The homomorphism of a point of the spectrum. -/
def pointHom (z : (spectrumPoints A).obj) : A ⟶ (spectrumPoints A).p.obj z :=
  ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage (X := op z.1) (Y := op A) z.2).unop

theorem map_pointHom (z : (spectrumPoints A).obj) :
    (algSpec (CommRingCat.of k)).map (pointHom z).op = z.2 :=
  (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage (X := op z.1) (Y := op A) z.2

theorem eq_pointHom_iff {z : (spectrumPoints A).obj} {g : A ⟶ (spectrumPoints A).p.obj z} :
    g = pointHom z ↔ (algSpec (CommRingCat.of k)).map g.op = z.2 := by
  rw [← map_pointHom z]
  exact ⟨fun h => h ▸ rfl, fun h => Quiver.Hom.op_inj
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h)⟩

theorem pointHom_comp {z w : (spectrumPoints A).obj} (φ : z ⟶ w) :
    pointHom z ≫ (spectrumPoints A).p.map φ = pointHom w := by
  refine eq_pointHom_iff.2 ?_
  have h : ((Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op A))).map φ.1 z.2 = w.2 := φ.2
  rw [op_comp, Functor.map_comp, map_pointHom]
  exact h

section Loci

variable (f : A)

/-- The points at which a function vanishes. -/
def zeros : Set (spectrumPoints A).obj := {z | (pointHom z).hom f = 0}

/-- The points at which a function is invertible. -/
def units : Set (spectrumPoints A).obj := {z | IsUnit ((pointHom z).hom f)}

/-- **The zeros of a function** are cut out by it, with complement the points where it is
invertible. -/
theorem cutOut_zeros : CutOut (spectrumPoints A) (zeros f) (units f) := fun z _ => by
  refine ⟨{(pointHom z).hom f}, fun w φ _ => ?_⟩
  have h : ((spectrumPoints A).p.map φ).hom ((pointHom z).hom f) = (pointHom w).hom f := by
    rw [← pointHom_comp φ]
    rfl
  refine ⟨⟨fun hw x hx => ?_, fun hw => h.symm.trans (hw _ (Finset.mem_singleton_self _))⟩, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hx
    exact h.trans hw
  · rw [Finset.coe_singleton, Set.image_singleton, h, Ideal.span_singleton_eq_top]
    exact Iff.rfl

/-- A function is invertible at the points in its basic open. -/
theorem mem_units_iff (z : (spectrumPoints A).obj) :
    z ∈ units f ↔ z.2 ∈ (Scheme.pointsIn ((algSpec (CommRingCat.of k)).obj (op A))
      (PrimeSpectrum.basicOpen (f : (A : Type u)))).obj z.1 := by
  have h : z.2 = (algSpec (CommRingCat.of k)).map (pointHom z).op := (map_pointHom z).symm
  rw [h]
  constructor
  · rintro hz _ ⟨q, rfl⟩ hq
    exact (q : PrimeSpectrum z.1).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq hz)
  · intro hz
    by_contra hne
    obtain ⟨m, hm, hfm⟩ := exists_max_ideal_of_mem_nonunits hne
    exact hz ⟨(⟨m, hm.isPrime⟩ : PrimeSpectrum z.1), rfl⟩ hfm

end Loci

section Algebras

variable (l : A ⟶ A')

/-- The points of a second algebra over the given one. -/
abbrev specPointsMap := (Scheme.schemePoints (CommRingCat.of k)).map
  ((algSpec (CommRingCat.of k)).map l.op)

/-- The points of a second algebra are the homomorphisms that factor through it. -/
theorem mem_range_specPointsMap_iff (z : (spectrumPoints A).obj) :
    z.2 ∈ Set.range ((specPointsMap l).app z.1) ↔ ∃ g, l ≫ g = pointHom z := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective y
    exact ⟨g.unop, eq_pointHom_iff.2 (((algSpec (CommRingCat.of k)).map_comp g l.op).trans hy)⟩
  · rintro ⟨g, hg⟩
    exact ⟨(algSpec (CommRingCat.of k)).map g.op,
      ((algSpec (CommRingCat.of k)).map_comp g.op l.op).symm.trans (eq_pointHom_iff.1 hg)⟩

instance mono_specPointsMap [Epi l] : Mono (specPointsMap l) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun R => (mono_iff_injective _).2 fun y y' h => ?_
  obtain ⟨g, rfl⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective y
  obtain ⟨g', rfl⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective y'
  refine congrArg _ (Quiver.Hom.unop_inj ((cancel_epi l).1 (Quiver.Hom.op_inj
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_))))
  exact ((algSpec (CommRingCat.of k)).map_comp g l.op).trans
    (h.trans ((algSpec (CommRingCat.of k)).map_comp g' l.op).symm)

variable {l} {f : A}

theorem epi_of_surjective (hl : Function.Surjective l.hom) : Epi l :=
  ⟨fun _ _ h => CommAlgCat.hom_ext ((AlgHom.cancel_right hl).1 (congrArg CommAlgCat.Hom.hom h))⟩

/-- The zeros of a function are the points of the quotient by it. -/
theorem mem_zeros_iff_exists (hl : Function.Surjective l.hom)
    (hf : RingHom.ker l.hom = Ideal.span {f}) (z : (spectrumPoints A).obj) :
    z ∈ zeros f ↔ ∃ g, l ≫ g = pointHom z := by
  constructor
  · intro hz
    exact ⟨CommAlgCat.ofHom (AlgHom.liftOfSurjective l.hom hl (pointHom z).hom
      (hf.trans_le (Ideal.span_le.2 (Set.singleton_subset_iff.2 hz)))), CommAlgCat.hom_ext
        (AlgHom.liftOfSurjective_comp _ _ _ _)⟩
  · rintro ⟨g, hg⟩
    have h0 : l.hom f = 0 := hf.ge (Ideal.mem_span_singleton_self f)
    show (pointHom z).hom f = 0
    rw [← hg]
    exact (congrArg g.hom h0).trans (map_zero _)

variable (hl : letI := l.hom.toRingHom.toAlgebra; IsLocalization.Away f A')

include hl

theorem epi_of_isLocalization : Epi l := by
  let := l.hom.toRingHom.toAlgebra
  exact ⟨fun _ _ h => CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (f : (A : Type u)))
      (congrArg (fun g => g.hom.toRingHom) h)))⟩

/-- The points where a function is invertible are the points of the localisation. -/
theorem mem_units_iff_exists (z : (spectrumPoints A).obj) :
    z ∈ units f ↔ ∃ g, l ≫ g = pointHom z := by
  let := l.hom.toRingHom.toAlgebra
  have : IsScalarTower k A A' := .of_algebraMap_eq fun x => (l.hom.commutes x).symm
  constructor
  · intro hz
    exact ⟨CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers (f : (A : Type u)))
      (f := (pointHom z).hom) (by
        rintro ⟨_, n, rfl⟩
        exact (map_pow (pointHom z).hom f n).symm ▸ hz.pow n)), CommAlgCat.hom_ext
          (AlgHom.ext fun x => IsLocalization.lift_eq _ x)⟩
  · rintro ⟨g, hg⟩
    have h0 : IsUnit (l.hom f) := IsLocalization.Away.algebraMap_isUnit f
    show IsUnit ((pointHom z).hom f)
    rw [← hg]
    exact h0.map g.hom

end Algebras

end SatakeTheory.MainEquivalence

end
