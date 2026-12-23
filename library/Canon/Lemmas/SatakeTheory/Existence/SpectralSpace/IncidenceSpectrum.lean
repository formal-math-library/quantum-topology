import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.TightIncidence
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# The spectrum under an incidence

The base of the pair of an incidence is the spectrum of the ring of components under it.  The class
of labels that the point touches splits the unit of this ring into idempotents, and an edge to a
tight incidence inverts exactly one of them.

## Main results

* `SatakeTheory.isHomeomorph_pairRing`: the two spectra.
* `SatakeTheory.exists_incident_idempotents`: the idempotents.
* `SatakeTheory.isTight_of_incidentClass`: edges with tight end.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Spectra

variable {R R' A A' : CommAlgCat.{u} k}

/-- The points of the scheme of an algebra, as primes of an algebra over which it lies. -/
def toPrime (ρ : R ⟶ A) (t : (testScheme A).left) : PrimeSpectrum R :=
  PrimeSpectrum.comap ρ.hom.toRingHom t

/-- Primes under a square of algebras. -/
theorem toPrime_map {ρ : R ⟶ A} {ρ' : R' ⟶ A'} {g : R ⟶ R'} {h : A ⟶ A'} (w : g ≫ ρ' = ρ ≫ h)
    (t : (testScheme A').left) :
    toPrime ρ (((algSpec (CommRingCat.of k)).map h.op).left t) =
      PrimeSpectrum.comap g.hom.toRingHom (toPrime ρ' t) :=
  congrArg (fun φ : R ⟶ A' => PrimeSpectrum.comap φ.hom.toRingHom t) w.symm

/-- A surjection with nilpotent kernel is a homeomorphism on primes. -/
theorem isHomeomorph_toPrime {ρ : R ⟶ A} (hs : Function.Surjective ρ.hom)
    (hn : ∀ a, ρ.hom a = 0 → IsNilpotent a) : IsHomeomorph (toPrime ρ) :=
  PrimeSpectrum.isHomeomorph_comap ρ.hom.toRingHom
    (fun x => ⟨1, one_pos, (hs x).imp fun _ h => h.trans (pow_one x).symm⟩)
    fun a ha => hn a ha

/-- The reduction of an algebra is a homeomorphism on primes, up to an identification. -/
theorem isHomeomorph_toPrime_reduction (h : (CommAlgCat.nilradicalReduction k).obj R = A) :
    IsHomeomorph (toPrime ((CommAlgCat.toReduction k).app R ≫ eqToHom h)) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact isHomeomorph_toPrime Ideal.Quotient.mk_surjective
    fun a ha => mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 ha)

/-- An element becomes invertible along a map exactly when the primes over which the target lies
do not contain it. -/
theorem isUnit_map_iff {ρ : R ⟶ A} {ρ' : R' ⟶ A'} {g : R ⟶ R'} {h : A ⟶ A'}
    (w : g ≫ ρ' = ρ ≫ h) (hρ' : IsHomeomorph (toPrime ρ')) (a : R) :
    IsUnit (g.hom a) ↔ ∀ t : (testScheme A').left,
      a ∉ (toPrime ρ (((algSpec (CommRingCat.of k)).map h.op).left t)).asIdeal := by
  simp only [toPrime_map w]
  refine ⟨fun hu t ht => (toPrime ρ' t).2.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu), fun H => ?_⟩
  by_contra hu
  obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits hu
  obtain ⟨t, ht⟩ := hρ'.surjective ⟨m, hm.isPrime⟩
  refine H t ?_
  rw [ht]
  exact ham

/-- Along a localisation at an element, the places where it does not vanish come from the
target. -/
theorem exists_map_eq_of_away {ρ : R ⟶ A} {ρ' : R' ⟶ A'} {g : R ⟶ R'} {h : A ⟶ A'}
    (w : g ≫ ρ' = ρ ≫ h) (hρ : IsHomeomorph (toPrime ρ)) (hρ' : IsHomeomorph (toPrime ρ')) {a : R}
    (hg : letI := g.hom.toRingHom.toAlgebra; IsLocalization.Away a R') {t : (testScheme A).left}
    (ht : a ∉ (toPrime ρ t).asIdeal) :
    ∃ t', ((algSpec (CommRingCat.of k)).map h.op).left t' = t := by
  let := g.hom.toRingHom.toAlgebra
  have : toPrime ρ t ∈ Set.range (PrimeSpectrum.comap (algebraMap R R')) :=
    (PrimeSpectrum.localization_away_comap_range R' a).symm ▸ ht
  obtain ⟨p, hp⟩ := this
  obtain ⟨t', rfl⟩ := hρ'.surjective p
  exact ⟨t', hρ.injective ((toPrime_map w t').trans hp)⟩

end Spectra

/-- The ring of components under an incidence. -/
abbrev incidentRing (z : (operationIncidence X).left _⦋0⦌) : CommAlgCat.{u} k :=
  pointRing (animatedAlgebras.piZero k) (incidenceAlgebras X) z

/-- The map of rings of components of an edge. -/
abbrev incidentRingMap {z z' : (operationIncidence X).left _⦋0⦌} (ε : SSet.Edge z z') :
    incidentRing z ⟶ incidentRing z' :=
  pointMap (animatedAlgebras.piZero k) (incidenceAlgebras X) ε

/-- The base of the pair of an incidence is the spectrum of the ring of components. -/
theorem isHomeomorph_pairRing (z : (operationIncidence X).left _⦋0⦌) :
    IsHomeomorph (toPrime (pairRing z)) :=
  isHomeomorph_toPrime_reduction _

/-- The class of labels that the point of an incidence touches. -/
abbrev incidentClass (z : (operationIncidence X).left _⦋0⦌) :
    pairBase X (incidentPair z) → Quotient (touchSetoid (agreement X (incidentPair z))) :=
  touchClass (exists_mem_agreement (nerveEquiv ((incidentChains X).app _ z)).property)

/-- **The idempotents under an incidence**: one for each class of labels that the point touches. -/
theorem exists_incident_idempotents [IsSeparated X.hom] (z : (operationIncidence X).left _⦋0⦌) :
    ∃ (n : ℕ) (q : ULift.{u + 1} (Fin n) → Quotient (touchSetoid (agreement X (incidentPair z))))
      (e : ULift.{u + 1} (Fin n) → incidentRing z), CompleteOrthogonalIdempotents e ∧
        Set.range q = Set.range (incidentClass z) ∧
        ∀ i t, e i ∉ (toPrime (pairRing z) t).asIdeal ↔ incidentClass z t = q i := by
  let c := incidentClass z
  let H := (isHomeomorph_pairRing z).homeomorph
  have hc : IsLocallyConstant (c ∘ H.symm) :=
    (isLocallyConstant_touchClass _ (isClosed_agreement _)).comp_continuous H.symm.continuous
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin (Set.range c)
  let q : ULift.{u + 1} (Fin n) → Quotient (touchSetoid (agreement X (incidentPair z))) :=
    fun i => (φ.symm i.down).1
  have hq : Function.Injective q := fun i j h =>
    ULift.down_injective (φ.symm.injective (Subtype.ext h))
  have hqr : Set.range q = Set.range c := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact (φ.symm i.down).2
    · rintro _ ⟨t, rfl⟩
      exact ⟨⟨φ ⟨c t, t, rfl⟩⟩, congrArg Subtype.val (φ.symm_apply_apply _)⟩
  obtain ⟨e, he, hec⟩ := exists_idempotents_of_isLocallyConstant hc hq
    (((Set.range_comp_subset_range _ _).trans hqr.ge))
  refine ⟨n, q, e, he, hqr, fun i t => ?_⟩
  refine (Set.ext_iff.1 (hec i) (H t)).trans ?_
  change c (H.symm (H t)) = q i ↔ _
  rw [H.symm_apply_apply]

/-- The class touched after a restriction is the image of the class touched. -/
theorem incidentClass_map [IsSeparated X.hom] {z z' : (operationIncidence X).left _⦋0⦌}
    (ε : SSet.Edge z z') {t : pairBase X (incidentPair z')}
    {i : (FactorisationOperation.colour (incidentPair z').1.1).Label}
    (hi : t ∈ agreement X (incidentPair z') i) :
    incidentClass z (pairBaseMap X (incidentMap ε) t) =
      Quotient.mk _ (FactorisationOperation.labelMap (incidentMap ε).1.1 i) :=
  touchClass_eq _ ((mem_agreement_iff (incidentMap ε) i t).1 hi)

/-- Along an edge to a tight incidence the class that is touched is constant. -/
theorem exists_incidentClass_eq [IsSeparated X.hom] {z z' : (operationIncidence X).left _⦋0⦌}
    (ε : SSet.Edge z z') (h : IsTight X (incidentPair z')) :
    ∃ K ∈ Set.range (incidentClass z),
      ∀ t, incidentClass z (pairBaseMap X (incidentMap ε) t) = K := by
  obtain ⟨hc, ⟨i₀, t₀, ht₀⟩, hl⟩ := h
  refine ⟨_, ⟨pairBaseMap X (incidentMap ε) t₀, rfl⟩, fun t => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_agreement hc t
  rw [incidentClass_map ε hi, incidentClass_map ε ht₀]
  exact Quotient.sound (touchSetoid_map (incidentMap ε) (hl _ _ ⟨t, hi⟩ ⟨t₀, ht₀⟩))

/-- The end of an edge over a constant operation that restricts to the places where one class is
touched is tight. -/
theorem isTight_of_incidentClass [IsSeparated X.hom] {z z' : (operationIncidence X).left _⦋0⦌}
    (ε : SSet.Edge z z')
    (hb : Function.Bijective (FactorisationOperation.labelMap (incidentMap ε).1.1))
    {K : Quotient (touchSetoid (agreement X (incidentPair z)))}
    (hK : K ∈ Set.range (incidentClass z))
    (hr : ∀ t, incidentClass z t = K ↔ ∃ t', pairBaseMap X (incidentMap ε) t' = t) :
    IsTight X (incidentPair z') := by
  have hc := (nerveEquiv ((incidentChains X).app _ z')).property
  obtain ⟨w, hwl, hwr⟩ := Function.bijective_iff_has_inverse.1 hb
  refine ⟨hc, ?_, fun i j ⟨t, ht⟩ ⟨s, hs⟩ => ?_⟩
  · obtain ⟨t, ht⟩ := hK
    obtain ⟨t', -⟩ := (hr t).1 ht
    exact (exists_mem_agreement hc t').imp fun i hi => ⟨t', hi⟩
  · have key : ∀ {a b}, Relation.EqvGen (fun i j => (agreement X (incidentPair z) i ∩
        agreement X (incidentPair z) j).Nonempty) a b → Quotient.mk _ a = K →
        touchSetoid (agreement X (incidentPair z')) (w a) (w b) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        intro ha
        obtain ⟨t, hta, htb⟩ := h
        obtain ⟨t', rfl⟩ := (hr t).1 ((touchClass_eq _ hta).trans ha)
        refine .rel _ _ ⟨t', (mem_agreement_iff (incidentMap ε) _ t').2 ?_,
          (mem_agreement_iff (incidentMap ε) _ t').2 ?_⟩
        · rwa [hwr]
        · rwa [hwr]
      | refl a => exact fun _ => .refl _
      | symm a b hab h => exact fun ha => .symm _ _ (h ((Quotient.sound hab).trans ha))
      | trans a b c hab _ h h' =>
        exact fun ha => .trans _ _ _ (h ha) (h' ((Quotient.sound hab).symm.trans ha))
    have hi := incidentClass_map ε ht
    have hj := incidentClass_map ε hs
    have hiK := (hr _).2 ⟨t, rfl⟩
    have hjK := (hr _).2 ⟨s, rfl⟩
    have := key (Quotient.exact ((hi.symm.trans hiK).trans (hj.symm.trans hjK).symm))
      (hi.symm.trans hiK)
    rwa [hwl, hwl] at this

end SatakeTheory
