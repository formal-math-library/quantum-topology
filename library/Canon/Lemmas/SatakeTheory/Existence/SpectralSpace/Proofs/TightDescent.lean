import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.EdgesOfIncidences
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PartOfEnds
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.ArrowsDescent

/-!
# Descent from the incidences to the tight ones

Among the edges out of an incidence those with a tight end form a disjoint union, one piece for each
class of labels that the point touches; the initial edge of a piece localises at an idempotent.  So
maps into a prestack that keeps finite products are determined on the tight incidences.

## Main results

* `SatakeTheory.restricts_tight`: descent at an incidence.
* `SatakeTheory.rlp_precomp_tight`: the mapping objects of the incidences and of the tight ones.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The part of a quasicategory over a nerve that a functor sees is a quasicategory. -/
theorem quasicategory_pullback_nerveMap {C B : Type (u + 1)} [Category.{u} C] [Category.{u} B]
    {S : SSet.{u + 1}} [SSet.Quasicategory S] (r : S ⟶ nerve B) (F : C ⥤ B) :
    SSet.Quasicategory (pullback r (nerveMap F)) :=
  have : SSet.InnerFibration (pullback.fst r (nerveMap F)) :=
    ⟨SSet.innerFibrations.pullback_fst _ _ (innerFibration_of_quasicategory_nerve _).mem⟩
  SSet.quasicategory_of_innerFibration (pullback.fst r (nerveMap F))

/-- Operations with animated algebras form a quasicategory. -/
theorem quasicategory_operations :
    SSet.Quasicategory (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}) :=
  have := animatedAlgebras.quasicategory k
  quasicategory_tensorObj _ _

variable (X) in
/-- The tuples form a quasicategory. -/
theorem quasicategory_operationTuples : SSet.Quasicategory (operationTuples X).left :=
  have := quasicategory_operations (k := k)
  quasicategory_pullback_nerveMap _ _

variable (X) in
/-- The incidences form a quasicategory. -/
theorem quasicategory_operationIncidence : SSet.Quasicategory (operationIncidence X).left :=
  have := quasicategory_operations (k := k)
  quasicategory_pullback_nerveMap _ _

variable [IsSeparated X.hom]

/-- An edge to a tight incidence inverts exactly one of the idempotents of the classes. -/
theorem existsUnique_isUnit_of_tight {z z' : (operationIncidence X).left _⦋0⦌} (ζ : SSet.Edge z z')
    (h : IsTight X (incidentPair z')) {I : Type*}
    {q : I → Quotient (touchSetoid (agreement X (incidentPair z)))}
    (hq : Set.range q = Set.range (incidentClass z)) {e : I → incidentRing z}
    (he : OrthogonalIdempotents e)
    (hqe : ∀ i t, e i ∉ (toPrime (pairRing z) t).asIdeal ↔ incidentClass z t = q i) :
    ∃! i, IsUnit ((incidentRingMap ζ).hom (e i)) := by
  obtain ⟨K, hK, hζ⟩ := exists_incidentClass_eq ζ h
  rw [← hq] at hK
  obtain ⟨i, rfl⟩ := hK
  have hi := (isUnit_map_iff (pairRing_naturality ζ) (isHomeomorph_pairRing z') (e i)).2 fun t =>
    (hqe i _).2 (hζ t)
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hij
  obtain ⟨-, ⟨_, t, -⟩, -⟩ := h
  have h0 := hj.mul hi
  rw [← map_mul, he.ortho hij, map_zero] at h0
  exact (toPrime (pairRing z') t).2.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.zero_mem _) h0)

omit [IsSeparated X.hom] in
/-- **Localisation of a point at an idempotent**: its edges to the localisation of its algebra
invert the idempotent, and such an edge is the initial one among those that do. -/
theorem exists_initial_unitArrow [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Z : SSet.{u + 1}} [SSet.Quasicategory Z] (A : Z ⟶ animatedAlgebras k) (z : Z _⦋0⦌)
    {e : pointRing (animatedAlgebras.piZero k) A z} (he : IsIdempotentElem e) :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (ε : SSet.Edge (A.app _ z) t),
      animatedAlgebras.IsEtale ε.edge ∧ ∀ {z' : Z _⦋0⦌} (ζ : SSet.Edge z z'),
        A.app _ ζ.edge = ε.edge → IsCoCartesianEdge (A ≫ animatedAlgebras.piZero k) ζ.edge →
        (letI := (pointMap (animatedAlgebras.piZero k) A ζ).hom.toRingHom.toAlgebra;
          IsLocalization.Away e (pointRing (animatedAlgebras.piZero k) A z')) ∧
        IsUnit ((pointMap (animatedAlgebras.piZero k) A ζ).hom e) ∧
        ∃ (a : (slice z) _⦋0⦌) (ha : a ∈ unitArrows (A ≫ animatedAlgebras.piZero k) ![e]),
          (sliceEnd z).app _ a = z' ∧
          (animatedAlgebras.IsEtale (sliceEdge ((sliceMap A z).app _ a)).edge ∧
            SplitsOff (edgeMap (animatedAlgebras.piZero k)
              (sliceEdge ((sliceMap A z).app _ a))).hom.toRingHom e) ∧
          IsStronglyInitial (X := (fullSubcomplex (slice z)
            (unitArrows (A ≫ animatedAlgebras.piZero k) ![e]) : SSet.{u + 1}))
              ⟨a, (vertex_mem_fullSubcomplex_iff _).2 ha⟩ := by
  have hs := @splitsOff_edgeMap_congr k _
  have hl := exists_localisation_edge hT (A.app _ z)
  generalize animatedAlgebras.piZero k = π at *
  obtain ⟨t, ε, hε, hl, hu, huniv⟩ := hl e
  refine ⟨t, ε, hε, fun {z'} ζ hζ hco => ?_⟩
  obtain rfl : A.app _ z' = t := (ζ.map A).tgt_eq.symm.trans
    ((congrArg ((animatedAlgebras k).δ 0) hζ).trans ε.tgt_eq)
  obtain rfl : ζ.map A = ε := SSet.Edge.ext hζ
  have := innerFibration_of_quasicategory_nerve (A ≫ π)
  obtain ⟨a, ha, hae, hai⟩ := exists_isStronglyInitial_unitArrows (A ≫ π) ζ hco e hu huniv
  have hedge : (sliceEdge ((sliceMap A z).app _ a)).edge = (ζ.map A).edge :=
    (map_sliceEdge_edge _ _ _).symm.trans (congrArg (A.app _) hae)
  exact ⟨hl, hu, a, ha, (sliceEdge a).tgt_eq.symm.trans ((congrArg (Z.δ 0) hae).trans ζ.tgt_eq),
    ⟨hedge ▸ hε, (hs _ _ hedge _).2 (splitsOff_of_away he hl)⟩, hai⟩

/-- The end of an edge over a constant operation that localises at the idempotent of a touched
class is tight. -/
theorem isTight_of_away {z z' : (operationIncidence X).left _⦋0⦌} (ζ : SSet.Edge z z')
    (hb : Function.Bijective (FactorisationOperation.labelMap (incidentMap ζ).1.1))
    {K : Quotient (touchSetoid (agreement X (incidentPair z)))}
    (hK : K ∈ Set.range (incidentClass z)) {e : incidentRing z}
    (heK : ∀ t, e ∉ (toPrime (pairRing z) t).asIdeal ↔ incidentClass z t = K)
    (hl : letI := (incidentRingMap ζ).hom.toRingHom.toAlgebra
      IsLocalization.Away e (incidentRing z')) (hu : IsUnit ((incidentRingMap ζ).hom e)) :
    IsTight X (incidentPair z') := by
  refine isTight_of_incidentClass ζ hb hK fun t => ?_
  rw [← heK]
  refine ⟨fun ht => exists_map_eq_of_away (pairRing_naturality ζ) (isHomeomorph_pairRing z)
    (isHomeomorph_pairRing z') hl ht, ?_⟩
  rintro ⟨t', rfl⟩
  exact (isUnit_map_iff (pairRing_naturality ζ) (isHomeomorph_pairRing z') e).1 hu t'

/-- **The localisation of an incidence at a class that the point touches**: the initial one among
the edges that invert its idempotent, with a tight end. -/
theorem exists_tight_arrow [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (z : (operationIncidence X).left _⦋0⦌)
    {K : Quotient (touchSetoid (agreement X (incidentPair z)))}
    (hK : K ∈ Set.range (incidentClass z)) {e : incidentRing z} (he : IsIdempotentElem e)
    (heK : ∀ t, e ∉ (toPrime (pairRing z) t).asIdeal ↔ incidentClass z t = K) :
    ∃ (a : (slice z) _⦋0⦌)
      (ha : a ∈ unitArrows (incidenceAlgebras X ≫ animatedAlgebras.piZero k) ![e]),
      IsTight X (incidentPair ((sliceEnd z).app _ a)) ∧
      (animatedAlgebras.IsEtale (sliceEdge ((sliceMap (incidenceAlgebras X) z).app _ a)).edge ∧
        SplitsOff (edgeMap (animatedAlgebras.piZero k)
          (sliceEdge ((sliceMap (incidenceAlgebras X) z).app _ a))).hom.toRingHom e) ∧
      IsStronglyInitial (X := (fullSubcomplex (slice z)
        (unitArrows (incidenceAlgebras X ≫ animatedAlgebras.piZero k) ![e]) : SSet.{u + 1}))
          ⟨a, (vertex_mem_fullSubcomplex_iff _).2 ha⟩ := by
  have := quasicategory_operationIncidence X
  obtain ⟨t, ε, hε, H⟩ := exists_initial_unitArrow hT (incidenceAlgebras X) z he
  obtain ⟨z', ζ, hζ, ρ, hρ⟩ := exists_edge_of_algebra z ε
  obtain ⟨hl, hu, a, ha, haz, h⟩ := H ζ hζ (isCoCartesianEdge_of_constant hρ
    (hζ ▸ animatedAlgebras.isCoCartesianEdge_of_isEtale hT hε))
  exact ⟨a, ha, haz ▸ isTight_of_away ζ (bijective_labelMap_of_constant ζ hρ) hK heK hl hu, h⟩

/-- **Descent to the tight incidences** at an incidence. -/
theorem restricts_tight [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hP : PreservesFiniteProductsOfPoints W) (z : (operationIncidence X).left _⦋0⦌) :
    Restricts (subι (sliceEnd z ≫ incidenceAlgebras X)
      ((tightIncidences X).preimage (sliceEnd z))) W := by
  have := quasicategory_operationIncidence X
  obtain ⟨n, q, e, he, hq, hqe⟩ := exists_incident_idempotents z
  exact restricts_of_arrows hT hW hP (incidenceAlgebras X) z he _
    (fun ζ h => existsUnique_isUnit_of_tight ζ h hq he.toOrthogonalIdempotents hqe)
    fun i => exists_tight_arrow hT z (hq ▸ ⟨i, rfl⟩) (he.idem i) (hqe i)

/-- **Mapping objects of the incidences** are those of the tight incidences: restriction is a
trivial fibration. -/
theorem rlp_precomp_tight [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hP : PreservesFiniteProductsOfPoints W) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (mappingFibration.precomp (partι (operationIncidence X) (tightIncidences X))
        ((Over.pullback (operationTuples.toAlgebras X)).obj W)).left := by
  have := quasicategory_operationTuples X
  have := quasicategory_operationIncidence X
  refine rlp_precomp_part _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hW)
    fun z => (restricts_over_pullback_iff _).2 ?_
  refine Restricts.of_arrowIso ?_ (restricts_tight hT hW hP z)
  exact Arrow.isoMk (Over.isoMk (Iso.refl _)) (Over.isoMk (Iso.refl _))

end SatakeTheory
