import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ConstantFactor

/-!
# Degrees of the twisted cohomology of intersection cohomology

The costalks of an intersection cohomology module on a semi-infinite orbit are in high degrees on
the large strata.  So its cohomology on the semi-infinite orbit of `t^(-κ)`, twisted by the
exponential of any function, is in degrees at least `⟨κ, 2ρ⟩`.

## Main results

* `SatakeTheory.range_loopPointOver_movedArc_subset`: moved arcs are in a semi-infinite orbit.
* `SatakeTheory.isGE_coefficient`: the degrees.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement Opposite TopologicalSpace
  PositiveGradedBialgebra
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {N : ℕ} {R : CommAlgCat.{u} k} {l κ ν : X →+ ℤ}

include hH in
/-- The lattices of the loops `t^(-l - κ) n t^l` are in the semi-infinite cell of `t^(-κ)`. -/
theorem range_loopPointOver_movedArc_subset [Algebra.Smooth k R]
    {n : Points k (H ⧸ P.radical) (PowerSeries R)} (h : HasLevel ρ N (P.movedArc l κ n)) :
    Set.range (loopPointOver h).left ⊆ ρ.semiInfiniteCell P N (-κ) := by
  let A := algebraVariety R
  let g : A ⟶ ambientVariety ρ N := ObjectProperty.homMk (loopPointOver h)
  have := A.property.1
  have : JacobsonSpace A.obj.left := LocallyOfFiniteType.jacobsonSpace A.obj.hom
  have key := IsLocallyClosed.subset_biUnion_of_closedPoints (s := {()})
    (f := fun _ => toSchemeHom g ⁻¹' ρ.semiInfiniteCell P N (-κ))
    (fun _ _ => (ρ.isLocallyClosed_semiInfiniteCell P N (-κ)).preimage (toSchemeHom g).continuous)
    isClosed_univ.isLocallyClosed fun q hq => Set.mem_biUnion (Finset.mem_singleton_self ()) ?_
  · rintro _ ⟨q, rfl⟩
    exact (Set.mem_iUnion₂.1 (key (Set.mem_univ q))).choose_spec.choose_spec
  obtain ⟨y, rfl⟩ := exists_pointImage_eq q hq.2
  obtain ⟨v, rfl⟩ := exists_algebraPoint_eq y
  have h₁ := pointImage_algebraPoint_comp h v
  rw [BorelTorus.pointsMap_movedArc] at h₁
  exact ((ρ.semiInfiniteCell_inter_closedPoints hH P (-κ)).superset
    ⟨_, ⟨hasLevel_iff_isBounded.1 (BorelTorus.pointsMap_movedArc v l κ n ▸ h.map v.hom),
      P.loopQuotientPoint_movedArc_mem l κ _⟩, h₁.symm⟩).1

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) {m : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
  (hu : IsUniversalArc P.radicalGrading l u) (hl : P.IsDominant l)
  (hx : HasLevel ρ N (P.movedArc l κ u))
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hM : IsHolonomicDModule M)

include hH hu hl in
/-- **Degrees of coefficients.** The cohomology of an intersection cohomology module along the
semi-infinite orbit of `t^(-κ)`, twisted by any function, is in degrees at least `⟨κ, 2ρ⟩`. -/
theorem isGE_coefficient (hν : P.IsDominant ν) (hIC : ρ.IsIntersectionCohomology P N ν M)
    (F : affineAlgebra k m) :
    ((coefficient E F hx).obj
        (moduleComplex (ambientVariety ρ N) hM)).obj.IsGE (κ P.twoRho) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  have hinv := MatrixRealisation.IsIntersectionCohomology.isInvariantAlong hH P ρ hν hIC
  obtain ⟨s, hs, hcov⟩ := ρ.exists_finset_schubertVariety_eq hH P hν
    ((ρ.schubertPoints_nonempty_iff P).2 hIC.1)
  let A := algebraVariety (affineAlgebra k m)
  let g : A ⟶ ambientVariety ρ N := ObjectProperty.homMk (loopPointOver hx)
  have : IsImmersion (toSchemeHom g) := isImmersion_loopPointOver_movedArc hH hl hu hx
  have hcell : Set.range (toSchemeHom g) ⊆ ρ.semiInfiniteCell P N (-κ) :=
    range_loopPointOver_movedArc_subset hH hx
  let ι := {η : X →+ ℤ //
    η ∈ s ∧ (ρ.semiInfiniteCell P N (-κ) ∩ ρ.schubertCell P N η).Nonempty}
  have : Finite ι := (s.finite_toSet.subset fun η h => h.1).to_subtype
  have hd (i : ι) : ∃ d : ℕ, (2 * d : ℤ) = (-κ + i.1) P.twoRho := by
    have hi := ((hs _).1 i.2.1).1
    obtain ⟨d, hd, -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hH (-κ) hi).2
      (ρ.grassmannianPoint_mem_of_stratum_nonempty hH P hi i.2.2)
    exact ⟨d, hd⟩
  choose d hd using hd
  refine isGE_push_point_of_costalk Q I _
    (fun i : ι => toSchemeHom g ⁻¹' ρ.schubertCell P N i.1) d (fun i => i.1 P.twoRho)
    (fun i => ?_) (fun x => ?_) _ fun i => ?_
  · have := A.property.1
    have : NoetherianSpace A.obj.left :=
      inferInstanceAs (NoetherianSpace (PrimeSpectrum (MvPolynomial (Fin m) k)))
    refine (topologicalKrullDim_closure_le A.obj.hom
      ((ρ.isLocallyClosed_schubertCell P i.1).preimage (toSchemeHom g).continuous)).trans
        (le_trans ?_ (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hH P (N := N)
          ((hs _).1 i.2.1).1 (hd i).ge))
    have hmaps : Set.MapsTo (toSchemeHom g) (toSchemeHom g ⁻¹' ρ.schubertCell P N i.1)
        (ρ.semiInfiniteCell P N (-κ) ∩ ρ.schubertCell P N i.1) :=
      fun z hz => ⟨hcell ⟨z, rfl⟩, hz⟩
    exact (((toSchemeHom g).isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal).codRestrict
      fun z => hmaps z.2).topologicalKrullDim_le
  · let K := moduleComplex (ambientVariety ρ N) hM
    obtain ⟨e₁⟩ := E.pull x (algebraFunction F)
    obtain ⟨e₂⟩ := Q.nonempty_holPullComp x g
    by_cases hz : pointImage (x ≫ g) ∈ ρ.schubertVariety P N ν
    · obtain ⟨η, hη, hzη⟩ := Set.mem_iUnion₂.1 (hcov ▸ hz)
      obtain ⟨δ, hδ, h⟩ :=
        exists_isGE_costalk_schubertCell hH P ρ hinv ((hs η).1 hη).1 (x ≫ g).hom hzη
      refine .inr ⟨⟨η, hη, _, hcell ⟨pointImage x, rfl⟩, hzη⟩, hzη, ?_⟩
      exact isGE_obj_of_iso (e₁.app _).symm
        (E.isGE _ _ _ (isGE_obj_of_iso (e₂.app K).symm (hδ ▸ h)))
    · have h1 := isZero_holPull_of_isZeroOn Q K (.refl _)
        (W := ⟨(closure (ρ.schubertCell P N ν))ᶜ, isClosed_closure.isOpen_compl⟩) hIC.2.2.1 (x ≫ g)
        fun h => hz (closure_minimal Set.sdiff_subset isClosed_closure h)
      exact .inl ((holonomicComplexes _).ι.map_isZero
        (((E.twist _ _).map_isZero (h1.of_iso (e₂.app K))).of_iso (e₁.app _)))
  · have := hd i
    simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply] at this
    omega

end SatakeTheory

end
