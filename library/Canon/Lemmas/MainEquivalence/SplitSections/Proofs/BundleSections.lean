import Canon.Lemmas.DerivedGeometry.IndProper.FunctorUnionSheaves
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.SplittingLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineSections
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.FunctionLocus

/-!
# Sections of vector bundles split on open parts

A vector bundle has coordinates on every affine prestack: its identity is a sum of maps through the
structure sheaf.  So the points where a section of it splits are the complement of a set that is cut
out by functions.

See more: Lurie, *Higher algebra*, Corollary 7.2.1.23 and Proposition 7.2.4.20.

## Main results

* `MainEquivalence.exists_coordinates`: coordinates on affine prestacks.
* `MainEquivalence.isFunctionLocus_of_isSplitMono`: where a section does not split.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet InfinityCat InfinityFoundations
  InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

section Functions

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Functions on an algebra, read at the vertices of the infinity-category of algebras. -/
theorem exists_pointRing_span {K : SSet.{u + 1}} (v : K ⟶ DGAlgebra k) {c : K _⦋0⦌}
    (hR : v.app _ c = algebraVertex R) {n : ℕ} (r : Fin n → R.1.zeroHomology) :
    ∃ t : Fin n → pointRing (dgAlgebraPiZero k) v c, ∀ {y : K _⦋0⦌} (e : SSet.Edge c y)
      {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      v.app _ e.edge = (algebraEdge φ).edge →
        (Ideal.span (Set.range fun i => (pointMap (dgAlgebraPiZero k) v e).hom (t i)) = ⊤ ↔
          Ideal.span (Set.range fun i => CommDGAlgCat.zeroHomologyMap φ (r i)) = ⊤) := by
  suffices key : ∀ s (_ : s = algebraVertex R), ∃ t : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) s,
      ∀ {s' : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge s s')
        {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
        e.edge = (algebraEdge φ).edge →
          (Ideal.span (Set.range fun i => (pointMap (dgAlgebraPiZero k) (𝟙 _) e).hom (t i)) = ⊤ ↔
            Ideal.span (Set.range fun i => CommDGAlgCat.zeroHomologyMap φ (r i)) = ⊤) by
    obtain ⟨t, ht⟩ := key _ hR
    exact ⟨t, fun e _ φ he => ht (e.map v) φ he⟩
  rintro _ rfl
  refine ⟨fun i => pointRingEquiv R (CommDGAlgCat.zeroClassEquiv R.1 (r i)), ?_⟩
  intro s' e S φ he
  obtain rfl : s' = algebraVertex S := by
    rw [← e.tgt_eq, he, (algebraEdge φ).tgt_eq]
  obtain rfl : e = algebraEdge φ := SSet.Edge.ext he
  have h (i) : (pointMap (dgAlgebraPiZero k) (𝟙 _) (algebraEdge φ)).hom
      (pointRingEquiv R (CommDGAlgCat.zeroClassEquiv R.1 (r i))) = pointRingEquiv S
        (CommDGAlgCat.zeroClassEquiv S.1 (CommDGAlgCat.zeroHomologyMap φ (r i))) :=
    (pointMap_algebraEdge_pointRingEquiv φ _).trans (congrArg (pointRingEquiv S) (by
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (r i)
      rw [← hz]
      rfl))
  simp only [h]
  let E := (CommDGAlgCat.zeroClassEquiv S.1).trans (pointRingEquiv S)
  refine ⟨fun h => ?_, fun h => span_range_map E.toRingHom h⟩
  have := span_range_map E.symm.toRingHom h
  convert this using 4 with i
  exact (E.symm_apply_apply _).symm

end Functions

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} {E : ColoursQCoh hm Y}
  (hE : toSkeleton E ∈ bundleClasses Y)

include hE in
/-- **Coordinates of a vector bundle** on an affine prestack. -/
theorem exists_coordinates {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) :
    ∃ (n : ℕ) (e : Fin n → (𝟙_ _ ⟶ E)) (f : Fin n → (E ⟶ 𝟙_ _)), ∑ i, f i ≫ e i = 𝟙 E := by
  obtain ⟨h, o, o', ⟨_⟩, ho, h'⟩ := hE
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ho
  obtain ⟨n, a, a', h⟩ := exists_sum_tensorSection (hm := hm) hy (K := o) (K' := o') (ho ▸ h) h'
    (ExactPairing.coevaluation o o')
  have h₁ := sum_coordinates (C := ColoursQCoh hm Y) (o := o) (o' := o') h
  refine ⟨n, fun j => a j ≫ i.hom, fun j => i.inv ≫ (λ_ o).inv ≫ a' j ▷ o ≫
    ExactPairing.evaluation o o', ?_⟩
  have h₂ := congrArg (fun g => i.inv ≫ g ≫ i.hom) h₁
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h₂

include hE in
/-- **The locus where a section of a vector bundle does not split** is cut out by functions. -/
theorem isFunctionLocus_of_isSplitMono {κ : 𝟙_ _ ⟶ E} {P : Set (Y.points _⦋0⦌)}
    (hκ : ∀ z, z ∈ P ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Y z)).map κ)) :
    IsFunctionLocus (dgPoints.algebra Y) {c | c.1.1 ∈ P}ᶜ := by
  intro c
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ c = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨n, e, f, hef⟩ := exists_coordinates (hm := hm)
    (E := (pullbackColourMap hm (pointSlice.toBase Y c.1.1)).obj E)
    (toSkeleton_pullbackColourMap hm _ E ▸ pullbackClass_mem_bundleClasses _ hE)
    (pointSlice.isStronglyInitial_identityDGPoint Y c (isEquivalence_toAnimated k))
  obtain ⟨r, -, hr⟩ := exists_coordinates_dgPoint hκ hR hef
  obtain ⟨t, ht⟩ := exists_pointRing_span (dgPoints.algebra Y) hR r
  refine ⟨n, t, fun {y} a => ?_⟩
  obtain ⟨R', S, φ, hφ⟩ := exists_eq_algebraEdge ((dgPoints.algebra Y).app _ a.edge)
  obtain rfl : R' = R := by
    have h' := SSet.δ_naturality_apply (dgPoints.algebra Y) (n := 0) 1 a.edge
    rw [a.src_eq, hφ, (algebraEdge φ).src_eq, hR] at h'
    exact (congrArg algebraOf h').symm
  rw [ht a φ hφ, ← hr S φ y a hφ]
  exact not_not

end MainEquivalence

end
