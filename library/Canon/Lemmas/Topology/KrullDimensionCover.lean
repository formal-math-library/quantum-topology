import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocalAtTarget

/-!
# Dimension on an open cover

The dimension of a space is bounded by that of the members of an open cover, an irreducible
component of a subset has a component of each chart it meets inside it, and the components of a
zero locus have the dimensions of the quotients by the minimal primes.

## Main results

* `topologicalKrullDim_le_of_isOpenEmbedding_cover`: the bound by an open cover.
* `exists_irreducibleComponent_preimage_le`: components are seen in the charts that they meet.
* `PrimeSpectrum.exists_minimalPrime_topologicalKrullDim_eq`: components of a zero locus.
-/

open Topology TopologicalSpace Set

universe u v w

variable {X : Type u} [TopologicalSpace X] {ι : Type w} {Y : ι → Type v}
  [∀ i, TopologicalSpace (Y i)]

/-- A space covered by open pieces of dimension at most `d` has dimension at most `d`: a chain of
irreducible closed subsets is seen in a piece meeting the least of them. -/
theorem topologicalKrullDim_le_of_isOpenEmbedding_cover (f : ∀ i, Y i → X)
    (hf : ∀ i, IsOpenEmbedding (f i)) (hcov : ∀ x, ∃ i, x ∈ range (f i)) {d : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim (Y i) ≤ d) : topologicalKrullDim X ≤ d := by
  refine iSup_le fun p => ?_
  obtain ⟨x, hx⟩ := p.head.2.nonempty
  obtain ⟨i, y, rfl⟩ := hcov x
  have hne : ∀ j, (f i ⁻¹' (p j : Set X)).Nonempty := fun j =>
    ⟨y, SetLike.coe_subset_coe.2 (p.monotone (Fin.zero_le _)) hx⟩
  let q : LTSeries (IrreducibleCloseds (Y i)) := LTSeries.mk p.length
    (fun j => (IrreducibleCloseds.orderIsoOfIsOpenEmbedding (f i) (hf i)).symm ⟨p j, hne j⟩)
    fun a b hab => (OrderIso.strictMono _) (Subtype.mk_lt_mk.2 (p.strictMono hab))
  exact le_trans (le_iSup_of_le q le_rfl) (hd i)

/-- A subset covered by charts in which it has dimension at most `d` has dimension at most `d`. -/
theorem topologicalKrullDim_le_of_subset_iUnion_range (f : ∀ i, Y i → X)
    (hf : ∀ i, IsOpenEmbedding (f i)) {S : Set X} (hS : S ⊆ ⋃ i, range (f i)) {d : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim (f i ⁻¹' S : Set (Y i)) ≤ d) : topologicalKrullDim S ≤ d := by
  refine topologicalKrullDim_le_of_isOpenEmbedding_cover (fun i => S.restrictPreimage (f i))
    (fun i => (hf i).restrictPreimage S) (fun x => ?_) hd
  obtain ⟨i, y, hy⟩ := mem_iUnion.1 (hS x.2)
  exact ⟨i, ⟨y, by simp [hy]⟩, Subtype.ext hy⟩

/-- A component of a subset that meets a chart contains a component of the trace on the chart. -/
theorem exists_irreducibleComponent_preimage_le {Y : Type v} [TopologicalSpace Y] {f : Y → X}
    (hf : IsOpenEmbedding f) {S : Set X} {C : Set S} (hC : C ∈ irreducibleComponents S)
    (hmeet : ∃ x ∈ C, x.1 ∈ range f) :
    ∃ D ∈ irreducibleComponents (f ⁻¹' S : Set Y),
      topologicalKrullDim D ≤ topologicalKrullDim C := by
  obtain ⟨x, hx, y, hy⟩ := hmeet
  have hf' := hf.restrictPreimage S
  have hne : (C ∩ range (S.restrictPreimage f)).Nonempty :=
    ⟨x, hx, ⟨y, by simp [hy]⟩, Subtype.ext hy⟩
  refine ⟨S.restrictPreimage f ⁻¹' C, preimage_mem_irreducibleComponents hC hf' hne, ?_⟩
  exact IsInducing.topologicalKrullDim_le (f := C.restrictPreimage (S.restrictPreimage f))
    (hf'.restrictPreimage C).isInducing

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

/-- The quotient by an ideal is its zero locus. -/
noncomputable def quotientHomeomorph (I : Ideal R) :
    PrimeSpectrum (R ⧸ I) ≃ₜ zeroLocus (I : Set R) :=
  (isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker]))

/-- The dimension of a zero locus is that of the quotient. -/
theorem topologicalKrullDim_zeroLocus (I : Ideal R) :
    topologicalKrullDim (zeroLocus (I : Set R)) = ringKrullDim (R ⧸ I) := by
  rw [← topologicalKrullDim_eq_ringKrullDim,
    IsHomeomorph.topologicalKrullDim_eq _ (quotientHomeomorph I).isHomeomorph]

/-- A component of a zero locus has the dimension of the quotient by a minimal prime. -/
theorem exists_minimalPrime_topologicalKrullDim_eq (I : Ideal R) {C : Set (zeroLocus (I : Set R))}
    (hC : C ∈ irreducibleComponents (zeroLocus (I : Set R))) :
    ∃ P ∈ I.minimalPrimes, topologicalKrullDim C = ringKrullDim (R ⧸ P) := by
  let e := quotientHomeomorph I
  obtain ⟨x, hx⟩ := hC.1.nonempty
  have hE : e ⁻¹' C ∈ irreducibleComponents (PrimeSpectrum (R ⧸ I)) :=
    preimage_mem_irreducibleComponents hC e.isOpenEmbedding
      ⟨x, hx, e.symm x, e.apply_symm_apply x⟩
  rw [← zeroLocus_minimalPrimes] at hE
  obtain ⟨Q, hQ, hQE⟩ := hE
  refine ⟨Q.comap (Ideal.Quotient.mk I), ?_, ?_⟩
  · rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨Q, hQ, rfl⟩
  · rw [← IsHomeomorph.topologicalKrullDim_eq _
      (e.subtype (p := fun y => y ∈ e ⁻¹' C) (q := fun y => y ∈ C) fun y => Iff.rfl).isHomeomorph]
    change topologicalKrullDim (e ⁻¹' C : Set _) = _
    rw [← hQE]
    refine (topologicalKrullDim_zeroLocus Q).trans (ringKrullDim_eq_of_ringEquiv ?_).symm
    exact (Ideal.quotEquivOfEq (by rw [← RingHom.comap_ker, Ideal.mk_ker])).trans
      (RingHom.quotientKerEquivOfSurjective (f := (Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk I))
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))

end PrimeSpectrum
