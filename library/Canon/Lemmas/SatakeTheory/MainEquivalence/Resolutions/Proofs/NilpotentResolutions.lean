import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PoleModel
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.NilpotentSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.CoherentBounds
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SupportedSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.ZeroLocusResolutions

/-!
# Resolutions of coherent sheaves on the stack of local systems

Local systems for a connected reductive group on a curve are the zeros of a section of an affine map
between smooth perfect Artin stacks.  So coherent sheaves on them are bounded and have resolutions
and coresolutions by compact sheaves, which have nilpotent singular support.

## Main results

* `SatakeTheory.MainEquivalence.isTriangulated_nilpotentSheaves`
* `SatakeTheory.MainEquivalence.exists_bounds_of_nilpotentSheaves`
* `SatakeTheory.MainEquivalence.hasResolutions_nilpotentSheaves`
* `SatakeTheory.MainEquivalence.exists_hasCoresolutions`
-/

universe u

open CategoryTheory Triangulated AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsStatement
open DerivedGeometry.Prestack LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hGd : IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
  {t : TStructure (SystemSheaves X BG)}
  (ht : ∀ M, t.le 0 M ↔ M.as.as ∈ Prestack.connectiveSheaves (localSystems X BG))

include hGd hη

/-- Coherent sheaves with nilpotent singular support form a triangulated subcategory. -/
theorem isTriangulated_nilpotentSheaves : (nilpotentSheaves X η).IsTriangulated ∧
    (nilpotentSheaves X η).IsClosedUnderIsomorphisms :=
  isTriangulated_supportedCoherent
    (isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1 _ fun _ => Iff.rfl

include ht

/-- **Coherent sheaves are bounded.** -/
theorem exists_bounds_of_nilpotentSheaves {M : SystemSheaves X BG} (hM : nilpotentSheaves X η M) :
    ∃ n m : ℤ, t.le n M ∧ t.ge m M := by
  obtain ⟨-, u, hu⟩ := isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη
  exact exists_bounds_of_isCoherent (isArtinStack_localSystems X hGd BG η hη) hu ht
    (isCoherent_valueTuple_of_mem_supportedCoherent hM)

/-- **Resolutions of coherent sheaves** by compact sheaves. -/
theorem hasResolutions_nilpotentSheaves :
    HasResolutions t (fun P => factorsFiniteSums.{u} _ P ∧ t.le 0 P) (nilpotentSheaves X η) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨_, _, _, _, _, _, h, hz, hf, -, e, he⟩ :=
    CoarseFunctor.exists_zeroLocus_localSystems (X := X) hGd hη
  obtain ⟨R, hR, hres, -⟩ := exists_resolutions_of_zeroLocus h hz hf he ht
  obtain ⟨_, _⟩ := isTriangulated_nilpotentSheaves (X := X) hGd hη
  exact hres.restrict (fun M hM => hR M (isCoherent_valueTuple_of_mem_supportedCoherent hM))
    fun P hP => mem_supportedCoherent_of_factorsFiniteSums
      (isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1
      (isPerfectArtinStack_localSystems hGd hη)
      (zeroSectionLocus_subset_nilpotentSupport_of_smooth X hGd.1 hη) hP.1

/-- **Coresolutions of coherent sheaves** by compact sheaves. -/
theorem exists_hasCoresolutions {M : SystemSheaves X BG} (hM : nilpotentSheaves X η M) :
    ∃ b, HasCoresolutions t (fun P => factorsFiniteSums.{u} _ P ∧
      ∀ N, t.le (-1) N → ∀ f : P ⟶ N, f = 0) b M := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨_, _, _, _, _, _, h, hz, hf, -, e, he⟩ :=
    CoarseFunctor.exists_zeroLocus_localSystems (X := X) hGd hη
  obtain ⟨R, hR, -, hcores⟩ := exists_resolutions_of_zeroLocus h hz hf he ht
  obtain ⟨b, hb⟩ := hcores M (hR M (isCoherent_valueTuple_of_mem_supportedCoherent hM))
  obtain ⟨-, m, -, hm⟩ := exists_bounds_of_nilpotentSheaves hGd hη ht hM
  exact ⟨b, hb m hm⟩

end SatakeTheory.MainEquivalence

end
