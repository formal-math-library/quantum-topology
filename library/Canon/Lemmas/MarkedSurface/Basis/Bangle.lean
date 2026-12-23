/-
Every irreducible diagram on a marked surface is the bangle of an integer lamination.
-/
import Canon.Lemmas.MarkedSurface.Basis.Group
import Canon.Lemmas.MarkedSurface.Basis.Parts
import Canon.Lemmas.MarkedSurface.Basis.SubIrreducible
import Canon.Lemmas.MarkedSurface.Parallel.Product

/-!
# Irreducible diagrams are bangles

An irreducible diagram on a marked surface has no crossing, so it is a finite union of curves
that meet one another at most in marked points.  Each curve is irreducible, and the class of the
diagram in the skein algebra is the product of the classes of its curves.  Collecting the curves
that are ambient isotopic gives an integer lamination whose bangle is the class of the diagram.

## Main results

* `MarkedSurface.IsIrreducible.exists_isIntegerLamination_bangle_eq`: the class of an
  irreducible diagram is the bangle of an integer lamination.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **An irreducible diagram is a bangle.**  On a marked surface the class in the skein algebra
of an irreducible diagram is the bangle of an integer lamination: its curves, one for each
ambient isotopy class, weighted by the number of curves in the class. -/
theorem IsIrreducible.exists_isIntegerLamination_bangle_eq (hSM : IsMarkedSurface I S M)
    {K : Set S} (hK : IsIrreducible M K) :
    ∃ μ : Set S →₀ ℕ, IsIntegerLamination M μ ∧ bangle M μ = SkeinAlgebra.mk M K := by
  have hc : ∀ p, ¬ IsCrossing M K p := fun p hp =>
    PlanarAt.not_cross (hK.2.1 p hp.1 hp.2.1) hp.2.2
  obtain ⟨𝒞, h𝒞, hu, hd, hparts⟩ := hK.1.exists_finite_parts hc
  have hsub : ∀ C ∈ 𝒞, C ⊆ K := fun C hC => by
    rw [← hu]
    exact Set.subset_sUnion_of_mem hC
  exact exists_isIntegerLamination_bangle_eq_of_parts h𝒞 hu hd
    (fun C hC => ⟨hK.of_subset hSM (hparts C hC).1 (hsub C hC) (hparts C hC).2.2,
      (hparts C hC).2.1⟩)
    fun s hs hds => mk_biUnion_eq_prod hSM.finite s hs hds

end MarkedSurface
