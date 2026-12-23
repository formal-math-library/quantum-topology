/-
The irreducible diagrams form a basis of the skein algebra of a marked surface.
-/
import Canon.Lemmas.MarkedSurface.Basis.Assembly
import Canon.Lemmas.MarkedSurface.DiskTangle.Main
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.Moves.Invariance
import Canon.Lemmas.MarkedSurface.StateSum.Exists
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction

/-!
# The basis of irreducible diagrams

Let `(S, M)` be a compact marked surface no connected component of which is a sphere with exactly
one marked point.  The classes of the irreducible diagrams, taken up to ambient isotopy, form a
basis of the skein algebra `Sk(S, M)` over `ℤ` (Thurston, *A positive basis for surface skein
algebras*, Proposition 3.8).  The marked points may lie in the interior or on the boundary, and
no orientation is needed.

## Main statements

* `MarkedSurface.exists_linearMap_stateModule`: a linear map from the skein algebra to the free
  module on the ambient isotopy classes of the irreducible diagrams, which sends the class of an
  irreducible diagram to its basis vector.
* `MarkedSurface.irreducible_basis`: the classes of the irreducible diagrams are linearly
  independent and span, and two irreducible diagrams have the same class exactly when they are
  ambient isotopic.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [CompactSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- On a compact marked surface no connected component of which is a sphere with exactly one
marked point, there is a linear map from the skein algebra to the free `ℤ`-module on the ambient
isotopy classes of the irreducible diagrams which sends the class of every irreducible diagram
to the basis vector of that diagram. -/
theorem exists_linearMap_stateModule (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ Φ : SkeinAlgebra M →ₗ[ℤ] StateModule M,
      ∀ (K : Set S) (h : IsIrreducible M K), Φ (SkeinAlgebra.mk M K) = StateModule.of M h := by
  obtain ⟨N, hN⟩ := exists_isStateSum hSM hS
  have hM : M.Finite := hSM.finite
  obtain ⟨Φ, hΦ⟩ := hN.exists_linearMap hM.isClosed
    (fun K L hK hL => by
      obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hM hK hL
      exact ⟨L', hLL', hKL'.1, hKL'.2⟩)
    (fun K L L' hK hL hLL' hKL hKL' hu hu' => hN.union_eq_of_forall_simple hM
      (fun K L L' hK hL hLL' hKL hKL' => hN.union_eq_of_simple hM hK hL hLL' hKL hKL')
      hK hL hLL' ⟨hKL, hu⟩ ⟨hKL', hu'⟩)
    (fun K L L' hK _ hL' hKL hu h => hN.union_loop hSM hK hL' hKL hu h)
    (fun K L L' p hK _ hL' hKL hu h => hN.union_puncture hSM hK hL' hKL hu h)
    (fun K L hK _ hKL hu h => hN.union_monogon hSM hK hKL hu h)
  exact ⟨Φ, fun K h => (hΦ K h.1).trans (hN.irreducible K h)⟩

/-- **The irreducible diagrams form a basis of the skein algebra** (Thurston, Proposition 3.8).
On a compact marked surface no connected component of which is a sphere with exactly one marked
point, the classes of the irreducible diagrams are linearly independent over `ℤ`, they span the
skein algebra, and two irreducible diagrams have the same class exactly when they are ambient
isotopic. -/
theorem irreducible_basis (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    LinearIndepOn ℤ id (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) ∧
      Submodule.span ℤ (SkeinAlgebra.mk M '' {K | IsIrreducible M K}) = ⊤ ∧
      ∀ K K' : Set S, IsIrreducible M K → IsIrreducible M K' →
        (SkeinAlgebra.mk M K = SkeinAlgebra.mk M K' ↔ AmbientIsotopic M K K') := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_stateModule hSM hS
  have hM : M.Finite := hSM.finite
  have hiff : ∀ K K' : Set S, IsIrreducible M K → IsIrreducible M K' →
      (SkeinAlgebra.mk M K = SkeinAlgebra.mk M K' ↔ AmbientIsotopic M K K') := by
    intro K K' hK hK'
    refine ⟨fun h => ?_, fun h => SkeinAlgebra.mk_eq_of_ambientIsotopic hK.1 hK'.1 h⟩
    have h1 := congrArg Φ h
    rwa [hΦ K hK, hΦ K' hK', StateModule.of_eq_of_iff] at h1
  refine ⟨?_, ?_, hiff⟩
  · -- `Φ` sends the set of classes injectively to basis vectors
    rw [LinearIndepOn]
    have hchoose : ∀ x : ↥(SkeinAlgebra.mk M '' {K | IsIrreducible M K}),
        ∃ K, IsIrreducible M K ∧ SkeinAlgebra.mk M K = (x : SkeinAlgebra M) := fun x => x.2
    choose c hc hcx using hchoose
    let κ : ↥(SkeinAlgebra.mk M '' {K | IsIrreducible M K}) → IrrClass M :=
      fun x => IrrClass.mk M (hc x)
    have hκ : Function.Injective κ := by
      intro x y hxy
      have h1 : AmbientIsotopic M (c x) (c y) := (IrrClass.mk_eq_mk_iff _ _).mp hxy
      have h2 := (hiff _ _ (hc x) (hc y)).mpr h1
      rw [hcx x, hcx y] at h2
      exact Subtype.ext h2
    have hcomp : (Φ ∘ fun x : ↥(SkeinAlgebra.mk M '' {K | IsIrreducible M K}) =>
        id (x : SkeinAlgebra M)) = fun x => Finsupp.single (κ x) (1 : ℤ) := by
      funext x
      exact (congrArg Φ (hcx x)).symm.trans (hΦ (c x) (hc x))
    refine LinearIndependent.of_comp Φ ?_
    rw [hcomp]
    exact (Finsupp.basisSingleOne (R := ℤ)).linearIndependent.comp κ hκ
  · have hspan := span_mk_isIrreducible hM.isClosed (fun K L hK hL => by
      obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hM hK hL
      exact ⟨L', hLL', hKL'.1, hKL'.2⟩)
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro x ⟨K, hK, rfl⟩
    exact ⟨K, hK, rfl⟩

end MarkedSurface
