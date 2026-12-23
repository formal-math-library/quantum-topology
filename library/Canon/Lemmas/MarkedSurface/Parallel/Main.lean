/-
Diagrams of parallel copies of the integer laminations of a marked surface: the assembly.
-/
import Canon.Lemmas.MarkedSurface.Parallel.Copies
import Canon.Lemmas.MarkedSurface.Parallel.Diagram
import Canon.Lemmas.MarkedSurface.Parallel.Unique
import Canon.Lemmas.MarkedSurface.Parallel.SlideCircle
import Canon.Lemmas.MarkedSurface.Parallel.SlideArc
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.MarkedSurface.Parallel.CollarArc

/-!
# A diagram for every integer lamination

Every integer lamination `μ` of a compact marked surface is given a curve diagram `D μ`, the
union of `μ C` parallel copies of each curve `C` of `μ`, such that

* `D μ` is irreducible, and its class in the skein algebra is the bangle of `μ`;
* an ambient isotopy from `D μ` to `D ν` gives an isotopy of the laminations `μ` and `ν`.

`MarkedSurface.exists_parallelDiagram_of` assembles this from the parallel copies of a lamination
(`MarkedSurface.IsIntegerLamination.exists_isCopies_of`), the irreducibility and the class of
their union (`MarkedSurface.IsCopies.isIrreducible_and_bangle_eq`) and the recovery of the
lamination from its copies (`MarkedSurface.IsCopies.laminationIsotopic`), given collars of flat
simple closed curves (`hloop`) and of simple arcs between marked points (`harc`).  On an oriented
surface the collars exist (`MarkedSurface.exists_collar_circle`,
`MarkedSurface.exists_collar_arc`), which gives `MarkedSurface.exists_parallelDiagram`.
-/

open Set Topology

open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **Diagrams of parallel copies.**  On a compact marked surface every integer lamination `μ`
has a curve diagram `D μ` that is irreducible, whose class is the bangle of `μ`, and from which
`μ` is recovered up to isotopy: an ambient isotopy from `D μ` to `D ν` gives an isotopy of the
laminations.  The hypotheses `hloop` and `harc` are the collars of circles and of arcs. -/
theorem exists_parallelDiagram_of [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    (hM : M.Finite)
    (hloop : ∀ {γ : Circle → S}, IsEmbedding γ →
      (∀ z, PlanarAt (range γ) (γ z) {w | w.im = 0}) →
      ∀ {W : Set S}, IsOpen W → range γ ⊆ W →
      ∃ c : Circle × ℝ → S, ContinuousOn c (univ ×ˢ Icc (-1) 1) ∧
        InjOn c (univ ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) ∧
        c '' (univ ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ z, c (z, 0) = γ z)
    (harc : ∀ {γ : ℝ → S}, IsCurveDiagram M (γ '' Icc 0 1) → ContinuousOn γ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) →
      (∀ t ∈ Ioo (0 : ℝ) 1, PlanarAt (γ '' Icc 0 1) (γ t) {w | w.im = 0}) →
      γ 0 ∈ M → γ 1 ∈ M → (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M) →
      ∀ {W : Set S}, IsOpen W → γ '' Ioo 0 1 ⊆ W →
      ∃ c : ℝ × ℝ → S, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = γ 0 ∧ c (1, y) = γ 1) ∧
        InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) ∧
        c '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t, 0) = γ t) :
    ∃ D : (Set S →₀ ℕ) → Set S,
      (∀ μ, IsIntegerLamination M μ →
        IsIrreducible M (D μ) ∧ bangle M μ = SkeinAlgebra.mk M (D μ)) ∧
      ∀ μ ν, IsIntegerLamination M μ → IsIntegerLamination M ν →
        AmbientIsotopic M (D μ) (D ν) → LaminationIsotopic M μ ν := by
  classical
  have key : ∀ μ : Set S →₀ ℕ, ∃ P : Set S → ℕ → Set S,
      IsIntegerLamination M μ → IsCopies M μ P := by
    intro μ
    by_cases hμ : IsIntegerLamination M μ
    · obtain ⟨P, hP⟩ := hμ.exists_isCopies_of hM hloop harc
        (fun hc hinj hopen => exists_isotopy_of_collar_circle hc hinj hopen)
        (fun hc hend hinj hne hopen => exists_isotopy_of_collar_arc hc hend hinj hne hopen)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨fun _ _ => ∅, fun h => absurd h hμ⟩
  choose P hP using key
  exact ⟨fun μ => copiesDiagram μ (P μ),
    fun μ hμ => (hP μ hμ).isIrreducible_and_bangle_eq hM hμ,
    fun μ ν hμ hν h => (hP μ hμ).laminationIsotopic hμ hν (hP ν hν) h⟩

section Oriented

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Diagrams of parallel copies on an oriented surface.**  On a compact oriented marked surface
every integer lamination `μ` has a curve diagram `D μ` that is irreducible, whose class is the
bangle of `μ`, and from which `μ` is recovered up to isotopy: an ambient isotopy from `D μ` to
`D ν` gives an isotopy of the laminations. -/
theorem exists_parallelDiagram (o : Manifold.Orientation I S) (hSM : IsMarkedSurface I S M) :
    ∃ D : (Set S →₀ ℕ) → Set S,
      (∀ μ, IsIntegerLamination M μ →
        IsIrreducible M (D μ) ∧ bangle M μ = SkeinAlgebra.mk M (D μ)) ∧
      ∀ μ ν, IsIntegerLamination M μ → IsIntegerLamination M ν →
        AmbientIsotopic M (D μ) (D ν) → LaminationIsotopic M μ ν :=
  exists_parallelDiagram_of hSM.finite
    (fun hγ hflat _ hW hγW => exists_collar_circle o hSM.finrank_eq_two hγ hflat hW hγW)
    fun hγ hγc hinj hflat h0 h1 _ _ hW hγW =>
      exists_collar_arc o hSM.finrank_eq_two hγ hγc hinj hflat h0 h1 hW hγW

end Oriented

end MarkedSurface
