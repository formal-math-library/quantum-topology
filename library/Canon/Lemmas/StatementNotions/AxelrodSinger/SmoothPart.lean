/-
Properties of the smooth part of a kernel on the diagonal.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalKernel

/-!
# The smooth part of a kernel on the diagonal

The smooth part of a kernel on the diagonal is antisymmetric in the indices and determined by the
kernel at distinct points.

* `Gauge.HasDiagonalValue.antisymm`: it is antisymmetric.
* `Gauge.HasDiagonalValue.congr`: it is determined.
-/

open Module Gauge.AxelrodSinger StatementNotions.AxelrodSinger Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.HasDiagonalValue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The smooth part of a kernel on the diagonal is antisymmetric in the indices. -/
theorem antisymm (h : HasDiagonalValue Θ L) (p : P.E) (v w : EuclideanSpace ℝ (Fin 3))
    (ξ ζ : E) : L p p ![(v, v), (w, w)] ζ ξ = -L p p ![(v, v), (w, w)] ξ ζ := by
  obtain ⟨U, s, -, hpU, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ trivial
  have := neBot_punctured_nhds (P.proj p)
  have h1 := (h U s hs _ hpU v w ξ ζ).neg
  have h2 := h U s hs _ hpU v w ζ ξ
  rw [hsp] at h1 h2
  exact tendsto_nhds_unique h2 (h1.congr fun y => by dsimp only; ring)

/-- The smooth part of a kernel on the diagonal is determined by the kernel at distinct points. -/
theorem congr (h : HasDiagonalValue Θ L) (h' : HasDiagonalValue Θ L')
    (hL : ∀ p q, P.proj p ≠ P.proj q → L p q = L' p q) (p : P.E)
    (v w : EuclideanSpace ℝ (Fin 3)) : L p p ![(v, v), (w, w)] = L' p p ![(v, v), (w, w)] := by
  obtain ⟨U, s, -, hpU, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ trivial
  have := neBot_punctured_nhds (P.proj p)
  ext ξ ζ
  have h1 := h U s hs _ hpU v w ξ ζ
  have h2 := h' U s hs _ hpU v w ξ ζ
  rw [hsp] at h1 h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (hs.1.mem_nhds hpU), self_mem_nhdsWithin] with y hy hne
  rw [hL _ _ (by rw [(hs.2.2 y hy).1]; exact Ne.symm hne)]

end Gauge.HasDiagonalValue

end
