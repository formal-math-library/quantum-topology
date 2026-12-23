/-
The value on the diagonal of a kernel with a smooth part.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalKernel

/-!
# The value on the diagonal of a kernel with a smooth part

A propagator is near the diagonal the sum of a singular part, symmetric in the indices of the Lie
algebra, and of a smooth part. Its value on the diagonal is the antisymmetric part of the latter.

## Main results

* `Gauge.hasDiagonalValue_iff_smoothPart`.
-/

open Gauge.AxelrodSinger StatementNotions.AxelrodSinger Filter
open scoped Manifold ContDiff Topology

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {L ρ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- If a kernel `L` is at distinct points the sum of a part that is symmetric in the indices of the
Lie algebra and of a part `ρ` that is continuous on the diagonal, then its value on the diagonal is
the antisymmetric part of `ρ`. -/
theorem hasDiagonalValue_iff_smoothPart
    (hS : ∀ p q, P.proj p ≠ P.proj q → ∀ v ξ ζ,
      L p q v ξ ζ - ρ p q v ξ ζ = L p q v ζ ξ - ρ p q v ζ ξ)
    (hρ : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x ∈ U,
      ∀ (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        Tendsto (fun y => ρ (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y v),
          (w, tangentCoordChange (𝓡 3) x y y w)] ξ ζ) (𝓝[≠] x)
          (𝓝 (ρ (s x) (s x) ![(v, v), (w, w)] ξ ζ))) :
    HasDiagonalValue Θ L ↔ ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ξ ζ =
        (ρ p p ![(v, v), (w, w)] ξ ζ - ρ p p ![(v, v), (w, w)] ζ ξ) / 2 := by
  have key : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x ∈ U,
      ∀ (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        Tendsto (fun y =>
          let u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
            ![(v, tangentCoordChange (𝓡 3) x y y v), (w, tangentCoordChange (𝓡 3) x y y w)]
          (L (s x) (s y) u ξ ζ - L (s x) (s y) u ζ ξ) / 2) (𝓝[≠] x)
          (𝓝 ((ρ (s x) (s x) ![(v, v), (w, w)] ξ ζ -
            ρ (s x) (s x) ![(v, v), (w, w)] ζ ξ) / 2)) := by
    intro U s hs x hx v w ξ ζ
    refine (((hρ U s hs x hx v w ξ ζ).sub (hρ U s hs x hx v w ζ ξ)).div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hs.1.mem_nhds hx)] with y hy hyU
    have h := hS (s x) (s y) (by
      rw [(hs.2.2 x hx).1, (hs.2.2 y hyU).1]
      exact fun he => hy he.symm)
    dsimp only
    linarith [h ![(v, tangentCoordChange (𝓡 3) x y y v),
      (w, tangentCoordChange (𝓡 3) x y y w)] ξ ζ]
  refine ⟨fun h p v w ξ ζ => ?_, fun h U s hs x hx v w ξ ζ => ?_⟩
  · obtain ⟨U, s, -, hpU, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ trivial
    have := neBot_punctured_nhds (P.proj p)
    have h1 := h U s hs _ hpU v w ξ ζ
    have h2 := key U s hs _ hpU v w ξ ζ
    rw [hsp] at h1 h2
    exact tendsto_nhds_unique h1 h2
  · rw [h]
    exact key U s hs x hx v w ξ ζ

end Gauge
