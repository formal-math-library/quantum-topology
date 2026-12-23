/-
Propagators with their smooth part as value on the diagonal.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.StatementNotions.AxelrodSinger.DiagonalValues
import Canon.Lemmas.StatementNotions.AxelrodSinger.NearbyVectors

/-!
# Propagators with their smooth part on the diagonal

A propagator that is a polar kernel can be given its smooth part as value on the diagonal, where it
is the diagonal part of the polar kernel.  So all propagators with this property have the same
values on vectors tangent to the diagonal.

## Main results

* `StatementNotions.AxelrodSinger.eq_of_hasDiagonalValue`: the value is the diagonal part.
* `StatementNotions.AxelrodSinger.exists_hasDiagonalValue`: the propagator exists.
-/

open Set Filter Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A point of a manifold of dimension three is not isolated. -/
theorem neBot_punctured_nhds {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (x : M) : (𝓝[≠] x).NeBot := by
  have h : Tendsto (extChartAt (𝓡 3) x).symm (𝓝[≠] (extChartAt (𝓡 3) x x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuousAt_extChartAt_symm x).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by rw [extChartAt_to_inv])
    · filter_upwards [nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := 𝓡 3) x),
        self_mem_nhdsWithin] with z hz hne he
      exact hne (by rw [← (extChartAt (𝓡 3) x).right_inv hz, mem_singleton_iff.1 he]; rfl)
  exact h.neBot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The antisymmetric part of a polar kernel tends to the diagonal part on vectors tangent to the
diagonal. -/
theorem tendsto_antisymmetric (hL : IsPolarKernel Θ B τ hτ L ρ) (hB : ∀ x y, B x y = B y x)
    {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) (v w : E₃)
    (ξ ζ : E) :
    Tendsto (fun y =>
        let u : Fin 2 → E₃ × E₃ :=
          ![(v, tangentCoordChange (𝓡 3) x y y v), (w, tangentCoordChange (𝓡 3) x y y w)]
        (L (s x) (s y) u ξ ζ - L (s x) (s y) u ζ ξ) / 2)
      (𝓝[≠] x) (𝓝 (ρ (s x) ![v, w] ξ ζ)) :=
  tendsto_antisymmetric_part hL hB hs hx ξ ζ v w (fun _ => v) (fun _ => w)
    (by simpa using Asymptotics.isBigO_zero _ _) (by simpa using Asymptotics.isBigO_zero _ _)

/-- **The smooth part of a propagator is the diagonal part** of the polar kernel it agrees with at
pairs of distinct points. -/
theorem eq_of_hasDiagonalValue (hL : IsPolarKernel Θ B τ hτ L ρ)
    (hB : ∀ x y, B x y = B y x) (h : Gauge.HasDiagonalValue Θ L')
    (heq : ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q) (p : P.E) (v w : E₃) (ξ ζ : E) :
    L' p p ![(v, v), (w, w)] ξ ζ = ρ p ![v, w] ξ ζ := by
  obtain ⟨U, s, -, hp, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ (mem_univ _)
  have := neBot_punctured_nhds (P.proj p)
  have h1 := tendsto_antisymmetric hL hB hs hp v w ξ ζ
  have h2 := h U s hs (P.proj p) hp v w ξ ζ
  simp only [hsp] at h1 h2
  refine tendsto_nhds_unique (h2.congr' ?_) h1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hs.1.mem_nhds hp)] with y hne hy
  rw [heq p (s y) (by rw [(hs.2.2 y hy).1]; exact fun he => hne he.symm)]

omit [T2Space G] [CompactSpace G] in
/-- **A propagator with its smooth part on the diagonal** exists as soon as some propagator is a
polar kernel. -/
theorem exists_hasDiagonalValue [T2Space M] [CompactSpace M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M} (hL : IsPolarKernel Θ B τ hτ L ρ)
    (hB : ∀ x y, B x y = B y x) (hg : IsPropagatorKernel Θ g o B L) :
    ∃ L', IsPropagatorKernel Θ g o B L' ∧ Gauge.HasDiagonalValue Θ L' ∧
      ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q := by
  set σ : P.E → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := fun p =>
    (ρ p).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E₃ E₃)
  have hne : ∀ p q, P.proj p ≠ P.proj q → withDiagonal I L σ p q = L p q :=
    fun p q h => withDiagonal_of_ne h
  refine ⟨withDiagonal I L σ,
    isPropagatorKernel_congr hg (withDiagonal_equivariant hL.equivariant) hne,
    fun U s hs x hx v w ξ ζ => ?_, hne⟩
  rw [withDiagonal_self fun a p v ξ ζ => hL.equivariant_rho a p (fun i => (v i).1) ξ ζ]
  have hval : σ (s x) ![(v, v), (w, w)] ξ ζ = ρ (s x) ![v, w] ξ ζ :=
    congrArg (fun u => ρ (s x) u ξ ζ) (funext fun i => by fin_cases i <;> rfl)
  rw [hval]
  refine (tendsto_antisymmetric hL hB hs hx v w ξ ζ).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hs.1.mem_nhds hx)] with y hy hyU
  rw [hne (s x) (s y) (by rw [(hs.2.2 x hx).1, (hs.2.2 y hyU).1]; exact fun he => hy he.symm)]

end StatementNotions.AxelrodSinger

end
