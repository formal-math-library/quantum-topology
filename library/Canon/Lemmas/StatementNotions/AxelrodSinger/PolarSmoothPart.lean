/-
The smooth part on the diagonal of a polar kernel.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarBoundary
import Canon.StatementNotions.SmoothPartOnDiagonal

/-!
# The smooth part of a polar kernel

The boundary value of a polar kernel on the blow-up of the diagonal is the inner product times a
real form plus the diagonal part, so the diagonal part is its smooth part on the diagonal.  Two
smooth parts of one kernel differ by a real form times the inner product; as the latter is
symmetric, the part of a smooth part antisymmetric in the indices of the Lie algebra is the
diagonal part.

## Main results

* `StatementNotions.AxelrodSinger.hasSmoothPartOnDiagonal_of_isPolarKernel`: the diagonal part is a
  smooth part.
* `StatementNotions.AxelrodSinger.exists_eq_mul_add_of_hasSmoothPartOnDiagonal`: two smooth parts.
* `StatementNotions.AxelrodSinger.antisymm_of_hasSmoothPartOnDiagonal`: the antisymmetric part.
-/

open Set Filter Module Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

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
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ ρ' ρ₀ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The polar coordinates of pairs of points with `r ≥ 0`, among those with `r` of either sign. -/
theorem mem_pairDomain_iff {x₀ : M} {U : Set M} {q : PolarSpace} :
    q ∈ pairDomain x₀ U ↔ q ∈ chartPairDomain x₀ U ∧ 0 ≤ q.2.1 :=
  ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ => ⟨⟨h1, h2, h5, h6, h4⟩, h3⟩,
    fun ⟨⟨h1, h2, h5, h6, h4⟩, h3⟩ => ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩⟩

omit [T2Space G] [CompactSpace G] in
/-- **The diagonal part of a polar kernel is its smooth part on the diagonal.** -/
theorem hasSmoothPartOnDiagonal_of_isPolarKernel (hL : IsPolarKernel Θ B τ hτ L₀ ρ₀)
    (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q)
    (hg : ∃ (_ : T2Space M) (_ : CompactSpace M), ∃ g o, IsPropagatorKernel Θ g o B L := by
      exact ⟨inferInstance, inferInstance, _, _, by assumption⟩) :
    HasSmoothPartOnDiagonal Θ B L ρ₀ := by
  refine ⟨hg, hL.equivariant_rho, fun x₀ =>
    ⟨polarSingularForm hτ x₀, contDiffOn_polarSingularForm hτ x₀, fun U s hs => ?_⟩⟩
  obtain ⟨hσ, F, hF, hpos, hzero⟩ := exists_polarExtension hL heq x₀ hs
  have hsub : pairDomain x₀ U ⊆ chartPairDomain x₀ U := fun q hq => (mem_pairDomain_iff.1 hq).1
  exact ⟨hσ, F, hF.mono hsub, fun q hq => hpos q (hsub hq), fun z u hq => hzero z u (hsub hq)⟩

/-- **Two smooth parts of one kernel** differ by a real form times the inner product. -/
theorem exists_eq_mul_add_of_hasSmoothPartOnDiagonal (h : HasSmoothPartOnDiagonal Θ B L ρ)
    (h' : HasSmoothPartOnDiagonal Θ B L ρ') (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    ∃ c : ℝ, ∀ ξ ζ, ρ p v ξ ζ = c * B ξ ζ + ρ' p v ξ ζ := by
  obtain ⟨U, s, -, hp, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ (mem_univ _)
  obtain ⟨μ, -, h⟩ := h.2.2 (P.proj p)
  obtain ⟨μ', -, h'⟩ := h'.2.2 (P.proj p)
  obtain ⟨-, F, hF, hFpos, hFzero⟩ := h U s hs
  obtain ⟨-, F', hF', hFpos', hFzero'⟩ := h' U s hs
  obtain ⟨u, hu⟩ := exists_ne (0 : E₃)
  set z : E₃ := extChartAt (𝓡 3) (P.proj p) (P.proj p) with hz
  have h0 : (z, 0, u) ∈ chartPairDomain (P.proj p) U := by
    simpa [chartPairDomain, chartPair, Manifold.polarMap, hu, z] using hp
  have heq : F (z, 0, u) = F' (z, 0, u) :=
    eq_of_polarExtension hs.1 (hF.continuousOn.mono fun q => mem_pairDomain_iff.2)
      (hF'.continuousOn.mono fun q => mem_pairDomain_iff.2) (fun q hq h =>
        (hFpos q (mem_pairDomain_iff.2 ⟨hq, h.le⟩) h).trans
          (hFpos' q (mem_pairDomain_iff.2 ⟨hq, h.le⟩) h).symm) h0
  have hval : ∀ ρ : P.E → E₃ [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
      Manifold.formInChartB (𝓡 3) (P.proj p) (fun x => ρ (s x)) z ![v 0, v 1] = ρ p v := by
    intro ρ
    refine (formInChartB_self (fun x => ρ (s x)) _ _).trans ?_
    rw [hsp]
    exact congrArg (ρ p) (funext fun i => by fin_cases i <;> rfl)
  refine ⟨μ' (z, u) ![(v 0, 0), (v 1, 0)] - μ (z, u) ![(v 0, 0), (v 1, 0)], fun ξ ζ => ?_⟩
  have h1 := hFzero z u (mem_pairDomain_iff.2 ⟨h0, le_rfl⟩) (v 0, 0) (v 1, 0) ξ ζ
  have h2 := hFzero' z u (mem_pairDomain_iff.2 ⟨h0, le_rfl⟩) (v 0, 0) (v 1, 0) ξ ζ
  rw [hval] at h1 h2
  rw [heq, h2] at h1
  linarith

/-- **The part of the smooth part antisymmetric in the indices** is determined by the kernel: it is
the diagonal part of a polar kernel. -/
theorem antisymm_of_hasSmoothPartOnDiagonal (hL : IsPolarKernel Θ B τ hτ L₀ ρ₀)
    (hB : ∀ x y, B x y = B y x) (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q)
    (h : HasSmoothPartOnDiagonal Θ B L ρ) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (ξ ζ : E) : (ρ p v ξ ζ - ρ p v ζ ξ) / 2 = ρ₀ p v ξ ζ := by
  obtain ⟨c, hc⟩ := exists_eq_mul_add_of_hasSmoothPartOnDiagonal h
    (hasSmoothPartOnDiagonal_of_isPolarKernel hL heq h.1) p v
  rw [hc, hc, hB ζ ξ, hL.antisymm_rho p v ξ ζ]
  ring

end StatementNotions.AxelrodSinger

end
