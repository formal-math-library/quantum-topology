/-
The graph integrals of a metric around an acyclic flat connection.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimonsPath
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalKernel
import Canon.Lemmas.StatementNotions.AxelrodSinger.DiagonalReading
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopExistence
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopIntegral

/-!
# The graph integrals of a metric

Around an acyclic flat connection on a framed manifold every metric has a propagator with its
smooth part on the diagonal.  Every trivalent graph has exactly one integral in it, the same for
all such propagators of the metric.

## Main results

* `StatementNotions.AxelrodSinger.isGraphIntegral_unique`: a graph has at most one integral.
* `StatementNotions.AxelrodSinger.exists_isGraphIntegral`: the integrals of a metric.
-/

open Set Module Jacobi Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- A graph has at most one integral. -/
theorem isGraphIntegral_unique {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {P : PrincipalBundle G M} {o : Manifold.Orientation (𝓡 3) M}
    {B : LinearMap.BilinForm ℝ E}
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)} {m : ℕ} {D : Diagram (Fin m) Empty} {r r' : ℝ}
    (h : IsGraphIntegral I o D B L r) (h' : IsGraphIntegral I o D B L r') : r = r' := by
  obtain ⟨b, hb⟩ := h.1
  have hq : ∀ x, P.proj (Function.surjInv P.surjective_proj x) = x :=
    Function.surjInv_eq P.surjective_proj
  exact (h.2 b hb _ hq).unique (h'.2 b hb _ hq)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E}

/-- **The graph integrals of a metric**: a propagator with its smooth part on the diagonal exists,
and every graph has an integral that all of them share. -/
theorem exists_isGraphIntegral (X : FramedFlatBundle 𝓘(ℝ, E) G)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) :
    (∃ L, IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation B L ∧
      Gauge.HasDiagonalValue (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ L) ∧
    ∀ {m : ℕ} [NeZero m] (D : Diagram (Fin m) Empty), ∃ r, ∀ L,
      IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
          X.manifold.orientation B L →
        Gauge.HasDiagonalValue (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ L →
          IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B L r := by
  let Θ : X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth :=
    ⟨X.form, X.mem_connections, X.isFlat⟩
  obtain ⟨τ, α, h₀, h₁, hd, hα₀, hα₁, -, -⟩ :=
    exists_isFamilyData_of_framing X.manifold.orientation X.isLocalFrameOn_framing g g
  obtain ⟨L₀, ρ₀, hL₀, hp₀⟩ := exists_isPropagatorKernel_isPolarKernel (Θ := Θ) hB hΘ h₀
  obtain ⟨L₁, ρ₁, -, hp₁⟩ := exists_isPropagatorKernel_isPolarKernel (Θ := Θ) hB hΘ h₁
  obtain ⟨Ω, ρ, hΩ, hoff, hdiag⟩ := exists_isLoopFamily_joining X hB hΘ hd rfl rfl hα₀ hα₁ hp₀ hp₁
  obtain ⟨L, hL, hs, -⟩ := exists_hasDiagonalValue hp₀ hB.1.eq hL₀
  refine ⟨⟨L, hL, hs⟩, fun D => ?_⟩
  obtain ⟨r, hr, -⟩ := hΩ.existsUnique_isGraphIntegral hd hB D 0
  refine ⟨r, fun L hL hs => ?_⟩
  have heq : ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L p q = L₀ p q := fun p q h =>
    eq_of_isPropagatorKernel (fun _ _ hψ => (existsUnique_isTwistedLaplacian hB hΘ hψ).exists)
      hL₀ hL h
  refine isGraphIntegral_congr (fun p q h => (heq p q h).trans (hoff p q h).1.symm)
    (fun p v w ξ ζ => ?_) hr
  refine (eq_of_hasDiagonalValue hp₀ hB.1.eq hs heq p v w ξ ζ).trans
    ((hdiag p ![v, w] ξ ζ).1.symm.trans ?_)
  exact congrArg (fun u => familySlice Ω 0 p p u ξ ζ) (funext fun i => by fin_cases i <;> rfl)

end StatementNotions.AxelrodSinger

end
