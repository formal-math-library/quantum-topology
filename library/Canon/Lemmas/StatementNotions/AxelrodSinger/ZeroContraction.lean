/-
Graphs with an edge from a vertex to itself where the contraction of the diagonal vanishes.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.BracketTensor
import Canon.Lemmas.StatementNotions.AxelrodSinger.Amplitude

/-!
# The contribution where the contraction of the diagonal part vanishes

An edge from a vertex to itself contributes the contraction of the smooth part of the propagator
with the bracket.  Where this contraction vanishes the graphs with such edges contribute nothing,
and the contribution of order `l` is that of the connected graphs without.

## Main results

* `StatementNotions.AxelrodSinger.isGraphIntegral_zero_of_selfLoop`: such a graph has integral zero.
* `StatementNotions.AxelrodSinger.isLoopContribution_iff_of_hasZeroContraction`: the contribution.
-/

open Set Module Jacobi Jacobi.Diagram Gauge Gauge.AxelrodSinger FurtherNotions.SelfLoops
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

section Graph

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {m : ℕ} {D : Diagram (Fin m) Empty}

/-- **A graph with an edge from a vertex to itself has integral zero** in a kernel whose values at
one point have zero contraction with the bracket. -/
theorem isGraphIntegral_zero_of_selfLoop (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hb : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (h0 : ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
      ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (a : Fin (finrank ℝ E)),
        ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
          L p p ![(v, v), (w, w)] (b c) (b d) = 0)
    (hD : ¬ D.HasNoLoop) : IsGraphIntegral I o D B L 0 := by
  refine ⟨hb, fun b hb q _ => isIntegralOverConfigurations_zero fun x u => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, (D.slotPair s).1 = s.1 := by
    by_contra! hne
    exact hD ((Vacuum.isLoopFree_iff D).2 hne)
  exact graphForm_eq_zero_of_selfLoop (isBracketTensor_structureConstant hB hinv hb).cycle
    (i := s.2) (j := (D.slotPair s).2) (Prod.ext hs rfl)
    (fun a u u' => h0 b hb (q (x s.1)) u u' a) _

/-- **The sum over all connected graphs is that over the graphs without an edge from a vertex to
itself** for a kernel whose values at one point have zero contraction with the bracket. -/
theorem isKernelLoopSum_iff_isLooplessSum (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hb : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (h0 : ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
      ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (a : Fin (finrank ℝ E)),
        ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
          L p p ![(v, v), (w, w)] (b c) (b d) = 0) {l : ℕ} {r : ℝ} :
    IsKernelLoopSum I o B L l r ↔ IsLooplessSum I o B L l r := by
  classical
  constructor
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨J, fun D hD _ => hJ D hD, congrArg (_ * ·) (finsum_congr fun D => ?_)⟩
    by_cases hc : D.Connected <;> by_cases hl : D.HasNoLoop <;> simp only [mem_ofPred_eq, hc, hl,
      and_self, and_true, and_false, finsum_true, finsum_false]
    exact isGraphIntegral_unique (hJ D hc) (isGraphIntegral_zero_of_selfLoop hB hinv hb h0 hl)
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨fun D => if D.HasNoLoop then J D else 0, fun D hD => ?_,
      congrArg (_ * ·) (finsum_congr fun D => ?_)⟩
    · dsimp only
      split_ifs with hl
      · exact hJ D hD hl
      · exact isGraphIntegral_zero_of_selfLoop hB hinv hb h0 hl
    · by_cases hc : D.Connected <;> by_cases hl : D.HasNoLoop <;> simp [hc, hl]

end Graph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E}

/-- **Where the contraction of the diagonal part vanishes the contribution of order `l` is that of
the graphs without an edge from a vertex to itself.** -/
theorem isLoopContribution_iff_of_hasZeroContraction (X : FramedFlatBundle 𝓘(ℝ, E) G)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)} {τ hτ L' L₀ ρ}
    (hL' : IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B L')
    (hp : IsPolarKernel (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
      ⟨X.form, X.mem_connections, X.isFlat⟩ B τ hτ L₀ ρ)
    (heq : ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L' p q = L₀ p q)
    (hρ : HasZeroContraction 𝓘(ℝ, E) G B ρ) {l : ℕ} {r : ℝ} :
    IsLoopContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
        ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B l r ↔
      IsLooplessContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
        ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B l r := by
  have huniq : ∀ L, IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B L → ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L p q = L₀ p q :=
    fun L hL p q hpq => (eq_of_isPropagatorKernel (fun _ _ hψ =>
      (existsUnique_isTwistedLaplacian hB hΘ hψ).exists) hL' hL hpq).trans (heq p q hpq)
  have key : ∀ L, IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B L → Gauge.HasDiagonalValue (hP := X.isSmooth)
      ⟨X.form, X.mem_connections, X.isFlat⟩ L →
      (IsKernelLoopSum 𝓘(ℝ, E) X.manifold.orientation B L l r ↔
        IsLooplessSum 𝓘(ℝ, E) X.manifold.orientation B L l r) := fun L hL hs =>
    isKernelLoopSum_iff_isLooplessSum hB.1.eq hB.2.2
      (exists_bilinForm_orthonormal_basis hB.1 hB.2.1) fun b hb p v w a => by
        simp only [eq_of_hasDiagonalValue hp hB.1.eq hs (huniq L hL)]
        exact hρ b hb p ![v, w] a
  obtain ⟨L, hL, hs⟩ := (exists_isGraphIntegral X hB hΘ g).1
  exact ⟨fun h => ⟨hΘ, ⟨L, hL⟩, fun L₁ hL₁ => isLooplessSum_congr (fun p q hpq =>
      (huniq L₁ hL₁ p q hpq).trans (huniq L hL p q hpq).symm) ((key L hL hs).1 (h.2.2.2 L hL hs))⟩,
    fun h => ⟨hL.1, hΘ, ⟨L, hL, hs⟩, fun L₁ hL₁ hs₁ => (key L₁ hL₁ hs₁).2 (h.2.2 L₁ hL₁)⟩⟩

end StatementNotions.AxelrodSinger

end
