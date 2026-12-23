/-
Chains that are null-homologous relative to a Lagrangian submanifold.
-/
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.Lemmas.StatementNotions.CurveArea.SmoothLift

/-!
# Relative chains without area

Let a closed two-form vanish on a submanifold. A smooth chain with boundary in the submanifold whose
relative class is zero is the boundary of a smooth chain up to a smooth chain of the submanifold, so
the integral of the form over it is zero.

## Main results

* `StatementNotions.CurveArea.chainIntegral_eq_zero_of_relativeClass_eq_zero`.
-/

open Set AlgebraicTopology SingularSubdivision
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.CurveArea

/-- A singular chain in the image of an embedding comes from a chain of the subspace. -/
theorem exists_push_eq {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {i : C(M, X)}
    (hi : Topology.IsEmbedding i) {n : ℕ} {e : SChain X n}
    (he : ∀ υ ∈ e.support, range υ ⊆ range i) : ∃ d : SChain M n, push i n d = e := by
  have hinj : Function.Injective fun σ : C(Splx n, M) => i.comp σ := fun σ σ' h =>
    ContinuousMap.ext fun t => hi.injective (DFunLike.congr_fun h t)
  refine ⟨_, Finsupp.mapDomain_comapDomain _ hinj e fun υ hυ => ?_⟩
  choose s hs using fun t => he υ hυ (mem_range_self t)
  exact ⟨⟨s, hi.isInducing.continuous_iff.2 (υ.continuous.congr fun t => (hs t).symm)⟩,
    ContinuousMap.ext hs⟩

/-- The singular chain of the image of a smooth chain. -/
theorem toSChain_pushChain {E H E' H' M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H' X] {f : M → X} (hf : ContMDiff I J ∞ f) {k : ℕ}
    (z : Manifold.SmoothSimplex I M k →₀ ℤ) :
    Manifold.toSChain k (Manifold.pushChain hf k z) =
      push ⟨f, hf.continuous⟩ k (Manifold.toSChain k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [Manifold.pushChain_single, show Manifold.toSChain (I := I) k (Finsupp.single σ a) =
      Finsupp.single ⟨σ.1, σ.continuous⟩ a from Finsupp.mapDomain_single, push_single]
    exact Finsupp.mapDomain_single

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {i : M → X}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : M → W} {O : Set W} {ρ : W → M}

/-- A smooth chain in the image of an embedded retract comes from a smooth chain of it. -/
theorem exists_pushChain_eq (hi : Manifold.IsEmbeddedSubmanifold I 𝓘(ℝ, E) i)
    (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ) (hO : IsOpen O)
    (hρ : ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O) (hmem : ∀ x, κ x ∈ O) (hρκ : ∀ x, ρ (κ x) = x) {k : ℕ}
    {c : Manifold.SmoothSimplex 𝓘(ℝ, E) X k →₀ ℤ}
    (hc : ∀ υ ∈ (Manifold.toSChain k c).support, range υ ⊆ range i) :
    ∃ z : Manifold.SmoothSimplex I M k →₀ ℤ, Manifold.pushChain hi.contMDiff k z = c := by
  have hinj : Function.Injective (Manifold.SmoothSimplex.map (k := k) hi.contMDiff) :=
    fun s s' h => Subtype.ext (funext fun t =>
      hi.isEmbedding.injective (congrFun (congrArg Subtype.val h) t))
  refine ⟨_, Finsupp.mapDomain_comapDomain _ hinj c fun σ hσ => ?_⟩
  refine exists_map_eq hi hκ hO hρ hmem hρκ σ (hc ⟨σ.1, σ.continuous⟩ ?_)
  have h : Manifold.toSChain k c ⟨σ.1, σ.continuous⟩ = c σ :=
    Finsupp.mapDomain_apply (fun _ _ h => Subtype.ext
      (congrArg (fun f : C(Splx k, X) => (f : Splx k → X)) h)) c σ
  rw [Finsupp.mem_support_iff, h]
  exact Finsupp.mem_support_iff.1 hσ

/-- **Chains that are null-homologous relative to a submanifold have no area.**  Let `i` embed `M`
in `X`, and let a closed two-form pull back to zero on `M`.  Then a smooth chain with boundary in
the image of `i` and with relative class zero has integral zero. -/
theorem chainIntegral_eq_zero_of_relativeClass_eq_zero
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {i : M → X} (hi : Manifold.IsEmbeddedSubmanifold I 𝓘(ℝ, E) i)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : X → V} {U : Set V} {r : V → X}
    (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : M → W} {O : Set W} {ρ : W → M}
    (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ) (hO : IsOpen O) (hρ : ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O)
    (hmem' : ∀ x, κ x ∈ O) (hρκ : ∀ x, ρ (κ x) = x)
    {τ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : Manifold.IsSmoothForm 𝓘(ℝ, E) τ) (hd : Manifold.extDeriv 𝓘(ℝ, E) τ = 0)
    (h0 : Manifold.pullback I 𝓘(ℝ, E) i τ = 0)
    {c : Manifold.SmoothSimplex 𝓘(ℝ, E) X 2 →₀ ℤ}
    (hc : ∀ υ ∈ (sbdry X 1 (Manifold.toSChain 2 c)).support, range υ ⊆ range i)
    (hz : relativeClass (range i) (Manifold.toSChain 2 c) = 0) :
    Manifold.chainIntegral 𝓘(ℝ, E) τ c = 0 := by
  set j : C(M, X) := ⟨i, hi.contMDiff.continuous⟩
  obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff _ hc).1 hz
  obtain ⟨e, rfl⟩ := exists_push_eq (i := j) hi.isEmbedding he
  obtain ⟨z, hz'⟩ := exists_pushChain_eq hi hκ hO hρ hmem' hρκ (c := Manifold.chainBoundary 1 c)
    (by rwa [← Manifold.sbdry_toSChain])
  have hinj : Function.Injective (push j 1) := Finsupp.mapDomain_injective fun σ σ' h =>
    ContinuousMap.ext fun t => hi.isEmbedding.injective (DFunLike.congr_fun h t)
  have h1 : sbdry M 1 e = Manifold.toSChain 1 z := hinj <| by
    rw [← toSChain_pushChain hi.contMDiff, hz', ← Manifold.sbdry_toSChain, hbe, map_add,
      sbdry_sbdry, zero_add, push_sbdry]
  obtain ⟨v, hv⟩ := Manifold.exists_chainBoundary_eq_of_retraction hκ hO hρ hmem' hρκ h1
  obtain ⟨v', -, w, hw⟩ := Manifold.exists_smooth_cycle_of_retraction hκ hO hρ hmem' hρκ
    (z := e - Manifold.toSChain 2 v) (by rw [map_sub, Manifold.sbdry_toSChain, hv, h1, sub_self])
  have h2 : sbdry X 2 (b - push j 3 w) =
      Manifold.toSChain 2 (c - Manifold.pushChain hi.contMDiff 2 (v + v')) := by
    rw [map_sub (sbdry X 2), ← push_sbdry, hw, map_sub (Manifold.toSChain 2),
      toSChain_pushChain hi.contMDiff, hbe, map_add (Manifold.toSChain 2)]
    simp only [map_sub, map_add]
    abel
  obtain ⟨y, hy⟩ := Manifold.exists_chainBoundary_eq_of_retraction hι hU hr hmem hrι h2
  rw [← sub_add_cancel c (Manifold.pushChain hi.contMDiff 2 (v + v')), map_add, ← hy,
    Manifold.chainIntegral_chainBoundary_eq_zero_of_closed hτ hd, Manifold.chainIntegral_pushChain,
    h0, Manifold.chainIntegral_zero, add_zero]

end StatementNotions.CurveArea
