/-
The Feynman amplitude of a trivalent graph is the integral of the graph with named slots.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.FeynmanIntegrand
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphCounting
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphIntegrals
import Canon.Lemmas.StatementNotions.AxelrodSinger.IteratedIntegral
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarSmoothPart
import Canon.StatementNotions.FeynmanAmplitude

/-!
# Feynman amplitudes and graph integrals

The Feynman amplitude of a trivalent graph with named and directed edges is `(-36)^n` times the
integral of the graph with named slots.

## Main results

* `StatementNotions.AxelrodSinger.isFeynmanAmplitude_iff`: the amplitude of a graph.
* `StatementNotions.AxelrodSinger.sum_feynmanAmplitudes_eq`: sums over graphs.
-/

open Module Gauge Gauge.AxelrodSinger Jacobi
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- The integrand of a Feynman amplitude reads the propagator at pairs of distinct points only. -/
theorem feynmanIntegrand_congr {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {P : PrincipalBundle G M}
    {B : LinearMap.BilinForm ℝ E} {N n : ℕ} {T : Basis (Fin N) ℝ E}
    {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (heq : ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q)
    {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {q : M → P.E} (hq : ∀ x, P.proj (q x) = x) (Γ : Fin (3 * n) × Fin 2 → Fin (2 * n))
    {x : Fin (2 * n) → M} (hx : Function.Injective x) :
    feynmanIntegrand I B T L' ρ q Γ x = feynmanIntegrand I B T L ρ q Γ x := by
  have h : ∀ i j w w', edgeForm T L' ρ q x i j w w' = edgeForm T L ρ q x i j w w' := by
    intro i j w w'
    unfold edgeForm
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    split_ifs with hij
    · rfl
    · rw [heq _ _ (by rw [hq, hq]; exact hx.ne hij)]
  funext u
  simp only [feynmanIntegrand, h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) Set.univ}
  {L L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ₀ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)} {n : ℕ}

/-- **The Feynman amplitude of a trivalent graph** is `(-36)^n` times the integral of the graph with
named slots. -/
theorem isFeynmanAmplitude_iff (hΘ : IsAcyclic Θ) (hg : IsPropagatorKernel Θ g o B L)
    (hd : Gauge.HasDiagonalValue Θ L) (hL : IsPolarKernel Θ B τ hτ L₀ ρ₀)
    (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q)
    (β : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3) {D : Diagram (Fin (2 * n)) Empty}
    (hD : ∀ e, D.slotPair (β (e, 0)) = β (e, 1)) (r : ℝ) :
    IsFeynmanAmplitude Θ g o B (fun h => (β h).1) ((-36) ^ n * r) ↔
      IsGraphIntegral I o D B L r := by
  have hB := hg.1.1.eq
  have hB' : LinearMap.BilinForm.IsSymm B ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
    IsInvariantUnderAdjointAction I G B := ⟨⟨hB⟩, hg.1.2⟩
  have h36 : ((-36 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have key : ∀ L' ρ, IsPropagatorKernel Θ g o B L' → HasSmoothPartOnDiagonal Θ B L' ρ →
      ∀ T : Basis (Fin (finrank ℝ E)) ℝ E, (∀ a b, B (T a) (T b) = if a = b then 1 else 0) →
        ∀ q : M → P.E, (∀ x, P.proj (q x) = x) → ∀ x : Fin (2 * n) → M, Function.Injective x →
          feynmanIntegrand I B T L' ρ q (fun h => (β h).1) x = fun u =>
            (-36) ^ n * graphForm I D B T L q x fun a t => Diagram.slotVector t u a := by
    intro L' ρ hL' hρ T hT q hq x hx
    have hne : ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q := fun p q h =>
      eq_of_isPropagatorKernel (fun _ _ hψ => (existsUnique_isTwistedLaplacian hB' hΘ hψ).exists)
        hg hL' h
    rw [feynmanIntegrand_congr hne hq _ hx]
    funext u
    refine sum_totalTrace_eq_graphForm hB hg.1.2.2 hT (fun p q h v ξ ζ => ?_)
      (fun p v w ξ ζ => ?_) hq β hD hx u
    · rw [heq p q h, heq q p h.symm]
      exact hL.antisymm p q h v ξ ζ
    · rw [eq_of_hasDiagonalValue hL hB hd heq, antisymm_of_hasSmoothPartOnDiagonal hL hB
        (fun p q h => (hne p q h).trans (heq p q h)) hρ]
  constructor
  · intro h
    refine ⟨exists_bilinForm_orthonormal_basis hB'.1 hB'.2.1, fun b hb q hq => ?_⟩
    have hρ := hasSmoothPartOnDiagonal_of_isPolarKernel hL heq
    have := isIntegralOverConfigurations_const_mul (h.2.2.2 L ρ₀ hg hρ b hb q hq) ((-36) ^ n)⁻¹
    rw [inv_mul_cancel_left₀ h36] at this
    refine isIntegralOverConfigurations_congr (fun x hx => ?_) this
    rw [key L ρ₀ hg hρ b hb q hq x hx]
    exact funext fun u => (inv_mul_cancel_left₀ h36 _).symm
  · intro h
    refine ⟨hg.1, hΘ, ⟨L, ρ₀, hg, hasSmoothPartOnDiagonal_of_isPolarKernel hL heq⟩,
      fun L' ρ hL' hρ T hT q hq => ?_⟩
    exact isIntegralOverConfigurations_congr (fun x hx => key L' ρ hL' hρ T hT q hq x hx)
      (isIntegralOverConfigurations_const_mul (h.2 T hT q hq) _)

/-- **The weighted sums over the two kinds of graphs.**  The graphs with named edges that are summed
are trivalent and those of the bijections that give a graph with named slots of the set `S`. -/
theorem sum_feynmanAmplitudes_eq (hΘ : IsAcyclic Θ) (hg : IsPropagatorKernel Θ g o B L)
    (hd : Gauge.HasDiagonalValue Θ L) (hL : IsPolarKernel Θ B τ hτ L₀ ρ₀)
    (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q)
    {p : (Fin (3 * n) × Fin 2 → Fin (2 * n)) → Prop} {S : Set (Diagram (Fin (2 * n)) Empty)}
    (h3 : ∀ Γ, p Γ → ∀ v, Nat.card {h // Γ h = v} = 3)
    (hp : ∀ (β : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3) (D : Diagram (Fin (2 * n)) Empty),
      (∀ e, D.slotPair (β (e, 0)) = β (e, 1)) → (p (fun h => (β h).1) ↔ D ∈ S))
    {f : (Fin (3 * n) × Fin 2 → Fin (2 * n)) → ℝ} {z : Diagram (Fin (2 * n)) Empty → ℝ}
    (hf : ∀ Γ, p Γ → IsFeynmanAmplitude Θ g o B Γ (f Γ))
    (hz : ∀ D ∈ S, IsGraphIntegral I o D B L (z D)) :
    (2 ^ (3 * n) * 6 ^ (2 * n) * (2 * n).factorial * (3 * n).factorial : ℝ)⁻¹ *
        ∑ᶠ (Γ) (_ : p Γ), f Γ =
      (-1) ^ n * (Diagram.namingCount n : ℝ)⁻¹ * ∑ᶠ D ∈ S, z D := by
  have h36 : ((-36 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h := finsum_slots (f := f) (g := fun D => (-36) ^ n * z D) h3
    fun β D hD => ⟨hp β D hD, fun hc => ?_⟩
  · rw [← mul_finsum_mem, show ((-36 : ℝ) ^ n) = (-1) ^ n * 6 ^ (2 * n) by
      rw [pow_mul, ← mul_pow]; norm_num] at h
    have h' : ∑ᶠ (Γ) (_ : p Γ), f Γ = 2 ^ (3 * n) * (3 * n).factorial *
        ((-1) ^ n * ∑ᶠ D ∈ S, z D) :=
      mul_left_cancel₀ (pow_ne_zero (2 * n) (by norm_num : (6 : ℝ) ≠ 0)) (by linear_combination h)
    have := Nat.factorial_ne_zero (2 * n)
    have := Nat.factorial_ne_zero (3 * n)
    rw [h', Diagram.namingCount]
    push_cast
    field_simp
  · have h1 := hf _ ((hp β D hD).2 hc)
    rw [← mul_inv_cancel_left₀ h36 (f _)] at h1
    rw [isGraphIntegral_unique (hz D hc) ((isFeynmanAmplitude_iff hΘ hg hd hL heq β hD _).1 h1),
      mul_inv_cancel_left₀ h36]

end StatementNotions.AxelrodSinger

end
