import Canon.NumberTheory.Automorphic.Unramified.Satake
import Canon.NumberTheory.Automorphic.TraceFormula.InvariantLocal
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

noncomputable section

open TopologicalSpace
open scoped ContDiff Topology Distributions SchwartzMap

namespace TraceFormula

/-- The archimedean Hecke algebra `H(G(F_∞)) = H(G(F_∞), K_∞)`: the `K_∞`-finite functions in
`C_c^∞(G(F_∞))`, for `G(F_∞)` a Lie group (model `𝓜`) and `K_∞` its maximal compact subgroup.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119 (`H(G(F_∞))`).
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119 (`H_N(G(F_∞))`).
Catalogue: nt-def-the-archimedean-hecke-algebra-h-g-f-and-its-support-bounded. -/
def archimedeanHeckeAlgebra {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (𝓜 : ModelWithCorners ℝ E H) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] (K : Subgroup G) : Submodule ℂ (G → ℂ) :=
  (contMDiffCompactSupport 𝓜 G).kFinite K

/-- `H_N(G(F_∞))`: the `f ∈ H(G(F_∞))` supported in `{x : log ‖x‖ ≤ N}` (`ht x = ‖x‖`), i.e.
vanishing wherever `N < log ‖x‖`.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119 (`H(G(F_∞))`).
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119 (`H_N(G(F_∞))`).
Catalogue: nt-def-the-archimedean-hecke-algebra-h-g-f-and-its-support-bounded. -/
def archimedeanHeckeAlgebraOfHeight {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (𝓜 : ModelWithCorners ℝ E H) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] (K : Subgroup G) (ht : G → ℝ) (N : ℝ) : Submodule ℂ (G → ℂ) :=
  archimedeanHeckeAlgebra 𝓜 G K ⊓
    LinearMap.ker (LinearMap.funLeft ℂ ℂ ((↑) : {x : G // N < Real.log (ht x)} → G))

/-- The Cartan subalgebra `𝔥 = 𝔥_∞` with its Euclidean structure: the complex Weyl group `W = W_∞`
acting by isometries of the fixed positive-definite inner product, `𝔞_0 ⊆ 𝔥`, for each standard
`P ⊇ P_0` (`ι`) a subspace `𝔞_P ⊆ 𝔞_0` with the canonical projection `𝔥 → 𝔞_P` (whose transpose
is `𝔞_P^* ⊆ 𝔥^*`), and `exp : 𝔞_0 → G(𝔸)` with `‖H‖ ≤ log ‖exp H‖` (`ht = ‖·‖`) on `𝔞_0`.
See more: arthur-intro-trace-formula, §20, p. 118, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 118.
Catalogue: nt-con-the-cartan-subalgebra-h-h-and-its-euclidean-structure. -/
structure ArchimedeanCartan (𝔥 : Type*) [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥]
    (G : Type*) [Group G] (ht : G → ℝ) (ι : Type*) where
  /-- The complex Weyl group `W`, acting by isometries: the inner product is `W`-invariant. -/
  weyl : Subgroup (𝔥 ≃ₗᵢ[ℝ] 𝔥)
  finite_weyl : (weyl : Set (𝔥 ≃ₗᵢ[ℝ] 𝔥)).Finite
  /-- `𝔞_0 ⊆ 𝔥`. -/
  a0 : Submodule ℝ 𝔥
  /-- `𝔞_P ⊆ 𝔞_0` for `P ∈ ι`. -/
  aP : ι → Submodule ℝ 𝔥
  aP_le : ∀ P, aP P ≤ a0
  /-- The canonical projection `𝔥 → 𝔞_P`. -/
  proj : ∀ P, 𝔥 →ₗ[ℝ] aP P
  proj_coe : ∀ P (H : aP P), proj P (H : 𝔥) = H
  /-- `exp : 𝔞_0 → A_{M_0}(ℝ)^0 ⊆ G(𝔸)`. -/
  exp : Multiplicative a0 →* G
  norm_le_log_height : ∀ H : a0, ‖(H : 𝔥)‖ ≤ Real.log (ht (exp (Multiplicative.ofAdd H)))

variable {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥]

/-- `ℰ(𝔥)^W`: the complex distributions on `𝔥` vanishing off some compact set (compactly
supported) and `W`-invariant: `α(φ ∘ w) = α(φ)` for `w ∈ W` and test functions `φ`.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119.
Catalogue: nt-con-the-convolution-algebra-e-h-w-and-the-adjoint-fourier-transf. -/
def invariantCompactDistributions (W : Subgroup (𝔥 ≃ₗᵢ[ℝ] 𝔥)) :
    Submodule ℂ 𝓓'((⊤ : Opens 𝔥), ℂ) where
  carrier := {T | (∃ C, IsCompact C ∧ Distribution.IsVanishingOn ⇑T Cᶜ) ∧
    ∀ w ∈ W, ∀ φ ψ : 𝓓((⊤ : Opens 𝔥), ℝ), (∀ x, ψ x = φ (w x)) → T ψ = T φ}
  zero_mem' := ⟨⟨∅, isCompact_empty, fun _ _ => rfl⟩, fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro T T' ⟨⟨C, hC, hT⟩, hTw⟩ ⟨⟨C', hC', hT'⟩, hT'w⟩
    refine ⟨⟨C ∪ C', hC.union hC', fun u hu => ?_⟩, fun w hw φ ψ h => ?_⟩
    · rw [Set.compl_union] at hu
      change T u + T' u = 0
      rw [hT u (hu.trans Set.inter_subset_left), hT' u (hu.trans Set.inter_subset_right), add_zero]
    · change T ψ + T' ψ = T φ + T' φ
      rw [hTw w hw φ ψ h, hT'w w hw φ ψ h]
  smul_mem' := by
    rintro c T ⟨⟨C, hC, hT⟩, hTw⟩
    refine ⟨⟨C, hC, fun u hu => ?_⟩, fun w hw φ ψ h => ?_⟩
    · change c • T u = 0
      rw [hT u hu, smul_zero]
    · change c • T ψ = c • T φ
      rw [hTw w hw φ ψ h]

/-- The adjoint Fourier transform `α̂(ν) = α(e^ν)`, `ν ∈ 𝔥_ℂ^*` (`𝔥 →L[ℝ] ℂ`), of a compactly
supported distribution `α`: `α(χ Re e^ν) + i α(χ Im e^ν)` for a cutoff `χ` equal to `1` on a
neighbourhood of a compact set off which `α` vanishes. For `α` a function, this is
`α̂(ν) = ∫_𝔥 α(H) e^{ν(H)} dH`.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119.
Catalogue: nt-con-the-convolution-algebra-e-h-w-and-the-adjoint-fourier-transf. -/
def adjointFourierTransform (T : 𝓓'((⊤ : Opens 𝔥), ℂ))
    (χ : {χ : 𝓓((⊤ : Opens 𝔥), ℝ) // ∃ C, IsCompact C ∧ Distribution.IsVanishingOn ⇑T Cᶜ ∧
      ∃ U ∈ 𝓝ˢ C, Set.EqOn (⇑χ) 1 U})
    (ν : 𝔥 →L[ℝ] ℂ) : ℂ :=
  let e : (ℂ →L[ℝ] ℝ) → 𝓓((⊤ : Opens 𝔥), ℝ) := fun L =>
    { toFun := fun x => χ.1 x * L (Complex.exp (ν x))
      contDiff' := χ.1.contDiff.mul
        (L.contDiff.comp ((Complex.contDiff_exp (𝕜 := ℝ)).comp ν.contDiff))
      hasCompactSupport' := χ.1.hasCompactSupport.mul_right
      tsupport_subset' := Set.subset_univ _ }
  T (e Complex.reCLM) + Complex.I * T (e Complex.imCLM)

/-- The convolution `γ = α * β` in `ℰ(𝔥)`, as a relation: for every test function `φ`,
`γ(φ) = α(x ↦ β(τ_x φ))` with `τ_x φ = φ(· + x)`, computed as `α(ψ_re) + i α(ψ_im)` where the
test functions `ψ_re = χ · Re β(τ_· φ)` and `ψ_im = χ · Im β(τ_· φ)` are cut off by a `χ` equal
to `1` on a neighbourhood of a compact set off which `α` vanishes. `ℰ(𝔥)^W` with this product is
the convolution algebra of the source.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119.
Catalogue: nt-con-the-convolution-algebra-e-h-w-and-the-adjoint-fourier-transf. -/
def IsConvolution (α β γ : 𝓓'((⊤ : Opens 𝔥), ℂ)) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens 𝔥), ℝ),
    let τ : 𝔥 → 𝓓((⊤ : Opens 𝔥), ℝ) := fun x =>
      { toFun := fun y => φ (y + x)
        contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
        hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight x)
        tsupport_subset' := Set.subset_univ _ }
    ∃ χ : {χ : 𝓓((⊤ : Opens 𝔥), ℝ) // ∃ C, IsCompact C ∧ Distribution.IsVanishingOn ⇑α Cᶜ ∧
      ∃ U ∈ 𝓝ˢ C, Set.EqOn (⇑χ) 1 U},
    ∃ ψre ψim : 𝓓((⊤ : Opens 𝔥), ℝ), (∀ x, ψre x = χ.1 x * (β (τ x)).re) ∧
      (∀ x, ψim x = χ.1 x * (β (τ x)).im) ∧ γ φ = α ψre + Complex.I * α ψim

/-- `𝒮(i𝔥^*/i𝔞_G^*)^W`: the `W`-invariant Schwartz functions on `i𝔥^*/i𝔞_G^*`, realised on
`i𝔥^* ≅ 𝔥` as the `𝔞_G`-periodic, `W`-invariant `B` whose restriction to `𝔞_Gᗮ` is Schwartz.
See more: arthur-intro-trace-formula, §20, p. 120, unnumbered.
Catalogue: nt-def-the-space-s-ih-ia-g-w-of-w-invariant-schwartz-functions. -/
def invariantSchwartzQuotient (W : Subgroup (𝔥 ≃ₗᵢ[ℝ] 𝔥)) (aG : Submodule ℝ 𝔥) :
    Submodule ℂ (𝔥 → ℂ) where
  carrier := {B | (∀ a ∈ aG, ∀ x, B (x + a) = B x) ∧ (∀ w ∈ W, ∀ x, B (w x) = B x) ∧
    ∃ s : 𝓢(aGᗮ, ℂ), ∀ y : aGᗮ, B y = s y}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, 0, fun _ => rfl⟩
  add_mem' := by
    rintro B B' ⟨h1, h2, s, hs⟩ ⟨h1', h2', s', hs'⟩
    exact ⟨fun a ha x => by simp only [Pi.add_apply, h1 a ha, h1' a ha],
      fun w hw x => by simp only [Pi.add_apply, h2 w hw, h2' w hw],
      s + s', fun y => by simp only [Pi.add_apply, hs, hs', add_apply]⟩
  smul_mem' := by
    rintro c B ⟨h1, h2, s, hs⟩
    exact ⟨fun a ha x => by simp only [Pi.smul_apply, h1 a ha],
      fun w hw x => by simp only [Pi.smul_apply, h2 w hw],
      c • s, fun y => by simp only [Pi.smul_apply, hs, smul_apply]⟩

variable [CompleteSpace 𝔥]

/-- `B_π(λ) = B(iY_π + λ)`, `λ ∈ i𝔞_P^*` (`a`), with `Y_π` the minimal-norm imaginary part of the
representative `ν` of `ν_π`; in `i𝔥^* ≅ 𝔥` this is `B(Y_π + λ)`.
See more: arthur-intro-trace-formula, §20, p. 120, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 120.
Catalogue: nt-con-the-function-b-and-the-rescaling-b. -/
def shiftByInfinitesimalCharacter (B : 𝔥 → ℂ) (a : Submodule ℝ 𝔥) [a.HasOrthogonalProjection]
    (ν : 𝔥 →L[ℝ] ℂ) (l : a) : ℂ :=
  B ((AutomorphicRepresentation.infinitesimalCharacterParts a ν).2 + l)

/-- The rescaling `B^ε(ν) = B(εν)`, `ν ∈ i𝔥^* ≅ 𝔥` (the source takes `ε > 0`).
See more: arthur-intro-trace-formula, §20, p. 120, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 120.
Catalogue: nt-con-the-function-b-and-the-rescaling-b. -/
def dilate (B : 𝔥 → ℂ) (ε : ℝ) (ν : 𝔥) : ℂ := B (ε • ν)

end TraceFormula

namespace AutomorphicRepresentation

variable {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥] [CompleteSpace 𝔥]

/-- `Π_{t,unit}(M(𝔸)¹)`: the `π ∈ Π_unit(M(𝔸)¹)` (`P`, with representatives `ν π` of `ν_π`) with
`‖Im ν_π‖ = ‖Y_π‖ = t`, `Y_π` the minimal-norm point of its `𝔞_M^*`-coset (`a`).
See more: arthur-intro-trace-formula, §21, p. 138, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 138.
Catalogue: nt-def-representations-of-m-a-1-with-archimedean-infinitesimal-char. -/
def imaginaryNormLevel {P : Type*} (a : Submodule ℝ 𝔥) [a.HasOrthogonalProjection]
    (ν : P → 𝔥 →L[ℝ] ℂ) (t : NNReal) : Set P :=
  {π | ‖(infinitesimalCharacterParts a (ν π)).2‖ = t}

end AutomorphicRepresentation
