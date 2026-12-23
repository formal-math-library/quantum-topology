/-
Rational cochains of a pair as functionals on relative cycles.
-/
import Canon.Lemmas.Duality.CompactSupport
import Canon.Lemmas.Duality.DualityDirected
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CycleChains

/-!
# Universal coefficients over `ℚ` for pairs, on representatives

A rational cochain which kills every cycle relative to `S` is the coboundary
of a cochain vanishing on `S`, and every functional on the relative cycles of a pair which kills
the relative boundaries is given by a cocycle.  Both follow from the divisibility of `ℚ`.  They
turn statements on the rational homology of the quotient by a finite group into statements on
cohomology with compact support.

## Main results

* `StableMappingClass.Moduli.exists_isVanishingOn_coboundary_eq`: exactness.
* `StableMappingClass.Moduli.mem_compactSupportCoboundaries_of_forall`: with compact support.
* `StableMappingClass.Moduli.exists_cochain_of_relativeCycles`: existence.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type u} [TopologicalSpace X]

/-- The value of a cochain on the chain of one simplex. -/
theorem linearCombination_single_one {A : Type*} [AddCommGroup A] {k : ℕ}
    (φ : singularCochain X A k) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    Finsupp.linearCombination ℤ φ (Finsupp.single σ 1) = φ σ := by
  rw [Finsupp.linearCombination_single, one_smul]

/-- The rational `(k + 1)`-cochains which kill every chain with boundary in `S` are coboundaries
of cochains vanishing on `S`. -/
theorem exists_isVanishingOn_coboundary_eq {S : Set X} {k : ℕ}
    (ψ : singularCochain X ℚ (k + 1))
    (h : ∀ c, singularChainBoundary X (k + 1) c ∈ singularChainsIn X S k →
      Finsupp.linearCombination ℤ ψ c = 0) :
    ∃ β : singularCochain X ℚ k, IsVanishingOn β S ∧ singularCoboundary ℚ X ℚ k β = ψ :=
  AlgebraicTopology.exists_isVanishingOn_coboundary_eq (Module.Baer.of_divisible ℚ) fun c hc =>
    h c hc

/-- A cochain which kills every chain with boundary off the compact subset `K` of `W` is the
coboundary of a cochain with compact support in `W`. -/
theorem mem_compactSupportCoboundaries_of_forall {W K : Set X} (hK : IsCompact K) (hKW : K ⊆ W)
    {q : ℕ} {φ : singularCochain X ℚ q}
    (h : ∀ c, singularChainBoundary X q c ∈ singularChainsIn X Kᶜ (q - 1) →
      Finsupp.linearCombination ℤ φ c = 0) :
    φ ∈ compactSupportCoboundaries W q := by
  cases q with
  | zero =>
    exact mem_compactSupportCoboundaries_zero.2 (funext fun σ => by
      rw [← linearCombination_single_one φ σ]
      exact h _ (Submodule.zero_mem _))
  | succ m =>
    obtain ⟨β, hβK, hβ⟩ := exists_isVanishingOn_coboundary_eq φ h
    exact mem_compactSupportCoboundaries_succ.2 ⟨β, ⟨K, hK, hKW, hβK⟩, hβ⟩

/-- **Existence.**  An additive rational function on the `k`-chains carried by `W` with boundary
in `A ⊆ W` which kills the chains carried by `A` and the boundaries of the chains carried by `W`
is the value of a cochain which vanishes on `A` and is a cocycle on `W`. -/
theorem exists_cochain_of_relativeCycles {W A : Set X} (hAW : A ⊆ W) {k : ℕ}
    (f : singularChain X k → ℚ)
    (hadd : ∀ c c', c ∈ singularChainsIn X W k →
      singularChainBoundary X k c ∈ singularChainsIn X A (k - 1) →
      c' ∈ singularChainsIn X W k →
      singularChainBoundary X k c' ∈ singularChainsIn X A (k - 1) → f (c + c') = f c + f c')
    (hA : ∀ u ∈ singularChainsIn X A k, f u = 0)
    (hb : ∀ w ∈ singularChainsIn X W (k + 1), f (singularChainBoundary X (k + 1) w) = 0) :
    ∃ φ : singularCochain X ℚ k, IsVanishingOn φ A ∧
      IsVanishingOn (singularCoboundary ℚ X ℚ k φ) W ∧
      ∀ c ∈ singularChainsIn X W k, singularChainBoundary X k c ∈ singularChainsIn X A (k - 1) →
        Finsupp.linearCombination ℤ φ c = f c := by
  let Z : Submodule ℤ (singularChain X k) :=
    singularChainsIn X W k ⊓ (singularChainsIn X A (k - 1)).comap (singularChainBoundary X k)
  let g : Z →+ ℚ :=
    AddMonoidHom.mk' (fun c => f c) fun c c' => hadd c c' c.2.1 c.2.2 c'.2.1 c'.2.2
  obtain ⟨φ, hφ⟩ := exists_cochain_linearCombination_eq Z g.toIntLinearMap
  refine ⟨φ, fun σ hσ => ?_, fun σ hσ => ?_, fun c hc hdc => hφ ⟨c, hc, hdc⟩⟩
  · have hu := single_mem_singularChainsIn_of_forall_mem σ hσ 1
    rw [← linearCombination_single_one φ σ,
      hφ ⟨_, singularChainsIn_mono hAW k hu, singularChainBoundary_mem_singularChainsIn hu⟩]
    exact hA _ hu
  · have hw := single_mem_singularChainsIn_of_forall_mem σ hσ 1
    rw [← linearCombination_single_one (singularCoboundary ℚ X ℚ k φ) σ,
      linearCombination_singularCoboundary_eq,
      hφ ⟨_, singularChainBoundary_mem_singularChainsIn (n := k + 1) hw, by
        change singularChainBoundary X k _ ∈ singularChainsIn X A (k - 1)
        rw [singularChainBoundary_succ_singularChainBoundary]
        exact Submodule.zero_mem _⟩]
    exact hb _ hw

end StableMappingClass.Moduli
