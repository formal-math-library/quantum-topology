import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Matrix

open scoped ValuativeRel
open MeasureTheory (distribHaarChar)

noncomputable section

namespace Function

variable {X : Type*}

/-- The space of functions `f : X → ℂ` that are finite under the family of maps `T`: the
`ℂ`-span of the translates `f ∘ t`, `t ∈ T`, is finite-dimensional.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 139, prose (opening of §8).
Catalogue: nt-def-polynomial-exponential-finite-type-function-on-a-locally-com. -/
def translationFinite (T : Set (X → X)) : Submodule ℂ (X → ℂ) where
  carrier := {f | FiniteDimensional ℂ (Submodule.span ℂ ((f ∘ ·) '' T))}
  zero_mem' := by
    change FiniteDimensional ℂ (Submodule.span ℂ _)
    have h : ((fun t : X → X => (0 : X → ℂ) ∘ t) '' T) ⊆ {0} := by
      rintro _ ⟨t, -, rfl⟩
      rfl
    exact FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton 0).subset h)
  add_mem' {f g} hf hg := by
    change FiniteDimensional ℂ _ at hf hg ⊢
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((f ∘ ·) '' T) ⊔
      Submodule.span ℂ ((g ∘ ·) '' T)) ((Submodule.span_le).2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨t, ht, rfl⟩)
      (Submodule.subset_span ⟨t, ht, rfl⟩)
  smul_mem' c f hf := by
    change FiniteDimensional ℂ _ at hf ⊢
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ ((f ∘ ·) '' T)) ((Submodule.span_le).2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨t, ht, rfl⟩)

end Function

/-- The finite (`H`-finite) functions on a commutative topological group `H`: the continuous
`f : H → ℂ` whose translates `x ↦ f (x * h)`, `h ∈ H`, span a finite-dimensional space.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 139, prose (opening of §8).
Catalogue: nt-def-polynomial-exponential-finite-type-function-on-a-locally-com. -/
def finiteFunctions (H : Type*) [CommGroup H] [TopologicalSpace H] : Submodule ℂ (H → ℂ) where
  carrier := {f | Continuous f ∧
    f ∈ Function.translationFinite (Set.range fun (h : H) (x : H) => x * h)}
  zero_mem' := ⟨continuous_const, zero_mem _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, add_mem hf.2 hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, Submodule.smul_mem _ c hf.2⟩

/-- The finite functions on an additive commutative topological group `H`: the continuous
`f : H → ℂ` whose translates `x ↦ f (x + h)`, `h ∈ H`, span a finite-dimensional space.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 139, prose (opening of §8).
Catalogue: nt-def-polynomial-exponential-finite-type-function-on-a-locally-com. -/
def addFiniteFunctions (H : Type*) [AddCommGroup H] [TopologicalSpace H] :
    Submodule ℂ (H → ℂ) where
  carrier := {f | Continuous f ∧
    f ∈ Function.translationFinite (Set.range fun (h : H) (x : H) => x + h)}
  zero_mem' := ⟨continuous_const, zero_mem _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, add_mem hf.2 hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, Submodule.smul_mem _ c hf.2⟩

namespace FiniteFunction

variable {H₀ : Type*} {m n : ℕ}

/-- The coordinate projection `ξ_i : H₀ × ℤ^m × ℝ^n → ℝ`, `ξ_i(h₀, x₁, …, x_{m+n}) = x_i`, with
`ℤ^m × ℝ^n ⊂ ℝ^{m+n}` (the `ℤ`-coordinates first).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 139, prose.
Catalogue: nt-con-coordinate-projections-i-and-monomial-functions-i-p-i-on-h-h. -/
def coordinateProjection (i : Fin (m + n)) (h : H₀ × (Fin m → ℤ) × (Fin n → ℝ)) : ℝ :=
  Fin.append (fun j => (h.2.1 j : ℝ)) h.2.2 i

/-- The monomial function `χ · ∏_i ξ_i^{p_i}` on `H = H₀ × ℤ^m × ℝ^n`, for a quasi-character
`χ` of `H` and exponents `p_i ≥ 0`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 139, prose.
Catalogue: nt-con-coordinate-projections-i-and-monomial-functions-i-p-i-on-h-h. -/
def monomialFunction [AddCommGroup H₀] (χ : AddChar (H₀ × (Fin m → ℤ) × (Fin n → ℝ)) ℂ)
    (p : Fin (m + n) → ℕ) (h : H₀ × (Fin m → ℤ) × (Fin n → ℝ)) : ℂ :=
  χ h * ∏ i, (coordinateProjection i h : ℂ) ^ p i

end FiniteFunction

namespace IsNonarchimedeanLocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The diagonal torus `A_F` of `GL(2, F)` as the image of `(α₁, α₂) ↦ diag(α₁, α₂)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 142, prose.
Catalogue: nt-def-the-space-bf-of-k-finite-nf-invariant-af-finite-functions-on. -/
def diagonalUnits : (Fin 2 → Fˣ) →* GL (Fin 2) F :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) F).toMonoidHom).comp
    (MulEquiv.piUnits).symm.toMonoidHom

/-- The space `B_F` of continuous `f : GL(2, F) → ℂ` that are finite on the right under
`K = GL(2, 𝒪_F)`, invariant on the left under `N_F = {[1, x; 0, 1]}`, and finite on the left
under the diagonal torus `A_F`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 142, prose.
Catalogue: nt-def-the-space-bf-of-k-finite-nf-invariant-af-finite-functions-on. -/
def spaceB : Submodule ℂ (GL (Fin 2) F → ℂ) where
  carrier := {f | Continuous f ∧
    f ∈ Function.translationFinite (Set.range fun (k : GL (Fin 2) 𝒪[F]) (x : GL (Fin 2) F) =>
      x * Matrix.GeneralLinearGroup.map 𝒪[F].subtype k) ∧
    (∀ (x : F) (g : GL (Fin 2) F), f (Matrix.GeneralLinearGroup.upperRightHom x * g) = f g) ∧
    f ∈ Function.translationFinite (Set.range fun (α : Fin 2 → Fˣ) (x : GL (Fin 2) F) =>
      diagonalUnits F α * x)}
  zero_mem' := ⟨continuous_const, zero_mem _, fun _ _ => rfl, zero_mem _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, add_mem hf.2.1 hg.2.1,
    fun x g => by simp only [Pi.add_apply, hf.2.2.1 x g, hg.2.2.1 x g],
    add_mem hf.2.2.2 hg.2.2.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, Submodule.smul_mem _ c hf.2.1,
    fun x g => by simp only [Pi.smul_apply, hf.2.2.1 x g], Submodule.smul_mem _ c hf.2.2.2⟩

/-- The right-hand side of (8.2) restricted to `S` and `m + n ≤ M`:
`|α₁/α₂|^{1/2} Σ_{(µ,ν) ∈ S, m+n ≤ M} µ(α₁) ν(α₂) (log|α₁|)^m (log|α₂|)^n c_{m,n,µ,ν}(g)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 143, prose (formula (8.2)).
Catalogue: nt-def-the-filtration-spaces-b-s-m-and-b-1-2-m-of-bf. -/
def spaceBExpansion (S : Finset ((Fˣ →ₜ* ℂˣ) × (Fˣ →ₜ* ℂˣ))) (M : ℕ)
    (c : (Fˣ →ₜ* ℂˣ) × (Fˣ →ₜ* ℂˣ) → ℕ → ℕ → GL (Fin 2) F → ℂ) (α₁ α₂ : Fˣ)
    (g : GL (Fin 2) F) : ℂ :=
  (((distribHaarChar F (α₁ / α₂) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    ∑ p ∈ S, ∑ k ∈ Finset.range (M + 1), ∑ mn ∈ Finset.antidiagonal k,
      (p.1 α₁ : ℂ) * (p.2 α₂ : ℂ) * (Real.log (distribHaarChar F α₁) : ℂ) ^ mn.1 *
        (Real.log (distribHaarChar F α₂) : ℂ) ^ mn.2 * c p mn.1 mn.2 g

/-- `B(S, M) ⊆ B_F`: the `f ∈ B_F` whose expansion (8.2) need only run over the pairs
`(µ, ν) ∈ S` of quasi-characters of `F^×` and `m + n ≤ M`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 143, prose.
Catalogue: nt-def-the-filtration-spaces-b-s-m-and-b-1-2-m-of-bf. -/
def spaceBFiltration (S : Finset ((Fˣ →ₜ* ℂˣ) × (Fˣ →ₜ* ℂˣ))) (M : ℕ) :
    Submodule ℂ (GL (Fin 2) F → ℂ) where
  carrier := {f | f ∈ spaceB F ∧ ∃ c, ∀ (α₁ α₂ : Fˣ) (g : GL (Fin 2) F),
    f (diagonalUnits F ![α₁, α₂] * g) = spaceBExpansion F S M c α₁ α₂ g}
  zero_mem' := ⟨zero_mem _, 0, fun _ _ _ => by
    simp only [spaceBExpansion, Pi.zero_apply, mul_zero, Finset.sum_const_zero]⟩
  add_mem' := fun ⟨hf, c, hc⟩ ⟨hg, d, hd⟩ => ⟨add_mem hf hg, c + d, fun α₁ α₂ g => by
    simp only [Pi.add_apply, hc, hd, spaceBExpansion, mul_add, Finset.sum_add_distrib]⟩
  smul_mem' r f := fun ⟨hf, c, hc⟩ => ⟨Submodule.smul_mem _ r hf, r • c, fun α₁ α₂ g => by
    simp only [Pi.smul_apply, smul_eq_mul, hc, spaceBExpansion, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring⟩

/-- `B(µ₁, µ₂, M) = B({(µ₁, µ₂)}, M)`, for a single pair of quasi-characters of `F^×`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §8, p. 143, prose.
Catalogue: nt-def-the-filtration-spaces-b-s-m-and-b-1-2-m-of-bf. -/
def spaceBPair (μ₁ μ₂ : Fˣ →ₜ* ℂˣ) (M : ℕ) : Submodule ℂ (GL (Fin 2) F → ℂ) :=
  spaceBFiltration F {(μ₁, μ₂)} M

end IsNonarchimedeanLocalField
