/-
The quantum invariant of Brieskorn homology spheres as a radial limit.
-/
import Canon.Manifold3.Brieskorn
import Canon.NumberTheory.ModularForms.RealWeightCuspForm
import Canon.QuantumModular.Form
import Canon.QuantumModular.PeriodicSign
import Canon.WRT.HomologySphereValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The quantum invariant of Brieskorn homology spheres

Hikami's theorem: at each root of unity `exp (2πi/N)` the invariant of `Σ(p₀, p₁, p₂)` is, up to
elementary factors, the radial limit at `1/N` of the Eichler integral of a unary theta series of
weight `3/2`, and the function so given on the rational numbers is quantum modular.
-/

open Filter Topology Complex MatrixGroups
open scoped Manifold ContDiff

namespace Manifold3

/-- **Hikami.**  For pairwise coprime `p₀, p₁, p₂ ≥ 2` with `∑ 1/pᵢ < 1` let `P` be their product,
`χ` the odd sign `brieskornSign` of period `2P` of the triple `(1, 1, 1)`, carried by the eight
residues `P (1 + ∑ εᵢ/pᵢ)`, `Φ` the theta
series `(1/2) ∑ n χ n q^(n²/4P)` over all integers, a cusp form of weight `3/2`, and `θ` its
Eichler integral `∑ χ n q^(n²/4P)`, `n ≥ 1`.  The radial limit `f` of `θ` exists at every rational
number; for a rational `c` and all `N ≥ 2`, `ζ = e^(2πi/N)`, the only value `τ` of the invariant of
`Σ(p₀, p₁, p₂)` at `ζ` is the one with `(ζ - 1) τ = (1/2) e^(2πic/N) f (1/N)`; and `f` is a quantum
modular form of weight `1/2`.

Catalogue: qt-thm-w-hikami-s-theorem-wrt-invariants-of-brieskorn-hom
First proved or stated (we believe): Lawrence–Zagier (1999), Modular forms and quantum invariants of 3-manifolds; Hikami (2005), On the quantum invariant for the Brieskorn homology spheres. -/
theorem hikami_brieskornHomologySphere (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hlt : ∑ i, (1 : ℚ) / p i < 1) :
    let P : ℕ := p 0 * p 1 * p 2
    let r : (Fin 3 → ℤˣ) → ℤ := fun e =>
      P + e 0 * (p 1 * p 2 : ℕ) + e 1 * (p 0 * p 2 : ℕ) + e 2 * (p 0 * p 1 : ℕ)
    let χ : ℤ → ℂ := fun n => QuantumModular.brieskornSign p (fun _ => 1) n
    let θ : ℂ → ℂ := fun τ =>
      ∑' n : ℕ, χ (n + 1) * exp (2 * Real.pi * I * τ * (n + 1) ^ 2 / (4 * P))
    let Φ : UpperHalfPlane → ℂ := fun τ =>
      1 / 2 * ∑' n : ℤ, (n : ℂ) * χ n * exp (2 * Real.pi * I * τ * n ^ 2 / (4 * P))
    (∀ (e : Fin 3 → ℤˣ) (n : ℤ), n ≡ r e [ZMOD 2 * P] →
        χ n = -((e 0 * e 1 * e 2 : ℤˣ) : ℂ)) ∧
      (∀ n : ℤ, χ (-n) = -χ n ∧ χ (n + 2 * P) = χ n) ∧
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
        ModularForm.IsCuspFormOfRealWeight (3 / 2) Γ v Φ) ∧
      ∃ f : ℚ → ℂ,
        (∀ x : ℚ, Tendsto (fun t : ℝ => θ ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 (f x))) ∧
          (∃ c : ℚ, ∀ N : ℕ, 2 ≤ N →
            ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
                [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
              IsBrieskornManifold p M o →
                ∀ τ : ℂ, WRT.IsHomologySphereValue (exp (2 * Real.pi * I / N)) M o τ ↔
                  (exp (2 * Real.pi * I / N) - 1) * τ =
                    1 / 2 * exp (2 * Real.pi * I * c / N) * f (1 / N)) ∧
          ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
            QuantumModular.IsQuantumModularForm (1 / 2) Γ v f := by
  sorry

end Manifold3
