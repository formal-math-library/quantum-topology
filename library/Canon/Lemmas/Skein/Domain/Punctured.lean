/-
The Kauffman bracket skein algebra of a punctured surface of negative Euler characteristic has
no zero divisors.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothExists
import Canon.Lemmas.Unicity.SkeinTriangulated

/-!
# The skein algebra of a punctured surface has no zero divisors

Let `F` be an oriented surface of type `(g, 0, p)` with `p > 0` punctures and `2 g + p > 2`,
charted over any model, `R` a commutative domain and `w` a unit of `R`.  The Kauffman bracket
skein algebra of `F` over `R` at `A = w⁻²` has no zero divisors.

The surface is diffeomorphic to one charted over the half-plane (`Skein.exists_halfSpace_model`),
which has a smooth ideal triangulation (`Surface.IsOfType.exists_idealTriangulation_isSmooth`).
The quantum trace of the triangulation is a linear map `T` from the skein algebra to a quantum
torus which reverses products, and it is injective, since the classes of the multicurves form a
basis and have pairwise different leading monomials (`Skein.exists_linearMap_basis_hasLeading`,
`QuantumTorus.injective_of_hasLeading`).  A quantum torus over a domain has no zero divisors, so
`x * y = 0` gives `T y * T x = 0`, hence `T y = 0` or `T x = 0`.

## Main results

* `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_punctured`: the statement, at `A = w⁻²`.
* `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_punctured_complex`: over the complex numbers,
  at every parameter.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {g p : ℕ}

/-- **The skein algebra of a punctured surface has no zero divisors.**  Let `F` be an oriented
surface of type `(g, 0, p)` with at least one puncture and with `2 g + p > 2`, that is, of
negative Euler characteristic, `R` a commutative domain and `w` a unit of `R`.  Then the Kauffman
bracket skein algebra of `F` over `R` at `A = w⁻²` has no zero divisors: the quantum trace of an
ideal triangulation embeds it, reversing products, in a quantum torus. -/
theorem SkeinAlgebra.noZeroDivisors_of_isOfType_punctured (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F g 0 p) (hp : 0 < p) (hgp : 2 < 2 * g + p)
    (R : Type*) [CommRing R] [IsDomain R] (w : Rˣ) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)) := by
  -- a copy of the surface over the half-plane, with a smooth ideal triangulation
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  obtain ⟨F', E', _, _, lam, hlam⟩ := hF₀.exists_idealTriangulation_isSmooth o₀ hp hgp
  -- the quantum trace is injective and reverses products
  obtain ⟨T, b, κ, -, hTmul, -, hκ, hlead, -⟩ := exists_linearMap_basis_hasLeading w o₀ lam hlam
  have hTinj : Function.Injective T := QuantumTorus.injective_of_hasLeading hκ hlead
  have h₀ : NoZeroDivisors (SkeinModule (thickenedOrientation o₀) R (w⁻¹ ^ 2)) :=
    ⟨fun {x y} hxy => by
      have h1 : T y * T x = 0 := by rw [← hTmul, hxy, map_zero]
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inr (hTinj (h2.trans (map_zero T).symm))
      · exact Or.inl (hTinj (h2.trans (map_zero T).symm))⟩
  exact (SkeinAlgebra.mapAlgEquiv (R := R) (A := w⁻¹ ^ 2) Φ hΦ).injective.noZeroDivisors _
    (map_zero _) (map_mul _)

/-- **The complex skein algebra of a punctured surface has no zero divisors.**  Let `F` be an
oriented surface of type `(g, 0, p)` with at least one puncture and with `2 g + p > 2`.  Then the
Kauffman bracket skein algebra of `F` over `ℂ` at every parameter `ζ` has no zero divisors: `ζ`
is `w⁻²` for a square root `w` of its inverse. -/
theorem SkeinAlgebra.noZeroDivisors_of_isOfType_punctured_complex (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F g 0 p) (hp : 0 < p) (hgp : 2 < 2 * g + p) (ζ : ℂˣ) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) ℂ ζ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ⁻¹ : ℂˣ) : ℂ) two_pos
  have hz0 : z ≠ 0 := fun h0 => (ζ⁻¹).ne_zero (by rw [← hz, h0, zero_pow two_ne_zero])
  have hζ : ζ = (Units.mk0 z hz0)⁻¹ ^ 2 := by
    rw [inv_pow, eq_inv_iff_mul_eq_one]
    exact Units.ext (by simp [hz])
  rw [hζ]
  exact noZeroDivisors_of_isOfType_punctured o hF hp hgp ℂ _

end Skein
