/-
The Kauffman bracket skein algebra of a surface of finite type is a domain, once it is for one
closed surface of each genus at least two.
-/
import Canon.Lemmas.Skein.Domain.FiniteCenter
import Canon.Lemmas.Skein.Domain.Genus0
import Canon.Lemmas.Skein.Domain.Nontrivial
import Canon.Lemmas.Skein.Domain.Punctured
import Canon.Lemmas.Skein.Domain.Torus
import Canon.Lemmas.Skein.FiniteGeneration.Final
import Canon.Lemmas.Unicity.ShadowUnicity

/-!
# The skein algebra of a surface of finite type: reduction to closed surfaces of genus `≥ 2`

Let `F` be an oriented surface of type `(g, 0, p)`: a closed orientable surface of genus `g` with
`p` points removed, charted over any model.  Its Kauffman bracket skein algebra has no zero
divisors

* for `p > 0` and `2 g + p > 2`, by the quantum trace of an ideal triangulation
  (`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_punctured`);
* for the sphere, the plane and the annulus, where it is the ground ring or a polynomial ring
  (`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_sphere`, `_plane`, `_annulus`);
* for the torus, by the theorem of Frohman and Gelca
  (`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_torus`).

Two oriented surfaces of the same type are diffeomorphic by an orientation-preserving
diffeomorphism (`Surface.exists_diffeomorph_of_isOfType_punctured`), which induces an isomorphism
of skein algebras.  So what is left is one closed surface of each genus `g ≥ 2`, and this file
reduces to it the statements on all surfaces of finite type.

## Main results

* `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_of_closed`: no zero divisors over a domain at
  `A = w⁻²`, given one closed surface of each genus `g ≥ 2`.
* `Skein.SkeinAlgebra.isDomain_of_isOfType_of_closed`: the same over `ℂ` at every parameter.
* `Skein.SkeinAlgebra.isAffineAlmostAzumaya_of_isOfType_of_closed`: at a complex root of unity
  the skein algebra is then affine almost Azumaya, the hypothesis of the unicity theorem
  `Unicity.exists_classicalShadow_unicity`.
-/

open scoped Manifold ContDiff

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {g p : ℕ}

/-- **Reduction of the absence of zero divisors to one closed surface of each genus.**  Let `R`
be a commutative domain and `w` a unit of `R`, and suppose that for every `g ≥ 2` some closed
oriented surface of genus `g`, charted over the half-plane, has a Kauffman bracket skein algebra
over `R` at `A = w⁻²` without zero divisors.  Then the skein algebra at `A = w⁻²` of every
oriented surface of type `(g, 0, p)`, charted over any model, has no zero divisors.

The punctured surfaces of negative Euler characteristic embed in a quantum torus by the quantum
trace, the sphere, the plane, the annulus and the torus are computed, and two oriented surfaces
of the same type are diffeomorphic by an orientation-preserving diffeomorphism. -/
theorem noZeroDivisors_of_isOfType_of_closed {R : Type*} [CommRing R] [IsDomain R] (w : Rˣ)
    (hclosed : ∀ g, 2 ≤ g → ∃ (K : Type) (_ : TopologicalSpace K)
      (_ : ChartedSpace (EuclideanHalfSpace 2) K) (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : T2Space K)
      (oK : Manifold.Orientation (𝓡∂ 2) K), Surface.IsOfType K g 0 0 ∧
        NoZeroDivisors (SkeinModule (thickenedOrientation oK) R (w⁻¹ ^ 2)))
    (o : Manifold.Orientation I F) (hF : Surface.IsOfType F g 0 p) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- closed surfaces: the sphere, the torus, and the hypothesis in genus at least two
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g
      · exact noZeroDivisors_of_isOfType_sphere o hF R _
      · exact noZeroDivisors_of_isOfType_torus R _ o hF
    · obtain ⟨K, _, _, _, _, oK, hK, hdom⟩ := hclosed g hg
      obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o oK hF hK
      exact (mapAlgEquiv (R := R) (A := w⁻¹ ^ 2) Φ hΦ).injective.noZeroDivisors _ (map_zero _)
        (map_mul _)
  · -- punctured surfaces: the quantum trace, except for the plane and the annulus
    rcases Nat.lt_or_ge 2 (2 * g + p) with hgp | hgp
    · exact noZeroDivisors_of_isOfType_punctured o hF hp hgp R w
    · obtain rfl : g = 0 := by omega
      obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
      · exact noZeroDivisors_of_isOfType_plane o hF R _
      · exact noZeroDivisors_of_isOfType_annulus o hF R _

/-- **Reduction over the complex numbers.**  Let `ζ` be a nonzero complex number, and suppose
that for every `g ≥ 2` some closed oriented surface of genus `g`, charted over the half-plane,
has a skein algebra over `ℂ` at `ζ` without zero divisors.  Then the skein algebra over `ℂ` at
`ζ` of every oriented surface of type `(g, 0, p)`, charted over any model, is a domain. -/
theorem isDomain_of_isOfType_of_closed (ζ : ℂˣ)
    (hclosed : ∀ g, 2 ≤ g → ∃ (K : Type) (_ : TopologicalSpace K)
      (_ : ChartedSpace (EuclideanHalfSpace 2) K) (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : T2Space K)
      (oK : Manifold.Orientation (𝓡∂ 2) K), Surface.IsOfType K g 0 0 ∧
        NoZeroDivisors (SkeinModule (thickenedOrientation oK) ℂ ζ))
    (o : Manifold.Orientation I F) (hF : Surface.IsOfType F g 0 p) :
    IsDomain (SkeinModule (thickenedOrientation o) ℂ ζ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ⁻¹ : ℂˣ) : ℂ) two_pos
  have hz0 : z ≠ 0 := fun h0 => (ζ⁻¹).ne_zero (by rw [← hz, h0, zero_pow two_ne_zero])
  have hζ : ζ = (Units.mk0 z hz0)⁻¹ ^ 2 := by
    rw [inv_pow, eq_inv_iff_mul_eq_one]
    exact Units.ext (by simp [hz])
  have := nontrivial_of_isOfType o hF ℂ ζ
  have : NoZeroDivisors (SkeinModule (thickenedOrientation o) ℂ ζ) := by
    subst hζ
    exact noZeroDivisors_of_isOfType_of_closed _ hclosed o hF
  exact NoZeroDivisors.to_isDomain _

/-- **The skein algebra at a root of unity is affine almost Azumaya, given the closed case.**
Let `ζ` be a complex root of unity, and suppose that for every `g ≥ 2` some closed oriented
surface of genus `g`, charted over the half-plane, has a skein algebra over `ℂ` at `ζ` without
zero divisors.  Then the skein algebra over `ℂ` at `ζ` of every oriented surface of type
`(g, 0, p)` is affine almost Azumaya: finitely generated as an algebra, prime, and finitely
generated as a module over its centre. -/
theorem isAffineAlmostAzumaya_of_isOfType_of_closed (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (hclosed : ∀ g, 2 ≤ g → ∃ (K : Type) (_ : TopologicalSpace K)
      (_ : ChartedSpace (EuclideanHalfSpace 2) K) (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : T2Space K)
      (oK : Manifold.Orientation (𝓡∂ 2) K), Surface.IsOfType K g 0 0 ∧
        NoZeroDivisors (SkeinModule (thickenedOrientation oK) ℂ ζ))
    (o : Manifold.Orientation I F) (hF : Surface.IsOfType F g 0 p) :
    IsAffineAlmostAzumaya ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) := by
  have := isDomain_of_isOfType_of_closed ζ hclosed o hF
  exact ⟨finiteType_of_isOfType o hF ℂ ζ,
    ⟨inferInstance, fun a b h => mul_eq_zero.1 (by simpa using h 1)⟩,
    finite_center_of_isOfType o hF ζ hζ⟩

end SkeinAlgebra

end Skein
