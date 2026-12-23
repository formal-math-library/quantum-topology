import Canon.Clasper.GraphRealisation
import Canon.Jacobi.Connected
import Canon.Jacobi.ConnectedClass
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold3.FiniteType
import Canon.Manifold3.KKTInvariant
import Canon.Manifold3.RationalHomologySphere

/-!
# The configuration space invariant of homology spheres

The invariance of the series of configuration space integrals corrected by the framing anomaly,
and its universality among finite type invariants of integral homology spheres.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Invariance of the Kontsevich–Kuperberg–Thurston invariant.** For rational homology spheres:
there are framings of the complement of a point that are standard at infinity; every one of them
has a propagator and exactly one Pontryagin number, whatever bounding manifold is used; every
propagator has exactly one series of configuration space integrals; and there is one series `δ`,
the framing anomaly, without a term of degree zero, such that every one of them has a corrected
series and the corrected series takes one
value for all admissible choices, the same for manifolds related by an orientation-preserving
diffeomorphism.

Catalogue: qt-thm-w-invariance-of-the-kontsevichkuperbergthurston-co
First proved or stated (we believe): Kontsevich (1994), Feynman diagrams and low-dimensional topology; Kuperberg, Thurston (1999), Perturbative 3-manifold invariants by cut-and-paste topology; Lescop (2004), On the Kontsevich-Kuperberg-Thurston construction of a configuration-space invariant for rational homology 3-spheres.
See more: ohtsuki-problems-invariants p.60
Convention: configurations and framings are those of the complement of a point at infinity, without which the claim fails as we read it: on a closed manifold no closed form restricts to the normalised area form on every sphere of rays. -/
theorem exists_kktAnomaly :
    (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      (∃ e r τ, Manifold.IsStandardAtInfinity M.orientation e r τ) ∧
      (∀ e r τ, Manifold.IsStandardAtInfinity M.orientation e r τ →
        (∃ η, Manifold.IsPropagator M.orientation e r τ η) ∧
          ∃! p, Manifold.IsAsymptoticFramingNumber M.orientation e r τ p) ∧
      ∀ e r τ η, Manifold.IsPropagator M.orientation e r τ η →
        ∃! Z, Jacobi.Space.IsConfigurationSeries M.orientation η Z) ∧
    ∃ δ : Jacobi.Space.Completed ℝ,
      GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0 ∧
      (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
        ∃ z, IsKKTValue δ M z) ∧
      ∀ M N : BordismB.ClosedOrientedManifold 3,
        IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
        M.orientation.Diffeomorphic N.orientation →
        ∀ z z', IsKKTValue δ M z → IsKKTValue δ N z' → z = z' :=
  sorry

/-- **Universality of `log Z_KKT` on integral homology spheres.** There is a framing anomaly `δ`
for which every rational homology sphere has exactly one corrected value `Z`; the terms `z_n` of
`log Z` lie in the connected part; extended linearly to the free module on the integral homology
spheres, each `z_n` vanishes on the step `2n + 1` of the filtration by Y-graphs; and for `n ≥ 1`
there is a sign `ε_n` such that on the alternating sum of any realisation in the three-sphere of
a trivalent graph `D` of degree `n` it takes the value `ε_n π_c(D)`, which is `ε_n` times the
class of `D` if `D` is connected and zero otherwise; such alternating sums exist.

Catalogue: qt-thm-w-kuperbergthurston-universality-of-log-z-kkt-on-i
First proved or stated (we believe): Kuperberg, Thurston (1999), Perturbative 3-manifold invariants by cut-and-paste topology; Lescop (2004), Splitting formulae for the Kontsevich-Kuperberg-Thurston invariant of rational homology 3-spheres.
See more: ohtsuki-problems-invariants p.60 -/
theorem kktInvariant_universal :
    ∃ δ : Jacobi.Space.Completed ℝ,
      GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0 ∧
      (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
        (∃! z, IsKKTValue δ M z) ∧
          ∀ z, IsKKTValue δ M z → ∀ n,
            GradedCompletion.component (Jacobi.Space.degreePart ℝ) n (GradedCompletion.log z) ∈
              Jacobi.connSubmodule ℝ Empty) ∧
      ∀ n : ℕ, ∃ L : (HomologySphereClass →₀ ℝ) →ₗ[ℝ] Jacobi.Space ℝ Empty,
        (∀ (M : BordismB.ClosedOrientedManifold 3)
          (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Jacobi.Space.Completed ℝ),
          IsKKTValue δ M z → L (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1) =
            GradedCompletion.component (Jacobi.Space.degreePart ℝ) n (GradedCompletion.log z)) ∧
        yFiltration ℝ (2 * n + 1) ≤ LinearMap.ker L ∧
        (1 ≤ n → ∃ ε : ℤˣ, ∀ (M : BordismB.ClosedOrientedManifold 3),
          M.orientation.Diffeomorphic (Manifold.sphereOrientation 3) →
          ∀ (D : Jacobi.Diagram (Fin (2 * n)) Empty)
            (S : Fin (2 * n) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)),
            Clasper.IsGraphRealisation D S →
              (∃ κ x, IsYBracket ℝ S κ x) ∧
              ∀ κ x, IsYBracket ℝ S κ x → L x = ((ε : ℤ) : ℝ) •
                Jacobi.connectedClass ℝ D) :=
  sorry

end Manifold3
