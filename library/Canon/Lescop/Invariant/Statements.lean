/-
Lescop's global surgery formula and its invariant: statements.
-/
import Canon.AlgebraicTopology.CohomologyRing.Grading
import Canon.Casson.Walker
import Canon.Lescop.Invariant
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold3.AlexanderNorm
import Canon.Manifold3.FirstHomologyDual
import Canon.FurtherTheorems.CohomologyFundamentalClass
import Canon.RingTheory.GradedAlgebra.Isomorphism

/-!
# The Casson–Walker–Lescop invariant: statements

* Lescop's global surgery formula gives an invariant of closed connected oriented 3-manifolds.
* On rational homology spheres it is `|H₁| / 2` times Walker's invariant.
* With positive first Betti number it is determined by the Alexander polynomial and the
  cohomology ring, up to sign when that number is two.
-/

open AlgebraicTopology
open scoped Manifold

namespace Lescop

/-- **Well-definedness of Lescop's global surgery formula.**  Every framed link in the 3-sphere
has exactly one value `F(L)`.  If two framed links present orientation-preservingly diffeomorphic
manifolds, then `(-1)^(N₋) F` agrees on them.  So every closed connected oriented 3-manifold has
exactly one invariant `λ_L`, and diffeomorphic ones have the same.

Catalogue: qt-thm-w-well-definedness-of-lescop-s-global-surgery-form

First proved or stated (we believe): Lescop (1996), Global Surgery Formula for the Casson-Walker Invariant.
See more: meilhan-borromean-casson p.2 -/
theorem globalSurgeryFormula_wellDefined :
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃! x : ℚ, IsFormulaValue L x) ∧
    (∀ (n n' : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (M M' : BordismB.ClosedOrientedManifold 3),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
      M.orientation.Diffeomorphic M'.orientation →
      ∀ x x' : ℚ, IsFormulaValue L x → IsFormulaValue L' x' →
        (-1) ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia * x =
          (-1) ^ ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia * x') ∧
    ∀ M : BordismB.ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      (∃! z : ℚ, IsLescopInvariant M z) ∧
        ∀ M' : BordismB.ClosedOrientedManifold 3, M.orientation.Diffeomorphic M'.orientation →
          ∀ z : ℚ, IsLescopInvariant M z ↔ IsLescopInvariant M' z := sorry

/-- **Lescop's invariant recovers Walker's.**  Walker's invariant `λ_W` of rational homology
3-spheres, with `λ_W = 2 λ_C` on integral homology spheres, exists and is unique, and on every
rational homology 3-sphere `M` Lescop's invariant is `(|H₁(M; ℤ)| / 2) λ_W(M)`.

Here `λ_W` is given by its surgery formula.  It is the invariant that Walker defines by counting
representations of a Heegaard surface in `SU(2)`: the function given by these counts is the only one
with the surgery formula (`ComparisonTheorems.Walker.exists_isCorrectedCount_isWalkerInvariant_proved`).

Catalogue: qt-thm-w-lescop-s-invariant-recovers-walker-s-invariant-o

First proved or stated (we believe): Walker (1992), An Extension of Casson's Invariant [existence and uniqueness of Walker's invariant]; Lescop (1996), Global Surgery Formula for the Casson-Walker Invariant [comparison with Lescop's invariant].
See more: ohtsuki-problems-invariants p.142 -/
theorem lescopInvariant_eq_walker :
    (∃! lamW, Casson.IsWalkerInvariant lamW) ∧
    ∀ lamW, Casson.IsWalkerInvariant lamW →
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (z : ℚ),
        IsLescopInvariant M z ↔
          z = (Manifold3.firstHomologyOrder M.carrier : ℚ) / 2 * lamW M hM := sorry

/-- **With positive first Betti number Lescop's invariant depends only on the Alexander
polynomial and the cohomology ring.**  Let `M` and `N` be closed connected oriented 3-manifolds,
`g : H*(N; ℤ) → H*(M; ℤ)` an isomorphism of graded rings that sends `[N]^*` to `[M]^*`, `g₁` its
part of degree one, and `h` the dual of `g₁` on first homology modulo torsion, of rank
`b₁(M) ≥ 1`.  If `h` carries the Alexander polynomial of `M` to that of `N` up to a unit `± k`,
then `M` and `N` each have exactly one invariant, the two are equal when `b₁(M) ≠ 2`, and they are
equal or opposite when `b₁(M) = 2`.

Catalogue: qt-thm-w-lescop-invariant-in-positive-first-betti-number

First proved or stated (we believe): Lescop (1996), Global Surgery Formula for the Casson-Walker Invariant [case b_1=1, formulas for higher b_1]; Kerler (2002), p-Modular TQFT's, Milnor torsion and the Casson-Lescop invariant [Alexander polynomial relation for b_1≥2].
See more: ohtsuki-problems-invariants p.142
Convention: the equality takes the hypothesis `b₁(M) ≠ 2`, without which it is false: by the proved `Lescop.exists_opposite_lescopInvariant`, zero surgery on the Whitehead link and its reverse meet every hypothesis with invariants `-1` and `1`. -/
theorem lescopInvariant_eq_of_cohomologyRing_alexander
    (M N : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (x₀ : M.carrier) (y₀ : N.carrier)
    (hb : 1 ≤ Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀))
    (g : GradedRingHom (singularCohomologyRing.grading ℤ N.carrier)
      (singularCohomologyRing.grading ℤ M.carrier)) (hg : g.IsIsomorphism)
    (hclass : ∀ a, N.IsCohomologyFundamentalClass a →
      ∃ b, M.IsCohomologyFundamentalClass b ∧ g (DirectSum.of _ 3 a) = DirectSum.of _ 3 b)
    (g₁ : singularCohomologyB ℤ N.carrier ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ M.carrier ℤ 1)
    (hg₁ : ∀ a, g (DirectSum.of _ 1 a) = DirectSum.of _ 1 (g₁ a))
    (h : Manifold3.FreeFirstHomology M.carrier x₀ ≃+ Manifold3.FreeFirstHomology N.carrier y₀)
    (hdual : Manifold3.IsDualHom g₁ h.toAddMonoidHom)
    (halex : ∃ ΔM ΔN k, Manifold3.IsAlexanderPolynomial x₀ ΔM ∧
      Manifold3.IsAlexanderPolynomial y₀ ΔN ∧
      (AddMonoidAlgebra.mapDomain h ΔM = AddMonoidAlgebra.single k (1 : ℤ) * ΔN ∨
        AddMonoidAlgebra.mapDomain h ΔM = AddMonoidAlgebra.single k (-1 : ℤ) * ΔN)) :
    ∃ zM zN : ℚ, (∀ w : ℚ, IsLescopInvariant M w ↔ w = zM) ∧
      (∀ w : ℚ, IsLescopInvariant N w ↔ w = zN) ∧
      (Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) ≠ 2 → zM = zN) ∧
      (Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) = 2 → zM = zN ∨ zM = -zN) := sorry

end Lescop
