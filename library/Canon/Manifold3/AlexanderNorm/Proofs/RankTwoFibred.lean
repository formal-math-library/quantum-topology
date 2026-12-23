/-
Proof of McMullen's equality over fibred faces for first Betti number at least two.
-/
import Canon.Manifold3.AlexanderNorm.Proofs.RankTwo
import Canon.Manifold3.ThurstonNorm.Proofs.AlexanderFibred

/-!
# The Alexander norm equals the Thurston norm over fibred faces

For first Betti number at least two, the exponents of an order of the homology of the free abelian
cover spread over at least the seminorm of a class on a fibred face, which with
`Manifold3.alexanderNorm_le_of_isThurstonSeminorm` gives equality.

## Main results

* `Manifold3.alexanderNorm_eq_thurstonSeminorm_of_isFibredFace_proved`
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Finitely many inequalities `|⟨v, β⟩| ≤ 1` cut out a convex polyhedron. -/
theorem isConvexPolyhedron_of_abs_le {X : Type*} [TopologicalSpace X] {x₀ : X}
    (S : Finset (RealFirstHomology X x₀)) {B : Set (RealFirstCohomology X x₀)}
    (h : B = {v | ∀ β ∈ S, |kroneckerPairing v β| ≤ 1}) : IsConvexPolyhedron B := by
  classical
  refine ⟨S.image (fun β => (kroneckerPairing.flip β, 1)) ∪
    S.image fun β => (-kroneckerPairing.flip β, 1), ?_⟩
  rw [h]
  ext v
  simp [abs_le, neg_le, or_imp, forall_and, and_comm]

/-- **The norms agree over fibred faces.**

Route: McMullen's proof of equality: the fibre of a primitive fibred class has free or surface
group, and the monodromy gives a matrix whose minors have a common divisor of breadth at least
its complexity, `Alexander.McMullen.exists_fibred_divisor` and
`Manifold3.exists_thurstonNormOfHom_le_sub`; all integral classes in the open cone over a fibred
face are fibred, `Manifold3.fibredFaces_thurstonNormBall_proved`, and continuity gives the closed
cone, `Manifold3.exists_thurstonSeminorm_le_sub`.  Departures: the divisor is found by an adjugate
computation in place of the torsion formula; the other inequality is
`Manifold3.alexanderNorm_le_of_isThurstonSeminorm`; the finite inequalities for the ball are
`Manifold3.thurstonNormBall_rational_polyhedron_proved`. -/
theorem alexanderNorm_eq_thurstonSeminorm_of_isFibredFace_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ} (hbd : Nonempty (BoundaryTori M k)) (x₀ : M)
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) :
    (Module.Free ℤ (FreeFirstHomology M x₀) ∧ Module.Finite ℤ (FreeFirstHomology M x₀) ∧
      (Module.finrank ℤ (FreeFirstHomology M x₀) : Cardinal) = AlgebraicTopology.bettiNumber 1 M ∧
      UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀))) ∧
    (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
    ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
      (∀ Δ', IsAlexanderPolynomial x₀ Δ' ↔ Associated Δ Δ') ∧
      (∀ Δ', ∀ hΔ' : IsAlexanderPolynomial x₀ Δ', alexanderNorm hΔ' = alexanderNorm hΔ) ∧
      ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
        (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
        IsConvexPolyhedron (p.closedBall 0 1) ∧
        ∀ F : Set (RealFirstCohomology M x₀), IsFibredFace p F →
          ∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ F, alexanderNorm hΔ (t • ψ) = p (t • ψ) := by
  obtain ⟨⟨hfree, hfin, hufd⟩, hex, hall⟩ := exists_isAlexanderPolynomial_and_forall x₀
  obtain ⟨S, -, -, -, p, -, hp, huniq, hball, -⟩ :=
    thurstonNormBall_rational_polyhedron_proved o x₀
  refine ⟨⟨hfree, hfin, finrank_freeFirstHomology_eq_bettiNumber x₀, hufd⟩, hex,
    fun Δ hΔ => ⟨(hall Δ hΔ).1, (hall Δ hΔ).2, p, hp, huniq, isConvexPolyhedron_of_abs_le S hball,
    fun F hF t ht ψ hψ => le_antisymm (alexanderNorm_le_of_isThurstonSeminorm x₀ hb hΔ hp _) ?_⟩⟩
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := M) (x₀ := x₀)
  have hH := two_le_finrank_freeFirstHomology x₀ hb
  have : AddGroup.FG (FreeFirstHomology M x₀) := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨A, _, _, c, hc, hspan, huniv⟩ :=
    Alexander.McMullen.exists_universalCrossed (deckClass M x₀)
  obtain ⟨r, s, B, P, hP, hker⟩ :=
    Alexander.McMullen.exists_relationMatrix (deckClass M x₀) ‹_› hc hspan
  obtain ⟨hE, hgcd⟩ := (Alexander.McMullen.isOrder_multiModule_iff_elementaryIdeal hH
    ‹_› deckClass_surjective hc hspan huniv B P hP hker Δ).1 hΔ
  have hlift : ∀ χ : FundamentalGroup M x₀ →* Multiplicative ℤ,
      ∃ φ, Alexander.McMullen.composite φ (deckClass M x₀) = χ := fun χ =>
    let ⟨φ, hφ⟩ := exists_deckClass_lift χ
    ⟨φ, MonoidHom.ext fun g => Multiplicative.toAdd.injective (hφ g)⟩
  obtain ⟨h, hh, h', hh', hle⟩ := exists_thurstonSeminorm_le_sub o hH deckClass_surjective hlift
    hc hspan huniv B P hP hker hE hgcd hp hF ht hψ (-freeEval (t • ψ))
    (pullClass_neg_freeEval x₀ _)
  rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, neg_sub_neg] at hle
  rw [alexanderNorm, supportWidth, dif_pos ⟨h, hh⟩]
  exact hle.trans (Finset.le_sup' (fun y => freeEval (t • ψ) y.1 - freeEval (t • ψ) y.2)
    (b := (h', h)) (Finset.mem_product.2 ⟨hh', hh⟩))

end Manifold3
