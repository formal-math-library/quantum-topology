/-
Proof of McMullen's inequality for first Betti number at least two.
-/
import Canon.Lemmas.Alexander.McMullen.OrderComparison
import Canon.Lemmas.Alexander.McMullen.UniversalCrossed
import Canon.Lemmas.Manifold3.FreeFirstHomology
import Canon.Manifold3.AlexanderNorm.Statements
import Canon.Manifold3.ThurstonNorm.Proofs.AlexanderInequality
import Canon.Manifold3.ThurstonSeminorm.Proofs.Seminorm

/-!
# The Alexander norm is at most the Thurston norm for first Betti number at least two

An order of the homology of the free abelian cover is, for rank at least two, a greatest common
divisor of the first elementary ideal of the universal target of crossed homomorphisms, so the
inequality follows from the comparison of the exponents of such a divisor with the seminorm.  The
equality over fibred faces is in `Canon.Manifold3.AlexanderNorm.Proofs.RankTwoFibred`.

## Main results

* `Manifold3.alexanderNorm_le_thurstonSeminorm_proved`
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Existence and uniqueness of the Alexander polynomial and independence of the norm. -/
theorem exists_isAlexanderPolynomial_and_forall (x₀ : M) :
    (Module.Free ℤ (FreeFirstHomology M x₀) ∧ Module.Finite ℤ (FreeFirstHomology M x₀) ∧
      UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀))) ∧
    (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
    ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
      (∀ Δ', IsAlexanderPolynomial x₀ Δ' ↔ Associated Δ Δ') ∧
      ∀ Δ', ∀ hΔ' : IsAlexanderPolynomial x₀ Δ', alexanderNorm hΔ' = alexanderNorm hΔ := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := M) (x₀ := x₀)
  have := AddMonoidAlgebra.uniqueFactorizationMonoid_int_of_free (FreeFirstHomology M x₀)
  have : UniqueSums (FreeFirstHomology M x₀) :=
    (Module.Free.chooseBasis ℤ (FreeFirstHomology M x₀)).repr.toAddEquiv.uniqueSums_iff.mpr
      inferInstance
  have : IsDomain (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀)) := NoZeroDivisors.to_isDomain _
  have : IsGCDMonoid (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀)) :=
    nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, Module.exists_isOrder, fun Δ hΔ =>
    ⟨fun Δ' => Module.IsOrderB.iff_associated hΔ,
      fun Δ' hΔ' => supportWidth_congr (Module.IsOrderB.associated hΔ hΔ')⟩⟩

omit [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rank of first homology modulo torsion is the first Betti number. -/
theorem finrank_freeFirstHomology_eq_bettiNumber (x₀ : M) :
    (Module.finrank ℤ (FreeFirstHomology M x₀) : Cardinal) =
      AlgebraicTopology.bettiNumber 1 M := by
  have := fundamentalGroup_fg_of_compact x₀
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  exact (bettiNumber_one_eq_finrank (x₀ := x₀)).symm

omit [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rank of first homology modulo torsion is at least two when the first Betti number is. -/
theorem two_le_finrank_freeFirstHomology (x₀ : M)
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) :
    2 ≤ Module.finrank ℤ (FreeFirstHomology M x₀) := by
  have := fundamentalGroup_fg_of_compact x₀
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  rw [bettiNumber_one_eq_finrank (x₀ := x₀)] at hb
  exact_mod_cast hb

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A class on first homology modulo torsion pulls back along `deckClass` to minus its value. -/
theorem pullClass_neg_freeEval (x₀ : M) (φ : RealFirstCohomology M x₀) :
    pullClass (deckClass M x₀) (-freeEval φ) = φ :=
  AddMonoidHom.ext fun g => neg_freeEval_deckClass φ g.toMul

omit [SecondCountableTopology M] in
/-- The inequality for one polynomial and one seminorm with the integral values. -/
theorem alexanderNorm_le_of_isThurstonSeminorm (x₀ : M)
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M)
    {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology M x₀)} (hΔ : IsAlexanderPolynomial x₀ Δ)
    {p : Seminorm ℝ (RealFirstCohomology M x₀)} (hp : IsThurstonSeminorm p)
    (φ : RealFirstCohomology M x₀) : alexanderNorm hΔ φ ≤ p φ := by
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
  have hne : Δ ≠ 0 → B.elementaryIdeal 1 ≠ ⊥ := fun h0 h =>
    h0 (zero_dvd_iff.1 (hgcd 0 (by rw [h]; exact bot_le)))
  rw [alexanderNorm, supportWidth]
  split
  · refine Finset.sup'_le _ _ fun y hy => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hy
    have := sub_le_thurstonSeminorm hH deckClass_surjective hc hspan huniv B P hP hker hE hne hp
      (-freeEval φ) h2 h1
    rw [pullClass_neg_freeEval, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply,
      neg_sub_neg] at this
    exact this
  · exact apply_nonneg p φ

/-- **McMullen's inequality for first Betti number at least two.**

Route: McMullen's proof of his Theorem 1.1, which Dunfield cites.  For a generic primitive class the
specialised polynomial has degree at most the rank of the cyclic cover,
`Alexander.McMullen.finiteDimensional_and_breadth_le`, and a connected dual surface of least norm
bounds this rank by the norm plus two, `Manifold3.finrank_le_thurstonNormOfHom_add_two`.  Thurston's
theorem on this norm is `Manifold3.existsUnique_thurstonSeminorm_proved`.  Homogeneity removes the
constant, `Alexander.McMullen.sub_le_of_forall_primitive`, and continuity gives real classes,
`Alexander.McMullen.sub_le_seminorm`.  Departures: McMullen's Theorem 5.1 on the Alexander ideal,
with its duality, only evens out constants that homogeneity removes; it is not used, nor are the
orientation and the tori.  The relative module is the universal target of crossed homomorphisms,
compared with the order of the absolute one by
`Alexander.McMullen.isOrder_multiModule_iff_elementaryIdeal`. -/
theorem alexanderNorm_le_thurstonSeminorm_proved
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
        ∀ φ : RealFirstCohomology M x₀, alexanderNorm hΔ φ ≤ p φ := by
  obtain ⟨⟨hfree, hfin, hufd⟩, hex, hall⟩ := exists_isAlexanderPolynomial_and_forall x₀
  obtain ⟨-, -, -, p, hp, huniq, -⟩ := existsUnique_thurstonSeminorm_proved o x₀
  exact ⟨⟨hfree, hfin, finrank_freeFirstHomology_eq_bettiNumber x₀, hufd⟩, hex,
    fun Δ hΔ => ⟨(hall Δ hΔ).1, (hall Δ hΔ).2, p, hp, huniq,
    alexanderNorm_le_of_isThurstonSeminorm x₀ hb hΔ hp⟩⟩

end Manifold3
