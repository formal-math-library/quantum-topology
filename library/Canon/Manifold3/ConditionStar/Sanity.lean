/-
Tests for Condition (∗) of Friedl and Vidussi.
-/
import Canon.Manifold3.ConditionStar
import Canon.Manifold3.ConditionStar.Witnesses.Transport
import Canon.Manifold3.ConditionStar.Witnesses.ThickenedTorus
import Canon.Lemmas.CircleFibration.PowerBundle
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Manifold3.FibersOverCircle.Sanity
import Canon.Manifold3.BoundaryTori
import Canon.Manifold.Orientation
import Canon.AlgebraicTopology.BettiNumber.Sanity
import Canon.Algebra.LaurentBreadth.Sanity
import Canon.Manifold3.ThurstonNormOfHom.Sanity
import Canon.Surface.ChiMinus.Sanity
import Canon.TwistedAlexander.Basic.Sanity
import Canon.TwistedAlexander.Basic.Witnesses.Invariance
import Canon.TwistedAlexander.Basic.Witnesses.FibredExceptions
import Canon.TwistedAlexander.Divisibility.Sanity
import Canon.Lemmas.TwistedAlexander.FibredSpine
import Canon.Lemmas.TwistedAlexander.OppositeClass
import Canon.Lemmas.TwistedAlexander.TorusThreeFibred
import Canon.Lemmas.TwistedAlexander.IndexFactor
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for Condition (∗)

Tests for `Manifold3.SatisfiesConditionStar`.

* Wording: the condition holds for one representative of each twisted Alexander polynomial
  exactly when it holds for all of them; for the trivial group it says that the untwisted
  Alexander polynomial is monic of breadth `‖φ‖_T + (1 + b₃) div φ`; on a compact, connected,
  oriented 3-manifold with toroidal boundary, `1 + b₃` is `2` if the manifold is closed and `1`
  if not.
* The theorem behind the condition: a fibred class of a compact, connected, oriented 3-manifold
  with empty or toroidal boundary, other than `S¹ × S²` and `S¹ × D²`, satisfies it.
* Examples: the nonzero multiples of the first winding number on the 3-torus.  There
  `‖φ‖_T = 0` and `b₃ = 1`, the formula reads `deg Δ^α = 2 div φ_α`, and for the reduction
  modulo `2` of the first winding number the polynomial is `(t² - 1)²`, of breadth `4`.  The
  class of the circle coordinate of the thickened torus `S¹ × (S¹ × [0, 1])`, a manifold with
  two boundary tori: there `b₃ = 0` and the formula reads `deg Δ^α = div φ_α`.
* Non-examples: every non-trivial class of the solid torus and of `S¹ × S²`, although they are
  fibred; every space with the group of the knot `5_2` and the class of its abelianisation,
  whose Alexander polynomial `2 t² - 3 t + 2` is not monic.
* The surjections: read for all homomorphisms to finite groups, the condition fails on the
  3-torus, and for every non-trivial class of every space.
* Properties: a class that satisfies the condition has finite Thurston norm, and its twisted
  Alexander polynomials do not vanish; the condition does not depend on the base point and is
  invariant under homeomorphisms.
-/

namespace Manifold3

open scoped LaurentPolynomial Manifold ContDiff

open LaurentPolynomial

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-! ### Wording -/

/-- **Every representative.**  The twisted Alexander polynomial is defined up to units, and the
definition asks for one representative that is monic of the stated breadth.  It comes to the
same to ask this of all representatives: for every surjection `α` onto a finite group, a
twisted Alexander polynomial exists, and each one is monic of breadth
`|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`. -/
theorem satisfiesConditionStar_iff_forall (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    SatisfiesConditionStar φ ↔
      ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
        Function.Surjective α → ∀ Δ : ℤ[T;T⁻¹],
          IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ →
            Δ.IsMonic ∧ WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
              ((Nat.card G * thurstonNormOfHom φ +
                ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
                  (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  constructor
  · intro h G _ _ α hα Δ hΔ
    obtain ⟨Δ₀, hΔ₀, hm, hbr⟩ := h G α hα
    exact ⟨(TwistedAlexanderB.isMonic_iff_of_isTwistedAlexanderPolynomial φ _ 1 hΔ hΔ₀).2 hm,
      by rw [TwistedAlexanderB.breadth_eq_of_isTwistedAlexanderPolynomial φ _ 1 hΔ hΔ₀, hbr]⟩
  · intro h G _ _ α hα
    obtain ⟨Δ, hΔ⟩ := TwistedAlexanderB.exists_isTwistedAlexanderPolynomial φ
      ((Representation.leftRegular ℤ G).comp α) 1
    exact ⟨Δ, hΔ, h G α hα Δ hΔ⟩

/-- **The untwisted polynomial.**  For the trivial group, Condition (∗) is a statement on the
Alexander polynomial of `(N, φ)`, the twisted Alexander polynomial of degree one for the
trivial representation on `ℤ`: it is monic, and its breadth is `‖φ‖_T + (1 + b₃(N)) div φ`. -/
theorem SatisfiesConditionStar.exists_isMonic_breadth_trivial
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : SatisfiesConditionStar φ) :
    ∃ Δ : ℤ[T;T⁻¹],
      IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ (FundamentalGroup N x₀) ℤ) 1 Δ ∧
      Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((thurstonNormOfHom φ + ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
          φ.divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨Δ, hΔ, hm, hbr⟩ := h Unit 1 fun g => ⟨1, Subsingleton.elim _ _⟩
  have hdiv : (φ.comp (1 : FundamentalGroup N x₀ →* Unit).ker.subtype).divisibility =
      φ.divisibility :=
    MonoidHom.divisibility_comp_of_surjective φ _ fun g => ⟨⟨g, Subsingleton.elim _ _⟩, rfl⟩
  rw [Nat.card_unique, Nat.cast_one, one_mul, hdiv] at hbr
  exact ⟨Δ, (TwistedAlexanderB.isTwistedAlexanderPolynomial_leftRegular_iff_trivial_of_unique
    φ 1 1 Δ).1 hΔ, hm, hbr⟩

/-- **On the manifolds of the source.**  Let `N` be a compact, connected, oriented 3-manifold
whose boundary consists of `k` tori.  Then `b₃(N)` is `1` if `N` is closed and `0` if not, and
Condition (∗) says: for every surjection `α` onto a finite group, each twisted Alexander
polynomial is monic, of breadth `|G| ‖φ‖_T + 2 div φ_α` if `N` is closed and
`|G| ‖φ‖_T + div φ_α` if the boundary is not empty. -/
theorem satisfiesConditionStar_iff_of_boundaryTori
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ} (hbd : Nonempty (BoundaryTori N k))
    {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    SatisfiesConditionStar φ ↔
      ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
        Function.Surjective α → ∀ Δ : ℤ[T;T⁻¹],
          IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ →
            Δ.IsMonic ∧ WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
              ((Nat.card G * thurstonNormOfHom φ +
                (((if k = 0 then 2 else 1) *
                  (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨T⟩ := hbd
  have hb : 1 + (AlgebraicTopology.bettiNumber 3 N).toNat = if k = 0 then 2 else 1 := by
    split_ifs with hk
    · subst hk
      rw [toNat_bettiNumber_three_of_boundary_eq_empty o
        (T.iUnion_range.symm.trans (Set.iUnion_of_empty _))]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [toNat_bettiNumber_three_of_boundary_nonempty
        ⟨_, T.range_subset_boundary 0 ⟨(1, 1), rfl⟩⟩]
  rw [satisfiesConditionStar_iff_forall, hb]

/-! ### The theorem behind the condition -/

/-- **Fibred classes satisfy Condition (∗)** (Friedl and Vidussi, Theorem 1.1).  Let `N` be a
compact, connected, oriented 3-manifold whose boundary is the union of `k` tori, homeomorphic
neither to `S¹ × S²` nor to `S¹ × D²`.  Every non-trivial class of `N` that fibers over the
circle satisfies Condition (∗). -/
theorem satisfiesConditionStar_of_fibersOverCircle
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ} (hbd : Nonempty (BoundaryTori N k))
    (hS2 : ¬ Nonempty (N ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hD2 : ¬ Nonempty (N ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1))
    {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    (hfib : FibersOverCircle φ) : SatisfiesConditionStar φ := by
  obtain ⟨f, hf, hsurf, hfφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 hfib
  intro G _ _ α hα
  exact TwistedAlexanderB.isMonic_and_breadth_of_surface_bundle o hbd hS2 hD2 x₀ φ
    hφ f hf hfφ (hsurf (f x₀)) G α hα

/-! ### The 3-torus -/

/-- **The 3-torus.**  Every nonzero multiple of the winding number of the first coordinate, a
class of the 3-torus `S¹ × S¹ × S¹` that fibers over the circle with fibre a union of tori,
satisfies Condition (∗). -/
theorem satisfiesConditionStar_fst_zpow_torusThree (x₀ : Circle × Circle × Circle) {n : ℤ}
    (hn : n ≠ 0) :
    SatisfiesConditionStar
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n) := by
  have := TwistedAlexanderB.locallyPathConnectedSpace_torusThree
  have hfib := fibersOverCircle_fst_zpow Surface.ChiMinusSanity.hasChiMinus_torus x₀ hn
  have hφ := hfib.ne_one
  obtain ⟨f, hf, hsurf, hfφ⟩ := fibersOverCircle_iff_forall_hasChiMinus.1 hfib
  intro G _ _ α hα
  exact TwistedAlexanderB.isMonic_and_breadth_torusThree_of_surface_bundle x₀ _ hφ f
    hf hfφ (hsurf (f x₀)) G α hα

/-- The winding number of the first coordinate of the 3-torus satisfies Condition (∗). -/
theorem satisfiesConditionStar_fst_torusThree :
    SatisfiesConditionStar ((Circle.windingNumber 1).comp
      (FundamentalGroup.map ContinuousMap.fst ((1, 1, 1) : Circle × Circle × Circle))) := by
  have h := satisfiesConditionStar_fst_zpow_torusThree (1, 1, 1) one_ne_zero
  rwa [zpow_one] at h

/-- **The terms of the formula on the 3-torus.**  For the winding number `φ` of the first
coordinate, the Thurston norm is `0`, since `φ` is dual to a torus, the third Betti number is
`1` and `φ` is primitive. -/
theorem thurstonNormOfHom_bettiNumber_divisibility_fst_torusThree :
    thurstonNormOfHom ((Circle.windingNumber 1).comp
        (FundamentalGroup.map ContinuousMap.fst ((1, 1, 1) : Circle × Circle × Circle))) = 0 ∧
      (AlgebraicTopology.bettiNumber 3 (Circle × Circle × Circle)).toNat = 1 ∧
      ((Circle.windingNumber 1).comp (FundamentalGroup.map ContinuousMap.fst
        ((1, 1, 1) : Circle × Circle × Circle))).divisibility = 1 := by
  rw [TwistedAlexanderB.windingNumber_comp_map_fst_torusThree]
  exact ⟨TwistedAlexanderB.thurstonNormOfHom_torusThreeClass_one,
    TwistedAlexanderB.toNat_bettiNumber_three_torusThree,
    TwistedAlexanderB.divisibility_torusThreeClass_one⟩

/-- **The formula on the 3-torus.**  For the winding number `φ` of the first coordinate and a
surjection `α` onto a finite group, every twisted Alexander polynomial has breadth
`2 div φ_α`: the value `|G| · 0 + (1 + 1) div φ_α` of the formula of Condition (∗). -/
theorem breadth_eq_two_mul_divisibility_fst_torusThree (G : Type) [Group G] [Finite G]
    (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* G)
    (hα : Function.Surjective α) (Δ : ℤ[T;T⁻¹])
    (hΔ : IsTwistedAlexanderPolynomial ((Circle.windingNumber 1).comp
      (FundamentalGroup.map ContinuousMap.fst ((1, 1, 1) : Circle × Circle × Circle)))
      ((Representation.leftRegular ℤ G).comp α) 1 Δ) :
    Δ.breadth = ((2 * (((Circle.windingNumber 1).comp (FundamentalGroup.map ContinuousMap.fst
      ((1, 1, 1) : Circle × Circle × Circle))).comp α.ker.subtype).divisibility : ℕ) :
        WithBot ℕ) := by
  rw [TwistedAlexanderB.windingNumber_comp_map_fst_torusThree] at hΔ ⊢
  exact TwistedAlexanderB.breadth_eq_of_isTwistedAlexanderPolynomial_torusThree G α hα Δ hΔ

/-- **A twisted value on the 3-torus.**  Let `φ` be the winding number of the first coordinate
and `α` its reduction modulo `2`, a surjection onto a group of order two.  The restriction of
`φ` to the kernel of `α` has divisibility `2`, and the twisted Alexander polynomial is
`(t² - 1)²`, of breadth `4 = 2 · 0 + (1 + 1) · 2`. -/
theorem isTwistedAlexanderPolynomial_fst_torusThree_zmod_two
    (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative (ZMod 2))
    (hα : ∀ g, α g = Multiplicative.ofAdd (((Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g)).toAdd : ℤ) : ZMod 2)) :
    Function.Surjective α ∧
      (((Circle.windingNumber 1).comp (FundamentalGroup.map ContinuousMap.fst
        ((1, 1, 1) : Circle × Circle × Circle))).comp α.ker.subtype).divisibility = 2 ∧
      IsTwistedAlexanderPolynomial ((Circle.windingNumber 1).comp
        (FundamentalGroup.map ContinuousMap.fst ((1, 1, 1) : Circle × Circle × Circle)))
        ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp α) 1 ((T 2 - 1) ^ 2) ∧
      ((T 2 - 1 : ℤ[T;T⁻¹]) ^ 2).breadth = ((4 : ℕ) : WithBot ℕ) := by
  have hφ := TwistedAlexanderB.windingNumber_comp_map_fst_torusThree
  obtain ⟨hsurj, hdiv⟩ :=
    TwistedAlexanderB.surjective_and_divisibility_of_reduction_torusThree α fun g => by
      rw [hα, TwistedAlexanderB.torusThreeClass_apply, zpow_one]
  have hΔ := (TwistedAlexanderB.not_isTwistedAlexanderPolynomial_threeTorus_zmod_two
    (TwistedAlexanderB.torusThreeClass 1) α
    (fun g => TwistedAlexanderB.torusThreeClass_apply 1 g) hα).1
  rw [hφ]
  refine ⟨hsurj, hdiv, hΔ, ?_⟩
  rw [TwistedAlexanderB.breadth_eq_of_isTwistedAlexanderPolynomial_torusThree _ α hsurj _ hΔ,
    hdiv]

/-! ### The thickened torus -/

/-- **The thickened torus.**  The class of the circle coordinate of the thickened torus
`S¹ × (S¹ × [0, 1])`, a compact, connected, oriented 3-manifold with two boundary tori,
satisfies Condition (∗): it is fibred, with fibre an annulus. -/
theorem satisfiesConditionStar_angle_thickenedTorus
    (x₀ : CircleProd ThickenedTorus.AnnulusOverHalfSpace) :
    SatisfiesConditionStar ((Circle.windingNumber (CircleProd.angle x₀)).comp
      (FundamentalGroup.map (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd ThickenedTorus.AnnulusOverHalfSpace, Circle)) x₀)) := by
  have hfib := fibersOverCircle_angle_thickenedTorus x₀
  have : LocallyPathConnectedSpace (CircleProd ThickenedTorus.AnnulusOverHalfSpace) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  have : PathConnectedSpace (CircleProd ThickenedTorus.AnnulusOverHalfSpace) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hS2 : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hD2 : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact satisfiesConditionStar_of_fibersOverCircle
    (CircleProd.orientation (Manifold.EuclideanProdOverHalfSpace.orientation Manifold.torusCoord
      Manifold.torusCoord_inr_zero (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))))
    nonempty_boundaryTori_thickenedTorus
    (not_nonempty_homeomorph_thickenedTorus_circle_prod _)
    (not_nonempty_homeomorph_thickenedTorus_circle_prod _) hfib.ne_one hfib

/-- **The formula on the thickened torus.**  For the class `φ` of the circle coordinate,
`‖φ‖_T = 0`, and `b₃ = 0` since the boundary is not empty.  So for every surjection `α` onto a
finite group each twisted Alexander polynomial has breadth `div φ_α`, half of the value on the
closed 3-torus. -/
theorem breadth_eq_divisibility_angle_thickenedTorus
    (x₀ : CircleProd ThickenedTorus.AnnulusOverHalfSpace) (G : Type) [Group G] [Finite G]
    (α : FundamentalGroup (CircleProd ThickenedTorus.AnnulusOverHalfSpace) x₀ →* G)
    (hα : Function.Surjective α) (Δ : ℤ[T;T⁻¹])
    (hΔ : IsTwistedAlexanderPolynomial ((Circle.windingNumber (CircleProd.angle x₀)).comp
      (FundamentalGroup.map (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd ThickenedTorus.AnnulusOverHalfSpace, Circle)) x₀))
      ((Representation.leftRegular ℤ G).comp α) 1 Δ) :
    Δ.breadth = (((((Circle.windingNumber (CircleProd.angle x₀)).comp
      (FundamentalGroup.map (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd ThickenedTorus.AnnulusOverHalfSpace, Circle)) x₀)).comp
          α.ker.subtype).divisibility : ℕ) : WithBot ℕ) := by
  have h := ((satisfiesConditionStar_iff_forall _).1
    (satisfiesConditionStar_angle_thickenedTorus x₀) G α hα Δ hΔ).2
  rw [thurstonNormOfHom_angle_thickenedTorus, toNat_bettiNumber_three_thickenedTorus, mul_zero,
    zero_add, add_zero, one_mul] at h
  exact WithBot.map_injective Nat.cast_injective h

/-! ### Classes that do not satisfy the condition -/

/-- **The solid torus.**  No non-trivial class of the solid torus `S¹ × D²` satisfies Condition
(∗), although each of them is fibred: the twisted Alexander polynomials are units, of breadth
`0`, and `(1 + b₃) div φ_α` is positive. -/
theorem not_satisfiesConditionStar_solidTorus {x₀ : Circle × Metric.closedBall (0 : ℂ) 1}
    (φ : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* Multiplicative ℤ)
    (hφ : φ ≠ 1) : ¬ SatisfiesConditionStar φ := by
  intro h
  obtain ⟨Δ, hΔ⟩ := h Unit 1 fun g => ⟨1, Subsingleton.elim _ _⟩
  exact (TwistedAlexanderB.fibersOverCircle_and_not_exists_isMonic_breadth_solidTorus φ hφ).2
    Unit 1 _ _ ⟨Δ, hΔ⟩

/-- **The product `S¹ × S²`.**  No non-trivial class of `S¹ × S²` satisfies Condition (∗),
although each of them is fibred. -/
theorem not_satisfiesConditionStar_circle_prod_sphere_two
    {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
      Multiplicative ℤ)
    (hφ : φ ≠ 1) : ¬ SatisfiesConditionStar φ := by
  intro h
  obtain ⟨Δ, hΔ⟩ := h Unit 1 fun g => ⟨1, Subsingleton.elim _ _⟩
  exact (TwistedAlexanderB.fibersOverCircle_and_not_exists_isMonic_breadth_circle_prod_sphere_two
    φ hφ).2 Unit 1 _ _ ⟨Δ, hΔ⟩

/-- **The knot `5_2`**, which is not fibred.  Let `e` be an isomorphism of `π₁(N, x₀)` with the
group `⟨a, b | w a = b w⟩`, `w = a b a⁻¹ b⁻¹ a b`, of that knot, and let `φ` send both
generators to `1`.  Then `(N, φ)` does not satisfy Condition (∗): its Alexander polynomial
`2 t² - 3 t + 2` is not monic. -/
theorem not_satisfiesConditionStar_fiveTwo (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (e : FundamentalGroup N x₀ ≃* PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))))
    (hφ : ∀ i, φ (e.symm (PresentedGroup.of i)) = Multiplicative.ofAdd 1) :
    ¬ SatisfiesConditionStar φ := by
  intro h
  obtain ⟨Δ, hΔ, hm, -⟩ := h.exists_isMonic_breadth_trivial
  exact TwistedAlexanderB.not_isMonic_of_isTwistedAlexanderPolynomial_fiveTwo φ e hφ Δ hΔ hm

/-! ### The surjections -/

/-- **All homomorphisms.**  Read for all homomorphisms to finite groups instead of the
surjections, the condition fails for every non-trivial class of every space, whatever numbers
stand for the Thurston norm and for the third Betti number: the trivial homomorphism to a group
of order two has the square of the untwisted polynomial. -/
theorem not_forall_hom_exists_isMonic_breadth
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1) (n : ℕ∞) (b : ℕ) :
    ¬ ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
      ∃ Δ : ℤ[T;T⁻¹],
        IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
        Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * n + ((1 + b) * (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) :
            WithBot ℕ∞) := by
  exact TwistedAlexanderB.not_forall_hom_exists_isMonic_breadth φ hφ n b

/-- **The surjections matter on the 3-torus.**  The winding number of the first coordinate of
the 3-torus satisfies Condition (∗), and the same statement for all homomorphisms to finite
groups fails for it. -/
theorem satisfiesConditionStar_fst_torusThree_and_not_forall_hom :
    SatisfiesConditionStar ((Circle.windingNumber 1).comp
        (FundamentalGroup.map ContinuousMap.fst ((1, 1, 1) : Circle × Circle × Circle))) ∧
      ¬ ∀ (G : Type) [Group G] [Finite G]
        (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* G),
        ∃ Δ : ℤ[T;T⁻¹],
          IsTwistedAlexanderPolynomial ((Circle.windingNumber 1).comp
            (FundamentalGroup.map ContinuousMap.fst ((1, 1, 1) : Circle × Circle × Circle)))
            ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
            ((Nat.card G * thurstonNormOfHom ((Circle.windingNumber 1).comp
                (FundamentalGroup.map ContinuousMap.fst
                  ((1, 1, 1) : Circle × Circle × Circle))) +
              ((1 + (AlgebraicTopology.bettiNumber 3 (Circle × Circle × Circle)).toNat) *
                (((Circle.windingNumber 1).comp (FundamentalGroup.map ContinuousMap.fst
                  ((1, 1, 1) : Circle × Circle × Circle))).comp
                    α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  refine ⟨satisfiesConditionStar_fst_torusThree, ?_⟩
  refine not_forall_hom_exists_isMonic_breadth _ ?_ _ _
  rw [TwistedAlexanderB.windingNumber_comp_map_fst_torusThree]
  exact TwistedAlexanderB.torusThreeClass_one_ne_one

/-! ### Properties -/

/-- A class that satisfies Condition (∗) has finite Thurston norm: some surface is dual to
it. -/
theorem SatisfiesConditionStar.thurstonNormOfHom_ne_top
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : SatisfiesConditionStar φ) :
    thurstonNormOfHom φ ≠ ⊤ := by
  obtain ⟨Δ, -, hm, hbr⟩ := h.exists_isMonic_breadth_trivial
  have hΔ0 : Δ ≠ 0 := fun h0 => not_isMonic_zero (h0 ▸ hm)
  obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.1 (mt breadth_eq_bot_iff.1 hΔ0)
  intro htop
  rw [← hc, htop, top_add] at hbr
  exact ENat.natCast_ne_top c (WithBot.coe_injective hbr)

/-- If `(N, φ)` satisfies Condition (∗), no twisted Alexander polynomial of a surjection onto a
finite group vanishes. -/
theorem SatisfiesConditionStar.ne_zero {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : SatisfiesConditionStar φ) {G : Type} [Group G] [Finite G]
    (α : FundamentalGroup N x₀ →* G) (hα : Function.Surjective α) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ) :
    Δ ≠ 0 := fun h0 =>
  not_isMonic_zero (h0 ▸ ((satisfiesConditionStar_iff_forall φ).1 h G α hα Δ hΔ).1)

/-- **Invariance under homeomorphisms.**  For a homeomorphism `h : N ≃ₜ N'` and a class `φ` of
`N'`, the pull-back of `φ` to `N` satisfies Condition (∗) exactly when `φ` does. -/
theorem satisfiesConditionStar_comp_homeomorph_iff {N' : Type} [TopologicalSpace N']
    (h : N ≃ₜ N') (x₀ : N) (φ : FundamentalGroup N' (h x₀) →* Multiplicative ℤ) :
    SatisfiesConditionStar (φ.comp (FundamentalGroup.map (h : C(N, N')) x₀)) ↔
      SatisfiesConditionStar φ :=
  satisfiesConditionStar_comp_iff_of_bijective _ (FundamentalGroup.map_homeomorph_bijective h x₀)
    φ (fun G _ α Δ =>
      TwistedAlexanderB.isTwistedAlexanderPolynomial_comp_map_homeomorph_iff h x₀ φ
        ((Representation.leftRegular ℤ G).comp α) 1 Δ)
    (thurstonNormOfHom_comp_homeomorph h x₀ φ)
    (AlgebraicTopology.BettiNumberSanity.eq_of_homeomorph 3 h)

/-- **Independence of the base point.**  A class at the base point `x₁` satisfies Condition (∗)
exactly when the class that corresponds to it at `x₀`, along any path from `x₀` to `x₁`,
does. -/
theorem satisfiesConditionStar_comp_mulEquivOfPath_iff {x₁ : N} (p : Path x₀ x₁)
    (φ : FundamentalGroup N x₁ →* Multiplicative ℤ) :
    SatisfiesConditionStar
        (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) ↔
      SatisfiesConditionStar φ :=
  satisfiesConditionStar_comp_iff_of_bijective _
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).bijective φ
    (fun G _ α Δ => TwistedAlexanderB.isTwistedAlexanderPolynomial_comp_mulEquivOfPath_iff p φ
      ((Representation.leftRegular ℤ G).comp α) 1 Δ)
    (thurstonNormOfHom_comp_mulEquivOfPath p φ) rfl

end Manifold3
