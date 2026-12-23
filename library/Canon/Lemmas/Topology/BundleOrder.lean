import Canon.Lemmas.Topology.CircleDoubleCover
import Canon.Topology.BundleOrder

/-!
# Bundles of order `n` over a closed oriented manifold

## Main results

* `IsPrincipalBundle.isOfOrder_iff_exists`: a bundle is of order `n` exactly when `n` is positive
  and `n • c = 0` for an obstruction class `c` of the bundle.
* `IsPrincipalBundle.IsObstructionClass.isOfOrder_iff`: a bundle with obstruction class `c` is of
  order `n` exactly when `n` is positive and `n • c = 0`; equivalently, when `n` is a positive
  multiple of the additive order of `c` (`isOfOrder_iff_addOrderOf_dvd`).
* `IsPrincipalBundle.IsClassifyingMap.isOfOrder_iff_exists_boundary`: a bundle is of order `n`
  exactly when `n` copies of the image of a fundamental cycle under a classifying map bound a
  singular chain of the classifying space.
* `IsPrincipalBundle.isOfOrder_one_iff`: the bundles of order one are those whose obstruction
  class vanishes.
* `IsPrincipalBundle.IsOfOrder.of_dvd`, `IsPrincipalBundle.IsOfOrder.gcd`: the orders of a bundle
  are closed under positive multiples and greatest common divisors.
* `IsPrincipalBundle.IsOfOrder.of_isUniversalPrincipalBundle`: the orders of a bundle do not
  depend on the universal bundle.
* `IsPrincipalBundle.not_isOfOrder_of_isUniversalPrincipalBundle`,
  `IsPrincipalBundle.not_isOfOrder_point`: a universal bundle over a non-empty manifold of
  positive dimension, and a bundle over the positive point, are of no order.
* `IsPrincipalBundle.exists_isOfOrder_of_isTorsion`: when `H_m(BG; ℤ)` is a torsion group, every
  bundle over a manifold of dimension `m` has an order; for a finite discrete group and `m = 1`
  the number of elements of the group is one (`IsPrincipalBundle.isOfOrder_card_of_finite`).
* `Manifold.FlatTorus.isOfOrder_doubleHom_iff`: the orders of the double covering of the circle
  are the positive even numbers.
-/

open CategoryTheory AlgebraicTopology

namespace IsPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}
  {m : ℕ} {M : BordismB.ClosedOrientedManifold m} {P : Type*} [TopologicalSpace P]
  [MulAction G P] {p : P → M.carrier} {n : ℕ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of BG)}

/-- A bundle is of order `n` exactly when `n` is positive and `n • c = 0` for an obstruction
class `c` of the bundle: only a principal bundle has an obstruction class, and only with respect
to a universal principal bundle. -/
theorem isOfOrder_iff_exists :
    IsOfOrder G π M p n ↔ 0 < n ∧ ∃ c, IsObstructionClass G π M p c ∧ n • c = 0 :=
  ⟨fun h => h.2.2, fun ⟨hn, c, hc, h0⟩ =>
    have ⟨_, hγ, _⟩ := hc
    ⟨hγ.1, hγ.2.1, hn, c, hc, h0⟩⟩

/-- A bundle with obstruction class `c` is of order `n` exactly when `n` is positive and
`n • c = 0`. -/
theorem IsObstructionClass.isOfOrder_iff (h : IsObstructionClass G π M p c) :
    IsOfOrder G π M p n ↔ 0 < n ∧ n • c = 0 :=
  isOfOrder_iff_exists.trans
    ⟨fun ⟨hn, _, hc', h0⟩ => ⟨hn, (h.eq hc') ▸ h0⟩, fun ⟨hn, h0⟩ => ⟨hn, c, h, h0⟩⟩

/-- A bundle with obstruction class `c` is of order `n` exactly when `n` is a positive multiple
of the additive order of `c`. -/
theorem IsObstructionClass.isOfOrder_iff_addOrderOf_dvd (h : IsObstructionClass G π M p c) :
    IsOfOrder G π M p n ↔ 0 < n ∧ addOrderOf c ∣ n := by
  rw [h.isOfOrder_iff, addOrderOf_dvd_iff_nsmul_eq_zero]

/-- **A bundle is of order `n` exactly when `n` copies of the image of a fundamental cycle under
a classifying map bound a singular chain of the classifying space.** -/
theorem IsClassifyingMap.isOfOrder_iff_exists_boundary {γ : C(M.carrier, BG)}
    (hγ : IsClassifyingMap G π p γ) {z : singularChain M.carrier m}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    IsOfOrder G π M p n ↔ 0 < n ∧ ∃ b : singularChain BG (m + 1),
      singularChainBoundary BG (m + 1) b = n • singularChainPush m γ z := by
  have h := IsObstructionClass.of_isClassifyingMap (M := M) hγ
  rw [h.isOfOrder_iff, h.nsmul_eq_zero_iff hγ hz]

/-- The bundles of order one are those whose obstruction class vanishes. -/
theorem isOfOrder_one_iff : IsOfOrder G π M p 1 ↔ IsObstructionClass G π M p 0 :=
  isOfOrder_iff_exists.trans ⟨fun ⟨_, c, hc, h0⟩ => ((one_nsmul c).symm.trans h0) ▸ hc,
    fun h => ⟨one_pos, 0, h, nsmul_zero 1⟩⟩

namespace IsOfOrder

/-- An order of a bundle is positive. -/
protected theorem pos (h : IsOfOrder G π M p n) : 0 < n :=
  h.2.2.1

/-- Orders are taken with respect to a universal principal bundle. -/
theorem isUniversalPrincipalBundle (h : IsOfOrder G π M p n) : IsUniversalPrincipalBundle G π :=
  h.1

/-- Only a principal bundle has an order. -/
theorem isPrincipalBundle (h : IsOfOrder G π M p n) : IsPrincipalBundle G p :=
  h.2.1

/-- A bundle of order `n` is of order `k` for every positive multiple `k` of `n`. -/
theorem of_dvd (h : IsOfOrder G π M p n) {k : ℕ} (hk : 0 < k) (hnk : n ∣ k) :
    IsOfOrder G π M p k := by
  obtain ⟨hπ, hp, -, c, hc, h0⟩ := h
  obtain ⟨j, rfl⟩ := hnk
  exact ⟨hπ, hp, hk, c, hc, by rw [mul_comm, mul_nsmul', h0, nsmul_zero]⟩

/-- A bundle of the orders `n` and `k` is of the order `gcd n k`. -/
theorem gcd (h : IsOfOrder G π M p n) {k : ℕ} (hk : IsOfOrder G π M p k) :
    IsOfOrder G π M p (Nat.gcd n k) := by
  obtain ⟨hπ, hp, hn, c, hc, h0⟩ := h
  have h1 := (hc.isOfOrder_iff.1 hk).2
  refine ⟨hπ, hp, Nat.gcd_pos_of_pos_left k hn, c, hc, ?_⟩
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at h0 h1 ⊢
  exact Nat.dvd_gcd h0 h1

/-- A bundle of order `n` with respect to one universal bundle is of order `n` with respect to
every universal bundle of the group. -/
theorem of_isUniversalPrincipalBundle (h : IsOfOrder G π M p n) {EG' : Type*} {BG' : Type}
    [TopologicalSpace EG'] [TopologicalSpace BG'] [MulAction G EG'] {π' : EG' → BG'}
    (hπ' : IsUniversalPrincipalBundle G π') : IsOfOrder G π' M p n := by
  obtain ⟨β, hβ⟩ := hπ'.exists_isClassifyingMap_of_isUniversalPrincipalBundle
    h.isUniversalPrincipalBundle
  obtain ⟨-, -, hn, c, hc, h0⟩ := h
  exact isOfOrder_iff_exists.2 ⟨hn, _, hc.map hβ, by rw [← map_nsmul, h0, map_zero]⟩

/-- A bundle isomorphic to a bundle of order `n` is of order `n`. -/
theorem of_homeomorph (h : IsOfOrder G π M p n) {P' : Type*} [TopologicalSpace P']
    [MulAction G P'] {p' : P' → M.carrier} (hp' : IsPrincipalBundle G p') (Φ : P' ≃ₜ P)
    (hΦ : ∀ (g : G) (e : P'), Φ (g • e) = g • Φ e) (hpΦ : ∀ e : P', p (Φ e) = p' e) :
    IsOfOrder G π M p' n := by
  obtain ⟨hπ, -, hn, c, hc, h0⟩ := h
  exact ⟨hπ, hp', hn, c, hc.of_homeomorph hp' Φ hΦ hpΦ, h0⟩

end IsOfOrder

/-- Reversing the orientation of the manifold does not change the orders of a bundle. -/
theorem isOfOrder_reverse_iff : IsOfOrder G π M.reverse p n ↔ IsOfOrder G π M p n := by
  constructor
  · rintro ⟨hπ, hp, hn, c, hc, h0⟩
    exact ⟨hπ, hp, hn, -c, IsObstructionClass.reverse_iff.1 hc, by
      rw [neg_nsmul, h0, neg_zero]⟩
  · rintro ⟨hπ, hp, hn, c, hc, h0⟩
    exact ⟨hπ, hp, hn, -c, IsObstructionClass.reverse_iff.2 (by rwa [neg_neg]), by
      rw [neg_nsmul, h0, neg_zero]⟩

/-- A trivial bundle over a manifold of positive dimension is of order one: a trivial bundle is
one whose total space has a continuous map to the group that carries the action of `g` to left
multiplication by `g`. -/
theorem isOfOrder_one_of_smul (hπ : IsUniversalPrincipalBundle G π) (hp : IsPrincipalBundle G p)
    (τ : C(P, G)) (hτ : ∀ (g : G) (e : P), τ (g • e) = g * τ e) (hm : m ≠ 0) :
    IsOfOrder G π M p 1 := by
  obtain ⟨c, hc⟩ := hπ.exists_isObstructionClass (M := M) hp
  exact isOfOrder_one_iff.2 ((hc.eq_zero_of_smul τ hτ hm) ▸ hc)

/-- When the homology group `H_m(BG; ℤ)` is a torsion group, every principal bundle over a
closed oriented manifold of dimension `m` is of some order. -/
theorem exists_isOfOrder_of_isTorsion (hπ : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p)
    (hT : IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of BG))) :
    ∃ n, IsOfOrder G π M p n := by
  obtain ⟨c, hc⟩ := hπ.exists_isObstructionClass (M := M) hp
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hT c)
  exact ⟨n, hπ, hp, hn, c, hc, h0⟩

/-- A universal principal bundle over a non-empty closed oriented manifold of positive dimension
is of no order. -/
theorem not_isOfOrder_of_isUniversalPrincipalBundle {d : ℕ}
    {M : BordismB.ClosedOrientedManifold (d + 1)} [Nonempty M.carrier] {P : Type*}
    [TopologicalSpace P] [MulAction G P] {p : P → M.carrier}
    (hp : IsUniversalPrincipalBundle G p) (n : ℕ) : ¬ IsOfOrder G π M p n := by
  rintro ⟨-, -, hn, c, hc, h0⟩
  exact hc.nsmul_ne_zero_of_isUniversalPrincipalBundle hp hn.ne' h0

/-- A principal bundle over the positive point is of no order. -/
theorem not_isOfOrder_point {P : Type*} [TopologicalSpace P] [MulAction G P]
    {p : P → BordismB.point.carrier} (n : ℕ) : ¬ IsOfOrder G π BordismB.point p n := by
  rintro ⟨-, -, hn, c, hc, h0⟩
  exact hc.nsmul_ne_zero_of_point hn.ne' h0

end IsPrincipalBundle

namespace IsUniversalPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}

/-- For a discrete group `G`, the first integral homology group of the classifying space is
annihilated by the number of elements of the group: it is the abelianised fundamental group of
the classifying space, and the fundamental group is the opposite of `G`. -/
theorem card_nsmul_homology_one_eq_zero [DiscreteTopology G]
    (hπ : IsUniversalPrincipalBundle G π)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)) :
    Nat.card G • c = 0 := by
  have hcov := (IsPrincipalBundle.of_isUniversalPrincipalBundle hπ).isQuotientCoveringMap
  have : ContractibleSpace EG := hπ.2.2.2.2
  have : PathConnectedSpace BG := hcov.surjective.pathConnectedSpace hcov.continuous
  obtain ⟨e⟩ : Nonempty EG := inferInstance
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) (π e) c
  induction a using Additive.rec with | ofMul q =>
  have hq : q ^ Nat.card G = 1 := by
    refine hcov.fundamentalGroupToMulOpposite_injective ⟨e, rfl⟩ (MulOpposite.unop_injective ?_)
    rw [map_pow, map_one, MulOpposite.unop_pow, pow_card_eq_one', MulOpposite.unop_one]
  rw [← map_nsmul, ← ofMul_pow, hq, ofMul_one, map_zero]

end IsUniversalPrincipalBundle

namespace IsPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : Type*}
  {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}

/-- **For a finite discrete group, every principal bundle over a closed oriented manifold of
dimension one is of the order of the group**: the first homology of the classifying space is a
torsion group. -/
theorem isOfOrder_card_of_finite [DiscreteTopology G] [Finite G]
    (hπ : IsUniversalPrincipalBundle G π) {M : BordismB.ClosedOrientedManifold 1} {P : Type*}
    [TopologicalSpace P] [MulAction G P] {p : P → M.carrier} (hp : IsPrincipalBundle G p) :
    IsOfOrder G π M p (Nat.card G) := by
  obtain ⟨c, hc⟩ := hπ.exists_isObstructionClass (M := M) hp
  exact ⟨hπ, hp, Nat.card_pos, c, hc, hπ.card_nsmul_homology_one_eq_zero c⟩

end IsPrincipalBundle

namespace Manifold.FlatTorus

/-- **The double covering of the circle is of order `n` exactly when `n` is a positive even
number**: its obstruction class has order two. -/
theorem isOfOrder_doubleHom_iff {EG : Type*} {BG : Type} [TopologicalSpace EG]
    [TopologicalSpace BG] [MulAction (Multiplicative doubleHom.ker) EG] {π : EG → BG}
    (hπ : IsUniversalPrincipalBundle (Multiplicative doubleHom.ker) π) {n : ℕ} :
    IsPrincipalBundle.IsOfOrder (Multiplicative doubleHom.ker) π
      (⟨FlatTorus 1, orientation 1⟩ : BordismB.ClosedOrientedManifold 1) (⇑doubleHom) n ↔
      0 < n ∧ 2 ∣ n := by
  obtain ⟨c, hc⟩ := hπ.exists_isObstructionClass
    (M := ⟨FlatTorus 1, orientation 1⟩) isPrincipalBundle_doubleHom
  rw [hc.isOfOrder_iff_addOrderOf_dvd, addOrderOf_eq_two_of_isObstructionClass_doubleHom hc]

end Manifold.FlatTorus
