import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Covering.Quotient

/-!
# The orbits of the roots of unity

The circle acts on the orbits of the `k`-th roots of unity in a space `P` on which it acts: a number
turns an orbit as its `k`-th roots turn the points.  If `P` is the circle bundle of a line bundle,
the orbits are the circle bundle of its `k`-th power.  Here `k` is an integer other than `0`.

## Main definitions

* `Supplements.RootOrbits k P`: the orbits, with the action of the circle.

## Main results

* `Supplements.RootOrbits.zpow_smul_mk`: the action.
* `Supplements.RootOrbits.isCoveringMap_mk`: the map to the orbits of a free action is a covering.
-/

open Function Topology

noncomputable section

namespace Supplements

/-- The `k`-th roots of unity. -/
abbrev circleRoots (k : ℤ) : Subgroup Circle :=
  (zpowGroupHom k).ker

/-- The orbits of the `k`-th roots of unity in a space on which the circle acts. -/
def RootOrbits (k : ℤ) (P : Type) [MulAction Circle P] : Type :=
  MulAction.orbitRel.Quotient (circleRoots k) P

namespace RootOrbits

section Roots

variable (k : ℤ) [NeZero k]

instance finite_circleRoots : Finite (circleRoots k) := by
  refine Set.Finite.to_subtype (Set.Finite.of_finite_image (f := ((↑) : Circle → ℂ))
    ((Polynomial.nthRoots k.natAbs (1 : ℂ)).toFinset.finite_toSet.subset ?_)
    Subtype.val_injective.injOn)
  rintro _ ⟨c, hc, rfl⟩
  have h : c ^ k.natAbs = 1 := pow_natAbs_eq_one.2 hc
  rw [Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_nthRoots (Int.natAbs_pos.2 (NeZero.ne k)), ← Circle.coe_pow, h, Circle.coe_one]

theorem exp_div_zpow (t : ℝ) : Circle.exp (t / k) ^ k = Circle.exp t := by
  rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 (NeZero.ne k))]

theorem exists_zpow_eq (c : Circle) : ∃ a : Circle, a ^ k = c :=
  ⟨Circle.exp (Complex.arg c / k), (exp_div_zpow k _).trans (Circle.exp_arg c)⟩

/-- A `k`-th root. -/
def root (c : Circle) : Circle :=
  (exists_zpow_eq k c).choose

theorem root_zpow (c : Circle) : root k c ^ k = c :=
  (exists_zpow_eq k c).choose_spec

end Roots

variable (k : ℤ) {P : Type} [MulAction Circle P]

/-- The orbit of a point. -/
def mk (p : P) : RootOrbits k P :=
  Quotient.mk _ p

theorem mk_surjective : Surjective (mk k : P → RootOrbits k P) :=
  Quotient.mk_surjective

theorem mk_eq_iff {p q : P} : mk k p = mk k q ↔ ∃ c : Circle, c ^ k = 1 ∧ c • q = p :=
  Quotient.eq''.trans ⟨fun ⟨c, h⟩ => ⟨c.1, c.2, h⟩, fun ⟨c, h, h'⟩ => ⟨⟨c, h⟩, h'⟩⟩

theorem smul_eq_smul {a b : Circle} (h : a ^ k = b ^ k) (p : P) : mk k (a • p) = mk k (b • p) :=
  (mk_eq_iff k).2 ⟨a / b, by rw [div_zpow, h, div_self'], by rw [smul_smul, div_mul_cancel]⟩

section Continuous

variable [TopologicalSpace P]

instance : TopologicalSpace (RootOrbits k P) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient (circleRoots k) P))

instance [CompactSpace P] : CompactSpace (RootOrbits k P) :=
  inferInstanceAs (CompactSpace (MulAction.orbitRel.Quotient (circleRoots k) P))

theorem continuous_mk : Continuous (mk k : P → RootOrbits k P) :=
  continuous_quotient_mk'

end Continuous

variable [NeZero k]

/-- A number turns an orbit as its `k`-th roots turn the points. -/
instance : SMul Circle (RootOrbits k P) where
  smul c := Quotient.map' (root k c • ·) fun p q h => by
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, smul_comm _ _ _⟩

theorem zpow_smul_mk (c : Circle) (p : P) : c ^ k • mk k p = mk k (c • p) :=
  smul_eq_smul k (root_zpow k _) p

instance : MulAction Circle (RootOrbits k P) where
  one_smul x := by
    obtain ⟨p, rfl⟩ := mk_surjective k x
    rw [← one_zpow k, zpow_smul_mk, one_smul]
  mul_smul a b x := by
    obtain ⟨p, rfl⟩ := mk_surjective k x
    rw [← root_zpow k a, ← root_zpow k b, ← mul_zpow, zpow_smul_mk, zpow_smul_mk, zpow_smul_mk,
      mul_smul]

/-- The action on the orbits of a free action is free. -/
theorem eq_one_of_smul_eq (h : ∀ (c : Circle) (p : P), c • p = p → c = 1) (c : Circle)
    (x : RootOrbits k P) (hx : c • x = x) : c = 1 := by
  obtain ⟨p, rfl⟩ := mk_surjective k x
  rw [← root_zpow k c, zpow_smul_mk] at hx
  obtain ⟨a, ha, ha'⟩ := (mk_eq_iff k).1 hx
  have h1 : a⁻¹ * root k c = 1 := h _ p (by rw [mul_smul, ← ha', inv_smul_smul])
  rw [← root_zpow k c, ← inv_mul_eq_one.1 h1, ha]

variable [TopologicalSpace P] [ContinuousSMul Circle P] [T2Space P]

instance [LocallyCompactSpace P] : T2Space (RootOrbits k P) :=
  inferInstanceAs (T2Space (MulAction.orbitRel.Quotient (circleRoots k) P))

instance [CompactSpace P] : ContinuousSMul Circle (RootOrbits k P) := by
  have h1 : Continuous fun q : Circle × P => (q.1 ^ k, mk k q.2) := by
    have := continuous_mk k (P := P)
    fun_prop
  have h2 : IsQuotientMap fun q : Circle × P => (q.1 ^ k, mk k q.2) := by
    refine h1.isClosedMap.isQuotientMap h1 fun q => ?_
    obtain ⟨p, hp⟩ := mk_surjective k q.2
    exact ⟨(root k q.1, p), Prod.ext (root_zpow k _) hp⟩
  refine ⟨h2.continuous_iff.2 ?_⟩
  exact ((continuous_mk k).comp continuous_smul).congr fun q => (zpow_smul_mk k _ _).symm

/-- The map to the orbits of a free action is a covering. -/
theorem isCoveringMap_mk [LocallyCompactSpace P]
    (h : ∀ (c : Circle) (p : P), c • p = p → c = 1) :
    IsCoveringMap (mk k : P → RootOrbits k P) := by
  have : IsCancelSMul (circleRoots k) P := ⟨fun a b p h' => Subtype.ext <| by
    have h1 : (b.1⁻¹ * a.1) • p = p := by
      rw [mul_smul, inv_smul_eq_iff]
      exact h'
    exact (inv_mul_eq_one.1 (h _ _ h1)).symm⟩
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := circleRoots k)
    (E := P)).isCoveringMap

end RootOrbits

end Supplements
