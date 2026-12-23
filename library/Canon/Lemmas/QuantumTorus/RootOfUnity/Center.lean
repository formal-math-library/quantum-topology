/-
The centre of a quantum torus and a basis of the quantum torus over its centre.
-/
import Canon.Lemmas.Skein.QuantumTorusCentralGenerators
import Canon.Lemmas.RingTheory.RankOverCenter
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# A quantum torus over its centre

Let `T = Skein.QuantumTorus R q ω` be the quantum torus of an additive commutative group `Λ` with a
biadditive integer form `ω`, over a commutative domain `R` with a unit `q`.  Two generators
commute up to the scalar `q ^ (ω a b - ω b a)`.  The exponents `a` for which this scalar is `1`
for every `b` form a subgroup `Skein.QuantumTorus.centralExponents q ω` of `Λ`, and the centre of
`T` is spanned by the generators `e a` of these exponents.

The generators of a set of representatives of the cosets of this subgroup form a basis of `T`
over its centre.  Hence the rank of `T` over its centre is the cardinality of the quotient of
`Λ` by the subgroup of central exponents; when `q` has finite order and `Λ` is finitely generated
the quotient is finite, and `T` is a finitely generated module over its centre.

## Main results

* `Skein.QuantumTorus.centralExponents`: the subgroup of central exponents.
* `Skein.QuantumTorus.centerBasis`: the basis of the quantum torus over its centre.
* `Skein.QuantumTorus.rankOverCenter_eq_mk`, `Skein.QuantumTorus.rankOverCenter_eq_index`: the
  rank over the centre is the index of the subgroup of central exponents.
* `Skein.QuantumTorus.finite_quotient_centralExponents`: the index is finite at a root of unity,
  for a finitely generated lattice.
-/

namespace Skein

namespace QuantumTorus

universe u v

variable {R : Type u} [CommRing R] {q : Rˣ} {Λ : Type v} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The *central exponents* of a quantum torus: the subgroup of the exponents `a` whose generator
`e a` commutes with every generator, that is, with `q ^ (ω a b - ω b a) = 1` for all `b`. -/
def centralExponents (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) : AddSubgroup Λ where
  carrier := {a | ∀ b, q ^ (ω a b - ω b a) = 1}
  add_mem' := fun {a a'} ha ha' b => by
    have h : ω (a + a') b - ω b (a + a') = (ω a b - ω b a) + (ω a' b - ω b a') := by
      rw [map_add, map_add, AddMonoidHom.add_apply]
      ring
    rw [h, zpow_add, ha b, ha' b, one_mul]
  zero_mem' := fun b => by
    rw [map_zero, map_zero, AddMonoidHom.zero_apply, sub_zero, zpow_zero]
  neg_mem' := fun {a} ha b => by
    have h : ω (-a) b - ω b (-a) = -(ω a b - ω b a) := by
      rw [map_neg, map_neg, AddMonoidHom.neg_apply]
      ring
    rw [h, zpow_neg, ha b, inv_one]

/-- An exponent is central exactly when `q ^ (ω a b - ω b a) = 1` for all `b`. -/
theorem mem_centralExponents {a : Λ} :
    a ∈ centralExponents q ω ↔ ∀ b, q ^ (ω a b - ω b a) = 1 :=
  Iff.rfl

/-- An exponent is central exactly when `q ^ (ω b a - ω a b) = 1` for all `b`. -/
theorem mem_centralExponents_iff_swap {a : Λ} :
    a ∈ centralExponents q ω ↔ ∀ b, q ^ (ω b a - ω a b) = 1 := by
  refine forall_congr' fun b => ?_
  rw [← neg_sub (ω b a) (ω a b), zpow_neg, inv_eq_one]

/-- If `q ^ N = 1`, every multiple of `N` is a central exponent. -/
theorem nsmul_mem_centralExponents {N : ℕ} (hq : q ^ N = 1) (a : Λ) :
    N • a ∈ centralExponents q ω := by
  intro b
  have h : ω (N • a) b - ω b (N • a) = (N : ℤ) * (ω a b - ω b a) := by
    rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [h, zpow_mul, zpow_natCast, hq, one_zpow]

/-- At a root of unity, the central exponents of a finitely generated lattice have finite
index. -/
theorem finite_quotient_centralExponents [AddGroup.FG Λ] (hq : IsOfFinOrder q) :
    Finite (Λ ⧸ centralExponents q ω) := by
  obtain ⟨N, hN, hqN⟩ := isOfFinOrder_iff_pow_eq_one.1 hq
  refine AddCommGroup.finite_of_fg_isAddTorsion _ fun g => ?_
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective g
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact nsmul_mem_centralExponents hqN a

/-- The generator of a central exponent lies in the centre, as a subring. -/
theorem e_mem_subringCenter {a : Λ} (ha : a ∈ centralExponents q ω) :
    e q ω a ∈ Subring.center (QuantumTorus R q ω) :=
  Subring.mem_center_iff.2 fun x =>
    Subalgebra.mem_center_iff.1 ((e_mem_center_iff a).2 ha) x

/-- The coordinates of a central element of the quantum torus over a domain vanish outside the
central exponents. -/
theorem repr_eq_zero_of_mem_center [NoZeroDivisors R] {x : QuantumTorus R q ω}
    (hx : x ∈ Subring.center (QuantumTorus R q ω)) {a : Λ} (ha : a ∉ centralExponents q ω) :
    (basis q ω).repr x a = 0 := by
  have hmul : ∀ a b, basis q ω a * basis q ω b = ((q ^ ω a b : Rˣ) : R) • basis q ω (a + b) := by
    intro a b
    rw [basis_apply, basis_apply, basis_apply, e_mul_e]
  by_contra hne
  refine ha fun b => ?_
  have h1 : (basis q ω).repr (basis q ω b * x) (a + b) =
      (basis q ω).repr (x * basis q ω b) (a + b) := by
    rw [Subring.mem_center_iff.1 hx (basis q ω b)]
  rw [TwistedCenter.repr_basis_mul (basis q ω) q ω hmul,
    TwistedCenter.repr_mul_basis (basis q ω) q ω hmul, add_sub_cancel_right] at h1
  have h2 : ((q ^ ω b a : Rˣ) : R) = ((q ^ ω a b : Rˣ) : R) := mul_right_cancel₀ hne h1
  rw [zpow_sub, ← Units.ext h2, mul_inv_cancel]

/-- The family of generators of chosen representatives of the cosets of the central exponents. -/
noncomputable def centerFamily (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (g : Λ ⧸ centralExponents q ω) :
    QuantumTorus R q ω :=
  e q ω (Quotient.out g)

/-- The difference between an exponent and the chosen representative of its coset is central. -/
theorem sub_out_mem_centralExponents (a : Λ) :
    a - Quotient.out (a : Λ ⧸ centralExponents q ω) ∈ centralExponents q ω := by
  have h : ((Quotient.out (a : Λ ⧸ centralExponents q ω) : Λ) : Λ ⧸ centralExponents q ω) = a :=
    QuotientAddGroup.out_eq' _
  have h2 := QuotientAddGroup.eq.1 h
  rwa [neg_add_eq_sub] at h2

/-- Every generator is a central multiple of the generator of the representative of its coset. -/
theorem exists_center_smul_centerFamily (a : Λ) :
    ∃ z : Subring.center (QuantumTorus R q ω),
      e q ω a = z • centerFamily q ω (a : Λ ⧸ centralExponents q ω) := by
  set r : Λ := Quotient.out (a : Λ ⧸ centralExponents q ω) with hr
  have hc : a - r ∈ centralExponents q ω := sub_out_mem_centralExponents a
  refine ⟨⟨algebraMap R _ ((q ^ (-ω (a - r) r) : Rˣ) : R) * e q ω (a - r),
    Subring.mul_mem _ (Subring.mem_center_iff.2 fun g => (Algebra.commutes _ g).symm)
      (e_mem_subringCenter hc)⟩, ?_⟩
  rw [Subring.smul_def, smul_eq_mul]
  show e q ω a = algebraMap R _ ((q ^ (-ω (a - r) r) : Rˣ) : R) * e q ω (a - r) * e q ω r
  rw [mul_assoc, e_mul_e, sub_add_cancel, ← Algebra.smul_def, zpow_smul_zpow_smul, neg_add_cancel,
    zpow_zero, Units.val_one, one_smul]

/-- The generators of the chosen coset representatives span the quantum torus over its
centre. -/
theorem span_centerFamily :
    Submodule.span (Subring.center (QuantumTorus R q ω)) (Set.range (centerFamily q ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hterm : ∀ (a : Λ) (s : R), s • e q ω a ∈
      Submodule.span (Subring.center (QuantumTorus R q ω)) (Set.range (centerFamily q ω)) := by
    intro a s
    obtain ⟨z, hz⟩ := exists_center_smul_centerFamily (q := q) (ω := ω) a
    have hs : s • e q ω a = (⟨algebraMap R _ s,
        Subring.mem_center_iff.2 fun g => (Algebra.commutes _ g).symm⟩ :
          Subring.center (QuantumTorus R q ω)) • e q ω a := by
      rw [Subring.smul_def, smul_eq_mul, ← Algebra.smul_def]
    rw [hs, hz]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  rw [← (basis q ω).linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  show (basis q ω).repr x a • basis q ω a ∈ _
  rw [basis_apply]
  exact hterm a _

/-- The generators of the chosen coset representatives are linearly independent over the
centre. -/
theorem linearIndependent_centerFamily [IsDomain R] :
    LinearIndependent (Subring.center (QuantumTorus R q ω)) (centerFamily q ω) := by
  have hmul : ∀ a b, basis q ω a * basis q ω b = ((q ^ ω a b : Rˣ) : R) • basis q ω (a + b) := by
    intro a b
    rw [basis_apply, basis_apply, basis_apply, e_mul_e]
  rw [linearIndependent_iff']
  intro s g hg g₀ hg₀
  apply Subtype.ext
  apply (basis q ω).repr.injective
  ext a
  rw [ZeroMemClass.coe_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases ha : a ∈ centralExponents q ω
  · have h := congrArg (fun y => (basis q ω).repr y (a + Quotient.out g₀)) hg
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Subring.smul_def,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply, centerFamily] at h
    rw [Finset.sum_eq_single g₀] at h
    · rw [← basis_apply, TwistedCenter.repr_mul_basis (basis q ω) q ω hmul,
        add_sub_cancel_right] at h
      exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
    · intro g₁ _ hne
      rw [← basis_apply, TwistedCenter.repr_mul_basis (basis q ω) q ω hmul]
      have hnot : a + Quotient.out g₀ - Quotient.out g₁ ∉ centralExponents q ω := by
        intro hmem
        apply hne
        have h3 : Quotient.out g₀ - Quotient.out g₁ ∈ centralExponents q ω := by
          have := (centralExponents q ω).sub_mem hmem ha
          rwa [show a + Quotient.out g₀ - Quotient.out g₁ - a =
            Quotient.out g₀ - Quotient.out g₁ by abel] at this
        have h4 : ((Quotient.out g₁ : Λ) : Λ ⧸ centralExponents q ω) = (Quotient.out g₀ : Λ) := by
          rw [QuotientAddGroup.eq, neg_add_eq_sub]
          exact h3
        rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h4
      rw [repr_eq_zero_of_mem_center (g g₁).2 hnot, mul_zero]
    · intro h'
      exact absurd hg₀ h'
  · exact repr_eq_zero_of_mem_center (g g₀).2 ha

/-- The basis of a quantum torus over its centre formed by the generators of chosen
representatives of the cosets of the central exponents. -/
noncomputable def centerBasis [IsDomain R] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    Module.Basis (Λ ⧸ centralExponents q ω) (Subring.center (QuantumTorus R q ω))
      (QuantumTorus R q ω) :=
  Module.Basis.mk linearIndependent_centerFamily span_centerFamily.ge

/-- **Rank of a quantum torus over its centre.**  Over a domain, the rank of the quantum torus
over its centre is the cardinality of the quotient of the lattice by the subgroup of central
exponents. -/
theorem rankOverCenter_eq_mk [IsDomain R] :
    Ring.rankOverCenterB (QuantumTorus R q ω) =
      Cardinal.lift.{u} (Cardinal.mk (Λ ⧸ centralExponents q ω)) := by
  have hnt : Nontrivial (QuantumTorus R q ω) := ⟨⟨e q ω 0, 0, e_ne_zero 0⟩⟩
  rw [Ring.rankOverCenter_eq_rank_center]
  have h := (centerBasis q ω).mk_eq_rank
  rw [Cardinal.lift_id'.{v, u}, Cardinal.lift_umax.{v, u}] at h
  exact h.symm

/-- When the central exponents have finite index, the rank of the quantum torus over its centre
is that index. -/
theorem rankOverCenter_eq_index [IsDomain R] [Finite (Λ ⧸ centralExponents q ω)] :
    Ring.rankOverCenterB (QuantumTorus R q ω) = ((centralExponents q ω).index : Cardinal) := by
  rw [rankOverCenter_eq_mk, AddSubgroup.index, ← Nat.cast_card, Cardinal.lift_natCast]

/-- When the central exponents have finite index, the quantum torus is a finitely generated
module over its centre. -/
theorem finite_subringCenter [IsDomain R] [Finite (Λ ⧸ centralExponents q ω)] :
    Module.Finite (Subring.center (QuantumTorus R q ω)) (QuantumTorus R q ω) :=
  Module.Finite.of_basis (centerBasis q ω)

end QuantumTorus

end Skein
