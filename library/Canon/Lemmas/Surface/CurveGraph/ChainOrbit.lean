/-
The boundary chains of the iterated successor and their monodromy.
-/
import Canon.Lemmas.Surface.CurveGraph.ChainSuccessor
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.Period

/-!
# Chains of the successor

The iterates of the successor through a lift form a boundary chain. Since there are finitely many
oriented arcs, some positive iterate is a translate of the lift, and the translation is the
monodromy of the chain.

* `FareySet.chainOf`, `isBoundaryChain_chainOf`, `orbitPerm`, `exists_monodromy`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] {A : Set (ArcOrbit C G)}
  (E : Equiv.Perm (familyLifts A)) (hE : ∀ s : familyLifts A, IsNext A (s : C × C) (E s : C × C))

/-- The first ends of the iterated successors. -/
def chainOf (s : familyLifts A) (i : ℤ) : C := ((E ^ i) s : C × C).1

include hE

/-- The second end of an iterate is the next cusp of the chain. -/
theorem chainOf_snd (s : familyLifts A) (i : ℤ) :
    ((E ^ i) s : C × C).2 = chainOf E s (i + 1) := by
  rw [chainOf, add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  exact (hE _).1.symm

/-- An iterate is the pair of two successive cusps of the chain. -/
theorem coe_zpow_eq (s : familyLifts A) (i : ℤ) :
    ((E ^ i) s : C × C) = (chainOf E s i, chainOf E s (i + 1)) :=
  Prod.ext rfl (chainOf_snd E hE s i)

/-- The iterated successors form a boundary chain. -/
theorem isBoundaryChain_chainOf (s : familyLifts A) : IsBoundaryChain A (chainOf E s) := by
  have hn : ∀ i, IsNext A (chainOf E s i, chainOf E s (i + 1))
      (chainOf E s (i + 1), chainOf E s (i + 2)) := fun i => by
    have := hE ((E ^ i) s)
    rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm, coe_zpow_eq E hE, coe_zpow_eq E hE,
      add_assoc] at this
  exact ⟨fun i => coe_zpow_eq E hE s i ▸ ((E ^ i) s).2, fun i => (hn i).2.2.1,
    fun i => (hn i).2.2.2⟩

variable (hsmul : ∀ (g : G) (s : familyLifts A), E (g • s) = g • E s)
include hsmul

omit hE in
/-- Iterates of the successor commute with the group. -/
theorem zpow_smul_comm (g : G) (s : familyLifts A) (i : ℤ) : (E ^ i) (g • s) = g • (E ^ i) s := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hsmul]
  | pred n ih =>
    apply E.injective
    rw [hsmul, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih]

/-- The successor on oriented arcs. -/
def orbitPerm : Equiv.Perm (OrientedArcs A) :=
  Quotient.congr E fun s t => by
    show (∃ g : G, g • t = s) ↔ ∃ g : G, g • E t = E s
    simp only [← hsmul, EmbeddingLike.apply_eq_iff_eq]

omit hE in
/-- The permutation of orbits follows the iterates. -/
theorem orbitPerm_zpow_mk (s : familyLifts A) (i : ℤ) :
    (orbitPerm E hsmul ^ i) (Quotient.mk _ s) = Quotient.mk _ ((E ^ i) s) := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [add_comm, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply, ih]
    rfl
  | pred n ih =>
    apply (orbitPerm E hsmul).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih]
    show _ = Quotient.mk _ (E _)
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]

omit hE in
/-- The monodromy of the chain through a lift. -/
theorem exists_monodromy [IsFareyAction G C] (hA : A.Finite) (s : familyLifts A) :
    ∃ (k : ℤ) (g : G), 0 < k ∧ (∀ i, chainOf E s (i + k) = g • chainOf E s i) ∧
      ∀ i, (orbitPerm E hsmul ^ i) (Quotient.mk _ s) = Quotient.mk _ s ↔ k ∣ i := by
  have : Finite (OrientedArcs A) := finite_orientedArcs hA
  set σ := orbitPerm E hsmul
  set q : OrientedArcs A := Quotient.mk _ s
  let k : ℕ := MulAction.period σ q
  have hiff : ∀ i : ℤ, (σ ^ i) q = q ↔ (k : ℤ) ∣ i := fun i =>
    MulAction.zpow_smul_eq_iff_period_dvd (g := σ) (a := q)
  obtain ⟨g, hg⟩ : ∃ g : G, g • s = (E ^ (k : ℤ)) s := by
    have h := (hiff k).2 dvd_rfl
    rw [orbitPerm_zpow_mk] at h
    exact Quotient.exact h
  refine ⟨k, g, Int.natCast_pos.2
    (MulAction.period_pos_of_orderOf_pos (orderOf_pos σ) q), fun i => ?_, hiff⟩
  rw [chainOf, zpow_add, Equiv.Perm.mul_apply, ← hg, zpow_smul_comm E hsmul]
  rfl

end FareySet
