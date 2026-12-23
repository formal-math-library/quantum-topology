/-
Integrality of the quantum invariants of homology spheres, and the bound on the order of the root.
-/
import Canon.Lemmas.QuantumInvariant.LevelOneSimple
import Canon.Lemmas.RootSystem.ComarkSum
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.HighestExists
import Canon.QuantumInvariant.Proofs.Integrality

/-!
# Integrality and the bound on the order

Habiro and Lê define the quantum invariant of a simple Lie algebra on the set `Z_𝔤` of the powers
`ξ = ζ ^ (2 D)` of the roots of unity `ζ` at which the colour `Ω(ζ)` is a strong Kirby colour.  They
often assume that the order of `ξ` is greater than `d (h^∨ - 1)`.  This bound is no part of the
definition and does not follow from it: it fails at `ζ = 1`.  So the integrality of the invariants
holds on all of `Z_𝔤`, and in particular where the bound holds.

## Main results

* `WRT.Lie.isStrongKirbyLevel_one_and_not_lt`: the bound does not follow.
* `WRT.Lie.exists_mem_adjoin_isValueAt_iff`: at every `ξ` in `Z_𝔤` the invariant of an integral
  homology sphere has exactly one value, and it lies in `ℤ[ξ]`.
* `WRT.Lie.mem_adjoin_and_isIntegral_of_lt_orderOf`: the corollary of Habiro and Lê with the bound.
-/

open scoped Manifold ContDiff
open QuantumGroup

universe u v

namespace WRT.Lie

/-- The dual Coxeter number of a simple Lie algebra is at least two. -/
theorem one_lt_dualCoxeterNumber {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) : 1 < C.dualCoxeterNumber := by
  have hθ := hC.1.exists_isGreatest_roots hC.2.1
  obtain ⟨i⟩ := hC.2.1.1
  rw [← C.dualCoxeterNumberOfComarks_eq_dualCoxeterNumber, CartanDatum.dualCoxeterNumberOfComarks]
  have h := Finset.single_le_sum (f := C.comark) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h1 := C.comark_pos hθ i
  omega

/-- **The bound does not follow from the strong Kirby colour**: for every simple Lie algebra the
number `ζ = 1` is a strong Kirby level, and the order of `ζ ^ (2 D) = 1` is not greater than
`d (h^∨ - 1)`. -/
theorem isStrongKirbyLevel_one_and_not_lt {I : Type v} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} (hC : C.IsSimple) :
    IsStrongKirbyLevel C 1 ∧
      ¬C.lacingNumber * (C.dualCoxeterNumber - 1) < orderOf ((1 : ℂ) ^ (2 * C.index)) := by
  refine ⟨isStrongKirbyLevel_one_of_isSimple C hC, ?_⟩
  rw [one_zpow, orderOf_one, not_lt, Nat.one_le_iff_ne_zero]
  exact mul_ne_zero hC.2.1.lacingNumber_pos.ne'
    (Nat.sub_pos_of_lt (one_lt_dualCoxeterNumber hC)).ne'

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsSimple)

include hM hC

/-- **Integrality of the quantum invariants** (Habiro and Lê).  Let `ξ` be in the set `Z_𝔤`, that
is, `ξ = ζ ^ (2 D)` for a root of unity `ζ` at which `Ω(ζ)` is a strong Kirby colour of the simple
Lie algebra with Cartan datum `C`.  The quantum invariant of an integral homology sphere has exactly
one value at `ξ`, and this value is in `ℤ[ξ]`. -/
theorem exists_mem_adjoin_isValueAt_iff {ζ ξ : ℂ} (hζ : IsStrongKirbyLevel C ζ)
    (hξ : ζ ^ (2 * C.index) = ξ) :
    ∃ z ∈ Algebra.adjoin ℤ {ξ}, IsIntegral ℤ z ∧ ∀ w, IsValueAt C ξ M o w ↔ w = z := by
  have hfin : IsOfFinOrder ξ := by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isStrongKirbyLevel_iff.1 hζ).2.1
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    rw [← hξ, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]
  obtain ⟨C', h⟩ := CartanDatum.exists_isRelabelled C (Fintype.equivFin I).symm
  obtain ⟨J, hJ, -⟩ := exists_habiroRing_eval_iff (h.isSimple hC) o hM
  have hJ' : ∀ w, IsValueAt C ξ M o w ↔ HabiroRingB.eval ξ hfin J = w := fun w => by
    rw [← isValueAt_iff_of_isRelabelled h]
    exact hJ ζ ξ (IsStrongKirbyLevel.relabel h hζ) (h.index_eq ▸ hξ) hfin w
  exact ⟨HabiroRingB.eval ξ hfin J, HabiroRingB.eval_mem_adjoin hfin J,
    (mem_adjoin_and_isIntegral_of_isValueAt_proved M o hM C hC ξ _ ((hJ' _).2 rfl)).2,
    fun w => (hJ' w).trans eq_comm⟩

/-- **Integrality of the quantum invariants, with the bound on the order** (Habiro and Lê).  For
every integral homology sphere and every `ξ` whose order is greater than `d (h^∨ - 1)` and at which
the invariant of the simple Lie algebra is defined, its value lies in `ℤ[ξ]`; in particular it is an
algebraic integer. -/
theorem mem_adjoin_and_isIntegral_of_lt_orderOf (ξ : ℂ)
    (_ : C.lacingNumber * (C.dualCoxeterNumber - 1) < orderOf ξ) (z : ℂ)
    (hz : IsValueAt C ξ M o z) : z ∈ Algebra.adjoin ℤ {ξ} ∧ IsIntegral ℤ z :=
  mem_adjoin_and_isIntegral_of_isValueAt_proved M o hM C hC ξ z hz

end WRT.Lie
