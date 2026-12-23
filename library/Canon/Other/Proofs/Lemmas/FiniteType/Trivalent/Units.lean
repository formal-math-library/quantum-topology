import Canon.Other.Proofs.FiniteType.Jacobi.TrivalentAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Vertices
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Units of the algebra of trivalent graphs truncated above a degree

The graphs of positive degree generate a nilpotent ideal in `A(∅)/D_{>n}`, so an element that is
an invertible scalar up to them is invertible.
-/

noncomputable section

namespace Canon.FiniteType

open LeggedGraph

variable {R : Type} [CommRing R]

/-- Degrees above `a` times degrees above `b` are above `a + b + 1`. -/
theorem degreeGTIdeal_mul_le (a b : ℕ) :
    degreeGTIdeal R a * degreeGTIdeal R b ≤ degreeGTIdeal R (a + b + 1) := by
  rw [degreeGTIdeal, degreeGTIdeal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨D, hD, rfl⟩, _, ⟨E, hE, rfl⟩, rfl⟩
  have hb : ∀ F : JacobiDiagram (Skeleton.circles 0) Empty, Function.Bijective F.colour :=
    fun F => ⟨fun i => (F.colour i).elim, fun x => x.elim⟩
  have hcls : ∀ F : JacobiDiagram (Skeleton.circles 0) Empty,
      (JacobiModule.mk F trivial : TrivalentSpace R) =
        TrivalentSpace.ofLegged (cls R (LeggedGraph.ofDiagram F (hb F))) := fun F => by
    rw [cls_ofDiagram, TrivalentSpace.ofLegged, weaken_mk]
  have hv : ∀ F : JacobiDiagram (Skeleton.circles 0) Empty, 2 * F.degree = F.numVertices := by
    intro F
    have hl : F.numLegs = 0 := Nat.eq_zero_of_not_pos fun h => (F.colour ⟨0, h⟩).elim
    rw [F.two_mul_degree, hl, Fintype.sum_sum_type]
    simp
  show JacobiModule.mk D trivial * JacobiModule.mk E trivial ∈ degreeGTIdeal R (a + b + 1)
  rw [hcls D, hcls E, TrivalentSpace.ofLegged_cls_mul]
  refine Ideal.subset_span ⟨(((ofDiagram D (hb D)).union (ofDiagram E (hb E))).mapLegs
    (Equiv.sumEmpty Empty Empty)).toDiagram, ?_, ?_⟩
  · rw [TrivalentSpace.degree_toDiagram, Fintype.card_sum]
    simp only [Fintype.card_fin]
    have := hv D
    have := hv E
    omega
  · rw [cls, TrivalentSpace.ofLegged, weaken_mk]

/-- A power of the positive degrees is above that many degrees. -/
theorem degreeGTIdeal_zero_pow_le : ∀ j : ℕ,
    degreeGTIdeal R 0 ^ (j + 1) ≤ degreeGTIdeal R j
  | 0 => by rw [pow_one]
  | j + 1 => by
    rw [pow_succ]
    exact (Ideal.mul_mono_left (degreeGTIdeal_zero_pow_le j)).trans (degreeGTIdeal_mul_le j 0)

/-- An invertible scalar plus positive degrees is invertible in the truncated algebra. -/
theorem TruncatedTrivalentAlgebra.isUnit_mk {n : ℕ} {x : TrivalentSpace R} {r : R}
    (hr : IsUnit r) (hx : x - algebraMap R _ r ∈ degreeGTIdeal R 0) :
    IsUnit (Ideal.Quotient.mk (degreeGTIdeal R n) x) := by
  have hnil : IsNilpotent (Ideal.Quotient.mk (degreeGTIdeal R n) (x - algebraMap R _ r)) :=
    ⟨n + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact degreeGTIdeal_zero_pow_le n (Ideal.pow_mem_pow hx _)⟩
  have := hnil.isUnit_add_left_of_commute
    ((hr.map (algebraMap R (TrivalentSpace R))).map (Ideal.Quotient.mk (degreeGTIdeal R n)))
    (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end Canon.FiniteType
