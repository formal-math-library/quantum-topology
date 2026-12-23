/-
The dimensions of the simple complex representations of the dihedral group of order six.
-/
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.RepDihedral

/-!
# The classes of simple representations of the dihedral group of order six

The squares of the dimensions of the simple complex representations of `DihedralGroup 3`, one
from each isomorphism class, add up to `6`, and the plane `TensorCat.dihedralThreeRep` is one
of them. So there are exactly two more classes, both of dimension `1`.

* `TensorCat.fdRep_dihedralThree_sum_finrank`, `TensorCat.fdRep_dihedralThree_finsum_finrank`:
  a sum over the classes of a function `g` of the dimension of the representative is
  `g 1 + g 1 + g 2`.
* `TensorCat.fdRep_dihedralThree_card_simpleClass`: there are three classes.
-/

namespace TensorCat

open CategoryTheory Module

/-- The representative of the class of the plane representation of the dihedral group of order
six has dimension two. -/
theorem dihedralThreeRep_finrank_out :
    finrank ℂ (@SimpleClass.mk (FDRep ℂ (DihedralGroup 3)) _ _ (FDRep.of dihedralThreeRep)
      dihedralThreeRep_simple).out = 2 := by
  have hs : Simple (FDRep.of dihedralThreeRep) := dihedralThreeRep_simple
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (FDRep.of dihedralThreeRep)
  rw [(FDRep.isoToLinearEquiv e).finrank_eq, dihedralThreeRep_finrank]

/-- A sum over the classes of simple complex representations of the dihedral group of order
six of a function `g` of the dimension of the representative is `g 1 + g 1 + g 2`: besides the
class of the plane there are two classes, of dimension `1`. -/
theorem fdRep_dihedralThree_sum_finrank {M : Type*} [AddCommMonoid M]
    [Fintype (SimpleClass (FDRep ℂ (DihedralGroup 3)))] (g : ℕ → M) :
    ∑ a : SimpleClass (FDRep ℂ (DihedralGroup 3)), g (finrank ℂ a.out) = g 1 + g 1 + g 2 := by
  classical
  have hs : Simple (FDRep.of dihedralThreeRep) := dihedralThreeRep_simple
  have hsum : ∑ a : SimpleClass (FDRep ℂ (DihedralGroup 3)), finrank ℂ a.out ^ 2 = 6 := by
    rw [fdRep_sum_sq_finrank ℂ (DihedralGroup 3), Nat.card_eq_fintype_card, DihedralGroup.card]
  have hpos : ∀ a : SimpleClass (FDRep ℂ (DihedralGroup 3)), 0 < finrank ℂ a.out := fun a =>
    fdRep_finrank_pos a.out (Simple.not_isZero a.out)
  have h2 := dihedralThreeRep_finrank_out
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (SimpleClass.mk (FDRep.of dihedralThreeRep))),
    h2] at hsum ⊢
  have hrest : ∑ a ∈ Finset.univ.erase (SimpleClass.mk (FDRep.of dihedralThreeRep)),
      finrank ℂ a.out ^ 2 = 2 := by
    omega
  have hone : ∀ a ∈ Finset.univ.erase (SimpleClass.mk (FDRep.of dihedralThreeRep)),
      finrank ℂ a.out = 1 := by
    intro a ha
    have hle := Finset.single_le_sum (f := fun a : SimpleClass (FDRep ℂ (DihedralGroup 3)) =>
      finrank ℂ a.out ^ 2) (fun _ _ => Nat.zero_le _) ha
    rw [hrest] at hle
    have hp := hpos a
    have hlt : finrank ℂ a.out < 2 := by
      by_contra hge
      have h4 : 2 ^ 2 ≤ finrank ℂ a.out ^ 2 := Nat.pow_le_pow_left (not_lt.1 hge) 2
      have hle' : finrank ℂ a.out ^ 2 ≤ 2 := hle
      omega
    omega
  have hcard : (Finset.univ.erase (SimpleClass.mk (FDRep.of dihedralThreeRep))).card = 2 := by
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_congr rfl fun a ha => by rw [hone a ha, one_pow]).trans hrest
  rw [Finset.sum_congr rfl fun a ha => by rw [hone a ha], Finset.sum_const, hcard, two_nsmul,
    add_comm]

/-- The same for the sum over all classes, written without a chosen enumeration of them. -/
theorem fdRep_dihedralThree_finsum_finrank {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ᶠ a : SimpleClass (FDRep ℂ (DihedralGroup 3)), g (finrank ℂ a.out) = g 1 + g 1 + g 2 := by
  have hF : IsFusion ℂ (FDRep ℂ (DihedralGroup 3)) := fdRep_isFusion ℂ (DihedralGroup 3)
  have hfin : Finite (SimpleClass (FDRep ℂ (DihedralGroup 3))) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  have := Fintype.ofFinite (SimpleClass (FDRep ℂ (DihedralGroup 3)))
  rw [finsum_eq_sum_of_fintype, fdRep_dihedralThree_sum_finrank]

/-- The dihedral group of order six has three isomorphism classes of simple complex
representations. -/
theorem fdRep_dihedralThree_card_simpleClass :
    Nat.card (SimpleClass (FDRep ℂ (DihedralGroup 3))) = 3 := by
  have hF : IsFusion ℂ (FDRep ℂ (DihedralGroup 3)) := fdRep_isFusion ℂ (DihedralGroup 3)
  have hfin : Finite (SimpleClass (FDRep ℂ (DihedralGroup 3))) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  have := Fintype.ofFinite (SimpleClass (FDRep ℂ (DihedralGroup 3)))
  rw [Nat.card_eq_fintype_card, Finset.card_univ.symm, Finset.card_eq_sum_ones]
  exact fdRep_dihedralThree_sum_finrank fun _ => 1

end TensorCat
