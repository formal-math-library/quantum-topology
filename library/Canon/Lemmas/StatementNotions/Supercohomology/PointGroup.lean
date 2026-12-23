import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.PointClasses
import Canon.Lemmas.StatementNotions.Supercohomology.PointOrder

/-!
# Supercohomology of the point

The class of the point whose Majorana layer is the twist is of order sixteen and generates the
supercohomology group of the point.
-/

open CategoryTheory Simplicial Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

open FiniteSupergroup

/-- The classifying space of the trivial group has one simplex in each dimension. -/
theorem subsingleton_point (n : ℕ) : Subsingleton ((classifyingSuperspace point).X _⦋n⦌) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => rfl)
    fun _ _ _ => Subsingleton.elim (α := Unit) _ _⟩

/-- The class of the point whose Majorana layer is the twist is of order sixteen. -/
theorem addOrderOf_twistClass : addOrderOf (twistClass point) = 16 := by
  let X := classifyingSuperspace point
  let cls (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    supercohomologyFour.obj (op X) := SSet.π₀.mk f
  have h (k : ℕ) (f g) (hf : 2 ^ k • twistClass point = cls f) (hg : double f = g) :
      2 ^ (k + 1) • twistClass point = cls g := by
    rw [pow_succ, mul_nsmul, hf, two_nsmul, ← hg]
    exact (existsUnique_addCommGroup X).choose_spec.1 f f (double f) fun _ _ _ =>
      isStack_iff.2 ⟨rfl, sum_eq_stack _ _ rfl⟩
  have h3 := h 2 _ _ (h 1 _ _ (h 0 (twistMap X) _ (one_nsmul _) rfl) rfl) rfl
  have h4 := h 3 _ _ h3 double_twistMap_four
  have h0 : cls (zeroMap X) = 0 := NaturalCocycle.mk_eq_zero fun _ => rfl
  exact addOrderOf_eq_prime_pow (p := 2) (n := 3)
    (fun h8 => mk_double_twistMap_three subsingleton_point
      ((Functor.const _).obj (SingleObj.star Unit)) (h3.symm.trans (h8.trans h0.symm)))
    (h4.trans h0)

/-- Supercohomology of the point is of order sixteen. -/
theorem card_point : Nat.card (supercohomologyFour.obj (op (classifyingSuperspace point))) = 16 :=
  (addOrderOf_eq_card_of_forall_mem_zmultiples fun x =>
    (exists_zsmul_twistClass x).imp fun _ h => h.symm).symm.trans addOrderOf_twistClass

end FurtherProofs.EmergentFermions
