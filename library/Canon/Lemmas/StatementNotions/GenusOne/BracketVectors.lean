/-
Tangent vectors that are sums of brackets.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Canon.Lemmas.StatementNotions.GenusOne.CellRoots
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame

/-!
# Sums of brackets

The root vectors of a split reductive group are brackets, and so are the coroots.

## Main results

* `HopfAlgebra.CellDatum.mem_span_lie`: root vectors and sums of coroots are sums of brackets.
* `StatementNotions.GenusOne.exists_pos_mem_closure_coroot`: a sum of coroots that is positive on the
  positive roots.
-/

open FurtherNotions.QuantumGroup.ReductiveDatum

universe u

/-- Root vectors and sums of coroots are sums of brackets. -/
theorem HopfAlgebra.CellDatum.mem_span_lie {k H X : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    {r : Y} (hr : r ∈ AddSubgroup.closure (Set.range D.P.coroot)) {v : PointDerivation k H}
    (hv : v ∈ insert (torusLie D.torus ((Int.castAddHom k).comp
      ((D.P.toLinearMap.flip r).toAddMonoidHom))) (Set.range D.rootDerivation)) :
    v ∈ Submodule.span k {u | ∃ v w : PointDerivation k H, ⁅v, w⁆ = u} := by
  obtain rfl | ⟨i, rfl⟩ := hv
  · let θ : Y →+ PointDerivation k H := (torusLieHom D.torus).toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun r => (Int.castAddHom k).comp (D.P.toLinearMap.flip r).toAddMonoidHom)
        fun r s => AddMonoidHom.ext fun x => by simp)
    change θ r ∈ _
    induction hr using AddSubgroup.closure_induction with
    | mem r h =>
      obtain ⟨i, rfl⟩ := h
      exact Submodule.subset_span ⟨_, _, D.lie_rootDerivation_opp i⟩
    | zero => exact (map_zero θ).symm ▸ zero_mem _
    | add r s _ _ hr hs => exact (map_add θ r s).symm ▸ add_mem hr hs
    | neg r _ hr => exact (map_neg θ r).symm ▸ neg_mem hr
  · obtain ⟨v, w, h⟩ := D.exists_lie_eq_rootDerivation i
    exact Submodule.subset_span ⟨v, w, h.symm⟩

namespace StatementNotions.GenusOne

open QuantumGroup

/-- The sum of the positive coroots is positive on the positive roots. -/
theorem exists_pos_mem_closure_coroot {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) :
    ∃ r ∈ AddSubgroup.closure (Set.range (rootDatum G).coroot),
      ∀ i, (base G).IsPos i → 0 < (rootDatum G).root' i r := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  let r : Module.Dual ℤ Λ := G.twoRhoCoweight.toIntLinearMap
  have hr : r = ∑ i, (G.cartan.twoRho i * (G.cartan.d i : ℤ)) •
      (rootDatum G).coroot (CommutingPairs.simpleEquiv G i) := by
    ext x
    refine (G.twoRhoCoweight_apply x).trans ?_
    simp [CommutingPairs.coroot_simpleEquiv, mul_assoc]
  refine ⟨r, ?_, fun i hi => ?_⟩
  · rw [hr]
    exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _
  have h0 (i) (hi : i ∈ (base G).support) : 0 < (rootDatum G).root' i r := by
    obtain ⟨j, hj⟩ := (CommutingPairs.simpleEquiv G).surjective ⟨i, hi⟩
    have h1 : (rootDatum G).root i = G.root j := by rw [← CommutingPairs.root_simpleEquiv, hj]
    change 0 < G.twoRhoCoweight ((rootDatum G).root i)
    rw [h1, G.twoRhoCoweight_root]
    exact mul_pos two_pos (Nat.cast_pos.2 (G.cartan.d_pos j))
  refine hi.induction_on_add (p := fun i => 0 < (rootDatum G).root' i r) h0 fun i j l h hi hj => ?_
  change 0 < r ((rootDatum G).root l)
  rw [h, map_add]
  exact add_pos hi (h0 j hj)

end StatementNotions.GenusOne
