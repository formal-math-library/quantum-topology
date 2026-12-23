import Canon.Topology.CubeComplex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The end at a side of a cube is unique

An interior point of a side determines the edge that the side is glued to and the direction.
-/

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The point `1/3` of the unit interval. -/
noncomputable def oneThird : unitInterval :=
  ⟨1 / 3, by norm_num, by norm_num⟩

/-- At most one end is the end of a given side at a given corner. -/
theorem IsEdgeAt.unique {n : ℕ} {e : K.cell n} {c : Fin n → Bool} {i : Fin n} {a b : K.End}
    (ha : K.IsEdgeAt e c i a) (hb : K.IsEdgeAt e c i b) : a = b := by
  have h := (ha oneThird).symm.trans (hb oneThird)
  have hint : ∀ d : Bool, IsInterior (n := 1)
      (fun _ => if d then unitInterval.symm oneThird else oneThird) := by
    intro d j
    cases d <;> simp [oneThird, unitInterval.coe_symm_eq] <;> norm_num
  obtain ⟨p, -, hp⟩ := K.existsUnique_interior
    (K.map b.1 fun _ => if b.2 then unitInterval.symm oneThird else oneThird)
  have h1 := hp ⟨1, a.1, fun _ => if a.2 then unitInterval.symm oneThird else oneThird⟩
    ⟨hint a.2, h⟩
  have h2 := hp ⟨1, b.1, fun _ => if b.2 then unitInterval.symm oneThird else oneThird⟩
    ⟨hint b.2, rfl⟩
  have h3 := h1.trans h2.symm
  simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at h3
  obtain ⟨he, hf⟩ := h3
  refine Prod.ext he ?_
  have hv := congrArg Subtype.val (congrFun hf 0)
  revert hv
  cases a.2 <;> cases b.2 <;> simp [oneThird, unitInterval.coe_symm_eq] <;> norm_num

end CubeComplex
