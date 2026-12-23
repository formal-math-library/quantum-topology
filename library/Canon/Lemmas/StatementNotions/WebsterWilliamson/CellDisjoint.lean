/-
The big Bruhat cell over a field.
-/
import Canon.Lemmas.Supplements.WebsterWilliamson.BigCell
import Canon.StatementNotions.WebsterWilliamson.DiagramCell

/-!
# The big Bruhat cell over a field

## Main results

* `WebsterWilliamson.mem_bigCell_iff_inf_eq_bot`: the cell over a field consists of the matrices `g`
  for which `V i` and `g (V j)` meet in zero.
-/

open Matrix

namespace WebsterWilliamson

/-- **Over a field the big Bruhat cell consists of the matrices `g` with `V i ∩ g (V j) = 0`.**  Here
`V i` is the span of the first `i` coordinate vectors. -/
theorem mem_bigCell_iff_inf_eq_bot {i j : ℕ} {K : Type} [Field K] (g : GL (Fin (i + j)) K) :
    g ∈ bigCell i j K ↔
      Submodule.span K ((fun a : Fin (i + j) ↦ Pi.single a (1 : K)) '' {a | a.1 < i}) ⊓
        (Submodule.span K ((fun a : Fin (i + j) ↦ Pi.single a (1 : K)) '' {a | a.1 < j})).map
          (toLin' g.1) = ⊥ := by
  have h (k : Fin (i + j + 1)) : (Pi.basisFun K (Fin (i + j))).flag k =
      Submodule.span K ((fun a : Fin (i + j) ↦ Pi.single a (1 : K)) '' {a | a.1 < k}) := by
    simp [Module.Basis.flag, Fin.lt_def]
  refine (Supplements.WebsterWilliamson.isCompl_flag_map_iff g).trans (isUnit_iff_ne_zero.trans
    ((Supplements.WebsterWilliamson.disjoint_flag_map_iff g).symm.trans ?_))
  rw [disjoint_iff, h, h]

end WebsterWilliamson
