import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Basic

/-!
# Gluing patterns: the two definitions agree

A gluing pattern places the two ends of each of `n` handles on the boundary of a disc. In
`Surface.GluingPattern` an end is a symbol `i` or `i'`, in `Canon.GluingPattern` a handle with a
truth value. `SharedLemmasB.GluingPattern.equiv` is the bijection between the two.
-/

namespace SharedLemmasB.GluingPattern

open FactorizationHomology.Bridge

/-- The symbols `i` and `i'` are the pairs of a handle and a truth value. -/
def ends (n : ℕ) : Fin n × Bool ≃ Fin n ⊕ Fin n :=
  (Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)

/-- The gluing patterns of rank `n` in the two senses are in bijection: each end keeps its place. -/
def equiv (n : ℕ) : Surface.GluingPattern n ≃ Canon.GluingPattern n where
  toFun := ofPattern
  invFun P := ⟨(ends n).symm.trans P.place, P.lt⟩
  left_inv _ := Surface.GluingPattern.ext (Equiv.ext fun x => by cases x <;> rfl)
  right_inv P := by
    obtain ⟨e, he⟩ := P
    have h : (ends n).trans ((ends n).symm.trans e) = e := by
      rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
    exact (Canon.GluingPattern.mk.injEq _ _ _ _).mpr h

end SharedLemmasB.GluingPattern
