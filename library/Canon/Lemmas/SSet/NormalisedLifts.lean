import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Kan complexes as quotients

The target of a map from a Kan complex is a Kan complex too if every simplex of it has, for each of
its vertices, exactly one lift that is normalised at this vertex: a horn lifts face by face, each
face being normalised at the vertex opposite to the missing face.

## Main results

* `SSet.kanComplex_of_normalised`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- A map from a Kan complex for which every simplex has exactly one lift **normalised** at a given
vertex ends at a Kan complex. -/
theorem kanComplex_of_normalised {E B : SSet.{u}} [KanComplex E] (p : E ⟶ B)
    (P : ∀ {n : ℕ}, E _⦋n⦌ → Fin (n + 1) → Prop)
    (exists_lift : ∀ {n : ℕ} (b : B _⦋n⦌) (k : Fin (n + 1)), ∃ x, p.app _ x = b ∧ P x k)
    (eq_of_lift : ∀ {n : ℕ} {x y : E _⦋n⦌} {k : Fin (n + 1)}, p.app _ x = p.app _ y →
      P x k → P y k → x = y)
    (face : ∀ {n : ℕ} {x : E _⦋n + 1⦌} {j : Fin (n + 2)} {k : Fin (n + 1)},
      P x (j.succAbove k) → P (E.δ j x) k) : KanComplex B := by
  rw [KanComplex.iff]
  intro n i f hf
  choose t ht using fun (j : Fin (n + 2)) (hj : j ≠ i) =>
    Fin.exists_succAbove_eq (Ne.symm hj)
  choose e he he₁ using fun (j : Fin (n + 2)) (hj : j ≠ i) =>
    exists_lift (yonedaEquiv (f j hj)) (t j hj)
  have hc : horn.IsCompatible (i := i) fun j hj => yonedaEquiv.symm (e j hj) := by
    obtain _ | n := n
    · trivial
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨s, hs⟩ : ∃ s, (k.pred (Fin.ne_zero_of_lt hjk)).succAbove s = t j hj :=
      Fin.exists_succAbove_eq fun h => hk (by
        rw [← Fin.succAbove_pred_of_lt j k hjk, ← h, ht j hj])
    have hs' : (j.castPred (Fin.ne_last_of_lt hjk)).succAbove s = t k hk := by
      refine Fin.succAbove_right_injective (p := k) ?_
      rw [ht k hk, ← ht j hj, ← hs]
      have := congrArg (fun φ => φ.toOrderHom s)
        (SimplexCategory.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk))
          (j := k.pred (Fin.ne_zero_of_lt hjk) |>.succ) (by
            simp only [Fin.succ_pred, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred]
            exact hjk))
      simp only [Fin.succ_pred, Fin.castSucc_castPred] at this
      exact this
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    refine eq_of_lift (k := s) ?_ (face (hs ▸ he₁ j hj)) (face (hs' ▸ he₁ k hk))
    have h := congrArg yonedaEquiv (hf.δ_pred_comp j k hj hk hjk)
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, ← he j hj, ← he k hk] at h
    exact (NatTrans.naturality_apply p _ _).trans (h.trans (NatTrans.naturality_apply p _ _).symm)
  obtain ⟨φ, hφ⟩ := hc.exists_lift_of_kanComplex
  refine ⟨φ ≫ p, fun j hj => yonedaEquiv.injective ?_⟩
  rw [← Category.assoc, hφ j hj, ← he j hj]
  change p.app _ (yonedaEquiv (yonedaEquiv.symm (e j hj))) = _
  rw [Equiv.apply_symm_apply]

end SSet
