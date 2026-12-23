import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Kan complexes from unique lifting

A simplicial set that lifts the simplices of a Kan complex uniquely from each vertex is itself a
Kan complex.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

/-- If every simplex of a Kan complex `B` lifts uniquely along `f : E ⟶ B` from each of its
vertices, then `E` is a Kan complex. A horn is pushed to the base and filled there; the lift of the
filler from the vertex of the horn that is common to all its faces restricts to each of them, by
uniqueness of lifts. -/
theorem kanComplex_of_existsUnique_lift {E B : SSet.{u}} (f : E ⟶ B) [KanComplex B]
    (hf : ∀ (n : ℕ) (i : ⦋0⦌ ⟶ ⦋n⦌) (b : B _⦋n⦌) (e : E _⦋0⦌), f.app _ e = B.map i.op b →
      ∃! x : E _⦋n⦌, f.app _ x = b ∧ E.map i.op x = e) :
    KanComplex E := by
  rw [KanComplex.iff]
  intro n i s hs
  obtain ⟨φ, hφ⟩ := horn.IsCompatible.exists_lift_of_kanComplex
    (f := fun j hj => s j hj ≫ f) (i := i) (by
      cases n with
      | zero => trivial
      | succ n =>
        intro j k hj hk hjk
        rw [← Category.assoc, ← Category.assoc, hs j k hj hk hjk])
  have hface : ∀ (j : Fin (n + 2)) (hj : j ≠ i), ∀ a : Fin (n + 1), j.succAbove a = i →
      ∀ (k : Fin (n + 2)) (hk : k ≠ i), ∀ b : Fin (n + 1), k.succAbove b = i →
      E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op (yonedaEquiv (s j hj)) =
        E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op (yonedaEquiv (s k hk)) := by
    intro j hj a ha k hk b hb
    wlog hjk : j ≤ k generalizing j k a b
    · exact (this k hk b hb j hj a ha (le_of_not_ge hjk)).symm
    rcases hjk.eq_or_lt with rfl | hjk
    · rw [Fin.succAbove_right_injective (ha.trans hb.symm)]
    cases n with
    | zero => exact absurd hjk (by have := Fin.succAbove_ne j a; omega)
    | succ n =>
      obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (x := a) (y := k.pred (Fin.ne_zero_of_lt hjk))
        (by rintro rfl; rw [Fin.succAbove_pred_of_lt _ _ hjk] at ha; exact hk ha)
      have hd : (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))).toOrderHom c = b :=
        Fin.succAbove_right_injective (p := k) (by
          have h := congrArg (fun g => g.toOrderHom c) (SimplexCategory.δ_comp_δ
            (i := j.castPred (Fin.ne_last_of_lt hjk)) (j := k.pred (Fin.ne_zero_of_lt hjk))
            (by rw [Fin.le_def]; simp only [Fin.coe_castPred, Fin.val_pred]; omega))
          simp only [Fin.succ_pred, Fin.castSucc_castPred] at h
          exact h.trans (((congrArg j.succAbove hc).trans ha).trans hb.symm))
      have hsk := congrArg (fun g => E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ c).op (yonedaEquiv g))
        (hs j k hj hk hjk)
      simp only [stdSimplex.yonedaEquiv_δ_comp] at hsk
      change E.map _ (E.map _ _) = E.map _ (E.map _ _) at hsk
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        SimplexCategory.const_comp, SimplexCategory.const_comp, hd] at hsk
      exact (congrArg (fun t => E.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ t).op _) hc.symm).trans
        hsk
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne i 0).symm
  have hd : ∀ (j : Fin (n + 2)) (hj : j ≠ i), f.app _ (yonedaEquiv (s j hj)) =
      B.δ j (yonedaEquiv φ) := fun j hj =>
    (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv (hφ j hj)).symm.trans
      (stdSimplex.yonedaEquiv_δ_comp φ j))
  have hvertex : ∀ (j : Fin (n + 2)) (hj : j ≠ i) (b : Fin (n + 1)), j.succAbove b = i →
      f.app _ (E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op (yonedaEquiv (s j hj))) =
        B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op (yonedaEquiv φ) := by
    intro j hj b hb
    rw [NatTrans.naturality_apply, hd j hj]
    change B.map _ (B.map _ _) = _
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
    exact congrArg (fun t => B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ t).op _) hb
  obtain ⟨x, ⟨hx, hxi⟩, -⟩ := hf (n + 1) (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i) (yonedaEquiv φ) _
    (hvertex _ (Fin.succAbove_ne i 0) a ha)
  refine ⟨yonedaEquiv.symm x, fun j hj => yonedaEquiv.injective ?_⟩
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj.symm
  obtain ⟨_, _, huniq⟩ := hf n (SimplexCategory.const ⦋0⦌ ⦋n⦌ b) _
    (E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op (yonedaEquiv (s j hj)))
    ((NatTrans.naturality_apply f _ _).trans (congrArg _ (hd j hj)))
  refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨hd j hj, rfl⟩).symm
  · exact (NatTrans.naturality_apply f (SimplexCategory.δ j).op x).trans (congrArg _ hx)
  · change E.map _ (E.map _ x) = _
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
    exact ((congrArg (fun t => E.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ t).op x) hb).trans
      hxi).trans (hface _ (Fin.succAbove_ne i 0) a ha j hj b hb)

end SSet
