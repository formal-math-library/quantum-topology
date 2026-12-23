import Canon.Models.CoherentNerve.Horn

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial SSet

/-- Two faces `j < k` of `[n + 2]` meet in a face of codimension two containing every vertex
`x` other than `j` and `k`. -/
lemma exists_codimTwo {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k) {x : Fin (n + 3)}
    (hxj : x ≠ j) (hxk : x ≠ k) :
    ∃ c : Fin (n + 1), j.succAbove ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove c) = x ∧
      k.succAbove ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove c) = x := by
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hxk
  have hbj : b ≠ j.castPred (Fin.ne_last_of_lt hjk) := by
    rintro rfl
    rw [Fin.succAbove_castPred_of_lt _ _ hjk] at hb
    exact hxj hb.symm
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hbj
  have H : j.castPred (Fin.ne_last_of_lt hjk) ≤ k.pred (Fin.ne_zero_of_lt hjk) := by
    rw [Fin.le_iff_val_le_val, Fin.coe_castPred, Fin.val_pred]
    have := Fin.lt_def.1 hjk
    omega
  have h := SimplexCategory.δ_comp_δ H
  rw [Fin.succ_pred, Fin.castSucc_castPred] at h
  have h' := congrArg (fun f => f.toOrderHom c) h
  refine ⟨c, ?_, by rw [hc, hb]⟩
  calc j.succAbove ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove c)
      = k.succAbove ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove c) := h'.symm
    _ = x := by rw [hc, hb]

/-- Among three or more vertices, some vertex differs from two given ones. -/
lemma exists_ne_ne {n : ℕ} (i x : Fin (n + 3)) : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ x := by
  by_cases h0 : (0 : Fin (n + 3)) ≠ i ∧ (0 : Fin (n + 3)) ≠ x
  · exact ⟨0, h0⟩
  by_cases h1 : (1 : Fin (n + 3)) ≠ i ∧ (1 : Fin (n + 3)) ≠ x
  · exact ⟨1, h1⟩
  refine ⟨2, ?_, ?_⟩ <;> intro h2 <;>
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, not_and,
      not_not] at h0 h1 h2 <;> omega

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- In a compatible family of simplicial functors on the faces of `Λ[n + 2, i]`, the faces
`j < k` agree on the objects of their common face. -/
lemma facesAgree_obj {n : ℕ} {i : Fin (n + 3)}
    (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj)))
    (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) (c : Fin (n + 1)) :
    (F j hj).obj (SimplicialThickening.mk
        (ULift.up ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove c))) =
      (F k hk).obj (SimplicialThickening.mk
        (ULift.up ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove c))) :=
  congrArg (fun G => G.obj (SimplicialThickening.mk (ULift.up c)))
    (facesAgree C F hF j k hj hk hjk)

/-- A compatible family of simplicial functors on the faces of `Λ[n + 2, i]` has one object for
each vertex of `[n + 2]`: the face `j` sends its vertex `k` to the object of the vertex
`j.succAbove k` (HTT 1.1.5.10). -/
theorem exists_hornObj {n : ℕ} {i : Fin (n + 3)}
    (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) :
    ∃ o : Fin (n + 3) → C, ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
      (F j hj).obj (SimplicialThickening.mk (ULift.up k)) = o (j.succAbove k) := by
  choose jx hjx using fun x : Fin (n + 3) => exists_ne_ne i x
  choose ax hax using fun x : Fin (n + 3) => Fin.exists_succAbove_eq (hjx x).2.symm
  refine ⟨fun x => (F (jx x) (hjx x).1).obj (SimplicialThickening.mk (ULift.up (ax x))), ?_⟩
  intro j hj k
  set x := j.succAbove k with hx
  have hxj : x ≠ j := Fin.succAbove_ne j k
  rcases lt_trichotomy j (jx x) with hlt | heq | hgt
  · obtain ⟨c, hc₁, hc₂⟩ := exists_codimTwo hlt hxj (hjx x).2.symm
    have e₁ : k = ((jx x).pred (Fin.ne_zero_of_lt hlt)).succAbove c :=
      Fin.succAbove_right_injective (hx.symm.trans hc₁.symm)
    have e₂ : ax x = (j.castPred (Fin.ne_last_of_lt hlt)).succAbove c :=
      Fin.succAbove_right_injective ((hax x).trans hc₂.symm)
    have h := facesAgree_obj F hF j (jx x) hj (hjx x).1 hlt c
    rw [← e₁, ← e₂] at h
    exact h
  · have e : ax x = k := by
      have h := hax x
      rw [← heq] at h
      exact Fin.succAbove_right_injective (h.trans hx)
    change _ = (F (jx x) (hjx x).1).obj (SimplicialThickening.mk (ULift.up (ax x)))
    rw [e]
    revert hj
    rw [heq]
    intro hj
    rfl
  · obtain ⟨c, hc₁, hc₂⟩ := exists_codimTwo hgt (hjx x).2.symm hxj
    have e₁ : k = ((jx x).castPred (Fin.ne_last_of_lt hgt)).succAbove c :=
      Fin.succAbove_right_injective (hx.symm.trans hc₂.symm)
    have e₂ : ax x = (j.pred (Fin.ne_zero_of_lt hgt)).succAbove c :=
      Fin.succAbove_right_injective ((hax x).trans hc₁.symm)
    have h := facesAgree_obj F hF (jx x) j (hjx x).1 hj hgt c
    rw [← e₁, ← e₂] at h
    exact h.symm

end Canon.Models.CoherentNerve
