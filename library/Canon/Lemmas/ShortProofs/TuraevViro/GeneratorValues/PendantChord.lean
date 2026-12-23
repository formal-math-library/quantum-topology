/-
A chord from the free end of an edge across its 2-cell.
-/
import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingBases

/-!
# A chord from a free end

An edge with a free end lies on one 2-cell, with the other sides between its two.  A chord from
the free end to a corner at another vertex cuts the 2-cell into two; the free end becomes a
vertex of valency two and its two edges end at different vertices.

## Main results

* `exists_pendantChord`: the decomposition with the chord and the words of the two new 2-cells.
-/

universe t

namespace ShortProofs.TuraevViroExtended

open Equiv StringNet CombinatorialMapB

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The step from the first side of a walk is its second side. -/
theorem faceStep_eq_of_walk_eq_cons {a b : D} {L : List D} (h : walk M a = a :: b :: L) :
    (M.rot⁻¹ * M.flip) a = b := by
  have h1 : (walk M a)[1]? = some b := by rw [h]; rfl
  obtain ⟨hlt, h2⟩ := List.getElem?_eq_some_iff.1 h1
  simpa [walk, List.getElem_iterate] using h2

/-- **A chord from the free end of an edge.** -/
theorem exists_pendantChord {u : D} {W : List D} (hw : walk M u = u :: W ++ [M.flip u])
    (hW : ∃ x ∈ W, M.vert x ≠ M.vert (M.flip u)) :
    ∃ (V₂ E₂ F₂ : Type t) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂) (W₁ W₂ : List D) (x : D),
      W = W₁ ++ x :: W₂ ∧ M₂.IsEdgeErasure M Sum.inl (Sum.inr false) ∧
        M₂.flip (Sum.inr false) = Sum.inr true ∧ M₂.rot (Sum.inl u) = Sum.inr true ∧
        M₂.rot (Sum.inr true) = Sum.inl u ∧
        M₂.vert (Sum.inr false) ≠ M₂.vert (Sum.inl (M.flip u)) ∧
        walk M₂ (Sum.inr false) = Sum.inr false :: (u :: W₁).map Sum.inl ∧
        walk M₂ (Sum.inr true) = Sum.inr true :: (x :: W₂ ++ [M.flip u]).map Sum.inl := by
  obtain ⟨x, hx, hvx⟩ := hW
  obtain ⟨W₁, W₂, rfl⟩ := List.append_of_mem hx
  have hnd := nodup_walk (M := M) u
  rw [hw] at hnd
  have hxu : x ≠ u := fun e => by
    subst e
    simp at hnd
  have hfix : M.rot u = u := by
    have h1 := walk_of_eq_append (L₁ := u :: (W₁ ++ x :: W₂)) (L₂ := []) (d' := M.flip u) hw
    have h2 := faceStep_eq_of_walk_eq_cons h1
    rw [Perm.mul_apply, M.flip_flip, Perm.inv_eq_iff_eq] at h2
    exact h2.symm
  have hv : M.vert x ≠ M.vert u := fun e => hxu (by
    obtain ⟨i, hi⟩ := ((M.vert_eq_iff _ _).1 e.symm)
    rw [Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hi
    exact hi.symm)
  have hf : M.face x = M.face u :=
    (mem_walk_iff M u x).1 (by rw [hw]; simp)
  obtain ⟨V₂, E₂, F₂, M₂, he, hflip, hn₀, hn₁⟩ := M.exists_isEdgeErasure_inl hf hv
  have hlen : ∀ {a b : D ⊕ Bool}, (M₂.rot⁻¹ * M₂.flip) a = b → a ≠ b →
      ∃ L, walk M₂ a = a :: b :: L := by
    intro a b hab hne
    obtain ⟨L, hL⟩ : ∃ L, walk M₂ a = a :: L :=
      ⟨_, CombinatorialMapB.iterate_eq_cons_tail _ _ (walk_period_pos M₂ a)⟩
    rcases L with _ | ⟨c, L⟩
    · have hp : Function.minimalPeriod (⇑(M₂.rot⁻¹ * M₂.flip)) a = 1 := by
        simpa [walk] using congrArg List.length hL
      have hfa : (M₂.rot⁻¹ * M₂.flip) a = a := by
        have := Function.iterate_minimalPeriod (f := ⇑(M₂.rot⁻¹ * M₂.flip)) (x := a)
        rwa [hp, Function.iterate_one] at this
      exact absurd (hfa.symm.trans hab) hne
    · exact ⟨L, by rw [hL, ← faceStep_eq_of_walk_eq_cons hL, hab]⟩
  obtain ⟨L₀, hL₀⟩ := hlen hn₀ Sum.inr_ne_inl
  obtain ⟨L₁, hL₁⟩ := hlen hn₁ Sum.inr_ne_inl
  have hmap : (walk M u).map Sum.inl = Sum.inl u :: L₀ ++ Sum.inl x :: L₁ := by
    have h1 : (walk M u).map Sum.inl =
        (walk M₂ (Sum.inr false)).tail ++ (walk M₂ (M₂.flip (Sum.inr false))).tail :=
      he.map_iterate_faceStep _ hn₀.symm
    rw [hflip, hL₀, hL₁] at h1
    exact h1
  have hsplit : L₀ = W₁.map Sum.inl ∧ L₁ = (W₂ ++ [M.flip u]).map Sum.inl := by
    have h2 : (walk M u).map (Sum.inl (β := Bool)) =
        (Sum.inl u :: W₁.map Sum.inl) ++ Sum.inl x :: (W₂ ++ [M.flip u]).map Sum.inl := by
      rw [hw]
      simp
    have hn2 : ((walk M u).map (Sum.inl (β := Bool))).Nodup :=
      (nodup_walk (M := M) u).map Sum.inl_injective
    rw [h2] at hn2
    have hnot : ∀ {l r : List (D ⊕ Bool)} {c}, (l ++ c :: r).Nodup → c ∉ l ∧ c ∉ r := by
      intro l r c h
      simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at h
      exact ⟨fun hc => h.2.2 _ hc _ (Or.inl rfl) rfl, h.2.1.1⟩
    obtain ⟨hl, -, hr⟩ := (List.append_cons_inj_of_notMem (hnot hn2).1 (hnot hn2).2).1
      (h2.symm.trans hmap)
    exact ⟨(List.cons.inj hl).2.symm, hr.symm⟩
  have hru : M₂.rot (Sum.inl u) = Sum.inr true := by
    have := hn₀
    rw [Perm.mul_apply, hflip, Perm.inv_eq_iff_eq] at this
    exact this.symm
  refine ⟨V₂, E₂, F₂, M₂, W₁, W₂, x, rfl, he, hflip, hru, ?_, ?_, ?_, ?_⟩
  · obtain ⟨n, hn, hm⟩ := he.rot_apply u
    rw [hfix] at hn
    match n with
    | 0 => exact absurd (hn.trans hru) Sum.inl_ne_inr
    | 1 =>
      change Sum.inl u = M₂.rot (M₂.rot (Sum.inl u)) at hn
      rw [hru] at hn
      exact hn.symm
    | n + 2 =>
      have h1 := hm 1 (by omega)
      change M₂.rot (M₂.rot (Sum.inl u)) ∈ _ at h1
      rw [hru, hflip] at h1
      rcases h1 with h1 | h1
      · exact absurd (((congrArg M₂.vert h1).symm.trans (M₂.vert_rot_eq _)).trans
          (congrArg M₂.vert hflip.symm)) he.vert_ne
      · exact absurd (M₂.rot.injective (hru.trans h1.symm)) Sum.inl_ne_inr
  · intro e
    have h1 : M₂.rot (Sum.inl x) = Sum.inr false := by
      have := hn₁
      rw [Perm.mul_apply, ← hflip, M₂.flip_flip, Perm.inv_eq_iff_eq] at this
      exact this.symm
    rw [← h1, M₂.vert_rot_eq] at e
    exact hvx ((he.vert_eq_iff _ _).2 e)
  · rw [hL₀, hsplit.1]
    rfl
  · rw [hL₁, hsplit.2]
    rfl

end ShortProofs.TuraevViroExtended
