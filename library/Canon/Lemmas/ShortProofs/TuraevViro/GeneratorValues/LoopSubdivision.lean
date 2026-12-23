/-
A loop between two 2-cells cut by a new vertex.
-/
import Canon.Lemmas.CombinatorialMap.VertexInsertion
import Canon.Lemmas.StringNet.VertexMoveCells
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingBases

/-!
# A loop cut by a vertex

A side `d` between two 2-cells is cut by a vertex of valency two; the side becomes two, the first
half and the half after it, and the words of the two cells get one side more.  The first half ends
at two different vertices, also when `d` is a loop.

## Main results

* `exists_subdivided`: the decomposition, its orientation and first sides, and the two words.
-/

universe t

namespace ShortProofs.TuraevViroExtended

open Equiv StringNet CombinatorialMapB

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- A side of another 2-cell, and a side after the first one, are other sides. -/
theorem ne_of_mem_word {d : D} {K : List D} (hne : M.face d ≠ M.face (M.flip d))
    (hw : walk M d = d :: K) {x : D} (hx : x ∈ K) : x ≠ d ∧ x ≠ M.flip d := by
  refine ⟨fun e => ?_, fun e => hne ?_⟩
  · have h := nodup_walk (M := M) d
    rw [hw, List.nodup_cons] at h
    exact h.1 (e ▸ hx)
  · rw [← e]
    exact ((mem_walk_iff M d x).1 (by rw [hw]; exact List.mem_cons_of_mem _ hx)).symm

/-- **A side between two 2-cells cut by a vertex.** -/
theorem exists_subdivided (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})
    {d : D} (hne : M.face d ≠ M.face (M.flip d))
    {K₁ K₂ : List D} (hw₁ : walk M d = d :: K₁) (hw₂ : walk M (M.flip d) = M.flip d :: K₂) :
    ∃ (V₁ E₁ F₁ : Type t) (M₁ : CombinatorialMapB (D ⊕ Bool) V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ : {b : F₁ → D ⊕ Bool // ∀ f, M₁.face (b f) = f}),
      M₁.IsVertexErasure M Sum.inl (Sum.inr false) ∧
        (∀ x, o.1 x = o₁.1 (Sum.inl x)) ∧
        (∀ f, base₁.1 (M₁.face (Sum.inl (base.1 f))) = Sum.inl (base.1 f)) ∧
        M₁.flip (Sum.inl d) = Sum.inr true ∧ M₁.flip (Sum.inr false) = Sum.inl (M.flip d) ∧
        M₁.rot (Sum.inr false) = Sum.inr true ∧
        (∀ x, isMerged M₁ Sum.inl (Sum.inr false) x = true ↔ x = d ∨ x = M.flip d) ∧
        M₁.vert (Sum.inl d) ≠ M₁.vert (Sum.inr true) ∧
        M₁.face (Sum.inl d) ≠ M₁.face (Sum.inr true) ∧
        walk M₁ (Sum.inl d) = Sum.inl d :: Sum.inr false :: K₁.map Sum.inl ∧
        walk M₁ (Sum.inl (M.flip d)) =
          Sum.inl (M.flip d) :: Sum.inr true :: K₂.map Sum.inl := by
  obtain ⟨V₁, E₁, F₁, M₁, he, hflip⟩ := M.exists_isVertexErasure_inl d
  have hrot : M₁.rot (Sum.inr false) = Sum.inr true := by
    have h := he.range_eq
    rcases hr : M₁.rot (Sum.inr false) with x | b
    · have : Sum.inl x ∈ Set.range (Sum.inl : D → D ⊕ Bool) := ⟨x, rfl⟩
      rw [h] at this
      exact absurd (Or.inr (Set.mem_singleton_iff.2 hr.symm)) this
    · cases b
      · exact absurd hr he.rot_ne
      · rfl
  have hflip' : M₁.flip (Sum.inr true) = Sum.inl d := by rw [← hflip, M₁.flip_flip]
  have hfalse : M₁.flip (Sum.inr false) = Sum.inl (M.flip d) := by
    rcases hr : M₁.flip (Sum.inr false) with x | b
    · have h := he.flip_apply_flip x hr.symm
      rw [hrot, hflip'] at h
      rw [← Sum.inl_injective h, M.flip_flip]
    · cases b
      · exact absurd hr (M₁.flip_ne _)
      · exact absurd (hrot.trans hr.symm) he.rot_ne_flip
  have hmerged : ∀ x, isMerged M₁ Sum.inl (Sum.inr false) x = true ↔ x = d ∨ x = M.flip d :=
    fun x => by
      rw [isMerged_eq_true_iff, hrot, hflip', hfalse, Sum.inl_injective.eq_iff,
        Sum.inl_injective.eq_iff, or_comm]
  have hne' : M.face (M.flip d) ≠ M.face (M.flip (M.flip d)) := by
    rw [M.flip_flip]
    exact hne.symm
  have hsingle : ∀ K : List D, (∀ x ∈ K, x ≠ d ∧ x ≠ M.flip d) →
      (K.flatMap fun y => sides M₁ (isMerged M₁ Sum.inl (Sum.inr false) y) (Sum.inl y)) =
        K.map Sum.inl := fun K hK => by
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun y hy => ?_
    rw [Bool.eq_false_iff.2 fun h => ((hmerged y).1 h).elim (hK y hy).1 (hK y hy).2]
    rfl
  have hstep : (M₁.rot⁻¹ * M₁.flip) (Sum.inl d) = Sum.inr false := by
    rw [Perm.mul_apply, hflip, Perm.inv_eq_iff_eq, hrot]
  have hstep' : (M₁.rot⁻¹ * M₁.flip) (Sum.inl (M.flip d)) = Sum.inr true := by
    rw [Perm.mul_apply, ← hfalse, M₁.flip_flip, Perm.inv_eq_iff_eq, ← hrot, he.rot_rot]
  refine ⟨V₁, E₁, F₁, M₁,
    ⟨Sum.elim o.1 fun b => cond b (!o.1 d) (o.1 d), ?_⟩,
    ⟨fun f => Sum.inl (base.1 (he.faceEquiv.symm f)), fun f => ?_⟩,
    he, fun x => rfl, fun f => ?_, hflip, hfalse, hrot, hmerged, fun e => ?_, fun e => hne ?_,
    ?_, ?_⟩
  · rintro (x | b)
    · by_cases h₁ : x = d
      · subst h₁
        rw [hflip]
        rfl
      · by_cases h₂ : x = M.flip d
        · subst h₂
          rw [show M₁.flip (Sum.inl (M.flip d)) = Sum.inr false by rw [← hfalse, M₁.flip_flip]]
          simp [o.2]
        · rw [← he.flip_apply x (fun e => h₂ (Sum.inl_injective (e.trans hfalse)))
            fun e => h₁ (Sum.inl_injective (e.trans (hrot ▸ hflip')))]
          exact o.2 x
    · cases b
      · rw [hfalse]
        simp [o.2]
      · rw [hflip']
        simp
  · rw [← he.faceEquiv_face, base.2, Equiv.apply_symm_apply]
  · show Sum.inl (base.1 (he.faceEquiv.symm (M₁.face (Sum.inl (base.1 f))))) = _
    rw [← he.faceEquiv_face, base.2, Equiv.symm_apply_apply]
  · have h₂ : M₁.vert (Sum.inl d) = M₁.vert (Sum.inr false) :=
      e.trans (by rw [← hrot, M₁.vert_rot_eq])
    obtain ⟨i, hi⟩ := (M₁.vert_eq_iff _ _).1 h₂.symm
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (M₁.rot ^ n) (Sum.inr false) = Sum.inl d :=
      Perm.SameCycle.exists_nat_pow_eq ⟨i, hi⟩
    have h₃ : ∀ n, ∃ b, (M₁.rot ^ n) (Sum.inr false) = Sum.inr b := by
      intro n
      induction n with
      | zero => exact ⟨false, rfl⟩
      | succ n ih =>
        obtain ⟨b, hb⟩ := ih
        rw [pow_succ', Perm.mul_apply, hb]
        cases b
        · exact ⟨true, hrot⟩
        · exact ⟨false, by rw [← hrot, he.rot_rot]⟩
    obtain ⟨b, hb⟩ := h₃ n
    exact Sum.inr_ne_inl (hb.symm.trans hn)
  · refine (he.face_eq_iff _ _).2 (e.trans ?_)
    rw [← hstep']
    exact ((M₁.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  · rw [walk_eq_flatMap_sides he, hw₁, List.flatMap_cons, (hmerged d).2 (Or.inl rfl),
      hsingle K₁ fun x hx => ne_of_mem_word hne hw₁ hx]
    show [Sum.inl d, (M₁.rot⁻¹ * M₁.flip) (Sum.inl d)] ++ _ = _
    rw [hstep]
    rfl
  · rw [walk_eq_flatMap_sides he, hw₂, List.flatMap_cons, (hmerged _).2 (Or.inr rfl),
      hsingle K₂ fun x hx => ?_]
    · show [Sum.inl (M.flip d), (M₁.rot⁻¹ * M₁.flip) (Sum.inl (M.flip d))] ++ _ = _
      rw [hstep']
      rfl
    · have := ne_of_mem_word hne' hw₂ hx
      rw [M.flip_flip] at this
      exact this.symm

end ShortProofs.TuraevViroExtended
