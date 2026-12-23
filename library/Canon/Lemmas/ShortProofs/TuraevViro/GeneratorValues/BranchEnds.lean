/-
A branch of a spine read off its rim.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandPoints
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTurns

/-!
# A branch read off the rim

When the rim of a spine, read round, goes out along an arc and comes back along it, the inner
points of the arc have no other edges of the spine and each of its two ends keeps two.

## Main results

* `branch_of_round`: **the branch.**
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open StringNet

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ : Set E}

/-- **A branch of a spine.**  The rim `L` runs along `AP`, out along `AQ`, along `Z₁` and back. -/
theorem branch_of_round {L X AP AQ Z₁ Z₂ : List D}
    (hL : L = X ++ (AP ++ (AQ ++ (Z₁ ++ ((AQ.map M.flip).reverse ++ Z₂)))))
    (hnd : L.Nodup) (hchain : L.IsChain fun x y => IsNextIn M Γ y (M.flip x))
    (hΓ : ∀ x ∈ L, M.edge x ∈ Γ) (hP : AP ≠ []) (hQ : AQ ≠ []) (h₁ : Z₁ ≠ []) (h₂ : Z₂ ≠ [])
    (hone₁ : M.flip (Z₁.getLast h₁) ≠ Z₁.head h₁) (hone₂ : M.flip (AP.getLast hP) ≠ Z₂.head h₂) :
    (∀ b ∈ AQ.tail, ∀ d, M.vert d = M.vert b → M.edge d ∈ Γ → d ∈ AQ ∨ M.flip d ∈ AQ) ∧
      ∀ z, z = M.vert (AQ.head hQ) ∨ z = M.vert (M.flip (AQ.getLast hQ)) →
        ∃ d₁ d₂, d₁ ≠ d₂ ∧ M.vert d₁ = z ∧ M.vert d₂ = z ∧
          (M.edge d₁ ∈ Γ ∧ d₁ ∉ AQ ∧ M.flip d₁ ∉ AQ) ∧
          (M.edge d₂ ∈ Γ ∧ d₂ ∉ AQ ∧ M.flip d₂ ∉ AQ) := by
  subst hL
  set B := (AQ.map M.flip).reverse with hB
  have hB0 : B ≠ [] := by simpa [hB] using hQ
  obtain ⟨-, hc₁, -⟩ := List.isChain_append.1 hchain
  obtain ⟨-, hc₂, hPQ⟩ := List.isChain_append.1 hc₁
  obtain ⟨hcQ, hc₃, hQZ⟩ := List.isChain_append.1 hc₂
  obtain ⟨-, hc₄, hZB⟩ := List.isChain_append.1 hc₃
  obtain ⟨hcB, -, hBZ⟩ := List.isChain_append.1 hc₄
  obtain ⟨-, -, hnX⟩ := List.nodup_append.1 hnd
  obtain ⟨-, hn₂, hnP⟩ := List.nodup_append.1 (List.nodup_append.1 hnd).2.1
  obtain ⟨-, hn₃, hnQ⟩ := List.nodup_append.1 hn₂
  obtain ⟨-, hn₄, hnZ⟩ := List.nodup_append.1 hn₃
  obtain ⟨-, -, hnB⟩ := List.nodup_append.1 hn₄
  have hflip : ∀ d, M.flip d ∈ AQ → d ∈ B := fun d hd => List.mem_reverse.2
    (List.mem_map.2 ⟨_, hd, M.flip_flip d⟩)
  have hflip' : ∀ d, M.flip d ∈ B → d ∈ AQ := fun d hd => by
    obtain ⟨c, hc, e⟩ := List.mem_map.1 (List.mem_reverse.1 hd)
    exact M.flip.injective e ▸ hc
  refine ⟨fun b hb d hd hdΓ => ?_, fun z hz => ?_⟩
  · obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hQ
    obtain ⟨u, v, ht⟩ := List.mem_iff_append.1 hb
    simp only [List.tail_cons] at ht
    subst ht
    set a := (c :: u).getLast (List.cons_ne_nil _ _)
    have hab : IsNextIn M Γ b (M.flip a) := by
      rw [← List.cons_append] at hcQ
      exact (List.isChain_append.1 hcQ).2.2 _ (List.getLast?_eq_some_getLast _) _ rfl
    have hba : IsNextIn M Γ (M.flip a) b := by
      have e : B = (v.map M.flip).reverse ++ M.flip b :: ((c :: u).map M.flip).reverse := by
        simp [hB]
      rw [e] at hcB
      have h := (List.isChain_append.1 hcB).2.1.rel_head? (y := M.flip a)
        (by rw [List.head?_reverse, List.getLast?_map,
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; rfl)
      rwa [M.flip_flip] at h
    rcases hab.eq_or_eq hba hdΓ hd with rfl | rfl
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      rw [M.flip_flip, ← List.cons_append]
      exact List.mem_append_left _ (List.getLast_mem _)
  · rcases hz with rfl | rfl
    · refine ⟨M.flip (AP.getLast hP), Z₂.head h₂, hone₂, ?_, ?_, ⟨?_, fun e => ?_, fun e => ?_⟩,
        hΓ _ ?_, fun e => ?_, fun e => ?_⟩
      · exact (hPQ _ (List.getLast?_eq_some_getLast hP) _
          (by rw [List.head?_append_of_ne_nil _ hQ, List.head?_eq_some_head hQ]; rfl)).vert_eq
      · have e := (hBZ _ (List.getLast?_eq_some_getLast hB0) _
          (List.head?_eq_some_head h₂)).vert_eq
        have e' : B.getLast hB0 = M.flip (AQ.head hQ) := by
          simp [hB, List.getLast_reverse, List.head_map]
        rw [e', M.flip_flip] at e
        exact e.symm
      · rw [M.edge_flip_eq]
        exact hΓ _ (List.mem_append_right _ (List.mem_append_left _ (List.getLast_mem hP)))
      · have := hflip _ ((M.flip_flip (M.flip (AP.getLast hP))).symm ▸ e)
        rw [M.flip_flip] at this
        exact hnP _ (List.getLast_mem hP) _ (by simp [this]) rfl
      · rw [M.flip_flip] at e
        exact hnP _ (List.getLast_mem hP) _ (by simp [e]) rfl
      · simp [List.head_mem h₂]
      · exact hnQ _ e _ (by simp [List.head_mem h₂]) rfl
      · exact hnB _ (hflip _ e) _ (List.head_mem h₂) rfl
    · refine ⟨M.flip (Z₁.getLast h₁), Z₁.head h₁, hone₁, ?_, ?_, ⟨?_, fun e => ?_, fun e => ?_⟩,
        hΓ _ ?_, fun e => ?_, fun e => ?_⟩
      · have e := (hZB _ (List.getLast?_eq_some_getLast h₁) _
          (by rw [List.head?_append_of_ne_nil _ hB0, List.head?_eq_some_head hB0]; rfl)).vert_eq
        have e' : B.head hB0 = M.flip (AQ.getLast hQ) := by
          simp [hB, List.head_reverse, List.getLast_map]
        rwa [e'] at e
      · exact ((hQZ _ (List.getLast?_eq_some_getLast hQ) _
          (by rw [List.head?_append_of_ne_nil _ h₁, List.head?_eq_some_head h₁]; rfl)).vert_eq).symm
      · rw [M.edge_flip_eq]
        exact hΓ _ (by simp [List.getLast_mem h₁])
      · have := hflip _ ((M.flip_flip (M.flip (Z₁.getLast h₁))).symm ▸ e)
        rw [M.flip_flip] at this
        exact hnZ _ (List.getLast_mem h₁) _ (by simp [this]) rfl
      · rw [M.flip_flip] at e
        exact hnQ _ e _ (by simp [List.getLast_mem h₁]) rfl
      · simp [List.head_mem h₁]
      · exact hnQ _ e _ (by simp [List.head_mem h₁]) rfl
      · exact hnZ _ (List.head_mem h₁) _ (by simp [hflip _ e]) rfl

end ShortProofs.TuraevViroExtended

end
