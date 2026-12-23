/-
Two immersed discs with the same rim word are joined by elementary steps.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Collar

/-!
# Discs with the same rim word

An immersion of a disc may be followed by an injective map and its lifted names may be renamed
injectively.  So two immersed discs on different sets of names whose rims have the same word of
images are joined by elementary steps.

## Main results

* `IsImmersed.comp`, `IsImmersed.map`: the two changes of names.
* `reach_of_map_eq`: the joining.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U U' V W : Type*} [DecidableEq U] [DecidableEq U'] [DecidableEq V]
  {π : U → V} {w : List U} {D : Finset (Finset U)}

omit [DecidableEq U] [DecidableEq V] in
/-- An injective map after an immersion. -/
theorem IsImmersed.comp (h : IsImmersed π w D) {φ : V → W} (hφ : Function.Injective φ) :
    IsImmersed (φ ∘ π) w D where
  injOn_inner t ht y hy s hs z hz hyw e := h.injOn_inner t ht y hy s hs z hz hyw (hφ e)
  side_ne p hp e := h.side_ne p hp (hφ e)
  isSide := h.isSide
  exists_inner := h.exists_inner
  corner_inj t ht s hs y hyt hys hyw i hi i' hi' hiw hiw' e :=
    h.corner_inj t ht s hs y hyt hys hyw i hi i' hi' hiw hiw' (hφ e)

omit [DecidableEq U] [DecidableEq V] in
/-- An injective renaming of the lifted names keeps an immersion. -/
theorem IsImmersed.map (h : IsImmersed π w D) {f : U → U'} (hf : Function.Injective f)
    {π' : U' → V} (hπ : ∀ u, π' (f u) = π u) :
    IsImmersed π' (w.map f) (D.image (Finset.image f)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht y hy s hs z hz hyw e
    obtain ⟨t, ht₀, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨s, hs₀, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨y, hy₀, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨z, hz₀, rfl⟩ := Finset.mem_image.1 hz
    rw [hπ, hπ] at e
    exact congrArg f (h.injOn_inner t ht₀ y hy₀ s hs₀ z hz₀
      (fun e' => hyw (List.mem_map.2 ⟨y, e', rfl⟩)) e)
  · intro p hp
    rw [sides_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa only [hπ] using h.side_ne q hq
  · intro t ht i hi k hk hiw hkw hik
    obtain ⟨t, ht₀, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨i, hi₀, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨k, hk₀, rfl⟩ := Finset.mem_image.1 hk
    rw [List.mem_map_of_injective hf] at hiw hkw
    rw [IsSide, sides_map, List.mem_map, List.mem_map]
    rcases h.isSide t ht₀ i hi₀ k hk₀ hiw hkw (fun e => hik (congrArg f e)) with e | e
    exacts [Or.inl ⟨_, e, rfl⟩, Or.inr ⟨_, e, rfl⟩]
  · intro t ht
    obtain ⟨t, ht₀, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨y, hy, hyw⟩ := h.exists_inner t ht₀
    exact ⟨f y, Finset.mem_image_of_mem f hy, by rwa [List.mem_map_of_injective hf]⟩
  · intro t ht s hs y hyt hys hyw i hi i' hi' hiw hiw' e
    obtain ⟨t, ht₀, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨s, hs₀, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨y, hy₀, rfl⟩ := Finset.mem_image.1 hyt
    obtain ⟨y', hy₁, e₁⟩ := Finset.mem_image.1 hys
    obtain rfl : y' = y := hf e₁
    obtain ⟨i, hi₀, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨i', hi₁, rfl⟩ := Finset.mem_image.1 hi'
    rw [List.mem_map_of_injective hf] at hyw hiw hiw'
    rw [hπ, hπ] at e
    exact congrArg f (h.corner_inj t ht₀ s hs₀ y' hy₀ hy₁ hyw i hi₀ i' hi₁ hiw hiw' e)

/-- **Two immersed discs with one word on their rims are joined by elementary steps.** -/
theorem reach_of_map_eq [Infinite V] {π' : U' → V} {w' : List U'} {D' : Finset (Finset U')}
    (hd : Disc w D) (hπ : IsImmersed π w D) (hd' : Disc w' D') (hπ' : IsImmersed π' w' D')
    (he : w.map π = w'.map π') :
    Reach (rimImage π w) (D.image (Finset.image π)) (D'.image (Finset.image π')) := by
  have hlen : w.length = w'.length := by simpa using congrArg List.length he
  let f : U → U' ⊕ U := fun u =>
    if h : u ∈ w then Sum.inl (w'[w.idxOf u]'(hlen ▸ List.idxOf_lt_length_iff.2 h)) else Sum.inr u
  have hf : Function.Injective f := fun u u' e => by
    by_cases hu : u ∈ w <;> by_cases hu' : u' ∈ w <;>
      simp only [f, dif_pos, dif_neg, hu, hu', not_false_eq_true, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq] at e
    · rw [hd'.nodup.getElem_inj_iff, List.idxOf_inj hu] at e
      exact e
    · exact e
  have hfw : w.map f = w'.map Sum.inl := List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by
    have hi : i < w.length := by simpa using h₁
    simp only [List.getElem_map, f, dif_pos (List.getElem_mem hi),
      hd.nodup.idxOf_getElem i hi]
  let ρ : U' ⊕ U → V := Sum.elim π' π
  have hρ : ∀ u, ρ (f u) = π u := fun u => by
    by_cases hu : u ∈ w
    · have hi := List.idxOf_lt_length_iff.2 hu
      have := List.getElem_of_eq he (i := w.idxOf u) (by simpa using hi)
      simp only [List.getElem_map, List.getElem_idxOf hi] at this
      simp only [f, dif_pos hu, ρ, Sum.elim_inl]
      exact this.symm
    · simp [f, dif_neg hu, ρ]
  have h1 : Disc (w.map f) (D.image (Finset.image f)) :=
    hd.map f fun _ _ _ _ _ _ _ _ e => hf e
  have h2 : Disc (w.map f) (D'.image (Finset.image Sum.inl)) :=
    hfw ▸ hd'.map Sum.inl fun _ _ _ _ _ _ _ _ e => Sum.inl_injective e
  have := reach_of_eqOn (π := ρ) (π' := ρ) h1 (hπ.map hf hρ) h2
    (hfw ▸ hπ'.map Sum.inl_injective fun _ => rfl) fun _ _ => rfl
  rw [show rimImage ρ (w.map f) = rimImage π w by
      rw [rimImage, rimImage, List.map_map]; simp [Function.comp_def, hρ],
    Finset.image_image, Finset.image_image] at this
  simpa [Function.comp_def, Finset.image_image, hρ, ρ] using this

end ShortProofs.TuraevViroExtended.DiscMoves
