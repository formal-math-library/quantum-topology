import Canon.Lemmas.StateCircles.CableLoops

/-!
# A cap on two neighbouring copies of a cut cable

In the setting of `Canon.Lemmas.StateCircles.CableCut`, for the base diagram of a knot: if the
pairing that closes up the cut `(k + 2)`-th cable joins the ends at `d₀` of two neighbouring
copies, the two copies can be removed.  What is left is the cut `k`-th cable, closed up by the
pairing in which the points that were joined to the far ends of the two copies are joined to
each other; the Kauffman state sum is unchanged, up to a factor `-A² - A⁻²` when the far ends
of the two copies were joined to each other.

* `StateCircles.Cable.stateSumAt_cutEdge_cap`: the statement.

The proof passes the two copies through the diagram (`StateCircles.stateSumAt_cutEdge_rails`)
and then recognises the smaller cable inside the larger one
(`StateCircles.stateSumAt_subdiagram`).
-/

namespace StateCircles

namespace Cable

open Sum

variable {H : Type*} {α a b : H → H} {t : H → Bool}

/-- **Two neighbouring copies joined by a cap can be removed from a cut cable of a knot.**
The base diagram is a knot diagram (`hK`: the darts at which the oriented strand leaves form one
cycle of "an arc, then straight across", and so do the others).  The `k + 2` copies of the arc
at `d₀` are cut and closed up by a pairing `κ₂` of the `2 (k + 2)` ends that joins the ends
`inl j`, `inl (j + 1)` of the copies `j` and `j + 1`.  Let `κ₀` be the pairing of the `2 k` ends
of the cut `k`-cable obtained by removing these two copies and joining the points that `κ₂`
joined to their other ends `inr j`, `inr (j + 1)`.  Then the state sum of the first closed
diagram is the state sum of the second, times `-A² - A⁻²` if `κ₂` also joins `inr j` to
`inr (j + 1)`. -/
theorem stateSumAt_cutEdge_cap [Finite H] (h : IsBase α a b t) {out : H → Bool}
    (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)
    (hK : ∀ d d', out d = out d' → (baseStrandPerm h).SameCycle d d')
    (d₀ : H) {k j : ℕ} (hj : j ≤ k) {up : Fin k → Fin (k + 2)}
    (hup : ∀ i, (up i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 2)
    {Q₂ Q₀ : Type*} [DecidableEq Q₂] [Fintype Q₂] [DecidableEq Q₀] [Fintype Q₀]
    {cr₂ : H × Fin (k + 2) × Fin (k + 2) → Q₂} {cr₀ : H × Fin k × Fin k → Q₀}
    (hS₂ : IsSmoothingPair (edge α a b t (k + 2)) (pairA a (k + 2)) (pairB b (k + 2)) cr₂)
    (hS₀ : IsSmoothingPair (edge α a b t k) (pairA a k) (pairB b k) cr₀)
    (hcr₂ : Function.Surjective cr₂) (hcr₀ : Function.Surjective cr₀)
    {R : Type*} [CommRing R] (A : Rˣ) (g₂ : Q₂ → Fin 3) (g₀ : Q₀ → Fin 3)
    {κ₂ : Fin (k + 2) ⊕ Fin (k + 2) → Fin (k + 2) ⊕ Fin (k + 2)}
    {κ₀ : Fin k ⊕ Fin k → Fin k ⊕ Fin k}
    (hκ : ∀ p, κ₂ (κ₂ p) = p) (hκne : ∀ p, κ₂ p ≠ p)
    (hκ₀ : ∀ p, κ₀ (κ₀ p) = p) (hκ₀ne : ∀ p, κ₀ p ≠ p)
    (hcap : κ₂ (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩)
    (hmid : ∀ x, κ₂ (Sum.map up up x) ≠ inr ⟨j, by omega⟩ →
      κ₂ (Sum.map up up x) ≠ inr ⟨j + 1, by omega⟩ → Sum.map up up (κ₀ x) = κ₂ (Sum.map up up x))
    (hleft : ∀ x, κ₂ (Sum.map up up x) = inr ⟨j, by omega⟩ →
      Sum.map up up (κ₀ x) = κ₂ (inr ⟨j + 1, by omega⟩))
    (hright : ∀ x, κ₂ (Sum.map up up x) = inr ⟨j + 1, by omega⟩ →
      Sum.map up up (κ₀ x) = κ₂ (inr ⟨j, by omega⟩)) :
    stateSumAt A (cutEdge α a b t out (k + 2) d₀ κ₂) (pairA a (k + 2)) (pairB b (k + 2)) cr₂ g₂
        Finset.univ =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (if κ₂ (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0) *
        stateSumAt A (cutEdge α a b t out k d₀ κ₀) (pairA a k) (pairB b k) cr₀ g₀ Finset.univ := by
  obtain ⟨Q, hQ, hlast, hinj, hsurj⟩ := exists_strand_period h hK d₀
  have hj0 : j < k + 2 := by omega
  have hj1 : j + 1 < k + 2 := by omega
  -- the two copies pass through the diagram
  rw [stateSumAt_cutEdge_rails h (k + 2) ho_α ho_ab d₀ hlast hinj hS₂ A g₂ hκ hκne ⟨j, hj0⟩
    ⟨j + 1, hj1⟩ rfl hcap]
  set LC := ladderCrossings cr₂ (rail h (k + 2) out d₀ ⟨j, hj0⟩)
    (rail h (k + 2) out d₀ ⟨j + 1, hj1⟩) (Q * (k + 2)) with hLC
  -- the crossings met by the two copies
  have hrow : ∀ x, RailRow t out k j x → cr₂ x ∈ LC := by
    intro x hx
    rw [railRow_iff hj] at hx
    refine (mem_ladderCrossings_rail h (k + 2) ho_ab d₀ hsurj hS₂ _ _ _).2 ⟨x, rfl, ?_⟩
    rcases hx with hx | hx
    · exact Or.inl (Fin.ext hx)
    · exact Or.inr (Fin.ext hx)
  have honrail : ∀ x, OnRail a t out k j x → cr₂ x ∈ LC := by
    rintro x (hx | hx)
    · exact hrow x hx
    · rw [← hS₂.cr_a]
      exact hrow _ hx
  have hLCrail : ∀ x, cr₂ x ∈ LC → OnRail a t out k j x := by
    intro x hx
    obtain ⟨y, hy, hrow'⟩ := (mem_ladderCrossings_rail h (k + 2) ho_ab d₀ hsurj hS₂ _ _ _).1 hx
    have hy' : OnRail a t out k j y := by
      refine Or.inl ((railRow_iff hj y).2 ?_)
      rcases hrow' with e | e
      · exact Or.inl (congrArg Fin.val e)
      · exact Or.inr (congrArg Fin.val e)
    rcases hS₂.fibre x y hy with e | e | e | e
    · rwa [e] at hy'
    · rwa [e, onRail_pairA h] at hy'
    · rwa [e, onRail_pairB h ho_ab hj] at hy'
    · rwa [e, onRail_pairA h, onRail_pairB h ho_ab hj] at hy'
  -- the crossings of the smaller cable among those of the larger one
  set ι : Q₀ → Q₂ := fun c => cr₂ (embed a t out k j (Function.surjInv hcr₀ c)) with hι
  have hcr : ∀ x, cr₂ (embed a t out k j x) = ι (cr₀ x) := by
    intro x
    have h1 : cr₀ (Function.surjInv hcr₀ (cr₀ x)) = cr₀ x := Function.surjInv_eq hcr₀ _
    show _ = cr₂ (embed a t out k j (Function.surjInv hcr₀ (cr₀ x)))
    rcases hS₀.fibre x _ h1 with e | e | e | e
    · rw [e]
    · rw [e, embed_pairA h, hS₂.cr_a]
    · rw [e, embed_pairB h ho_ab hj, hS₂.cr_b]
    · rw [e, embed_pairA h, embed_pairB h ho_ab hj, hS₂.cr_a, hS₂.cr_b]
  have hιinj : Function.Injective ι := by
    intro c c' e
    have e' : cr₂ (embed a t out k j (Function.surjInv hcr₀ c)) =
        cr₂ (embed a t out k j (Function.surjInv hcr₀ c')) := e
    have hc : cr₀ (Function.surjInv hcr₀ c) = c := Function.surjInv_eq hcr₀ c
    have hc' : cr₀ (Function.surjInv hcr₀ c') = c' := Function.surjInv_eq hcr₀ c'
    rw [← hc, ← hc']
    rcases hS₂.fibre _ _ e' with e1 | e1 | e1 | e1
    · rw [embed_injective e1]
    · rw [← embed_pairA h] at e1
      rw [embed_injective e1, hS₀.cr_a]
    · rw [← embed_pairB h ho_ab hj] at e1
      rw [embed_injective e1, hS₀.cr_b]
    · rw [← embed_pairB h ho_ab hj, ← embed_pairA h] at e1
      rw [embed_injective e1, hS₀.cr_a, hS₀.cr_b]
  have himage : Finset.univ \ LC = (Finset.univ : Finset Q₀).image ι := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      obtain ⟨x, rfl⟩ := hcr₂ c
      have hx : ¬ OnRail a t out k j x := fun ho => hc (honrail x ho)
      obtain ⟨x', rfl⟩ := (mem_range_embed hj x).2 hx
      exact ⟨cr₀ x', (hcr x').symm⟩
    · rintro ⟨c₀, rfl⟩ hc
      obtain ⟨x', rfl⟩ := hcr₀ c₀
      rw [← hcr] at hc
      exact (mem_range_embed hj _).1 ⟨x', rfl⟩ (hLCrail _ hc)
  rw [himage]
  -- the smaller cable inside the larger one
  have hS₂' : IsSmoothingPair (cutEdge α a b t out (k + 2) d₀ κ₂) (pairA a (k + 2))
      (pairB b (k + 2)) cr₂ :=
    hS₂.rewire (cutDart_injective h (k + 2) d₀)
      (fun p => ⟨p.swap, edge_cutDart h (k + 2) ho_α ho_ab d₀ p⟩) hκ hκne
  have hS₀' : IsSmoothingPair (cutEdge α a b t out k d₀ κ₀) (pairA a k) (pairB b k) cr₀ :=
    hS₀.rewire (cutDart_injective h k d₀)
      (fun p => ⟨p.swap, edge_cutDart h k ho_α ho_ab d₀ p⟩) hκ₀ hκ₀ne
  have hpass : ∀ x, x ∉ Set.range (embed a t out k j) →
      cr₂ x ∉ (Finset.univ : Finset Q₀).image ι ∧ passOn g₂ LC (cr₂ x) = 2 := by
    intro x hx
    have ho : OnRail a t out k j x := by
      by_contra hn
      exact hx ((mem_range_embed hj x).2 hn)
    have hmem := honrail x ho
    refine ⟨?_, if_pos hmem⟩
    rw [← himage]
    simp [hmem]
  have hret : ∀ x', ∃ n : ℕ, embed a t out k j (cutEdge α a b t out k d₀ κ₀ x') =
      cutEdge α a b t out (k + 2) d₀ κ₂ ((fun y => pairA a (k + 2) (pairB b (k + 2)
        (cutEdge α a b t out (k + 2) d₀ κ₂ y)))^[n] (embed a t out k j x')) ∧
      ∀ i < n, cutEdge α a b t out (k + 2) d₀ κ₂ ((fun y => pairA a (k + 2) (pairB b (k + 2)
        (cutEdge α a b t out (k + 2) d₀ κ₂ y)))^[i] (embed a t out k j x')) ∉
          Set.range (embed a t out k j) := by
    intro x'
    obtain ⟨v, hp, hv⟩ := exists_passes_embed h ho_α ho_ab hj d₀ κ₂ hQ hlast hinj hup hκ hcap
      hmid hleft hright x'
    exact hp.exists_return hv
  rw [stateSumAt_subdiagram A hS₂' hS₀' embed_injective hιinj hcr (embed_pairA h)
    (embed_pairB h ho_ab hj) (passOn g₂ LC) g₀ Finset.univ
    (fun c' hc' => absurd (Finset.mem_univ c') hc') hpass hret,
    card_strands_not_meeting_embed h ho_α ho_ab hj d₀ κ₂ hκ hκne hcap hQ hlast hinj hsurj]

/-- **The cap at the other end.**  The statement of `StateCircles.Cable.stateSumAt_cutEdge_cap`
for a pairing that joins the ends `inr j`, `inr (j + 1)` of two neighbouring copies at the far
end `α d₀` of the cut arc. -/
theorem stateSumAt_cutEdge_cap_top [Finite H] (h : IsBase α a b t) {out : H → Bool}
    (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)
    (hK : ∀ d d', out d = out d' → (baseStrandPerm h).SameCycle d d')
    (d₀ : H) {k j : ℕ} (hj : j ≤ k) {up : Fin k → Fin (k + 2)}
    (hup : ∀ i, (up i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 2)
    {Q₂ Q₀ : Type*} [DecidableEq Q₂] [Fintype Q₂] [DecidableEq Q₀] [Fintype Q₀]
    {cr₂ : H × Fin (k + 2) × Fin (k + 2) → Q₂} {cr₀ : H × Fin k × Fin k → Q₀}
    (hS₂ : IsSmoothingPair (edge α a b t (k + 2)) (pairA a (k + 2)) (pairB b (k + 2)) cr₂)
    (hS₀ : IsSmoothingPair (edge α a b t k) (pairA a k) (pairB b k) cr₀)
    (hcr₂ : Function.Surjective cr₂) (hcr₀ : Function.Surjective cr₀)
    {R : Type*} [CommRing R] (A : Rˣ) (g₂ : Q₂ → Fin 3) (g₀ : Q₀ → Fin 3)
    {κ₂ : Fin (k + 2) ⊕ Fin (k + 2) → Fin (k + 2) ⊕ Fin (k + 2)}
    {κ₀ : Fin k ⊕ Fin k → Fin k ⊕ Fin k}
    (hκ : ∀ p, κ₂ (κ₂ p) = p) (hκne : ∀ p, κ₂ p ≠ p)
    (hκ₀ : ∀ p, κ₀ (κ₀ p) = p) (hκ₀ne : ∀ p, κ₀ p ≠ p)
    (hcap : κ₂ (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩)
    (hmid : ∀ x, κ₂ (Sum.map up up x) ≠ inl ⟨j, by omega⟩ →
      κ₂ (Sum.map up up x) ≠ inl ⟨j + 1, by omega⟩ → Sum.map up up (κ₀ x) = κ₂ (Sum.map up up x))
    (hleft : ∀ x, κ₂ (Sum.map up up x) = inl ⟨j, by omega⟩ →
      Sum.map up up (κ₀ x) = κ₂ (inl ⟨j + 1, by omega⟩))
    (hright : ∀ x, κ₂ (Sum.map up up x) = inl ⟨j + 1, by omega⟩ →
      Sum.map up up (κ₀ x) = κ₂ (inl ⟨j, by omega⟩)) :
    stateSumAt A (cutEdge α a b t out (k + 2) d₀ κ₂) (pairA a (k + 2)) (pairB b (k + 2)) cr₂ g₂
        Finset.univ =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (if κ₂ (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ then 1 else 0) *
        stateSumAt A (cutEdge α a b t out k d₀ κ₀) (pairA a k) (pairB b k) cr₀ g₀ Finset.univ := by
  have hj0 : j < k + 2 := by omega
  have hj1 : j + 1 < k + 2 := by omega
  have hswap : ∀ (m : ℕ) (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m),
      cutEdge α a b t out m d₀ κ = cutEdge α a b t out m (α d₀) (Sum.swap ∘ κ ∘ Sum.swap) := by
    intro m κ
    rw [cutEdge_α h]
    congr 1
    funext p
    simp
  have hmap : ∀ x : Fin k ⊕ Fin k, Sum.map up up x.swap = (Sum.map up up x).swap := by
    rintro (i | i) <;> rfl
  have key := stateSumAt_cutEdge_cap h ho_α ho_ab hK (α d₀) hj hup hS₂ hS₀ hcr₂ hcr₀ A g₂ g₀
    (κ₂ := Sum.swap ∘ κ₂ ∘ Sum.swap) (κ₀ := Sum.swap ∘ κ₀ ∘ Sum.swap)
    (fun p => by simp [hκ]) (fun p e => hκne p.swap (by
      have := congrArg Sum.swap e
      simpa using this))
    (fun p => by simp [hκ₀]) (fun p e => hκ₀ne p.swap (by
      have := congrArg Sum.swap e
      simpa using this))
    (by
      show (κ₂ (inr ⟨j, hj0⟩)).swap = inl ⟨j + 1, hj1⟩
      rw [hcap]
      rfl)
    (fun x h1 h2 => by
      show Sum.map up up (κ₀ x.swap).swap = (κ₂ (Sum.map up up x).swap).swap
      rw [hmap, ← hmap x, hmid x.swap]
      · intro e
        apply h1
        show (κ₂ (Sum.map up up x).swap).swap = _
        rw [← hmap, e]
        rfl
      · intro e
        apply h2
        show (κ₂ (Sum.map up up x).swap).swap = _
        rw [← hmap, e]
        rfl)
    (fun x h1 => by
      show Sum.map up up (κ₀ x.swap).swap = (κ₂ (inl ⟨j + 1, hj1⟩)).swap
      rw [hmap, hleft x.swap]
      have h1' : (κ₂ (Sum.map up up x).swap).swap = inr ⟨j, hj0⟩ := h1
      have := congrArg Sum.swap h1'
      rw [Sum.swap_swap] at this
      rw [hmap, this]
      rfl)
    (fun x h1 => by
      show Sum.map up up (κ₀ x.swap).swap = (κ₂ (inl ⟨j, hj0⟩)).swap
      rw [hmap, hright x.swap]
      have h1' : (κ₂ (Sum.map up up x).swap).swap = inr ⟨j + 1, hj1⟩ := h1
      have := congrArg Sum.swap h1'
      rw [Sum.swap_swap] at this
      rw [hmap, this]
      rfl)
  rw [hswap (k + 2) κ₂, hswap k κ₀, key]
  have hiff : (Sum.swap ∘ κ₂ ∘ Sum.swap) (inr ⟨j, hj0⟩) = inr ⟨j + 1, hj1⟩ ↔
      κ₂ (inl ⟨j, hj0⟩) = inl ⟨j + 1, hj1⟩ := by
    show (κ₂ (inl ⟨j, hj0⟩)).swap = inr ⟨j + 1, hj1⟩ ↔ _
    constructor
    · intro e
      have := congrArg Sum.swap e
      rwa [Sum.swap_swap] at this
    · intro e
      rw [e]
      rfl
  rw [if_congr hiff rfl rfl]

end Cable

end StateCircles
