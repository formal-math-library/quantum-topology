/-
Unions of discs are determined by the order of their open boundaries and the branes of free discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.IsDiscs

/-!
# The classification of unions of discs

Two unions of discs with the same order of open boundaries and the same branes of the discs without
open boundaries are smoothly isomorphic; the images of some discs without open boundaries can be
prescribed.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsDiscs.exists_isSmoothIso`.
-/

open ChainFactorization Manifold Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- Finite families with the same values, counted with multiplicity, have a bijection that keeps the
values and extends a given correspondence. -/
theorem exists_equiv_of_map_univ_eq {A B L ι : Type*} [Fintype A] [Fintype B] [Finite ι] {f : A → L}
    {g : B → L} (h : Finset.univ.val.map f = Finset.univ.val.map g) {a : ι → A} {b : ι → B}
    (hab : ∀ k l, a k = a l ↔ b k = b l) (hfg : ∀ k, f (a k) = g (b k)) :
    ∃ σ : A ≃ B, (∀ i, g (σ i) = f i) ∧ ∀ k, σ (a k) = b k := by
  classical
  have := Fintype.ofFinite ι
  have c (r : L) : Nonempty ({i // f i = r} ≃ {i // g i = r}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have := congrArg (Multiset.count r) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, eq_comm] using this
  suffices ∀ s : Finset ι, ∃ σ : A ≃ B, (∀ i, g (σ i) = f i) ∧ ∀ k ∈ s, σ (a k) = b k by
    obtain ⟨σ, h1, h2⟩ := this .univ
    exact ⟨σ, h1, fun k => h2 k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.ofFiberEquiv fun r => (c r).some, Equiv.ofFiberEquiv_map _, by simp⟩
  | insert m s _ ih =>
    obtain ⟨σ, h1, h2⟩ := ih
    refine ⟨σ.trans (Equiv.swap (σ (a m)) (b m)), fun i => ?_, fun k hk => ?_⟩
    · exact (Equiv.apply_swap_eq_self ((h1 _).trans (hfg m)) _).trans (h1 i)
    · show Equiv.swap (σ (a m)) (b m) (σ (a k)) = b k
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Equiv.swap_apply_left _ _
      · by_cases h3 : a k = a m
        · rw [h3, Equiv.swap_apply_left, (hab k m).1 h3]
        · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne h3)
            (by rw [h2 k hk]; exact mt (hab k m).2 h3), h2 k hk]

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- **The classification of unions of discs**, with given images of some discs without open
boundaries. -/
theorem IsDiscs.exists_isSmoothIso {X Y : SurfaceFamily α β 0}
    {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} {s : Multiset L} (hX : X.IsThick)
    (hY : Y.IsThick) (h : X.IsDiscs π s) (h' : Y.IsDiscs π s) {n : ℕ} {x : Fin n → X.carrier}
    {y : Fin n → Y.carrier} (hx : ∀ k, X.endsAt (x k) = ∅) (hy : ∀ k, Y.endsAt (y k) = ∅)
    (hxy : ∀ k l, x l ∈ connectedComponent (x k) ↔ y l ∈ connectedComponent (y k))
    (hl : ∀ k (x' : (𝓡∂ 2).boundary X.carrier) (y' : (𝓡∂ 2).boundary Y.carrier),
      x'.1 ∈ connectedComponent (x k) → y'.1 ∈ connectedComponent (y k) →
        X.label x' = Y.label y') :
    ∃ φ, IsSmoothIso X Y φ ∧ ∀ b k, φ b (x k) ∈ connectedComponent (y k) := by
  obtain ⟨N, p, hp, hp', hs⟩ := h.exists_free
  obtain ⟨N', q, hq, hq', hs'⟩ := h'.exists_free
  choose a ha using fun k => (hp' (x k)).1 (hx k)
  choose b hb using fun k => (hq' (y k)).1 (hy k)
  have hpa : ∀ k, connectedComponent (p (a k)).1 = connectedComponent (x k) := fun k =>
    connectedComponent_eq (ha k)
  have hqb : ∀ k, connectedComponent (q (b k)).1 = connectedComponent (y k) := fun k =>
    connectedComponent_eq (hb k)
  have hp1 : ∀ k l, x l ∈ connectedComponent (x k) ↔ a k = a l := fun k l => by
    refine ⟨fun h => hp _ _ ?_, fun h => ?_⟩
    · rw [hpa, connectedComponent_eq h, ← hpa]
      exact mem_connectedComponent
    · rw [← hpa, h]
      exact ha l
  have hq1 : ∀ k l, y l ∈ connectedComponent (y k) ↔ b k = b l := fun k l => by
    refine ⟨fun h => hq _ _ ?_, fun h => ?_⟩
    · rw [hqb, connectedComponent_eq h, ← hqb]
      exact mem_connectedComponent
    · rw [← hqb, h]
      exact hb l
  obtain ⟨σ, hσ, hσb⟩ := exists_equiv_of_map_univ_eq (hs.symm.trans hs')
    (fun k l => (hp1 k l).symm.trans ((hxy k l).trans (hq1 k l))) fun k => hl k _ _
      (hpa k ▸ mem_connectedComponent) (hqb k ▸ mem_connectedComponent)
  obtain ⟨φ, hφ, hφp⟩ := hX.exists_isSmoothIso_of_components hY h.simplyConnectedSpace
    h'.simplyConnectedSpace (h.next_eq.trans h'.next_eq.symm) (q := q ∘ σ) hp hp'
    (fun k l hkl => σ.injective (hq _ _ hkl))
    (fun z => (hq' z).trans
      (σ.exists_congr_right (q := fun k => z ∈ connectedComponent (q k).1)).symm)
    fun k => (hσ k).symm
  refine ⟨φ, hφ, fun c k => ?_⟩
  have := hφp c (a k) (x k) (ha k)
  rwa [comp_apply, hσb, hqb] at this

end SurfaceFamily

end StatementNotions.OpenModuli
