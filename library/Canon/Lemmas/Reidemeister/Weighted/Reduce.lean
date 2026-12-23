/-
Reducing a weighted signed Gauss code by removing auxiliary components.
-/
import Canon.Lemmas.Reidemeister.Weighted.Kill
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Multiset.Filter

/-!
# Removing auxiliary components from a weighted code

A code with weights in `A × B` is reduced by removing a list of crossings: the weight of an arc
that is left is the first coordinate of the sum over the arcs joined to it, the second coordinate
being zero, and of the components that close up only those whose weight has second coordinate zero
are kept.  The second coordinate marks the auxiliary components, which disappear.

## Main definitions and results

* `Reidemeister.keptWeights`: the first coordinates of the weights whose second one is zero.
* `Reidemeister.GaussCode.IsReduct`: a weighted code is the reduction of a code with weights.
* `Reidemeister.GaussCode.IsReduct.exists_embeds`: when a code is another one with crossings
  removed, so is its reduction, with the weights.
-/

namespace Reidemeister

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [DecidableEq B]

/-- The first coordinates of the weights whose second coordinate is zero. -/
def keptWeights (X : Multiset (A × B)) : Multiset A :=
  (X.filter fun x => x.2 = 0).map Prod.fst

omit [AddCommGroup A] in
/-- Keeping is additive. -/
theorem keptWeights_add (X Y : Multiset (A × B)) :
    keptWeights (X + Y) = keptWeights X + keptWeights Y := by
  simp [keptWeights, Multiset.filter_add]

/-- Weights with second coordinate zero are all kept. -/
theorem keptWeights_map_inl (X : Multiset A) :
    keptWeights (X.map (AddMonoidHom.inl A B)) = X := by
  unfold keptWeights
  rw [Multiset.filter_eq_self.2 (fun x hx => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
    rfl), Multiset.map_map]
  exact Multiset.map_id' X

/-- Zero weights are kept as zero weights. -/
theorem keptWeights_eq_replicate {X : Multiset (A × B)} (h : ∀ x ∈ X, x = 0) :
    keptWeights X = Multiset.replicate X.card 0 := by
  unfold keptWeights
  rw [Multiset.filter_eq_self.2 (fun x hx => by rw [h x hx]; rfl), Multiset.eq_replicate]
  refine ⟨Multiset.card_map _ _, fun a ha => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  rw [h x hx]
  rfl

namespace GaussCode

variable {C C₀ : Type*} [DecidableEq C] [DecidableEq C₀]

/-- The weighted code `W` is the reduction of the code `G` with the weights `ω` by the list `cs`
of crossings: its crossings are the others, named by `g`, its successors, signs and weights are
those of `G` with the crossings of `cs` removed, all weights left having second coordinate zero,
and its weights without crossings are zero for those of `G` and the kept ones for the components
that close up. -/
structure IsReduct (G : GaussCode C) (ω : C × Bool → A × B) (cs : List C) (W : WeightedCode A)
    (g : Fin W.n → C) : Prop where
  /-- The removed crossings are different. -/
  nodup : cs.Nodup
  /-- Different crossings have different names. -/
  injective : Function.Injective g
  /-- The crossings left are those outside the list. -/
  range : ∀ c, c ∈ cs ↔ ∀ a, g a ≠ c
  /-- The successors. -/
  nxt : ∀ q, (G.killList cs).nxt (g q.1, q.2) = (g (W.code.nxt q).1, (W.code.nxt q).2)
  /-- The signs. -/
  sgn : ∀ a, G.sgn (g a) = W.code.sgn a
  /-- The weights. -/
  weight : ∀ q, G.killListWeight ω cs (g q.1, q.2) = (W.weight q, 0)
  /-- The weights without crossings. -/
  loopWeight : W.loopWeight =
    Multiset.replicate G.loops 0 + keptWeights (G.killListLoopWeight ω cs)

/-- A crossing outside the list has a name. -/
theorem IsReduct.exists_name {G : GaussCode C} {ω : C × Bool → A × B} {cs : List C}
    {W : WeightedCode A} {g : Fin W.n → C} (h : G.IsReduct ω cs W g) {c : C} (hc : c ∉ cs) :
    ∃ a, g a = c := by
  by_contra hcon
  exact hc ((h.range c).2 fun a ha => hcon ⟨a, ha⟩)

/-- A name is outside the list. -/
theorem IsReduct.name_notMem {G : GaussCode C} {ω : C × Bool → A × B} {cs : List C}
    {W : WeightedCode A} {g : Fin W.n → C} (h : G.IsReduct ω cs W g) (a : Fin W.n) :
    g a ∉ cs := fun hc => (h.range _).1 hc a rfl

/-- **Reduction respects the removal of crossings.**  Let `G₀` be the code `G` with the crossings
of `ys` removed, with its weights, the components closed up in this having weight zero, and let
the crossings removed in the reductions of the two correspond.  Then the reduction of `G₀` is
that of `G` with the crossings of `ys` that it has removed, with weights and loop weights. -/
theorem IsReduct.exists_embeds {G₀ : GaussCode C₀} {ω₀ : C₀ × Bool → A × B} {cs₀ : List C₀}
    {W₀ : WeightedCode A} {g₀ : Fin W₀.n → C₀} {G : GaussCode C} {ω : C × Bool → A × B}
    {cs : List C} {W : WeightedCode A} {g : Fin W.n → C} (h₀ : G₀.IsReduct ω₀ cs₀ W₀ g₀)
    (h : G.IsReduct ω cs W g) {f : C₀ → C} {ys : List C} (hys : ys.Nodup)
    (hf : G₀.Embeds (G.killList ys) f) (hrange : ∀ c, c ∈ ys ↔ ∀ c₀, f c₀ ≠ c)
    (hω : ∀ q, ω₀ q = G.killListWeight ω ys (f q.1, q.2))
    (hzero : ∀ x ∈ G.killListLoopWeight ω ys, x = 0) (haux : ∀ c₀, c₀ ∈ cs₀ ↔ f c₀ ∈ cs)
    {zs : List (Fin W.n)} (hzs : zs.Nodup) (hmem : ∀ a, a ∈ zs ↔ g a ∈ ys) :
    ∃ f' : Fin W₀.n → Fin W.n, W₀.code.Embeds (W.code.killList zs) f' ∧
      (∀ a, a ∈ zs ↔ ∀ a₀, f' a₀ ≠ a) ∧ (∀ a₀, g (f' a₀) = f (g₀ a₀)) ∧
      (∀ q, W₀.weight q = W.code.killListWeight W.weight zs (f' q.1, q.2)) ∧
      W₀.loopWeight = W.loopWeight + W.code.killListLoopWeight W.weight zs := by
  obtain ⟨hfi, hfn, hfs, hfl⟩ := hf
  have hfy : ∀ c₀, f c₀ ∉ ys := fun c₀ hc => (hrange _).1 hc c₀ rfl
  choose f' hf' using fun a₀ =>
    h.exists_name (c := f (g₀ a₀)) fun hc => h₀.name_notMem a₀ ((haux _).2 hc)
  have hfz : ∀ a, a ∈ zs ↔ ∀ a₀, f' a₀ ≠ a := by
    intro a
    rw [hmem]
    constructor
    · intro ha a₀ e
      rw [← e, hf'] at ha
      exact hfy _ ha
    · intro ha
      by_contra hcon
      obtain ⟨c₀, hc₀⟩ : ∃ c₀, f c₀ = g a := by
        by_contra hno
        exact hcon ((hrange _).2 fun c₀ e => hno ⟨c₀, e⟩)
      obtain ⟨a₀, ha₀⟩ := h₀.exists_name (c := c₀) fun hc =>
        h.name_notMem a (hc₀ ▸ (haux c₀).1 hc)
      exact ha a₀ (h.injective (by rw [hf', ha₀, hc₀]))
  -- the two orders of removal
  set L₁ := zs.map g ++ cs with hL₁
  set L₂ := cs₀.map f ++ ys with hL₂
  have n₁ : L₁.Nodup := by
    refine List.Nodup.append (hzs.map h.injective) h.nodup fun c hc hc' => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
    exact h.name_notMem a hc'
  have n₂ : L₂.Nodup := by
    refine List.Nodup.append (h₀.nodup.map hfi) hys fun c hc hc' => ?_
    obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
    exact hfy c₀ hc'
  have hperm : L₁.Perm L₂ := by
    rw [List.perm_ext_iff_of_nodup n₁ n₂]
    intro c
    simp only [hL₁, hL₂, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨a, ha, rfl⟩ | hc)
      · exact Or.inr ((hmem a).1 ha)
      · by_cases hy : c ∈ ys
        · exact Or.inr hy
        · obtain ⟨c₀, rfl⟩ : ∃ c₀, f c₀ = c := by
            by_contra hno
            exact hy ((hrange _).2 fun c₀ e => hno ⟨c₀, e⟩)
          exact Or.inl ⟨c₀, (haux c₀).2 hc, rfl⟩
    · rintro (⟨c₀, hc₀, rfl⟩ | hy)
      · exact Or.inr ((haux c₀).1 hc₀)
      · by_cases hc : c ∈ cs
        · exact Or.inr hc
        · obtain ⟨a, rfl⟩ := h.exists_name hc
          exact Or.inl ⟨a, (hmem a).2 hy, rfl⟩
  obtain ⟨n1, w1, l1⟩ := killList_comp (G₀ := W.code) (G := G.killList cs) h.injective h.nxt
    (G.killListWeight ω cs) zs
  obtain ⟨n2, w2, l2⟩ := killList_comp (G₀ := G₀) (G := G.killList ys) hfi hfn
    (G.killListWeight ω ys) cs₀
  have hW : (fun r => G.killListWeight ω cs (g r.1, r.2)) =
      fun r => AddMonoidHom.inl A B (W.weight r) := funext h.weight
  have hω' : (fun r => G.killListWeight ω ys (f r.1, r.2)) = ω₀ := funext fun r => (hω r).symm
  rw [hW, (killListWeight_map _ W.code W.weight zs).1] at w1
  rw [hW, (killListWeight_map _ W.code W.weight zs).2] at l1
  rw [hω'] at w2 l2
  have hpn := congrArg GaussCode.nxt (G.killList_perm hperm n₁)
  rw [hL₁, hL₂, killList_append, killList_append] at hpn
  obtain ⟨hpw, hpl⟩ := G.killListWeight_perm ω hperm n₁
  rw [hL₁, hL₂, killListWeight_append, killListWeight_append] at hpw
  rw [hL₁, hL₂, killListLoopWeight_append, killListLoopWeight_append, l1, l2] at hpl
  have hloop : W₀.loopWeight = W.loopWeight + W.code.killListLoopWeight W.weight zs := by
    have e := congrArg keptWeights hpl
    rw [keptWeights_add, keptWeights_add, keptWeights_map_inl,
      keptWeights_eq_replicate hzero] at e
    rw [h₀.loopWeight, h.loopWeight, add_assoc, e, hfl,
      ← card_killListLoopWeight G ω ys, Multiset.replicate_add, add_assoc]
  refine ⟨f', ⟨fun a b hab => h₀.injective (hfi (by rw [← hf', ← hf', hab])), fun q => ?_,
    fun a => ?_, ?_⟩, hfz, hf', fun q => ?_, hloop⟩
  · have e1 := n1 (f' q.1, q.2)
    rw [hpn, hf', n2 (g₀ q.1, q.2), h₀.nxt q] at e1
    simp only at e1
    refine Prod.ext (h.injective ?_) (congrArg Prod.snd e1).symm
    rw [hf']
    exact (congrArg Prod.fst e1).symm
  · rw [killList_sgn, ← h.sgn, hf', ← h₀.sgn, ← hfs, killList_sgn]
  · rw [← W₀.card_loopWeight, hloop, Multiset.card_add, W.card_loopWeight,
      card_killListLoopWeight]
  · have e1 := w1 (f' q.1, q.2)
    rw [hpw, hf', w2 (g₀ q.1, q.2), h₀.weight q] at e1
    exact congrArg Prod.fst e1

end GaussCode

end Reidemeister
