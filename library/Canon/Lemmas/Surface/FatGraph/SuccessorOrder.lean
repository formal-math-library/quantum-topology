/-
Cyclic orders and the permutations of their successors.
-/
import Canon.Lemmas.Surface.FatGraph.CyclicOrder

/-!
# Cyclic orders and successors

The order of the darts at a vertex of a fat graph, and the order of the strands of a map over a
vertex of the target, are cyclic orders on the classes of an equivalence relation.  Such an order
on a finite type is the same as a permutation with these classes as its cycles.

## Main results

* `Surface.FatGraph.isCyclicOrder_btw`, `Surface.FatGraph.FatMap.isCyclicOrder`.
* `Surface.FatGraph.IsCyclicOrder.eq_btw`: a cyclic order at the vertices in which every dart is
  followed by its rotation is the order of the fat graph.
* `Surface.FatGraph.IsCyclicOrder.exists_perm`: the permutation of a cyclic order.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

/-- The relation `B x y z` says that `x`, `y`, `z` follow each other in a cyclic order of the
class which the relation `r` makes of them. -/
structure IsCyclicOrder {α : Type*} (r : α → α → Prop) (B : α → α → α → Prop) : Prop where
  /-- The three lie in one class. -/
  mem : ∀ {x y z}, B x y z → r x y ∧ r x z
  /-- The order is cyclic. -/
  rotate : ∀ {x y z}, B x y z → B y z x
  /-- The reversed triple is not in the order. -/
  asymm : ∀ {x y z}, B x y z → ¬ B z y x
  /-- The orders seen from one point are transitive. -/
  trans : ∀ {x y z w}, B x y z → B x z w → B x y w
  /-- Three different points of one class are ordered. -/
  total : ∀ {x y z}, r x y → r x z → x ≠ y → y ≠ z → x ≠ z → B x y z ∨ B z y x

namespace IsCyclicOrder

variable {α : Type*} {r : α → α → Prop} {B : α → α → α → Prop} {x y z w : α}

theorem ne₁₃ (hB : IsCyclicOrder r B) (h : B x y z) : x ≠ z := by
  rintro rfl
  exact hB.asymm h h

theorem ne₁₂ (hB : IsCyclicOrder r B) (h : B x y z) : x ≠ y :=
  (hB.ne₁₃ (hB.rotate h)).symm

theorem ne₂₃ (hB : IsCyclicOrder r B) (h : B x y z) : y ≠ z :=
  (hB.ne₁₃ (hB.rotate (hB.rotate h))).symm

/-- A cyclic order can be pulled back along an injective map. -/
theorem comap (hB : IsCyclicOrder r B) {β : Type*} {j : β → α} (hj : Function.Injective j) :
    IsCyclicOrder (fun a b => r (j a) (j b)) fun a b c => B (j a) (j b) (j c) where
  mem h := hB.mem h
  rotate h := hB.rotate h
  asymm h := hB.asymm h
  trans h h' := hB.trans h h'
  total h h' h₁ h₂ h₃ := hB.total h h' (hj.ne h₁) (hj.ne h₂) (hj.ne h₃)

/-- A cyclic order restricts to smaller classes. -/
theorem restrict (hB : IsCyclicOrder r B) {r' : α → α → Prop} (hr' : Equivalence r')
    (hle : ∀ a b, r' a b → r a b) :
    IsCyclicOrder r' fun a b c => B a b c ∧ r' a b ∧ r' a c where
  mem h := h.2
  rotate h := ⟨hB.rotate h.1, hr'.trans (hr'.symm h.2.1) h.2.2, hr'.symm h.2.1⟩
  asymm h h' := hB.asymm h.1 h'.1
  trans h h' := ⟨hB.trans h.1 h'.1, h.2.1, h'.2.2⟩
  total h h' h₁ h₂ h₃ :=
    (hB.total (hle _ _ h) (hle _ _ h') h₁ h₂ h₃).imp (fun hb => ⟨hb, h, h'⟩)
      fun hb => ⟨hb, hr'.trans (hr'.symm h') h, hr'.symm h'⟩

end IsCyclicOrder

variable {G H : FatGraph}

/-- **The rotation orders the darts of each vertex cyclically.** -/
theorem isCyclicOrder_btw (G : FatGraph) : IsCyclicOrder G.SameVertex G.Btw where
  mem h := ⟨h.1, h.2.1⟩
  rotate h := h.rotate
  asymm h h' := h.rotate.asymm h'.rotate
  trans h h' := ⟨h.1, h'.2.1, h.2.2.1, h'.2.2.2.1, h.2.2.2.2.trans h'.2.2.2.2⟩
  total h h' h₁ h₂ h₃ := (btw_or_btw h h' h₁ h₃ h₂).imp_right fun hb => hb.rotate

/-- The steps from one dart to the others within one turn. -/
theorem steps_pow {x : G.Dart} {k : ℕ} (hk : 0 < k) (hk' : k ≤ G.steps x x) :
    G.steps x ((G.σ ^ k) x) = k := by
  simpa using steps_pow_pow (a := x) (i := 0) hk (by omega)

namespace IsCyclicOrder

/-- **The order of a fat graph is determined by the successors.** -/
theorem eq_btw {B : G.Dart → G.Dart → G.Dart → Prop} (hB : IsCyclicOrder G.SameVertex B)
    (hsucc : ∀ x z, ¬ B x z (G.σ x)) : B = G.Btw := by
  have key : ∀ x y z, G.Btw x y z → B x y z := by
    rintro x y z ⟨hxy, hxz, hne, hne', hlt⟩
    -- the successors increase in the order seen from `x`
    have step : ∀ i, 0 < i → i + 1 < G.steps x x →
        B x ((G.σ ^ i) x) ((G.σ ^ (i + 1)) x) := fun i hi hi' => by
      have hv : ∀ k, G.SameVertex x ((G.σ ^ k) x) := fun k => ⟨k, by rw [zpow_natCast]⟩
      have hne₀ : ∀ k, 0 < k → k < G.steps x x → x ≠ (G.σ ^ k) x := fun k hk hk' e =>
        pow_ne_pow (a := x) (i := 0) hk (by omega) (by simpa using e)
      have hne₁ : (G.σ ^ i) x ≠ (G.σ ^ (i + 1)) x := fun e => by
        have := congrArg (G.steps x) e
        rw [steps_pow hi (by omega), steps_pow (by omega) hi'.le] at this
        omega
      refine (hB.total (hv i) (hv _) (hne₀ i hi (by omega)) hne₁
        (hne₀ _ (by omega) hi')).resolve_right fun h => hsucc ((G.σ ^ i) x) x ?_
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      exact hB.rotate h
    have chain : ∀ j, G.steps x y < j → j < G.steps x x → B x y ((G.σ ^ j) x) := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj hj'
        have hstep := step j (by have := steps_pos hxy; omega) hj'
        rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with e | e
        · rwa [← e, pow_steps hxy, e] at hstep
        · exact hB.trans (ih e (by omega)) hstep
    simpa [pow_steps hxz] using chain _ hlt (steps_lt_self hxz hne')
  funext x y z
  refine propext ⟨fun h => ?_, key x y z⟩
  rcases (isCyclicOrder_btw G).total (hB.mem h).1 (hB.mem h).2 (hB.ne₁₂ h) (hB.ne₂₃ h)
    (hB.ne₁₃ h) with h' | h'
  · exact h'
  · exact absurd h (hB.asymm (key _ _ _ h'))

/-- **A cyclic order on a finite type comes from a permutation** with the classes as cycles, in
which nothing lies between a point and its image. -/
theorem exists_perm {α : Type*} [Finite α] {r : α → α → Prop} (hr : Equivalence r)
    {B : α → α → α → Prop} (hB : IsCyclicOrder r B) :
    ∃ ρ : Equiv.Perm α, (∀ x y, ρ.SameCycle x y ↔ r x y) ∧ ∀ x z, ¬ B x z (ρ x) := by
  cases nonempty_fintype α
  let btwn : α → α → Finset α := fun x y => Finset.univ.filter fun z => B x z y
  -- a first point after `x` is one with nothing between
  have hfirst : ∀ x, ∃ y, r x y ∧ (∀ z, ¬ B x z y) ∧ (y = x → ∀ z, r x z → z = x) := by
    intro x
    by_cases hx : ∀ z, r x z → z = x
    · exact ⟨x, hr.refl x, fun z h => hB.ne₁₃ h rfl, fun _ => hx⟩
    push Not at hx
    obtain ⟨y₀, hy₀, hy₀'⟩ := hx
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun y => r x y ∧ y ≠ x) (fun y => (btwn x y).card)
      ⟨y₀, by simp [hy₀, hy₀']⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y, hy.1, fun z hz => ?_, fun h => absurd h hy.2⟩
    have hsub : btwn x z ⊂ btwn x y :=
      (Finset.ssubset_iff_of_subset fun w hw => by
        simp only [btwn, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hB.trans hw hz).2 ⟨z, by simp [btwn, hz], by
          simpa [btwn] using fun h => hB.ne₂₃ h rfl⟩
    exact absurd (Finset.card_lt_card hsub) (not_lt.2 (hmin z
      (by simp [(hB.mem hz).1, (hB.ne₁₂ hz).symm])))
  choose next hnext using hfirst
  have hinj : Function.Injective next := by
    intro x y e
    by_contra hne
    have hxy : r x y := hr.trans (hnext x).1 (e ▸ hr.symm (hnext y).1)
    by_cases hx : next x = x
    · exact hne ((hnext x).2.2 hx y hxy).symm
    by_cases hy : next y = y
    · exact hne ((hnext y).2.2 hy x (hr.symm hxy))
    rcases hB.total hxy (hnext x).1 hne (fun e' => hy (e.symm.trans e'.symm)) (Ne.symm hx) with
      h | h
    · exact (hnext x).2.1 y h
    · exact (hnext y).2.1 x (by rw [← e]; exact hB.rotate h)
  let ρ : Equiv.Perm α := Equiv.ofBijective next
    ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨ρ, fun x y => ⟨?_, ?_⟩, fun x => (hnext x).2.1⟩
  · intro h
    obtain ⟨i, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    induction i with
    | zero => exact hr.refl x
    | succ i ih =>
      refine hr.trans (ih ⟨i, by rw [zpow_natCast]⟩) ?_
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (hnext _).1
  · intro h
    induction hn : (btwn x y).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases hxy : x = y
      · exact hxy ▸ Equiv.Perm.SameCycle.refl _ _
      by_cases hy : next x = y
      · exact ⟨1, by rw [zpow_one]; exact hy⟩
      have hne : next x ≠ x := fun e => hxy ((hnext x).2.2 e y h).symm
      have hin : B x (next x) y :=
        (hB.total (hnext x).1 h hne.symm hy hxy).resolve_right fun h' =>
          (hnext x).2.1 y (hB.rotate (hB.rotate h'))
      have hsub : btwn (next x) y ⊂ btwn x y :=
        (Finset.ssubset_iff_of_subset fun w hw => by
          simp only [btwn, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact hB.rotate (hB.trans (hB.rotate (hB.rotate hin))
            (hB.rotate (hB.rotate hw)))).2 ⟨next x, by simp [btwn, hin], by
          simpa [btwn] using fun h' => hB.ne₁₂ h' rfl⟩
      exact Equiv.Perm.SameCycle.trans ⟨1, by rw [zpow_one]; rfl⟩
        (ih _ (hn ▸ Finset.card_lt_card hsub) _ (hr.trans (hr.symm (hnext x).1) h) rfl)

end IsCyclicOrder

/-- **The strands of a fat map over one vertex are cyclically ordered.** -/
theorem FatMap.isCyclicOrder (g : FatMap G H) :
    IsCyclicOrder (fun s t : g.Strands => H.SameVertex s.over t.over) (CycBtw g.lt) where
  mem h := g.sameVertex_over_of_cycBtw h
  rotate h := g.cycBtw_rotate h
  asymm h h' := g.cycBtw_asymm h (g.cycBtw_rotate (g.cycBtw_rotate h'))
  trans {x y z w} h h' := by
    obtain ⟨hxy, hxz⟩ := g.sameVertex_over_of_cycBtw h
    have hxw := (g.sameVertex_over_of_cycBtw h').2
    have hwy : H.SameVertex w.over y.over := hxw.symm.trans hxy
    have e₁ := g.arcLen_add h
    have e₂ := g.arcLen_add h'
    have hne : y ≠ w := fun e => by
      have := g.arcLen_add_arcLen (hxy.symm.trans hxz) (g.ne_of_cycBtw h).2.1
      have := steps_pos (SameVertex.refl H y.over)
      subst e
      omega
    refine (g.cycBtw_or_cycBtw hxy hxw (g.ne_of_cycBtw h).1 (g.ne_of_cycBtw h').2.2
      hne).resolve_right fun hw => ?_
    have e₃ := g.arcLen_add hw
    -- three strands over one dart would follow each other in a circle
    have key : ∀ {s t : g.Strands}, H.SameVertex s.over t.over → g.arcLen s t = 0 → g.lt s t :=
      fun {s t} hst h0 => by
        by_contra hl
        rw [g.arcLen_of_not_lt hl] at h0
        exact (steps_pos hst).ne' h0
    exact g.lt_asymm (key hwy (by omega)) (g.lt_trans _ _ _
      (key (hxy.symm.trans hxz) (by omega)) (key (hxz.symm.trans hxw) (by omega)))
  total h h' h₁ h₂ h₃ :=
    (g.cycBtw_or_cycBtw h h' h₁ h₃ h₂).imp_right fun hb => g.cycBtw_rotate hb

end FatGraph

end Surface

end
