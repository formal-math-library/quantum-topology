/-
Disjoint circles made up of arcs are the closed chains of these arcs.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.Surface.ArcChainCircle
import Canon.Lemmas.Surface.PermChain

/-!
# Circles made up of arcs

Let finitely many arcs be given, and a permutation of them such that every arc ends where the next
one begins, while the arcs have no other point in common.  If disjoint embedded circles cover the
arcs and otherwise only a closed set away from them, then every arc lies on one of the circles, and
a circle that contains an arc consists of the arcs of a cycle of the permutation.

## Main results

* `Surface.exists_isClosedChain_of_circle`: an embedded circle is a closed chain.
* `Surface.exists_isClosedChain_of_arcs`: disjoint circles made up of arcs are closed chains of
  these arcs.
-/

open Set Function

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- An embedded circle is the union of a closed chain. -/
theorem exists_isClosedChain_of_circle {γ : Circle → X} (hγ : Continuous γ) (hi : Injective γ) :
    ∃ l : List C(unitInterval, X), IsClosedChain l ∧ ⋃ c ∈ l, range c = range γ := by
  have hπ := Real.pi_pos
  have h := isClosedChain_angleArc le_rfl (fun k => k * Real.pi)
    (fun k _ => by push_cast; nlinarith) (by push_cast; ring)
  have hu := iUnion_range_angleArc (r := 2) (fun k => k * Real.pi)
    (fun k _ => by push_cast; nlinarith) (by push_cast; ring)
  set l := List.ofFn fun k : Fin 2 => angleArc ((k : ℕ) * Real.pi) (((k : ℕ) + 1 : ℕ) * Real.pi)
  let g : C(Circle, X) := ⟨γ, hγ⟩
  refine ⟨l.map g.comp, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_map]
    exact h.two_le
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact hi.comp (h.injective a ha)
  · intro i hi'
    rw [List.length_map] at hi'
    simpa using congrArg g (h.next i hi')
  · intro i j hi' hj' s t hij e
    rw [List.length_map] at hi' hj'
    have := h.separated i j hi' hj' s t hij (hi (by simpa [g] using e))
    simpa using this
  · ext x
    simp only [List.mem_map, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right, mem_iUnion]
    constructor
    · rintro ⟨a, -, s, rfl⟩
      exact ⟨a s, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨a, ha, s, rfl⟩ := mem_iUnion₂.1 (hu.ge (mem_univ z))
      exact ⟨a, ha, s, rfl⟩

variable [T2Space X] {A ι : Type*} [Finite A]

/-- **Circles made up of arcs.**  Let `ν` be a permutation of finitely many arcs, each of which ends
where the next one begins, without other points in common.  If disjoint embedded circles `C i` cover
the arcs and otherwise only a closed set `W` away from them, they are the unions of closed chains
which contain all the arcs. -/
theorem exists_isClosedChain_of_arcs (ν : Equiv.Perm A) (arc : A → C(unitInterval, X))
    (hinj : ∀ a, Injective (arc a)) (hnext : ∀ a, arc a 1 = arc (ν a) 0)
    (hsep : ∀ (a b : A) (s t : unitInterval), a ≠ b → arc a s = arc b t →
      (b = ν a ∧ s = 1 ∧ t = 0) ∨ (a = ν b ∧ s = 0 ∧ t = 1))
    {W : Set X} (hW : IsClosed W) (hd : ∀ a, Disjoint (range (arc a)) W) {C : ι → Set X}
    (hC : ∀ i, ∃ γ : Circle → X, Continuous γ ∧ Injective γ ∧ range γ = C i)
    (hu : ⋃ i, C i = (⋃ a, range (arc a)) ∪ W) :
    ∃ l : ι → List C(unitInterval, X),
      (∀ i, IsClosedChain (l i) ∧ ⋃ c ∈ l i, range c = C i) ∧ ∀ a, ∃ i, arc a ∈ l i := by
  -- the closed chain of the cycle of an arc
  have key : ∀ a, ∃ l : List C(unitInterval, X), IsClosedChain l ∧
      ∀ c, c ∈ l ↔ ∃ b, ν.SameCycle a b ∧ arc b = c := by
    intro a
    have hper : a ∈ periodicPts ν := by
      refine mk_mem_periodicPts (orderOf_pos ν) ?_
      rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    have hpos := minimalPeriod_pos_of_mem_periodicPts hper
    have hne : minimalPeriod ν a ≠ 1 := fun h => by
      have h1 : ν a = a := minimalPeriod_eq_one_iff_isFixedPt.1 h
      have h2 := hnext a
      rw [h1] at h2
      exact one_ne_zero (hinj a h2)
    refine ⟨_, isClosedChain_ofFn_pow ν arc (fun _ => True) (fun _ _ => trivial)
      (fun a _ => hinj a) (fun a _ => hnext a) (fun a b s t _ _ => hsep a b s t) a trivial
      (m := minimalPeriod ν a) (by omega) ?_ ?_, fun c => ?_⟩
    · rw [← Equiv.Perm.iterate_eq_pow]
      exact iterate_minimalPeriod
    · intro k hk hkm h
      rw [← Equiv.Perm.iterate_eq_pow] at h
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk.ne' hkm h
    · rw [List.mem_ofFn']
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨_, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨k, rfl⟩ := hb.exists_nat_pow_eq
        refine ⟨⟨k % minimalPeriod ν a, Nat.mod_lt _ hpos⟩, ?_⟩
        have := iterate_mod_minimalPeriod_eq (f := ν) (x := a) (n := k)
        rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow] at this
        exact congrArg arc this
  choose L hL hL' using key
  have hLu : ∀ a, ⋃ c ∈ L a, range c = ⋃ b ∈ {b | ν.SameCycle a b}, range (arc b) := fun a => by
    ext x
    simp only [mem_iUnion, hL', mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, hb, hx⟩
    · rintro ⟨b, hb, hx⟩
      exact ⟨_, ⟨b, hb, rfl⟩, hx⟩
  -- a circle that meets an arc consists of the arcs of its cycle
  have main : ∀ i a, (range (arc a) ∩ C i).Nonempty → ⋃ c ∈ L a, range c = C i := by
    rintro i a ⟨x, hxa, hxi⟩
    obtain ⟨γ, hγ, hγi, hγC⟩ := hC i
    obtain ⟨δ, hδ, hδi, hδL, -⟩ := (hL a).exists_circle
    have hcl : ∀ s : Set A, IsClosed (⋃ b ∈ s, range (arc b)) := fun s =>
      s.toFinite.isClosed_biUnion fun b _ => (isCompact_range (arc b).continuous).isClosed
    have hdis : Disjoint (⋃ b ∈ {b | ν.SameCycle a b}, range (arc b))
        ((⋃ b ∈ {b | ¬ ν.SameCycle a b}, range (arc b)) ∪ W) := by
      refine disjoint_union_right.2 ⟨?_, disjoint_iUnion₂_left.2 fun b _ => hd b⟩
      refine disjoint_iUnion₂_left.2 fun b hb => disjoint_iUnion₂_right.2 fun c hc => ?_
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      have hbc : b ≠ c := fun h => hc (h ▸ hb)
      rcases hsep b c s t hbc e.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hc (Equiv.Perm.sameCycle_apply_right.2 hb)
      · exact hc (Equiv.Perm.sameCycle_apply_right.1 hb)
    have hsub : C i ⊆ ⋃ b ∈ {b | ν.SameCycle a b}, range (arc b) := by
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1
        (hγC ▸ isPreconnected_range hγ)) _ _ (hcl _) ((hcl _).union hW) (fun y hy => ?_)
          (by rw [disjoint_iff_inter_eq_empty.1 hdis, inter_empty])).resolve_right fun h => ?_
      · rcases hu.le (mem_iUnion.2 ⟨i, hy⟩) with h | h
        · obtain ⟨b, hb⟩ := mem_iUnion.1 h
          by_cases hab : ν.SameCycle a b
          · exact Or.inl (mem_iUnion₂.2 ⟨b, hab, hb⟩)
          · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨b, hab, hb⟩))
        · exact Or.inr (Or.inr h)
      · exact disjoint_left.1 hdis (mem_iUnion₂.2 ⟨a, Equiv.Perm.SameCycle.refl _ _, hxa⟩) (h hxi)
    rw [← hδL, ← hγC]
    refine (BordismPresentation.Markings.range_eq_of_subset hδ hδi hγ hγi ?_).symm
    rw [hγC, hδL, hLu]
    exact hsub
  classical
  choose γ hγ hγi hγC using hC
  choose l hl hlγ using fun i => exists_isClosedChain_of_circle (hγ i) (hγi i)
  refine ⟨fun i => if h : ∃ a, (range (arc a) ∩ C i).Nonempty then L h.choose else l i,
    fun i => ?_, fun a => ?_⟩
  · by_cases h : ∃ a, (range (arc a) ∩ C i).Nonempty
    · simp only [dif_pos h]
      exact ⟨hL _, main i _ h.choose_spec⟩
    · simp only [dif_neg h]
      exact ⟨hl i, (hlγ i).trans (hγC i)⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hu.ge (Or.inl (mem_iUnion.2 ⟨a, 0, rfl⟩)))
    have h : ∃ a, (range (arc a) ∩ C i).Nonempty := ⟨a, _, ⟨0, rfl⟩, hi⟩
    refine ⟨i, ?_⟩
    simp only [dif_pos h]
    have h1 := main i _ h.choose_spec
    rw [← h1, hLu] at hi
    obtain ⟨b, hb, s, e⟩ := mem_iUnion₂.1 hi
    refine (hL' _ _).2 ⟨a, ?_, rfl⟩
    by_cases hab : b = a
    · exact hab ▸ hb
    rcases hsep b a s 0 hab e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Equiv.Perm.sameCycle_apply_right.2 hb
    · exact Equiv.Perm.sameCycle_apply_right.1 hb

end Surface
