/-
Counting the orbits of interval pairings: the steps keep the census.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.MergeStatic

/-!
# Soundness of the reduction

Each step keeps a state valid and keeps the sum of the orbits found so far and of the census of
what remains.  Hence, once the bound is zero, the orbits found are the census of the system that
was started with.
-/

namespace NormalSurfaces.OrbitCount

open Relation Finset

namespace State

variable {M : Type*} [AddCommGroup M] {s : State M}

omit [AddCommGroup M] in
/-- The leader is a widest pairing with top at the bound. -/
theorem leader_eq_some {g : Pairing} (h : s.leader = some g) :
    g ∈ s.pairings ∧ g.top = s.bound ∧
      ∀ p ∈ s.pairings, p.top = s.bound → p.width ≤ g.width := by
  unfold leader at h
  suffices H : ∀ (L : List Pairing) (o : Option Pairing) (g : Pairing),
      L.foldl (fun r p => match r with
        | none => some p
        | some g => if g.width < p.width then some p else some g) o = some g →
      (g ∈ L ∨ o = some g) ∧ (∀ p ∈ L, p.width ≤ g.width) ∧ ∀ a ∈ o, a.width ≤ g.width by
    obtain ⟨hmem, hmax, -⟩ := H _ _ _ h
    obtain hmem | hmem := hmem
    · obtain ⟨hm, ht⟩ := List.mem_filter.1 hmem
      exact ⟨hm, by simpa using ht,
        fun p hp hpt => hmax p (List.mem_filter.2 ⟨hp, by simp [hpt]⟩)⟩
    · simp at hmem
  intro L
  induction L with
  | nil =>
    rintro o g rfl
    simp
  | cons p L ih =>
    intro o g h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih _ _ h
    rcases o with _ | a
    · have := h3 p rfl
      exact ⟨.inl (h1.elim (List.mem_cons_of_mem _) fun e => by simp_all),
        List.forall_mem_cons.2 ⟨this, h2⟩, by simp⟩
    · dsimp only at h1 h3
      split_ifs at h1 h3 with hlt
      · have := h3 p rfl
        exact ⟨.inl (h1.elim (List.mem_cons_of_mem _) fun e => by simp_all),
          List.forall_mem_cons.2 ⟨this, h2⟩, by simp; omega⟩
      · have := h3 a rfl
        exact ⟨h1.imp_left (List.mem_cons_of_mem _),
          List.forall_mem_cons.2 ⟨by omega, h2⟩, by simp; omega⟩

omit [AddCommGroup M] in
/-- Moving all other pairings along the leader keeps the orbits. -/
private theorem transmit_eqv (hs : s.IsValid) {g : Pairing} (hg : g ∈ s.pairings)
    (hgtop : g.top = s.bound) (u v : ℕ × Bool) :
    EqvGen (ListEdge s.pairings []) u v ↔
      EqvGen (ListEdge (g :: ((s.pairings.erase g).map (Pairing.transmit g)).filterMap Prod.fst)
        (((s.pairings.erase g).map (Pairing.transmit g)).flatMap Prod.snd)) u v := by
  have hspec : ∀ p ∈ s.pairings.erase g, _ := fun p hp =>
    Pairing.transmit_spec (hs.1 g hg).1 (hs.1 p (List.mem_of_mem_erase hp)).1
      ((hs.1 p (List.mem_of_mem_erase hp)).2.trans hgtop.ge)
  revert u v
  refine eqvGen_congr ?_ ?_
  · rintro a b (⟨p, hp, h⟩ | ⟨l, hl, -⟩)
    · rcases List.mem_cons.1 ((List.perm_cons_erase hg).subset hp) with rfl | hp
      · exact .rel _ _ (.inl ⟨p, List.mem_cons_self, h⟩)
      · refine eqvGen_listEdge_mono ?_ ?_ (((hspec p hp).2.2 a b).1
          (.rel _ _ (.inl ⟨p, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)))
        · refine List.cons_subset_cons _ fun q hq => ?_
          simp only [List.mem_filterMap, List.mem_map]
          exact ⟨_, ⟨p, hp, rfl⟩, by simpa using hq⟩
        · intro l hl
          simp only [List.mem_flatMap, List.mem_map]
          exact ⟨_, ⟨p, hp, rfl⟩, hl⟩
    · simp at hl
  · intro a b h
    have back : ∀ p ∈ s.pairings.erase g, EqvGen (ListEdge (g :: (Pairing.transmit g p).1.toList)
        (Pairing.transmit g p).2) a b → EqvGen (ListEdge s.pairings []) a b := fun p hp h =>
      eqvGen_listEdge_mono (by simp [hg, List.mem_of_mem_erase hp]) (List.Subset.refl _)
        (((hspec p hp).2.2 a b).2 h)
    rcases h with ⟨q, hq, h⟩ | ⟨l, hl, h⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact .rel _ _ (.inl ⟨q, hg, h⟩)
      · simp only [List.mem_filterMap, List.mem_map] at hq
        obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := hq
        exact back p hp (.rel _ _ (.inl ⟨q, List.mem_cons_of_mem _ (by simpa using hpq), h⟩))
    · simp only [List.mem_flatMap, List.mem_map] at hl
      obtain ⟨_, ⟨p, hp, rfl⟩, hl⟩ := hl
      exact back p hp (.rel _ _ (.inr ⟨l, hl, h⟩))

/-- Moving down by a leader and cutting keeps validity and the census. -/
theorem leadStep_spec (hs : s.IsValid) {g : Pairing} (hg : g ∈ s.pairings)
    (hgtop : g.top = s.bound) : (s.leadStep g).IsValid ∧ (s.leadStep g).total = s.total := by
  obtain ⟨hgn, -⟩ := hs.1 g hg
  set moved := (s.pairings.erase g).map (Pairing.transmit g) with hmoved
  set ps := moved.filterMap Prod.fst with hps
  set L := moved.flatMap Prod.snd with hL
  set e := max g.high (maxTop ps) with he
  have hspec : ∀ p ∈ s.pairings.erase g, _ := fun p hp =>
    Pairing.transmit_spec hgn (hs.1 p (List.mem_of_mem_erase hp)).1
      ((hs.1 p (List.mem_of_mem_erase hp)).2.trans hgtop.ge)
  have hpsv : ∀ q ∈ ps, q.IsNormal ∧ q.top ≤ g.top := by
    intro q hq
    simp only [hps, hmoved, List.mem_filterMap, List.mem_map] at hq
    obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := hq
    exact (hspec p hp).1 q hpq
  have hLv : ∀ l ∈ L, l.1 ≤ l.2 ∧ l.2 ≤ s.bound := by
    intro l hl
    simp only [hL, hmoved, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨_, ⟨p, hp, rfl⟩, hl⟩ := hl
    exact hgtop ▸ (hspec p hp).2.1 l hl
  have hhigh : g.high ≤ e := le_max_left _ _
  have hetop : e ≤ g.top :=
    max_le (Nat.le_add_right _ _) (maxTop_le_iff.2 fun q hq => (hpsv q hq).2)
  set mark := s.mark ++ markJumps L with hmark
  have hmark0 : ∀ i < g.top, 0 ≤ valueAt mark i := by
    intro i hi
    have := (valueAt_markJumps_pos (fun l hl => (hLv l hl).1) i).1
    have := hs.2 i (hgtop ▸ hi)
    simp only [hmark, valueAt_append]
    omega
  have hfold0 : ∀ q < e, 0 ≤ valueAt (fold g e mark) q := fun q hq => by
    rw [valueAt_fold hgn hhigh hetop hq]
    exact Finset.sum_nonneg fun i hi => hmark0 i (mem_range.1 (mem_filter.1 hi).1)
  refine ⟨⟨?_, hfold0⟩, ?_⟩
  · intro q hq
    simp only [leadStep, List.mem_append, Option.mem_toList] at hq
    rcases hq with hq | hq
    · have := Pairing.cut_valid hgn hetop q hq
      exact ⟨this.1, this.2.1⟩
    · exact ⟨(hpsv q hq).1, (maxTop_le_iff.1 le_rfl q hq).trans (le_max_right _ _)⟩
  simp only [total, gen_eq, leadStep]
  congr 1
  -- first all are moved down, with the leader still whole
  rw [census_congr (N := s.bound) (G := InitialGen s.bound s.pairings s.mark)
    (G' := InitialGen s.bound (g :: ps) mark) (f' := valueAt s.weight)
    (fun u v _ => eqvGen_replace hs.2 hLv ?_ u v) fun _ _ => rfl]
  · -- then the points above the cut are folded onto their images
    symm
    have hjoined : ∀ i t, i < g.top → EqvGen (InitialGen s.bound (g :: ps) mark) (i, t)
        ((g.foldTo e i).1, Bool.xor t (g.foldTo e i).2) := fun i t hi =>
      EqvGen.eqvGen_le (fun a b h => .rel _ _ (.inl ⟨g, List.mem_cons_self, h⟩)) _ _
        (Pairing.foldTo_joined hgn hhigh hi t)
    refine census_retract (π := fun i => (g.foldTo e i).1) (δ := fun i => (g.foldTo e i).2)
      (hgtop ▸ hetop) (isEven_initialGen _ _ _) (fun i hi => ?_) ?_ ?_ ?_ ?_ ?_
    · simp [Pairing.foldTo, show i < e from hi]
    · exact fun i _ hi => Pairing.foldTo_lt hgn hhigh (hgtop ▸ hi)
    · exact fun i t hi => hjoined i t (hgtop ▸ hi)
    · rintro u v (⟨p, hp, h⟩ | ⟨h₁, h₂, h₃, h₄⟩)
      · rcases List.mem_cons.1 hp with rfl | hp
        · obtain ⟨hu, hv⟩ := hgn.edge_lt h
          refine ⟨hgtop ▸ hu, hgtop ▸ hv,
            EqvGen.eqvGen_le ?_ _ _ (Pairing.fold_edge hgn hhigh hetop h)⟩
          rintro a b (⟨q, hq, hab⟩ | ⟨l, hl, -⟩)
          · exact .rel _ _ (.inl ⟨q, List.mem_append_left _ hq, hab⟩)
          · simp at hl
        · obtain ⟨hu, hv⟩ := (hpsv p hp).1.edge_lt h
          have hpe : p.top ≤ e := (maxTop_le_iff.1 le_rfl p hp).trans (le_max_right _ _)
          refine ⟨by omega, by omega, .rel _ _ (.inl ⟨p, List.mem_append_right _ hp, ?_⟩)⟩
          simpa [Pairing.foldTo, show u.1 < e by omega, show v.1 < e by omega] using h
      · refine ⟨h₁, by omega, ?_⟩
        have hlt := Pairing.foldTo_lt hgn hhigh (hgtop ▸ h₁)
        refine .rel _ _ (.inr ⟨hlt, ?_, by rw [h₃], ?_⟩)
        · rw [valueAt_fold hgn hhigh hetop hlt]
          exact Finset.sum_pos' (fun i hi => hmark0 i (mem_range.1 (mem_filter.1 hi).1))
            ⟨u.1, mem_filter.2 ⟨mem_range.2 (hgtop ▸ h₁), rfl⟩, h₂⟩
        · rw [h₃, h₄]; cases u.2 <;> cases (g.foldTo e u.1).2 <;> rfl
    · rintro u v (⟨p, hp, h⟩ | ⟨h₁, h₂, h₃, h₄⟩)
      · rcases List.mem_append.1 hp with hp | hp
        · exact .rel _ _ (.inl ⟨g, List.mem_cons_self,
            Pairing.cut_edge hetop (Option.mem_toList.1 hp) h⟩)
        · exact .rel _ _ (.inl ⟨p, List.mem_cons_of_mem _ hp, h⟩)
      · obtain ⟨q, r⟩ := u
        obtain ⟨q', r'⟩ := v
        simp only at h₁ h₂ h₃ h₄
        subst h₃ h₄
        rw [valueAt_fold hgn hhigh hetop h₁] at h₂
        obtain ⟨i, hi, hpos⟩ : ∃ i ∈ (range g.top).filter (fun i => (g.foldTo e i).1 = q'),
            0 < valueAt mark i := by
          by_contra hno
          push Not at hno
          exact absurd h₂ (not_lt.2 (Finset.sum_nonpos hno))
        simp only [mem_filter, mem_range] at hi
        obtain ⟨hiN, rfl⟩ := hi
        have e₁ := hjoined i (Bool.xor r (g.foldTo e i).2) hiN
        have e₂ := hjoined i (Bool.xor (!r) (g.foldTo e i).2) hiN
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e₁ e₂
        refine .trans _ _ _ (.symm _ _ e₁) (.trans _ _ _ (.rel _ _ (.inr ?_)) e₂)
        exact ⟨hgtop ▸ hiN, hpos, rfl, by cases r <;> cases (g.foldTo e i).2 <;> rfl⟩
    · exact fun q hq => by rw [valueAt_fold hgn hhigh hetop hq, hgtop]
  · exact transmit_eqv hs hg hgtop

/-- A step keeps validity and the census. -/
theorem step_spec (hs : s.IsValid) : s.step.IsValid ∧ s.step.total = s.total := by
  unfold step
  split
  · rename_i r hr
    exact mergeStep_spec hs (List.mem_of_mem_head? hr)
  · split
    · rename_i h
      exact staticStep_spec hs (maxTop_le_iff.1 le_rfl) h.le
    · split
      · rename_i g hg
        obtain ⟨hmem, htop, -⟩ := leader_eq_some hg
        exact leadStep_spec hs hmem htop
      · exact ⟨hs, rfl⟩

/-- Any number of steps keeps validity and the census. -/
theorem iterate_step_spec (hs : s.IsValid) (m : ℕ) :
    (State.step^[m] s).IsValid ∧ (State.step^[m] s).total = s.total := by
  induction m with
  | zero => exact ⟨hs, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step_spec ih.1).1, (step_spec ih.1).2.trans ih.2⟩

/-- When the bound has come down to zero, the orbits found are those of the given system. -/
theorem expand_found_eq_census {N : ℕ} {ps : List Pairing}
    (hps : ∀ p ∈ ps, p.low + p.width ≤ N ∧ p.high + p.width ≤ N) (weight : List (ℕ × M))
    {mark : List (ℕ × ℤ)} (hmark : ∀ i < N, 0 ≤ valueAt mark i) {m : ℕ}
    (hm : (State.step^[m] (start N ps weight mark)).bound = 0) :
    expand (State.step^[m] (start N ps weight mark)).found =
      census N (InitialGen N ps mark) (valueAt weight) := by
  rw [← total_start hps weight hmark,
    ← (iterate_step_spec (isValid_start hps weight hmark) m).2, total, hm]
  simp [census]

end State

end NormalSurfaces.OrbitCount
