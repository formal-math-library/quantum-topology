/-
The merge step of the end game on movies and their grids.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Relabel
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Good

/-!
# The merge step

An interior point of a disc movie with two saddles and at most one chord to the link is merged
away. A grid of the movie turns into a grid of the merged one by cyclic permutations and an
exchange of two blocks of columns.

## Main results

* `LowDimensionalTopology.Movie.exists_two_steps`
* `LowDimensionalTopology.Movie.IsMerge.exists_grid`
* `LowDimensionalTopology.Movie.IsDisc.exists_merge`
-/

open Finset Function Grid Grid.Diagram LowDimensionalTopology.GridMoves

namespace LowDimensionalTopology.Movie

variable {M M' T : ℕ} [NeZero T] {m : Movie M T} {p s₁ s₂ : Fin M}

/-- **An interior point with two saddles has two partners**, one on an interval of pages and the
other on the rest. -/
theorem exists_two_steps (hp : p ∈ m.interior) (hd : m.degree p = 2) :
    ∃ (a b : ZMod T), m.saddleSteps p = {a, b} ∧ a ≠ b ∧ m.mate (a + 1) p ≠ m.mate (b + 1) p ∧
      (∀ t, (t - (a + 1)).val < (b - a).val → m.mate t p = m.mate (a + 1) p) ∧
      ∀ t, (b - a).val ≤ (t - (a + 1)).val → m.mate t p = m.mate (b + 1) p := by
  obtain ⟨a, b, hab, hS⟩ := card_eq_two.1 hd
  set k := (b - a).val with hk
  have hkT : k < T := ZMod.val_lt _
  have hk₀ : 0 < k := by
    rw [Nat.pos_iff_ne_zero, hk, Ne, ZMod.val_eq_zero, sub_eq_zero]
    exact hab.symm
  have hchg : ∀ t, p ∈ m.changedAt t ↔ t = a ∨ t = b := fun t => by
    rw [← mem_saddleSteps_of_interior hp, hS, mem_insert, mem_singleton]
  have hb : a + (k : ZMod T) = b := by rw [hk, ZMod.natCast_zmod_val, add_sub_cancel]
  have ha : b + ((T - k : ℕ) : ZMod T) = a := by
    rw [← hb, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hkT.le, ZMod.natCast_self, add_zero]
  have hne : ∀ i j : ℕ, i < j → j < T → ∀ t : ZMod T, t + (i : ZMod T) ≠ t + (j : ZMod T) :=
    fun i j hij hj t e => hij.ne (by
      have := congrArg ZMod.val (add_left_cancel e)
      rwa [ZMod.val_natCast_of_lt (hij.trans hj), ZMod.val_natCast_of_lt hj] at this)
  have h₁ : ∀ j, 0 < j → j < k → p ∉ m.changedAt (a + j) := fun j hj hjk hc => by
    rcases (hchg _).1 hc with e | e
    · exact hne 0 j hj (hjk.trans hkT) a (by simpa using e.symm)
    · exact hne j k hjk hkT a (e.trans hb.symm)
  have h₂ : ∀ j, 0 < j → j < T - k → p ∉ m.changedAt (b + j) := fun j hj hjk hc => by
    rcases (hchg _).1 hc with e | e
    · exact hne j (T - k) hjk (by omega) b (e.trans ha.symm)
    · exact hne 0 j hj (by omega) b (by simpa using e.symm)
  refine ⟨a, b, hS, hab, fun e => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hc := mem_changed.1 ((hchg a).2 (.inl rfl))
    refine hc ?_
    conv_lhs => rw [← ha]
    rw [mate_add_eq h₂ (by omega) le_rfl, e]
  · have e : t = a + (((t - (a + 1)).val + 1 : ℕ) : ZMod T) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; ring
    rw [e, mate_add_eq h₁ (by omega) (by omega)]
  · have hlt := ZMod.val_lt (t - (a + 1))
    have e : t = b + (((t - (a + 1)).val - k + 1 : ℕ) : ZMod T) := by
      rw [← hb, Nat.cast_add, Nat.cast_sub ht, ZMod.natCast_zmod_val, Nat.cast_one,
        ZMod.natCast_zmod_val]
      ring
    rw [e, mate_add_eq h₂ (by omega) (by omega)]

omit [NeZero T] in
/-- The new order reverses two of the remaining points where they are in the two blocks, the first
partner counting as the merged one. -/
theorem blockKey_rep_lt_iff (h₁ : s₁ < p) (h₂ : p < s₂) {y z : Fin M} (hyz : y < z) (hy : y ≠ p)
    (hz : z ≠ p) (hexcl : ¬(y = s₁ ∧ z = s₂)) :
    blockKey p s₁ s₂ (if z = s₁ then s₂ else z) < blockKey p s₁ s₂ (if y = s₁ then s₂ else y) ↔
      InBlock s₁ p y ∧ InBlock p (s₂ + 1) z := by
  have hne : ∀ x, x ≠ p → (if x = s₁ then s₂ else x) ≠ p ∧ (if x = s₁ then s₂ else x) ≠ s₁ :=
    fun x hx => by
      split_ifs with g
      exacts [⟨h₂.ne', (h₁.trans h₂).ne'⟩, ⟨hx, g⟩]
  have hy' := hne y hy
  have hz' := hne z hz
  have hvy : ((if y = s₁ then s₂ else y : Fin M) : ℕ) = if (y : ℕ) = s₁ then (s₂ : ℕ) else y := by
    simp only [apply_ite Fin.val, Fin.val_inj]
  have hvz : ((if z = s₁ then s₂ else z : Fin M) : ℕ) = if (z : ℕ) = s₁ then (s₂ : ℕ) else z := by
    simp only [apply_ite Fin.val, Fin.val_inj]
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at hyz hy hz hexcl
  have hs₁ : (s₁ : ℕ) < p := h₁
  have hs₂ : (p : ℕ) < s₂ := h₂
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have := blockKey_lt g h₁ h₂ hy'
    rw [hvy, hvz] at this
    unfold InBlock
    split_ifs at this <;> omega
  · rcases lt_trichotomy (blockKey p s₁ s₂ (if z = s₁ then s₂ else z))
      (blockKey p s₁ s₂ (if y = s₁ then s₂ else y)) with i | i | i
    · exact i
    · have := congrArg (fun x => ((ofLex x).2 : ℕ)) i
      simp only [blockKey, ofLex_toLex, hvy, hvz] at this
      split_ifs at this <;> omega
    · have := blockKey_lt i h₁ h₂ hz'
      rw [hvy, hvz] at this
      unfold InBlock at g
      split_ifs at this <;> omega

/-- **The grid of a merge.** Where the pages on which the point is at its second partner are the
first `D` from `s` on, the two blocks of columns between the partners are exchanged. -/
theorem IsMerge.exists_grid {m' : Movie M' T} {φ : Fin M' → Fin M}
    (hm : IsMerge m p s₁ s₂ m' φ) (h : m.IsMergeable p s₁ s₂) (s : ZMod T) (D : ℕ)
    (hD : ∀ t, (t - s).val < D ↔ m.mate t p = s₂) {n : ℕ} [NeZero n] {G : Diagram n}
    (c : GridChart G m) :
    ∃ G₁ G₂ : Diagram n, G.IsCyclicPermutation G₁ ∧ CommutesWithin (3 * (n * n / 4)) G₁ G₂ ∧
      IsGridOf G₂ m' := by
  classical
  have h₁ := h.lt_left
  have h₂ := h.lt_right
  have hrep : ∀ y, ∃ x, φ x = if y = p ∨ y = s₁ then s₂ else y := fun y => (hm.exists_iff _).2 <| by
    by_cases hy : y = p ∨ y = s₁
    · rw [if_pos hy]
      exact ⟨h₂.ne', (h₁.trans h₂).ne'⟩
    · rw [if_neg hy]
      exact not_or.1 hy
  choose π hπ using hrep
  have hpL : p ∉ m.linkPts := fun g => notMem_interior_iff.2 g h.mem_interior_point
  have hback : ∀ x, π (mergedPoint m s₁ s₂ (φ x)) = x := fun x => hm.injective <| by
    obtain ⟨hx, hx'⟩ := (hm.exists_iff _).1 ⟨x, rfl⟩
    rw [hπ]
    unfold mergedPoint
    split_ifs with g g' <;> simp_all
  have hforth : ∀ y ∈ m.linkPts, mergedPoint m s₁ s₂ (φ (π y)) = y := fun y hy => by
    have hyp : y ≠ p := fun e => hpL (e ▸ hy)
    rw [hπ]
    unfold mergedPoint
    by_cases hy₁ : y = s₁
    · subst hy₁; simp [hy]
    · rw [if_neg (c := y = p ∨ y = s₁) (by simp [hyp, hy₁]), if_neg]
      rintro ⟨rfl, g⟩
      rcases h.interior_or with i | i <;> exact notMem_interior_iff.2 ‹_› i
  have hinj : Set.InjOn π m.linkPts := fun y hy z hz e => by
    rw [← hforth y hy, e, hforth z hz]
  have hL : m'.linkPts = m.linkPts.image π := by
    ext x
    rw [hm.mem_linkPts_iff h, mem_image]
    exact ⟨fun g => ⟨_, g, hback x⟩, fun ⟨y, hy, e⟩ => by rw [← e, hforth y hy]; exact hy⟩
  have hlink : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → ∀ y ∈ m.changedAt t, y ∈ m.linkPts :=
    fun t ht y hy => by
      rcases event_of_mem_changedAt hy with ⟨-, e, -⟩ | ⟨-, -, e⟩ | ⟨g, -⟩
      · exact mem_linkPts.2 ⟨_, e⟩
      · exact mem_linkPts.2 ⟨_, e⟩
      · rcases ht with i | i
        exacts [absurd g (not_isSaddleAt_of_isBirthAt i), absurd g (not_isSaddleAt_of_isDeathAt i)]
  have hch : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → m'.changedAt t = (m.changedAt t).image π := by
    intro t ht
    ext x
    rw [hm.mem_changedAt_iff h ht, mem_image]
    exact ⟨fun g => ⟨_, g, hback x⟩,
      fun ⟨y, hy, e⟩ => by rw [← e, hforth y (hlink t ht y hy)]; exact hy⟩
  -- an event of two points keeps the block under the chord of the point
  have hblock : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → ∀ x ∈ m.changedAt t, ∀ y ∈ m.changedAt t,
      (m.mate t p = s₂ → InBlock p (s₂ + 1) x → InBlock p (s₂ + 1) y) ∧
        (m.mate t p = s₁ → InBlock s₁ p x → InBlock s₁ p y) := by
    intro t ht x hx y hy
    have hpc : p ∉ m.changedAt t := fun g => hpL (hlink t ht p g)
    have hsc : m.mate t p ∉ m.changedAt t := mate_notMem_changedAt hpc
    obtain ⟨u, hu, hset, hux⟩ : ∃ u, p ≠ x ∧ m.changedAt t = {x, m.mate u x} ∧
        (u = t ∨ u = t + 1) := by
      rcases ht with g | g
      · exact ⟨t + 1, fun e => hpc (e ▸ hx),
          (IsBirth.changed_eq g (m.involutive _) (m.involutive _) hx).1, .inr rfl⟩
      · exact ⟨t, fun e => hpc (e ▸ hx),
          (IsDeath.changed_eq g (m.involutive _) (m.involutive _) hx).1, .inl rfl⟩
    have hyv : y = x ∨ y = m.mate u x := by simpa [hset] using hy
    have hp' : m.mate u p = m.mate t p := by
      rcases hux with rfl | rfl
      · rfl
      · simpa [changedAt, eq_comm] using hpc
    have hx' : x ≠ m.mate t p := fun e => hsc (e ▸ hx)
    refine ⟨fun e hb => ?_, fun e hb => ?_⟩ <;> rcases hyv with rfl | rfl <;> try exact hb
    · obtain ⟨hb₁, hb₂⟩ := hb
      have g : x ∈ Set.Ioo p s₂ := ⟨lt_of_le_of_ne (Fin.le_def.2 hb₁) hu,
        lt_of_le_of_ne (Fin.le_def.2 (Nat.lt_succ_iff.1 hb₂)) (e ▸ hx')⟩
      have := (m.isPage u).mapsTo_Ioo (.inl (hp'.trans e)) g
      simp only [Set.mem_Ioo, Fin.lt_def] at this
      exact ⟨by omega, by omega⟩
    · obtain ⟨hb₁, hb₂⟩ := hb
      have g : x ∈ Set.Ioo s₁ p :=
        ⟨lt_of_le_of_ne (Fin.le_def.2 hb₁) (e ▸ hx'.symm), Fin.lt_def.2 hb₂⟩
      have := (m.isPage u).mapsTo_Ioo (.inr (hp'.trans e)) g
      simp only [Set.mem_Ioo, Fin.lt_def] at this
      exact ⟨by omega, by omega⟩
  have hord : ∀ y ∈ m.linkPts, ∀ z ∈ m.linkPts, y < z →
      (π z < π y ↔ InBlock s₁ p y ∧ InBlock p (s₂ + 1) z) := fun y hy z hz hyz => by
    have hyp : y ≠ p := fun e => hpL (e ▸ hy)
    have hzp : z ≠ p := fun e => hpL (e ▸ hz)
    have hexcl : ¬(y = s₁ ∧ z = s₂) := by
      rintro ⟨rfl, rfl⟩
      rcases h.interior_or with i | i <;> exact notMem_interior_iff.2 ‹_› i
    have hy' : φ (π y) = if y = s₁ then s₂ else y := by simp [hπ, hyp]
    have hz' : φ (π z) = if z = s₁ then s₂ else z := by simp [hπ, hzp]
    rw [← hm.strictMono.lt_iff_lt, hy', hz']
    exact blockKey_rep_lt_iff h₁ h₂ hyz hyp hzp hexcl
  obtain ⟨G₁, G₂, hG₁, hG₂, c', -⟩ := c.exists_exchange hinj hL
    (fun t => or_congr (hm.isBirthAt_iff h t) (hm.isDeathAt_iff h t)) hch
    (a := s₁) (b := p) (d := s₂ + 1) ⟨h₁.le, by omega⟩ hord s D
    (fun t ht hlt x hx y hy => (hblock t ht x hx y hy).1 ((hD t).1 hlt))
    (fun t ht hle x hx y hy => (hblock t ht x hx y hy).2
      ((h.mate_eq t).resolve_right (mt (hD t).2 (not_lt.2 hle))))
  exact ⟨G₁, G₂, hG₁, hG₂, ⟨c'⟩⟩

/-- **The merge step.** A disc movie with an interior point with two saddles and at most one
chord to the link has, two points less, a disc movie whose grids are reached by cyclic permutations
and commutations. -/
theorem IsDisc.exists_merge (hm : m.IsDisc) (hp : p ∈ m.interior) (hd : m.degree p = 2)
    (hL : (linkSteps m p).card ≤ 1) :
    ∃ (M₂ : ℕ) (m₂ : Movie M₂ T), M₂ + 2 = M ∧ m₂.IsDisc ∧
      ∀ {n : ℕ} [NeZero n] (G : Diagram n), IsGridOf G m → ∃ G₀ G₁ G₂ : Diagram n,
        G.IsCyclicPermutation G₀ ∧ G₀.IsCyclicPermutation G₁ ∧
          CommutesWithin (3 * (n * n / 4)) G₁ G₂ ∧ IsGridOf G₂ m₂ := by
  obtain ⟨a, b, hS, hab, hne, hfirst, hlast⟩ := exists_two_steps hp hd
  set v := m.mate (a + 1) p
  set w := m.mate (b + 1) p
  have : NeZero M := ⟨fun e => (Fin.cast e p).elim0⟩
  have hvp : v ≠ p := mem_interior.1 hp _
  have hwp : w ≠ p := mem_interior.1 hp _
  have hint : v ∈ m.interior ∨ w ∈ m.interior := by
    by_contra g
    rw [not_or, notMem_interior_iff, notMem_interior_iff] at g
    exact hab (card_le_one.1 hL a (mem_filter.2 ⟨by simp [hS], g.1⟩) b
      (mem_filter.2 ⟨by simp [hS], g.2⟩))
  -- the first partner is the first point of the rotated line, the point lies between the two
  obtain ⟨c, d, a', k, hcd, hcp, hpd, hk, hint', hk'⟩ : ∃ c d : Fin M, ∃ a' : ZMod T, ∃ k : ℕ,
      c ≠ d ∧ c ≠ p ∧ (p - c : Fin M) < d - c ∧ (∀ t, m.mate t p = c ∨ m.mate t p = d) ∧
      (c ∈ m.interior ∨ d ∈ m.interior) ∧ ∀ t, (t - a').val < k ↔ m.mate t p = d := by
    have hvw : ∀ t, m.mate t p = v ∨ m.mate t p = w := fun t =>
      (lt_or_ge _ _).imp (hfirst t) (hlast t)
    have hcyc : (p - w : Fin M) < v - w ∨ (p - v : Fin M) < w - v := by
      have hs : ∀ x y : Fin M, ((x - y : Fin M) : ℕ) =
          if (y : ℕ) ≤ x then (x : ℕ) - y else x + M - y := fun x y => by
        split_ifs with g
        · exact Fin.coe_sub_iff_le.2 g
        · exact Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (not_le.1 g)) |>.trans (by omega)
      simp only [Fin.lt_def, hs]
      simp only [ne_eq, Fin.ext_iff] at hne hvp hwp
      split_ifs <;> omega
    rcases hcyc with g | g
    · refine ⟨w, v, a + 1, (b - a).val, hne.symm, hwp, g, fun t => (hvw t).symm, hint.symm,
        fun t => ⟨hfirst t, fun e => ?_⟩⟩
      by_contra g'
      exact hne (e.symm.trans (hlast t (not_lt.1 g')))
    · refine ⟨v, w, b + 1, (a - b).val, hne, hvp, g, hvw, hint, fun t => ?_⟩
      have hT := ZMod.val_lt (t - (b + 1))
      have e₁ : (a - b).val = T - (b - a).val := by
        rw [show a - b = -(b - a) by ring, ZMod.neg_val, if_neg (sub_ne_zero.2 hab.symm)]
      have e₂ : (t - (b + 1)).val = if (b - a).val ≤ (t - (a + 1)).val then
          (t - (a + 1)).val - (b - a).val else (t - (a + 1)).val + T - (b - a).val := by
        rw [show t - (b + 1) = (t - (a + 1)) - (b - a) by ring, val_sub_eq_ite]
      have hT' := ZMod.val_lt (t - (a + 1))
      have hT'' := ZMod.val_lt (b - a)
      constructor
      · intro g'
        refine hlast t ?_
        split_ifs at e₂ <;> omega
      · intro e
        have : (b - a).val ≤ (t - (a + 1)).val := not_lt.1 fun g' =>
          hne ((hfirst t g').symm.trans e)
        rw [if_pos this] at e₂
        omega
  let e := Equiv.subRight c
  set m₁ := m.relabel e (isPage_subRight c)
  have he : ∀ t, m₁.mate t (p - c) = m.mate t p - c := fun t => by simp [m₁, e]
  have h : m₁.IsMergeable (p - c) (c - c) (d - c) :=
    { lt_left := lt_of_le_of_ne (by simp) fun g => hcp (sub_left_injective g)
      lt_right := hpd
      mate_eq := fun t => (hk t).imp (fun g => by rw [he, g]) fun g => by rw [he, g]
      degree_eq := by
        rw [degree, show p - c = e p from rfl, saddleSteps_relabel]
        exact hd
      interior_or := hint'.imp (mem_interior_relabel c).2 (mem_interior_relabel d).2 }
  obtain ⟨M₂, m₂, φ, hM, hφ⟩ := h.exists_isMerge
  refine ⟨M₂, m₂, hM, hφ.isDisc h hm.relabel, fun {n} _ G ⟨ch⟩ => ?_⟩
  obtain ⟨G₀, hG₀, ⟨ch₀⟩⟩ := ch.exists_rotatePoints c
  obtain ⟨G₁, G₂, hG₁, hG₂, hG⟩ := hφ.exists_grid h a' k (fun t => by
    rw [he, hk', (sub_left_injective (b := c)).eq_iff]) ch₀
  exact ⟨G₀, G₁, G₂, hG₀, hG₁, hG₂, hG⟩

end LowDimensionalTopology.Movie
