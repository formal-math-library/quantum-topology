/-
Promoting an interior corner in a disc movie.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Remove
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridPromote

/-!
# Promotion

A vertex `p` of the link has one saddle, after the page `t`, and the corner opposite to it is
interior.  A page is inserted there, on which the four corners are inactive, and `p` is deleted:
the second partner of `p` dies with the corner and the first is born with it.  The movie is a disc
again with one point less and one saddle less.

## Main definitions

* `LowDimensionalTopology.Movie.promotedPage`: the pages of the new movie.

## Main results

* `LowDimensionalTopology.Movie.IsDisc.exists_promote`: the smaller disc movie and its grid.
-/

open Finset Function Grid

noncomputable section

namespace LowDimensionalTopology.Movie

variable {M M' T N : ℕ} [NeZero T] {m : Movie M T} {t : ZMod T}

/-- The chords common to two pages. -/
def commonPage (f g : Fin M → Fin M) (q : Fin M) : Fin M := if f q = g q then f q else q

/-- A changed point is inactive on the common page. -/
theorem commonPage_of_mem {f g : Fin M → Fin M} {q : Fin M} (h : q ∈ changed f g) :
    commonPage f g q = q := if_neg (mem_changed.1 h)

/-- The other points keep their chords on the common page. -/
theorem commonPage_of_notMem {f g : Fin M → Fin M} {q : Fin M} (h : q ∉ changed f g) :
    commonPage f g q = f q := if_pos (by simpa using h)

/-- The common chords form a symmetric pairing. -/
theorem involutive_commonPage {f g : Fin M → Fin M} (hf : Involutive f) (hg : Involutive g) :
    Involutive (commonPage f g) := fun q => by
  by_cases h : q ∈ changed f g
  · rw [commonPage_of_mem h, commonPage_of_mem h]
  · have h' : f q ∉ changed f g := fun g' => h (hf q ▸ (apply_mem_changed hf hg g').1)
    rw [commonPage_of_notMem h, commonPage_of_notMem h', hf q]

/-- The common chords do not cross. -/
theorem isNoncrossing_commonPage {f g : Fin M → Fin M} (hf : IsNoncrossing f) :
    IsNoncrossing (commonPage f g) := by
  intro a b h₁ h₂
  by_cases ha : a ∈ changed f g
  · rw [commonPage_of_mem ha] at h₂
    exact absurd (h₁.trans h₂) (lt_irrefl a)
  rw [commonPage_of_notMem ha] at h₂ ⊢
  by_cases hb : b ∈ changed f g
  · rw [commonPage_of_mem hb]
    exact ⟨h₁, h₂⟩
  · rw [commonPage_of_notMem hb]
    exact hf a b h₁ h₂

/-- The pages of a promotion: the inserted one first, then the old ones from `t + 1` on. -/
def promotedPage (m : Movie M T) (p : Fin M) (t : ZMod T) (k : ZMod (T + 1)) : Fin M → Fin M :=
  if k = 0 then commonPage (m.mate t) (m.mate (t + 1))
  else erasePage {p} (m.mate (t + (k.val : ℕ)))

/-- An old page is not the inserted one. -/
theorem promotedStep_ne_zero (t x : ZMod T) : promotedStep t x ≠ 0 := fun h => by
  have h' := congrArg ZMod.val h
  have := ZMod.val_lt (x - (t + 1))
  rw [promotedStep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h'
  omega

/-- The old page at a place. -/
theorem promotedStep_val (t x : ZMod T) : t + ((promotedStep t x).val : ℕ) = x := by
  have := ZMod.val_lt (x - (t + 1))
  rw [promotedStep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.cast_succ,
    ZMod.natCast_zmod_val]
  ring

/-- Different old pages have different places. -/
theorem promotedStep_injective (t : ZMod T) : Injective (promotedStep t) := fun x z h => by
  rw [← promotedStep_val t x, h, promotedStep_val]

omit [NeZero T] in
/-- Every page but the inserted one is an old one. -/
theorem exists_promotedStep (t : ZMod T) {k : ZMod (T + 1)} (hk : k ≠ 0) :
    ∃ x, promotedStep t x = k := by
  have h₁ := ZMod.val_lt k
  have h₂ : 0 < k.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).2 hk)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h₂
  refine ⟨t + 1 + (j : ℕ), ?_⟩
  rw [promotedStep, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    ← hj, ZMod.natCast_zmod_val]

/-- The last place is that of the page of the saddle. -/
theorem promotedStep_self (t : ZMod T) : promotedStep t t = (T : ℕ) := by
  have hT : 1 ≤ T := NeZero.pos T
  rw [promotedStep, show t - (t + 1) = ((T - 1 : ℕ) : ZMod T) by
    rw [Nat.cast_sub hT]; simp, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.sub_add_cancel hT]

/-- The inserted page follows the page of the saddle. -/
theorem promotedStep_self_add_one (t : ZMod T) : promotedStep t t + 1 = 0 := by
  rw [promotedStep_self, ← Nat.cast_succ, ZMod.natCast_self]

omit [NeZero T] in
/-- The first old page follows the inserted one. -/
theorem promotedStep_add_one_self (t : ZMod T) : promotedStep t (t + 1) = 1 := by
  simp [promotedStep]

/-- The other old pages follow each other. -/
theorem promotedStep_add_one (t : ZMod T) {x : ZMod T} (h : x ≠ t) :
    promotedStep t (x + 1) = promotedStep t x + 1 := by
  have hlt := ZMod.val_lt (x - (t + 1))
  have hne : (x - (t + 1)).val + 1 < T := by
    refine lt_of_le_of_ne hlt fun e => h ?_
    have := congrArg (Nat.cast (R := ZMod T)) e
    rw [Nat.cast_succ, ZMod.natCast_zmod_val, ZMod.natCast_self] at this
    linear_combination this
  rw [promotedStep, promotedStep, val_add_one_sub hne, Nat.cast_succ]

/-- An old page at its place. -/
theorem promotedPage_promotedStep (p : Fin M) (x : ZMod T) :
    promotedPage m p t (promotedStep t x) = erasePage {p} (m.mate x) := by
  rw [promotedPage, if_neg (promotedStep_ne_zero t x), promotedStep_val]

/-- A vertex of the link with one saddle, whose opposite corner is interior. -/
structure IsPromotable (m : Movie M T) (p : Fin M) (t : ZMod T) : Prop where
  /-- The point is a vertex of the link. -/
  mem_linkPts : p ∈ m.linkPts
  /-- It has this saddle only. -/
  saddleSteps_eq : m.saddleSteps p = {t}
  /-- The corner opposite to it is interior. -/
  mem_interior : m.mate (t + 1) (m.mate t p) ∈ m.interior

namespace IsPromotable

variable {p : Fin M} (h : IsPromotable m p t)

include h

/-- The four corners of the saddle. -/
theorem corners :
    m.IsSaddleAt t ∧ p ∈ m.changedAt t ∧
      m.changedAt t = {p, m.mate t p, m.mate (t + 1) p, m.mate (t + 1) (m.mate t p)} ∧
      m.mate t (m.mate (t + 1) p) = m.mate (t + 1) (m.mate t p) ∧
      m.mate t p ≠ p ∧ m.mate (t + 1) p ≠ p ∧ m.mate t p ≠ m.mate (t + 1) p ∧
      m.mate (t + 1) (m.mate t p) ≠ p ∧ m.mate (t + 1) (m.mate t p) ≠ m.mate t p ∧
      m.mate (t + 1) (m.mate t p) ≠ m.mate (t + 1) p := by
  obtain ⟨hst, htc⟩ := mem_saddleSteps.1 (h.saddleSteps_eq ▸ mem_singleton_self t)
  obtain ⟨hset, hcross, hne⟩ :=
    IsSaddle.changed_eq hst (m.involutive t) (m.involutive (t + 1)) htc
  obtain ⟨h₁, h₂⟩ := hst.2 p htc
  refine ⟨hst, htc, hcross ▸ hset, hcross.symm, h₁, h₂, hne, fun e => hne ?_,
    fun e => ?_, fun e => h₁ ((m.involutive (t + 1)).injective e)⟩
  · conv_rhs => rw [← e, m.involutive (t + 1)]
  · exact (hst.2 _ (apply_mem_changed (m.involutive t) (m.involutive (t + 1)) htc).1).2 e

/-- The partners of the point are vertices born, resp. dying, with it. -/
theorem partners :
    ∃ b d, m.IsBirthAt b ∧ p ∈ m.changedAt b ∧ m.mate t p ∈ m.changedAt b ∧ m.IsDeathAt d ∧
      p ∈ m.changedAt d ∧ m.mate (t + 1) p ∈ m.changedAt d ∧
      (∀ s, p ∈ m.changedAt s → s = b ∨ s = t ∨ s = d) ∧
      ∀ v, m.mate v p = p ∨ m.mate v p = m.mate t p ∨ m.mate v p = m.mate (t + 1) p := by
  obtain ⟨b, d, hbc, hb, hdc, hd, hbv, hdv, hall, hval⟩ :=
    exists_birth_saddle_death h.saddleSteps_eq h.mem_linkPts
  exact ⟨b, d, hb, hbc, hbv ▸ (apply_mem_changedAt hbc).2, hd, hdc,
    hdv ▸ (apply_mem_changedAt hdc).1, hall, hval⟩

/-- The two partners of the point are vertices of the link. -/
theorem partners_mem_linkPts : m.mate t p ∈ m.linkPts ∧ m.mate (t + 1) p ∈ m.linkPts := by
  obtain ⟨b, d, hb, -, hub, hd, -, hud, -⟩ := h.partners
  exact ⟨Movie.mem_linkPts.2 ⟨b, hb.2 _ hub⟩, Movie.mem_linkPts.2 ⟨d + 1, hd.2 _ hud⟩⟩

/-- The point is inactive on all new pages. -/
theorem promotedPage_self (k : ZMod (T + 1)) : promotedPage m p t k p = p := by
  unfold promotedPage
  split_ifs
  · exact commonPage_of_mem h.corners.2.1
  · exact erasePage_of_mem (mem_singleton_self p)

/-- The birth after the inserted page. -/
theorem changed_zero :
    changed (promotedPage m p t 0) (promotedPage m p t (0 + 1)) =
        {m.mate t p, m.mate (t + 1) (m.mate t p)} ∧
      IsBirth (promotedPage m p t 0) (promotedPage m p t (0 + 1)) := by
  obtain ⟨-, -, hset, -, hu₁, -, hu, hy, hy₁, hy₂⟩ := h.corners
  have e₀ : promotedPage m p t 0 = commonPage (m.mate t) (m.mate (t + 1)) := if_pos rfl
  have e₁ : promotedPage m p t (0 + 1) = erasePage {p} (m.mate (t + 1)) := by
    rw [zero_add, ← promotedStep_add_one_self t, promotedPage_promotedStep]
  have hval : erasePage {p} (m.mate (t + 1)) (m.mate t p) = m.mate (t + 1) (m.mate t p) :=
    erasePage_of_notMem (by simpa using hu₁) (by simpa using hy)
  have hval' : erasePage {p} (m.mate (t + 1)) (m.mate (t + 1) (m.mate t p)) = m.mate t p := by
    rw [erasePage_of_notMem (by simpa using hy) (by rw [m.involutive]; simpa using hu₁),
      m.involutive]
  have hc : changed (promotedPage m p t 0) (promotedPage m p t (0 + 1)) =
      {m.mate t p, m.mate (t + 1) (m.mate t p)} := by
    ext q
    rw [mem_changed, e₀, e₁]
    by_cases hq : q ∈ m.changedAt t
    · rw [commonPage_of_mem hq]
      rw [hset] at hq
      simp only [mem_insert, mem_singleton] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl
      · simp [erasePage_of_mem, hu₁.symm, hy.symm]
      · simp [hval, hy₁.symm]
      · rw [erasePage_of_apply_mem (by simp [m.involutive (t + 1) p])]
        simpa using ⟨hu.symm, hy₂.symm⟩
      · simp [hval', hy₁]
    · rw [commonPage_of_notMem hq]
      have hq' := hq
      rw [hset] at hq'
      simp only [mem_insert, mem_singleton, not_or] at hq'
      have heq : m.mate t q = m.mate (t + 1) q := by simpa [changedAt] using hq
      rw [erasePage_of_notMem (by simpa using hq'.1) ?_, ← heq]
      · simp [hq'.2.1, hq'.2.2.2]
      · simp only [mem_singleton]
        exact fun e => hq'.2.2.1 (by rw [← e, m.involutive])
  refine ⟨hc, ?_, fun q hq => ?_⟩
  · rw [hc, card_pair hy₁.symm]
  · rw [hc] at hq
    rw [e₀]
    refine commonPage_of_mem ?_
    change q ∈ m.changedAt t
    rw [hset]
    simp only [mem_insert, mem_singleton] at hq ⊢
    tauto

/-- The death before the inserted page. -/
theorem changed_last :
    changed (promotedPage m p t (promotedStep t t))
        (promotedPage m p t (promotedStep t t + 1)) =
        {m.mate (t + 1) p, m.mate (t + 1) (m.mate t p)} ∧
      IsDeath (promotedPage m p t (promotedStep t t))
        (promotedPage m p t (promotedStep t t + 1)) := by
  obtain ⟨-, -, hset, hcross, hu₁, hu₂, hu, hy, hy₁, hy₂⟩ := h.corners
  have e₀ : promotedPage m p t (promotedStep t t + 1) =
      commonPage (m.mate t) (m.mate (t + 1)) := by
    rw [promotedStep_self_add_one]
    exact if_pos rfl
  rw [e₀, promotedPage_promotedStep]
  have hval : erasePage {p} (m.mate t) (m.mate (t + 1) p) = m.mate (t + 1) (m.mate t p) := by
    rw [erasePage_of_notMem (by simpa using hu₂) (by rw [hcross]; simpa using hy), hcross]
  have hval' : erasePage {p} (m.mate t) (m.mate (t + 1) (m.mate t p)) = m.mate (t + 1) p := by
    rw [← hcross, erasePage_of_notMem (by rw [hcross]; simpa using hy)
      (by rw [m.involutive]; simpa using hu₂), m.involutive]
  have hc : changed (erasePage {p} (m.mate t)) (commonPage (m.mate t) (m.mate (t + 1))) =
      {m.mate (t + 1) p, m.mate (t + 1) (m.mate t p)} := by
    ext q
    rw [mem_changed]
    by_cases hq : q ∈ m.changedAt t
    · rw [commonPage_of_mem hq]
      rw [hset] at hq
      simp only [mem_insert, mem_singleton] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl
      · simp [erasePage_of_mem, hu₂.symm, hy.symm]
      · rw [erasePage_of_apply_mem (by simp [m.involutive t p])]
        simp [hu, hy₁.symm]
      · simp [hval, hy₂]
      · simp [hval', hy₂.symm]
    · rw [commonPage_of_notMem hq]
      have hq' := hq
      rw [hset] at hq'
      simp only [mem_insert, mem_singleton, not_or] at hq'
      rw [erasePage_of_notMem (by simpa using hq'.1) ?_]
      · simp [hq'.2.2.1, hq'.2.2.2]
      · simp only [mem_singleton]
        exact fun e => hq'.2.1 (by rw [← e, m.involutive])
  refine ⟨hc, ?_, fun q hq => ?_⟩
  · rw [hc, card_pair hy₂.symm]
  · rw [hc] at hq
    refine commonPage_of_mem ?_
    change q ∈ m.changedAt t
    rw [hset]
    simp only [mem_insert, mem_singleton] at hq ⊢
    tauto

/-- Another old event becomes idle at the point and is kept elsewhere. -/
theorem changed_old {x : ZMod T} (hx : x ≠ t) :
    (p ∈ m.changedAt x ∧ changed (promotedPage m p t (promotedStep t x))
        (promotedPage m p t (promotedStep t x + 1)) = ∅) ∨
      p ∉ m.changedAt x ∧
        changed (promotedPage m p t (promotedStep t x))
          (promotedPage m p t (promotedStep t x + 1)) = m.changedAt x ∧
        (∀ q ∈ m.changedAt x, promotedPage m p t (promotedStep t x) q = m.mate x q ∧
          promotedPage m p t (promotedStep t x + 1) q = m.mate (x + 1) q) ∧
        (IsBirth (promotedPage m p t (promotedStep t x))
          (promotedPage m p t (promotedStep t x + 1)) ↔ m.IsBirthAt x) ∧
        (IsDeath (promotedPage m p t (promotedStep t x))
          (promotedPage m p t (promotedStep t x + 1)) ↔ m.IsDeathAt x) ∧
        (IsSaddle (promotedPage m p t (promotedStep t x))
          (promotedPage m p t (promotedStep t x + 1)) ↔ m.IsSaddleAt x) := by
  rw [← promotedStep_add_one t hx, promotedPage_promotedStep, promotedPage_promotedStep]
  by_cases hp : p ∈ m.changedAt x
  · refine .inl ⟨hp, ?_⟩
    rcases event_of_mem_changedAt hp with ⟨g, -⟩ | ⟨g, -⟩ | ⟨g, -⟩
    · exact changed_erasePage_of_isBirth (m.involutive x) (m.involutive (x + 1)) g
        (mem_singleton_self p) hp
    · exact changed_erasePage_of_isDeath (m.involutive x) (m.involutive (x + 1)) g
        (mem_singleton_self p) hp
    · exact absurd (mem_singleton.1 (h.saddleSteps_eq ▸ mem_saddleSteps.2 ⟨g, hp⟩)) hx
  · have heq : ∀ a ∈ ({p} : Finset (Fin M)), m.mate x a = m.mate (x + 1) a := fun a ha => by
      rw [mem_singleton.1 ha]
      simpa [changedAt] using hp
    obtain ⟨hc, hv⟩ := changed_erasePage_of_eq (m.involutive x) (m.involutive (x + 1)) heq
    obtain ⟨h₁, h₂, h₃⟩ := event_erasePage_of_eq (m.involutive x) (m.involutive (x + 1)) heq
    exact .inr ⟨hp, hc, hv, h₁, h₂, h₃⟩

/-- The event after each new page. -/
theorem isStep (k : ZMod (T + 1)) :
    IsStep (promotedPage m p t k) (promotedPage m p t (k + 1)) := by
  by_cases hk : k = 0
  · subst hk
    exact .inr (.inl h.changed_zero.2)
  obtain ⟨x, rfl⟩ := exists_promotedStep t hk
  by_cases hx : x = t
  · subst hx
    exact .inr (.inr (.inl h.changed_last.2))
  rcases h.changed_old hx with ⟨-, g⟩ | ⟨-, g, -, h₁, h₂, h₃⟩
  · exact .inl g
  · rcases m.step x with k | k | k | k
    · exact .inl (g.trans k)
    · exact .inr (.inl (h₁.2 k))
    · exact .inr (.inr (.inl (h₂.2 k)))
    · exact .inr (.inr (.inr (h₃.2 k)))

/-- The other points are active somewhere. -/
theorem exists_active {q : Fin M} (hq : q ≠ p) : ∃ k, promotedPage m p t k q ≠ q := by
  obtain ⟨v, hv⟩ := m.exists_active q
  by_cases hvp : m.mate v q = p
  · obtain ⟨-, -, -, -, -, -, -, -, -, hval⟩ := h.partners
    have hqv : m.mate v p = q := by rw [← hvp, m.involutive]
    obtain ⟨-, -, -, hcross, hu₁, hu₂, -, hy, hy₁, hy₂⟩ := h.corners
    rcases hqv ▸ hval v with g | g | g
    · exact absurd g hq
    · refine ⟨promotedStep t (t + 1), ?_⟩
      rw [promotedPage_promotedStep, g, erasePage_of_notMem (by simpa using hu₁)
        (by simpa using hy)]
      exact hy₁
    · refine ⟨promotedStep t t, ?_⟩
      rw [promotedPage_promotedStep, g, erasePage_of_notMem (by simpa using hu₂)
        (by rw [hcross]; simpa using hy), hcross]
      exact hy₂
  · refine ⟨promotedStep t v, ?_⟩
    rwa [promotedPage_promotedStep, erasePage_of_notMem (by simpa using hq) (by simpa using hvp)]

/-- A stop of the new movie is that before the inserted page or an old one away from the point. -/
theorem stop_cases {k : ZMod (T + 1)} {q : Fin M} (h₀ : promotedPage m p t k q ≠ q)
    (h₁ : promotedPage m p t (k + 1) q = q) :
    (k = promotedStep t t ∧ (q = m.mate (t + 1) p ∨ q = m.mate (t + 1) (m.mate t p))) ∨
      ∃ x, k = promotedStep t x ∧ p ∉ m.changedAt x ∧ m.mate x q ≠ q ∧
        m.mate (x + 1) q = q := by
  have hc : q ∈ changed (promotedPage m p t k) (promotedPage m p t (k + 1)) :=
    mem_changed.2 (by rw [h₁]; exact h₀)
  by_cases hk : k = 0
  · subst hk
    exact absurd (h.changed_zero.2.2 q hc) h₀
  obtain ⟨x, rfl⟩ := exists_promotedStep t hk
  by_cases hx : x = t
  · subst hx
    refine .inl ⟨rfl, ?_⟩
    rw [h.changed_last.1] at hc
    simpa using hc
  rcases h.changed_old hx with ⟨-, g⟩ | ⟨hp, g, hv, -⟩
  · simp [g] at hc
  · rw [g] at hc
    exact .inr ⟨x, rfl, hp, (hv q hc).1 ▸ h₀, (hv q hc).2 ▸ h₁⟩

/-- A point stops once. -/
theorem stop_unique {q : Fin M} (k k' : ZMod (T + 1)) (h₀ : promotedPage m p t k q ≠ q)
    (h₁ : promotedPage m p t (k + 1) q = q) (h₀' : promotedPage m p t k' q ≠ q)
    (h₁' : promotedPage m p t (k' + 1) q = q) : k = k' := by
  obtain ⟨b, d, -, -, -, hd, hpd, hud, -⟩ := h.partners
  have hclash : ∀ x, p ∉ m.changedAt x → m.mate x q ≠ q → m.mate (x + 1) q = q →
      ¬(q = m.mate (t + 1) p ∨ q = m.mate (t + 1) (m.mate t p)) := by
    rintro x hx g₀ g₁ (rfl | rfl)
    · exact hx (m.stop_unique _ x d g₀ g₁
        (fun g => mem_changed.1 hud (g.trans (hd.2 _ hud).symm)) (hd.2 _ hud) ▸ hpd)
    · exact Movie.mem_interior.1 h.mem_interior (x + 1) g₁
  rcases h.stop_cases h₀ h₁ with ⟨rfl, g⟩ | ⟨x, rfl, hx, g₀, g₁⟩ <;>
    rcases h.stop_cases h₀' h₁' with ⟨rfl, g'⟩ | ⟨x', rfl, hx', g₀', g₁'⟩
  · rfl
  · exact absurd g (hclash x' hx' g₀' g₁')
  · exact absurd g' (hclash x hx g₀ g₁)
  · rw [m.stop_unique q x x' g₀ g₁ g₀' g₁']

variable {m' : Movie M' (T + 1)} {e : Fin M' → Fin M}

/-- The events of the new movie. -/
theorem event_iff (he : Injective e) (hrange : ∀ q, (∃ r, e r = q) ↔ q ≠ p)
    (hmate : ∀ k r, e (m'.mate k r) = promotedPage m p t k (e r)) (k : ZMod (T + 1)) :
    (m'.IsBirthAt k ↔ IsBirth (promotedPage m p t k) (promotedPage m p t (k + 1))) ∧
      (m'.IsDeathAt k ↔ IsDeath (promotedPage m p t k) (promotedPage m p t (k + 1))) ∧
      (m'.IsSaddleAt k ↔ IsSaddle (promotedPage m p t k) (promotedPage m p t (k + 1))) ∧
      ∀ r, r ∈ m'.changedAt k ↔
        e r ∈ changed (promotedPage m p t k) (promotedPage m p t (k + 1)) := by
  obtain ⟨-, g⟩ := events_iff he (hmate k) (hmate (k + 1)) fun y hy => (hrange y).2 fun e' =>
    mem_changed.1 hy (by rw [e', h.promotedPage_self, h.promotedPage_self])
  refine ⟨g.1, g.2.1, g.2.2, fun r => ?_⟩
  rw [changedAt, mem_changed, mem_changed, ← hmate, ← hmate, he.ne_iff]

/-- The births and deaths of the new movie. -/
theorem isBirthAt_or_isDeathAt_iff (he : Injective e) (hrange : ∀ q, (∃ r, e r = q) ↔ q ≠ p)
    (hmate : ∀ k r, e (m'.mate k r) = promotedPage m p t k (e r)) (k : ZMod (T + 1)) :
    m'.IsBirthAt k ∨ m'.IsDeathAt k ↔ k = 0 ∨ k = (T : ℕ) ∨
      ∃ z, (m.IsBirthAt z ∨ m.IsDeathAt z) ∧ p ∉ m.changedAt z ∧ promotedStep t z = k := by
  obtain ⟨hb, hd, -, -⟩ := h.event_iff he hrange hmate k
  rw [hb, hd, ← promotedStep_self t]
  by_cases hk : k = 0
  · subst hk
    exact iff_of_true (.inl h.changed_zero.2) (.inl rfl)
  obtain ⟨x, rfl⟩ := exists_promotedStep t hk
  by_cases hx : x = t
  · subst hx
    exact iff_of_true (.inr h.changed_last.2) (.inr (.inl rfl))
  simp only [hk, (promotedStep_injective t).eq_iff, hx, false_or]
  rcases h.changed_old hx with ⟨hp, g⟩ | ⟨hp, -, -, h₁, h₂, -⟩
  · refine iff_of_false ?_ fun ⟨z, _, hz, hzx⟩ => hz (hzx ▸ hp)
    rintro (g' | g') <;> simpa [g] using g'.1
  · rw [h₁, h₂]
    exact ⟨fun g => ⟨x, g, hp, rfl⟩, fun ⟨z, g, _, hzx⟩ => hzx ▸ g⟩

/-- As many births as before and one saddle less. -/
theorem eulerChar_eq (he : Injective e) (hrange : ∀ q, (∃ r, e r = q) ↔ q ≠ p)
    (hmate : ∀ k r, e (m'.mate k r) = promotedPage m p t k (e r)) (hM : M' + 1 = M) :
    m'.eulerChar = m.eulerChar := by
  obtain ⟨hst, -⟩ := h.corners
  obtain ⟨b, d, hb, hbc, -, hd, hdc, -, hall, -⟩ := h.partners
  have hdb : d ≠ b := fun g => mem_changed.1 hbc ((hb.2 p hbc).trans (g ▸ hd.2 p hdc).symm)
  have hold : ∀ x, x ≠ t → (m'.IsBirthAt (promotedStep t x) ↔ x ≠ b ∧ m.IsBirthAt x) ∧
      (m'.IsSaddleAt (promotedStep t x) ↔ m.IsSaddleAt x) := fun x hx => by
    obtain ⟨g₁, -, g₂, -⟩ := h.event_iff he hrange hmate (promotedStep t x)
    rw [g₁, g₂]
    rcases h.changed_old hx with ⟨hp, g⟩ | ⟨hp, -, -, k₁, -, k₃⟩
    · refine ⟨iff_of_false (fun g' => by simpa [g] using g'.1) fun g' => ?_,
        iff_of_false (fun g' => by simpa [g] using g'.1) fun g' => ?_⟩
      · rcases hall x hp with e' | e' | e'
        · exact g'.1 e'
        · exact hx e'
        · exact mem_changed.1 hdc (((e' ▸ g'.2 : m.IsBirthAt d).2 p hdc).trans (hd.2 p hdc).symm)
      · rcases event_of_mem_changedAt hp with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
        · exact not_isSaddleAt_of_isBirthAt k g'
        · exact not_isSaddleAt_of_isDeathAt k g'
        · exact absurd (mem_singleton.1 (h.saddleSteps_eq ▸ mem_saddleSteps.2 ⟨k, hp⟩)) hx
    · exact ⟨k₁.trans ⟨fun g => ⟨fun e' => hp (e' ▸ hbc), g⟩, And.right⟩, k₃⟩
  have hzero := h.event_iff he hrange hmate 0
  have hlast := h.event_iff he hrange hmate (promotedStep t t)
  have hB : m'.births = insert 0 ((m.births.erase b).image (promotedStep t)) := by
    ext k
    simp only [births, mem_insert, mem_image, mem_erase, mem_filter, mem_univ, true_and]
    by_cases hk : k = 0
    · subst hk
      exact iff_of_true (hzero.1.2 h.changed_zero.2) (.inl rfl)
    obtain ⟨x, rfl⟩ := exists_promotedStep t hk
    simp only [hk, false_or, (promotedStep_injective t).eq_iff, exists_eq_right]
    by_cases hx : x = t
    · subst hx
      refine iff_of_false (fun g => ?_) fun g => not_isSaddleAt_of_isBirthAt g.2 hst
      obtain ⟨hc, hdl⟩ := h.changed_last
      obtain ⟨q, hq⟩ := card_pos.1 (hdl.1.symm ▸ Nat.two_pos)
      exact mem_changed.1 hq (((hlast.1.1 g).2 q hq).trans (hdl.2 q hq).symm)
    · exact (hold x hx).1
  have hS : m'.saddles = (m.saddles.erase t).image (promotedStep t) := by
    ext k
    simp only [saddles, mem_image, mem_erase, mem_filter, mem_univ, true_and]
    by_cases hk : k = 0
    · subst hk
      refine iff_of_false (fun g => ?_) fun ⟨x, _, hx⟩ => promotedStep_ne_zero t x hx
      have g₁ := (hzero.2.2.1.1 g).1
      have g₂ := h.changed_zero.2.1
      omega
    obtain ⟨x, rfl⟩ := exists_promotedStep t hk
    simp only [(promotedStep_injective t).eq_iff, exists_eq_right]
    by_cases hx : x = t
    · subst hx
      refine iff_of_false (fun g => ?_) fun g => g.1 rfl
      simpa [h.changed_last.2.1] using (hlast.2.2.1.1 g).1
    · simp [(hold x hx).2, hx]
  have hbm : b ∈ m.births := by simp [births, hb]
  have htm : t ∈ m.saddles := by simp [saddles, hst]
  have h₁ := card_erase_add_one hbm
  have h₂ := card_erase_add_one htm
  rw [eulerChar_eq_sub, eulerChar_eq_sub, hB, hS, card_insert_of_notMem
    (by simp only [mem_image, not_exists, not_and]; exact fun x _ => promotedStep_ne_zero t x),
    card_image_of_injective _ (promotedStep_injective t),
    card_image_of_injective _ (promotedStep_injective t)]
  omega

/-- The vertices of the link of the new movie. -/
theorem mem_linkPts_iff (he : Injective e) (hrange : ∀ q, (∃ r, e r = q) ↔ q ≠ p)
    (hmate : ∀ k r, e (m'.mate k r) = promotedPage m p t k (e r)) (r : Fin M') :
    e r ∈ m.linkPts ∧ e r ≠ p ∨ e r = m.mate (t + 1) (m.mate t p) ↔ r ∈ m'.linkPts := by
  obtain ⟨-, -, hset, -⟩ := h.corners
  obtain ⟨-, -, -, -, -, -, -, -, -, hval⟩ := h.partners
  have hr : e r ≠ p := (hrange _).1 ⟨r, rfl⟩
  simp only [Movie.mem_linkPts (m := m'), ← he.eq_iff, hmate]
  constructor
  · rintro (⟨g, -⟩ | g)
    · obtain ⟨v, hv⟩ := Movie.mem_linkPts.1 g
      exact ⟨promotedStep t v, by rw [promotedPage_promotedStep, erasePage, hv, ite_self]⟩
    · exact ⟨0, by
        rw [promotedPage, if_pos rfl, commonPage_of_mem]
        change _ ∈ m.changedAt t
        simp [hset, g]⟩
  · rintro ⟨k, hk⟩
    by_cases hk₀ : k = 0
    · rw [hk₀, promotedPage, if_pos rfl] at hk
      by_cases hc : e r ∈ m.changedAt t
      · rw [hset] at hc
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with g | g | g | g
        · exact absurd g hr
        · exact .inl ⟨g ▸ h.partners_mem_linkPts.1, hr⟩
        · exact .inl ⟨g ▸ h.partners_mem_linkPts.2, hr⟩
        · exact .inr g
      · rw [commonPage_of_notMem hc] at hk
        exact .inl ⟨Movie.mem_linkPts.2 ⟨t, hk⟩, hr⟩
    obtain ⟨x, rfl⟩ := exists_promotedStep t hk₀
    rw [promotedPage_promotedStep] at hk
    by_cases hp : m.mate x (e r) = p
    · have hv := hval x
      have e' : m.mate x p = e r := by rw [← hp, m.involutive]
      rw [e'] at hv
      rcases hv with g | g | g
      · exact absurd g hr
      · exact .inl ⟨g ▸ h.partners_mem_linkPts.1, hr⟩
      · exact .inl ⟨g ▸ h.partners_mem_linkPts.2, hr⟩
    · rw [erasePage_of_notMem (by simpa using hr) (by simpa using hp)] at hk
      exact .inl ⟨Movie.mem_linkPts.2 ⟨x, hk⟩, hr⟩

/-- The new movie is connected. -/
theorem isConnected (hm : m.IsConnected) (he : Injective e)
    (hrange : ∀ q, (∃ r, e r = q) ↔ q ≠ p)
    (hmate : ∀ k r, e (m'.mate k r) = promotedPage m p t k (e r)) : m'.IsConnected := by
  classical
  obtain ⟨-, -, hset, hcross, hu₁, hu₂, -, hy, -, -⟩ := h.corners
  obtain ⟨-, -, -, -, -, -, -, -, -, hval⟩ := h.partners
  obtain ⟨r₀, hr₀⟩ := (hrange (m.mate t p)).2 hu₁
  let π : Fin M → Fin M' := fun x => if g : x = p then r₀ else ((hrange x).2 g).choose
  have hπp : e (π p) = m.mate t p := by simp [π, hr₀]
  have hπ : ∀ x, x ≠ p → e (π x) = x := fun x hx => by
    simp only [π, dif_neg hx]
    exact ((hrange x).2 hx).choose_spec
  set R := fun x y => ∃ k, promotedPage m p t k x = y with hR
  have hjoin : Relation.EqvGen R (m.mate t p) (m.mate (t + 1) p) := by
    refine .trans _ (m.mate (t + 1) (m.mate t p)) _ (.rel _ _ ⟨promotedStep t (t + 1), ?_⟩)
      (.rel _ _ ⟨promotedStep t t, ?_⟩)
    · rw [promotedPage_promotedStep, erasePage_of_notMem (by simpa using hu₁)
        (by simpa using hy)]
    · rw [promotedPage_promotedStep, ← hcross, erasePage_of_notMem (by rw [hcross]; simpa using hy)
        (by rw [m.involutive]; simpa using hu₂), m.involutive]
  have hp : ∀ v, Relation.EqvGen R (m.mate t p) (e (π (m.mate v p))) := fun v => by
    rcases hval v with g | g | g <;> rw [g]
    · rw [hπp]; exact .refl _
    · rw [hπ _ hu₁]; exact .refl _
    · rw [hπ _ hu₂]; exact hjoin
  refine isConnected_of_map he (fun k => ?_) hmate π
    (fun r => he (hπ _ ((hrange _).1 ⟨r, rfl⟩))) hm fun v x => ?_
  · unfold promotedPage
    split_ifs
    · exact involutive_commonPage (m.involutive t) (m.involutive (t + 1))
    · exact involutive_erasePage (m.involutive _)
  by_cases hx : x = p
  · subst hx
    rw [hπp]
    exact hp v
  by_cases hxv : m.mate v x = p
  · rw [hxv, hπp]
    refine .symm _ _ ?_
    have := hp v
    have e' : m.mate v p = x := by rw [← hxv, m.involutive]
    rwa [e'] at this
  · rw [hπ x hx, hπ _ hxv]
    exact .rel _ _ ⟨promotedStep t v, by
      rw [promotedPage_promotedStep, erasePage_of_notMem (by simpa using hx)
        (by simpa using hxv)]⟩

end IsPromotable

/-- **Promotion.** A disc movie with a grid and a promotable point has a disc movie with one point
less, whose grid is reached by at most `N - 1` commutations, a cyclic permutation, a
destabilisation and a stabilisation. -/
theorem IsDisc.exists_promote (hm : m.IsDisc) {p : Fin M} (h : IsPromotable m p t)
    {G : Diagram (N + 1)} (hG : IsGridOf G m) :
    ∃ (M' : ℕ) (m' : Movie M' (T + 1)) (G' : Diagram (N + 1)), M' + 1 = M ∧ m'.IsDisc ∧
      IsGridOf G' m' ∧ GridMoves.MovesWithin (N + 1) (N - 1) 1 2 G G' := by
  obtain ⟨M', m', e, hM, he, hrange, hmate⟩ := exists_restrict (promotedPage m p t) {p}
    (fun k => by
      unfold promotedPage
      split_ifs
      · exact involutive_commonPage (m.involutive t) (m.involutive (t + 1))
      · exact involutive_erasePage (m.involutive _))
    (fun k => by
      unfold promotedPage
      split_ifs
      · exact isNoncrossing_commonPage (m.noncrossing t)
      · exact isNoncrossing_erasePage (m.noncrossing _))
    (fun k q hq => mem_singleton.1 hq ▸ h.promotedPage_self k) h.isStep
    (fun q hq => h.exists_active (by simpa using hq)) fun q _ => h.stop_unique
  rw [card_singleton] at hM
  simp only [mem_singleton] at hrange
  have hei := he.injective
  obtain ⟨G', hG', hmoves⟩ := hG.exists_promote h.mem_linkPts h.saddleSteps_eq
    (notMem_interior_iff.not.1 (not_not.2 h.mem_interior)) he
    (h.mem_linkPts_iff hei hrange hmate) (fun q hq => (hrange q).2 hq)
    (h.isBirthAt_or_isDeathAt_iff hei hrange hmate)
    (fun z hz hpz r hr => by
      have hzt : z ≠ t := fun e' => hz.elim
        (fun g => not_isSaddleAt_of_isBirthAt (e' ▸ g) h.corners.1)
        fun g => not_isSaddleAt_of_isDeathAt (e' ▸ g) h.corners.1
      rw [(h.event_iff hei hrange hmate _).2.2.2 r]
      rcases h.changed_old hzt with ⟨g, -⟩ | ⟨-, g, -⟩
      · exact absurd g hpz
      · rwa [g])
    (fun r hr => by
      rw [(h.event_iff hei hrange hmate _).2.2.2 r, h.changed_zero.1]
      simpa using hr)
    fun r hr => by
      rw [(h.event_iff hei hrange hmate _).2.2.2 r, ← promotedStep_self t, h.changed_last.1]
      simpa using hr
  refine ⟨M', m', G', hM, ⟨h.isConnected hm.connected hei hrange hmate, ?_, ?_⟩, hG', hmoves⟩
  · obtain ⟨r, hr⟩ := (hrange _).2 h.corners.2.2.2.2.2.2.2.1
    exact ⟨r, (h.mem_linkPts_iff hei hrange hmate r).1 (.inr hr)⟩
  · rw [h.eulerChar_eq hei hrange hmate hM, hm.eulerChar_eq]

end LowDimensionalTopology.Movie
