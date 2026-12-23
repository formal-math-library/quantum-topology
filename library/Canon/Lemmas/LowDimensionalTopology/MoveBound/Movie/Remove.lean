/-
Removing a pair of vertices of the link from a disc movie.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Life
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Restrict

/-!
# Removing a pair

A vertex `p` of the link with one saddle and one of its two partners, which has that saddle only,
are deleted.  The saddle becomes the death or the birth of the chord of the two other corners, the
other events at the pair become idle, and the movie is a disc again with two vertices less.

## Main results

* `LowDimensionalTopology.Movie.IsDisc.exists_remove`.
-/

open Finset Function

noncomputable section

namespace LowDimensionalTopology.Movie

variable {M M' T : ℕ} [NeZero T] {m : Movie M T}

/-- The Euler characteristic through the number of points. -/
theorem eulerChar_eq_sub (m : Movie M T) :
    m.eulerChar = (M : ℤ) - m.births.card - m.saddles.card := by
  have h := card_interior_add_card_linkPts (m := m)
  rw [card_linkPts] at h
  unfold Movie.eulerChar
  omega

omit [NeZero T] in
/-- A restriction is connected when the old chords are joined after sending each erased point to
one that is kept. -/
theorem isConnected_of_map {T' : ℕ} {m' : Movie M' T'} {e : Fin M' → Fin M}
    (he : Injective e) {P : ZMod T' → Fin M → Fin M} (hinv : ∀ k, Involutive (P k))
    (hP : ∀ k r, e (m'.mate k r) = P k (e r))
    (π : Fin M → Fin M') (hπ : ∀ r, π (e r) = r) (h : m.IsConnected)
    (hedge : ∀ v a, Relation.EqvGen (fun x y => ∃ k, P k x = y) (e (π a)) (e (π (m.mate v a)))) :
    m'.IsConnected := by
  have key : ∀ x y, Relation.EqvGen (fun x y => ∃ k, P k x = y) x y →
      (∀ r, e r = x → ∃ r', e r' = y ∧ Relation.EqvGen (fun a b => ∃ k, m'.mate k a = b) r r') ∧
      ∀ r, e r = y → ∃ r', e r' = x ∧ Relation.EqvGen (fun a b => ∃ k, m'.mate k a = b) r r' := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨k, hk⟩ := hxy
      refine ⟨fun r hr => ⟨m'.mate k r, by rw [hP, hr, hk], .rel _ _ ⟨k, rfl⟩⟩,
        fun r hr => ⟨m'.mate k r, by rw [hP, hr, ← hk, hinv], .rel _ _ ⟨k, rfl⟩⟩⟩
    | refl x => exact ⟨fun r hr => ⟨r, hr, .refl _⟩, fun r hr => ⟨r, hr, .refl _⟩⟩
    | symm x y _ ih => exact ⟨ih.2, ih.1⟩
    | trans x y z _ _ ih ih' =>
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · obtain ⟨r₁, h₁, e₁⟩ := ih.1 r hr
        obtain ⟨r₂, h₂, e₂⟩ := ih'.1 r₁ h₁
        exact ⟨r₂, h₂, .trans _ _ _ e₁ e₂⟩
      · obtain ⟨r₁, h₁, e₁⟩ := ih'.2 r hr
        obtain ⟨r₂, h₂, e₂⟩ := ih.2 r₁ h₁
        exact ⟨r₂, h₂, .trans _ _ _ e₁ e₂⟩
  have hall : ∀ a b, Relation.EqvGen (fun a b => ∃ t, m.mate t a = b) a b →
      Relation.EqvGen (fun x y => ∃ k, m'.mate k x = y) (π a) (π b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨v, rfl⟩ := hab
      obtain ⟨r', hr', he'⟩ := (key _ _ (hedge v a)).1 _ rfl
      rwa [he hr'] at he'
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  intro r r'
  simpa [hπ] using hall _ _ (h (e r) (e r'))

/-- A vertex with one saddle and a partner there with that saddle only. -/
structure IsPair (m : Movie M T) (p a : Fin M) (t : ZMod T) : Prop where
  /-- The first is a vertex of the link. -/
  mem_linkPts : p ∈ m.linkPts
  /-- It has one saddle. -/
  saddleSteps_eq : m.saddleSteps p = {t}
  /-- The other is one of its partners. -/
  eq_or_eq : a = m.mate t p ∨ a = m.mate (t + 1) p
  /-- It has that saddle only. -/
  saddleSteps_eq' : m.saddleSteps a = {t}
  /-- It is a vertex of the link. -/
  mem_linkPts' : a ∈ m.linkPts

namespace IsPair

variable {p a : Fin M} {t : ZMod T} (h : IsPair m p a t)
include h

/-- The saddle. -/
theorem isSaddleAt : m.IsSaddleAt t ∧ p ∈ m.changedAt t ∧ a ∈ m.changedAt t :=
  ⟨(mem_saddleSteps.1 (h.saddleSteps_eq ▸ mem_singleton_self t)).1,
    (mem_saddleSteps.1 (h.saddleSteps_eq ▸ mem_singleton_self t)).2,
    (mem_saddleSteps.1 (h.saddleSteps_eq' ▸ mem_singleton_self t)).2⟩

/-- The two are different. -/
theorem ne : a ≠ p := by
  obtain ⟨hst, htc, -⟩ := h.isSaddleAt
  rcases h.eq_or_eq with rfl | rfl
  exacts [(hst.2 p htc).1, (hst.2 p htc).2]

/-- Another event at the pair is a birth or a death. -/
theorem event_of_mem {s : ZMod T} {q : Fin M} (hq : q ∈ ({p, a} : Finset (Fin M)))
    (hs : q ∈ m.changedAt s) : s = t ∨ m.IsBirthAt s ∨ m.IsDeathAt s := by
  rcases event_of_mem_changedAt hs with ⟨g, -⟩ | ⟨g, -⟩ | ⟨g, -⟩
  · exact .inr (.inl g)
  · exact .inr (.inr g)
  · left
    rw [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact mem_singleton.1 (h.saddleSteps_eq ▸ mem_saddleSteps.2 ⟨g, hs⟩)
    · exact mem_singleton.1 (h.saddleSteps_eq' ▸ mem_saddleSteps.2 ⟨g, hs⟩)

/-- Another event at the pair becomes idle. -/
theorem changed_eq_empty {s : ZMod T} (hs : s ≠ t) {q : Fin M}
    (hq : q ∈ ({p, a} : Finset (Fin M))) (hqs : q ∈ m.changedAt s) :
    changed (erasePage {p, a} (m.mate s)) (erasePage {p, a} (m.mate (s + 1))) = ∅ := by
  rcases (h.event_of_mem hq hqs).resolve_left hs with g | g
  · exact changed_erasePage_of_isBirth (m.involutive s) (m.involutive (s + 1)) g hq hqs
  · exact changed_erasePage_of_isDeath (m.involutive s) (m.involutive (s + 1)) g hq hqs

/-- The partners of the pair are corners of the saddle. -/
theorem mate_mem_changedAt (v : ZMod T) {q : Fin M} (hq : q ∈ ({p, a} : Finset (Fin M))) :
    m.mate v q = q ∨ m.mate v q ∈ m.changedAt t := by
  obtain ⟨-, htc, hatc⟩ := h.isSaddleAt
  rw [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, hpart⟩ :=
      exists_birth_saddle_death h.saddleSteps_eq h.mem_linkPts
    exact (hpart v).imp_right fun g => g.elim (fun g => g ▸ (apply_mem_changedAt htc).1)
      fun g => g ▸ (apply_mem_changedAt htc).2
  · obtain ⟨-, -, -, -, -, -, -, -, -, hpart⟩ :=
      exists_birth_saddle_death h.saddleSteps_eq' h.mem_linkPts'
    exact (hpart v).imp_right fun g => g.elim (fun g => g ▸ (apply_mem_changedAt hatc).1)
      fun g => g ▸ (apply_mem_changedAt hatc).2

/-- **The two other corners**, and what becomes of their chord. -/
theorem exists_corners : ∃ u w, m.changedAt t = {p, a, u, w} ∧
    (u ≠ w ∧ u ∉ ({p, a} : Finset (Fin M)) ∧ w ∉ ({p, a} : Finset (Fin M))) ∧
    changed (erasePage {p, a} (m.mate t)) (erasePage {p, a} (m.mate (t + 1))) = {u, w} ∧
    ((a = m.mate t p ∧ m.mate t u = w ∧
        IsDeath (erasePage {p, a} (m.mate t)) (erasePage {p, a} (m.mate (t + 1)))) ∨
      (a = m.mate (t + 1) p ∧ m.mate (t + 1) u = w ∧
        IsBirth (erasePage {p, a} (m.mate t)) (erasePage {p, a} (m.mate (t + 1))))) := by
  obtain ⟨hst, htc, -⟩ := h.isSaddleAt
  obtain ⟨hset, hcross, hfg⟩ :=
    IsSaddle.changed_eq hst (m.involutive t) (m.involutive (t + 1)) htc
  have ha := h.eq_or_eq
  obtain ⟨f, hfdef⟩ : ∃ f, m.mate t = f := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, m.mate (t + 1) = g := ⟨_, rfl⟩
  have hf : Involutive f := hfdef ▸ m.involutive t
  have hg : Involutive g := hgdef ▸ m.involutive (t + 1)
  have hsad : IsSaddle f g := hfdef ▸ hgdef ▸ hst
  have hm : m.changedAt t = changed f g := by rw [changedAt, hfdef, hgdef]
  rw [hfdef, hgdef] at hset hcross hfg ha ⊢
  rw [hm] at htc ⊢
  obtain ⟨hfp, hgp⟩ := apply_mem_changed hf hg htc
  have hne := hsad.2 p htc
  have hy₁ : f (g p) ≠ g p := (hsad.2 _ hgp).1
  have hy₂ : f (g p) ≠ f p := fun e => hne.2 (hf.injective e)
  have hy₃ : f (g p) ≠ p := fun e => hfg (by rw [← hf (g p), e])
  have htwo : ∀ {u w : Fin M}, ∀ f' g' : Fin M → Fin M, changed f g = {p, a, u, w} →
      f' u ≠ g' u → f' w ≠ g' w → (∀ x ∈ ({p, a} : Finset (Fin M)), f' x = g' x) →
      (∀ x, x ∉ changed f g → f' x = g' x) → changed f' g' = {u, w} := by
    intro u w f' g' hc hu hw hS hout
    ext x
    simp only [mem_changed, mem_insert, mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun e => e ▸ hu) fun e => e ▸ hw⟩
    by_contra hxn
    by_cases hxc : x ∈ changed f g
    · rw [hc] at hxc
      simp only [mem_insert, mem_singleton, not_or] at hxc hxn
      exact hx (hS x (by simpa [hxn.1, hxn.2] using hxc))
    · exact hx (hout x hxc)
  have hS : ∀ x ∈ ({p, a} : Finset (Fin M)), erasePage {p, a} f x = erasePage {p, a} g x :=
    fun x hx => by rw [erasePage_of_mem hx, erasePage_of_mem hx]
  have hout : ∀ x, x ∉ changed f g → erasePage {p, a} f x = erasePage {p, a} g x := fun x hx => by
    simp only [mem_changed, not_not] at hx
    simp [erasePage, hx]
  rcases ha with rfl | rfl
  · have hu : g p ∉ ({p, f p} : Finset (Fin M)) := by simp [hne.2, hfg.symm]
    have hw : f (g p) ∉ ({p, f p} : Finset (Fin M)) := by simp [hy₂, hy₃]
    have e₁ : erasePage {p, f p} f (g p) = f (g p) := erasePage_of_notMem hu hw
    have e₂ : erasePage {p, f p} f (f (g p)) = g p := by
      rw [erasePage_of_notMem hw (by rwa [hf]), hf]
    have e₃ : erasePage {p, f p} g (g p) = g p := erasePage_of_apply_mem (by simp [hg p])
    have e₄ : erasePage {p, f p} g (f (g p)) = f (g p) :=
      erasePage_of_apply_mem (by simp [← hcross, hg (f p)])
    have hc := htwo _ _ hset (by rw [e₁, e₃]; exact hy₁) (by rw [e₂, e₄]; exact hy₁.symm) hS hout
    refine ⟨g p, f (g p), hset, ⟨hy₁.symm, hu, hw⟩, hc, .inl ⟨rfl, rfl,
      by rw [hc, card_pair hy₁.symm], fun x hx => ?_⟩⟩
    rw [hc, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [e₃, e₄]
  · have hu : f p ∉ ({p, g p} : Finset (Fin M)) := by simp [hne.1, hfg]
    have hw : f (g p) ∉ ({p, g p} : Finset (Fin M)) := by simp [hy₁, hy₃]
    have e₁ : erasePage {p, g p} g (f p) = f (g p) := by
      rw [erasePage_of_notMem hu (by rwa [hcross]), hcross]
    have e₂ : erasePage {p, g p} g (f (g p)) = f p := by
      rw [← hcross, erasePage_of_notMem (by rwa [hcross]) (by rwa [hg]), hg]
    have e₃ : erasePage {p, g p} f (f p) = f p := erasePage_of_apply_mem (by simp [hf p])
    have e₄ : erasePage {p, g p} f (f (g p)) = f (g p) :=
      erasePage_of_apply_mem (by simp [hf (g p)])
    have hset' : changed f g = {p, g p, f p, f (g p)} := by
      rw [hset, insert_comm (f p)]
    have hc := htwo _ _ hset' (by rw [e₁, e₃]; exact hy₂.symm) (by rw [e₂, e₄]; exact hy₂)
      hS hout
    refine ⟨f p, f (g p), hset', ⟨hy₂.symm, hu, hw⟩, hc, .inr ⟨rfl, hcross,
      by rw [hc, card_pair hy₂.symm], fun x hx => ?_⟩⟩
    rw [hc, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [e₃, e₄]

/-- The event after each page. -/
theorem isStep (s : ZMod T) :
    IsStep (erasePage {p, a} (m.mate s)) (erasePage {p, a} (m.mate (s + 1))) := by
  by_cases hs : s = t
  · subst hs
    obtain ⟨_, _, -, -, -, g⟩ := h.exists_corners
    exact g.elim (fun g => .inr (.inr (.inl g.2.2))) fun g => .inr (.inl g.2.2)
  by_cases hq : ∃ q ∈ ({p, a} : Finset (Fin M)), q ∈ m.changedAt s
  · obtain ⟨q, hq, hqs⟩ := hq
    exact .inl (h.changed_eq_empty hs hq hqs)
  push Not at hq
  have he : ∀ q ∈ ({p, a} : Finset (Fin M)), m.mate s q = m.mate (s + 1) q := fun q hq' => by
    simpa [changedAt] using hq q hq'
  obtain ⟨h₁, h₂, h₃⟩ := event_erasePage_of_eq (m.involutive s) (m.involutive (s + 1)) he
  rcases m.step s with g | g | g | g
  · exact .inl ((changed_erasePage_of_eq (m.involutive s) (m.involutive (s + 1)) he).1.trans g)
  · exact .inr (.inl (h₁.2 g))
  · exact .inr (.inr (.inl (h₂.2 g)))
  · exact .inr (.inr (.inr (h₃.2 g)))

/-- The other points are active somewhere. -/
theorem exists_active {q : Fin M} (hq : q ∉ ({p, a} : Finset (Fin M))) :
    ∃ k, erasePage {p, a} (m.mate k) q ≠ q := by
  obtain ⟨u, w, hrest, -, hc, -⟩ := h.exists_corners
  by_cases hqc : q ∈ changed (erasePage {p, a} (m.mate t)) (erasePage {p, a} (m.mate (t + 1)))
  · by_contra hno
    push Not at hno
    exact mem_changed.1 hqc ((hno t).trans (hno (t + 1)).symm)
  obtain ⟨k, hk⟩ := m.exists_active q
  refine ⟨k, ?_⟩
  rwa [erasePage_of_notMem hq fun hS => ?_]
  rcases h.mate_mem_changedAt k hS with g | g <;> rw [m.involutive] at g
  · exact hk g.symm
  · rw [hrest, mem_insert, mem_insert, ← or_assoc, ← hc] at g
    simp only [mem_insert, mem_singleton] at hq
    exact g.elim hq hqc

/-- A stop after erasing is the saddle or an old one away from the pair. -/
theorem stop_cases {k : ZMod T} {q : Fin M} (h₀ : erasePage {p, a} (m.mate k) q ≠ q)
    (h₁ : erasePage {p, a} (m.mate (k + 1)) q = q) :
    (k = t ∧ a = m.mate t p ∧
        q ∈ changed (erasePage {p, a} (m.mate t)) (erasePage {p, a} (m.mate (t + 1)))) ∨
      ((∀ x ∈ ({p, a} : Finset (Fin M)), x ∉ m.changedAt k) ∧ m.mate k q ≠ q ∧
        m.mate (k + 1) q = q) := by
  have hc : q ∈ changed (erasePage {p, a} (m.mate k)) (erasePage {p, a} (m.mate (k + 1))) :=
    mem_changed.2 (by rw [h₁]; exact h₀)
  by_cases hk : k = t
  · subst hk
    obtain ⟨_, _, -, -, -, g⟩ := h.exists_corners
    exact .inl ⟨rfl, g.elim And.left fun g => absurd (g.2.2.2 q hc) h₀, hc⟩
  have hno : ∀ x ∈ ({p, a} : Finset (Fin M)), x ∉ m.changedAt k := fun x hx hxc => by
    rw [h.changed_eq_empty hk hx hxc] at hc
    exact notMem_empty _ hc
  have heq : ∀ x ∈ ({p, a} : Finset (Fin M)), m.mate k x = m.mate (k + 1) x := fun x hx => by
    simpa [changedAt] using hno x hx
  obtain ⟨hce, hv⟩ := changed_erasePage_of_eq (m.involutive k) (m.involutive (k + 1)) heq
  rw [hce] at hc
  exact .inr ⟨hno, (hv q hc).1 ▸ h₀, (hv q hc).2 ▸ h₁⟩

/-- A corner that dies at the saddle had its old death at the pair. -/
theorem exists_death_at_pair {q : Fin M} (hq : q ∉ ({p, a} : Finset (Fin M)))
    (hqt : q ∈ m.changedAt t) (ha : a = m.mate t p) :
    ∃ x ∈ ({p, a} : Finset (Fin M)), ∃ s, x ∈ m.changedAt s ∧ m.IsDeathAt s ∧
      q ∈ m.changedAt s := by
  obtain ⟨hst, htc, -⟩ := h.isSaddleAt
  obtain ⟨hset, hcross, -⟩ := IsSaddle.changed_eq hst (m.involutive t) (m.involutive (t + 1)) htc
  rw [changedAt, hset] at hqt
  simp only [mem_insert, mem_singleton] at hqt hq
  obtain ⟨-, d, -, -, hdc, hd, -, hdv, -, -⟩ :=
    exists_birth_saddle_death h.saddleSteps_eq h.mem_linkPts
  obtain ⟨-, d', -, -, hdc', hd', -, hdv', -, -⟩ :=
    exists_birth_saddle_death h.saddleSteps_eq' h.mem_linkPts'
  rcases hqt with rfl | rfl | rfl | rfl
  · exact absurd (.inl rfl) hq
  · exact absurd (.inr ha.symm) hq
  · exact ⟨p, by simp, d, hdc, hd, hdv ▸ (apply_mem_changedAt hdc).1⟩
  · refine ⟨a, by simp, d', hdc', hd', ?_⟩
    have : m.mate d' a = m.mate t (m.mate (t + 1) p) := by rw [hdv', ha, hcross]
    exact this ▸ (apply_mem_changedAt hdc').1

/-- A point stops once. -/
theorem stop_unique {q : Fin M} (hq : q ∉ ({p, a} : Finset (Fin M))) (k k' : ZMod T)
    (h₀ : erasePage {p, a} (m.mate k) q ≠ q) (h₁ : erasePage {p, a} (m.mate (k + 1)) q = q)
    (h₀' : erasePage {p, a} (m.mate k') q ≠ q)
    (h₁' : erasePage {p, a} (m.mate (k' + 1)) q = q) : k = k' := by
  have hclash : ∀ j, (∀ x ∈ ({p, a} : Finset (Fin M)), x ∉ m.changedAt j) → m.mate j q ≠ q →
      m.mate (j + 1) q = q → a = m.mate t p →
      q ∈ changed (erasePage {p, a} (m.mate t)) (erasePage {p, a} (m.mate (t + 1))) → False := by
    intro j hno hj₀ hj₁ ha hqc
    obtain ⟨u, w, hrest, -, hc, -⟩ := h.exists_corners
    rw [hc] at hqc
    have hqt : q ∈ m.changedAt t := by
      rw [hrest]
      exact mem_insert_of_mem (mem_insert_of_mem hqc)
    obtain ⟨x, hx, s, hxs, hsd, hqs⟩ := h.exists_death_at_pair hq hqt ha
    have := m.stop_unique q j s hj₀ hj₁
      (fun g => mem_changed.1 hqs (g.trans (hsd.2 q hqs).symm)) (hsd.2 q hqs)
    exact hno x hx (this ▸ hxs)
  rcases h.stop_cases h₀ h₁ with ⟨rfl, ha, hqc⟩ | ⟨hno, g₀, g₁⟩ <;>
    rcases h.stop_cases h₀' h₁' with ⟨rfl, ha', hqc'⟩ | ⟨hno', g₀', g₁'⟩
  · rfl
  · exact (hclash k' hno' g₀' g₁' ha hqc).elim
  · exact (hclash k hno g₀ g₁ ha' hqc').elim
  · exact m.stop_unique q k k' g₀ g₁ g₀' g₁'

variable {m' : Movie M' T} {e : Fin M' → Fin M}

omit [NeZero T] h in
/-- The events of the smaller movie. -/
theorem event_iff (he : Injective e) (hrange : ∀ q, (∃ r, e r = q) ↔ q ∉ ({p, a} : Finset (Fin M)))
    (hmate : ∀ k r, e (m'.mate k r) = erasePage {p, a} (m.mate k) (e r)) (s : ZMod T) :
    (m'.IsBirthAt s ↔
        IsBirth (erasePage {p, a} (m.mate s)) (erasePage {p, a} (m.mate (s + 1)))) ∧
      (m'.IsSaddleAt s ↔
        IsSaddle (erasePage {p, a} (m.mate s)) (erasePage {p, a} (m.mate (s + 1)))) := by
  obtain ⟨-, h₁, -, h₃⟩ := events_iff he (hmate s) (hmate (s + 1)) fun y hy => (hrange y).2
    fun hS => mem_changed.1 hy (by rw [erasePage_of_mem hS, erasePage_of_mem hS])
  exact ⟨h₁, h₃⟩

/-- One saddle less. -/
theorem card_saddles (he : Injective e)
    (hrange : ∀ q, (∃ r, e r = q) ↔ q ∉ ({p, a} : Finset (Fin M)))
    (hmate : ∀ k r, e (m'.mate k r) = erasePage {p, a} (m.mate k) (e r)) :
    m'.saddles.card + 1 = m.saddles.card := by
  obtain ⟨hst, -, -⟩ := h.isSaddleAt
  obtain ⟨u, w, -, huw, hc, -⟩ := h.exists_corners
  have : m'.saddles = m.saddles.erase t := by
    ext s
    simp only [saddles, mem_erase, mem_filter, mem_univ, true_and,
      (event_iff he hrange hmate s).2]
    by_cases hs : s = t
    · subst hs
      simp only [ne_eq, not_true, false_and, iff_false]
      rintro ⟨g, -⟩
      rw [hc, card_pair huw.1] at g
      omega
    by_cases hq : ∃ q ∈ ({p, a} : Finset (Fin M)), q ∈ m.changedAt s
    · obtain ⟨q, hq, hqs⟩ := hq
      refine iff_of_false (fun g => by simpa [h.changed_eq_empty hs hq hqs] using g.1) ?_
      rintro ⟨-, g⟩
      rcases (h.event_of_mem hq hqs).resolve_left hs with g' | g'
      exacts [not_isSaddleAt_of_isBirthAt g' g, not_isSaddleAt_of_isDeathAt g' g]
    push Not at hq
    simp only [ne_eq, hs, not_false_iff, true_and]
    exact (event_erasePage_of_eq (m.involutive s) (m.involutive (s + 1))
      fun q hq' => by simpa [changedAt] using hq q hq').2.2
  have hmem : t ∈ m.saddles := by simp [saddles, hst]
  rw [this, card_erase_add_one hmem]

/-- One birth less. -/
theorem card_births (he : Injective e)
    (hrange : ∀ q, (∃ r, e r = q) ↔ q ∉ ({p, a} : Finset (Fin M)))
    (hmate : ∀ k r, e (m'.mate k r) = erasePage {p, a} (m.mate k) (e r)) :
    m'.births.card + 1 = m.births.card := by
  obtain ⟨hst, htc, -⟩ := h.isSaddleAt
  obtain ⟨b, -, hbc, hb, -, -, hbv, -, -, -⟩ :=
    exists_birth_saddle_death h.saddleSteps_eq h.mem_linkPts
  obtain ⟨b', -, hbc', hb', -, -, -, -, -, -⟩ :=
    exists_birth_saddle_death h.saddleSteps_eq' h.mem_linkPts'
  obtain ⟨b₀, -, -, hu⟩ := exists_birth h.mem_linkPts
  obtain ⟨b₀', -, -, hu'⟩ := exists_birth h.mem_linkPts'
  have hnt : t ∉ m.births := by
    simp only [births, mem_filter, mem_univ, true_and]
    exact fun g => not_isSaddleAt_of_isBirthAt g hst
  have hbirth : ∀ s, s ≠ t → (m'.IsBirthAt s ↔ m.IsBirthAt s ∧ s ≠ b ∧ s ≠ b') := by
    intro s hs
    rw [(event_iff he hrange hmate s).1]
    by_cases hq : ∃ q ∈ ({p, a} : Finset (Fin M)), q ∈ m.changedAt s
    · obtain ⟨q, hq, hqs⟩ := hq
      refine iff_of_false (fun g => by simpa [h.changed_eq_empty hs hq hqs] using g.1) ?_
      rintro ⟨g, hsb, hsb'⟩
      rw [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hsb ((hu s hqs g).trans (hu b hbc hb).symm)
      · exact hsb' ((hu' s hqs g).trans (hu' b' hbc' hb').symm)
    push Not at hq
    rw [(event_erasePage_of_eq (m.involutive s) (m.involutive (s + 1))
      fun q hq' => by simpa [changedAt] using hq q hq').1]
    exact ⟨fun g => ⟨g, fun e' => hq p (by simp) (e' ▸ hbc),
      fun e' => hq a (by simp) (e' ▸ hbc')⟩, And.left⟩
  have hbmem : b ∈ m.births ∧ b' ∈ m.births := by simp [births, hb, hb']
  obtain ⟨u, w, -, huw, hc, hev⟩ := h.exists_corners
  rcases hev with ⟨ha, -, hd⟩ | ⟨ha, -, hbt⟩
  · have hbb : b' = b := (hu' b' hbc' hb').trans
      (hu' b (by rw [ha, ← hbv]; exact (apply_mem_changedAt hbc).2) hb).symm
    have : m'.births = m.births.erase b := by
      ext s
      simp only [births, mem_erase, mem_filter, mem_univ, true_and]
      by_cases hs : s = t
      · subst hs
        refine iff_of_false (fun g => ?_) fun g => not_isSaddleAt_of_isBirthAt g.2 hst
        rw [(event_iff he hrange hmate _).1] at g
        obtain ⟨x, hx⟩ := card_pos.1 (g.1.symm ▸ Nat.two_pos)
        exact mem_changed.1 hx ((g.2 x hx).trans (hd.2 x hx).symm)
      · rw [hbirth s hs, hbb]
        tauto
    rw [this, card_erase_add_one hbmem.1]
  · have hbb : b' ≠ b := by
      intro g
      have hset := (hb.changed_eq (m.involutive b) (m.involutive (b + 1)) hbc).1
      rw [hbv] at hset
      have hab : a ∈ changed (m.mate b) (m.mate (b + 1)) := g ▸ hbc'
      rw [hset, mem_insert, mem_singleton] at hab
      rcases hab with g' | g'
      · exact h.ne g'
      · exact mem_changed.1 htc (g'.symm.trans ha)
    have : m'.births = insert t ((m.births.erase b).erase b') := by
      ext s
      simp only [births, mem_insert, mem_erase, mem_filter, mem_univ, true_and]
      by_cases hs : s = t
      · subst hs
        exact iff_of_true ((event_iff he hrange hmate _).1.2 hbt) (.inl rfl)
      · rw [hbirth s hs]
        tauto
    have hmem : b' ∈ m.births.erase b := mem_erase.2 ⟨hbb, hbmem.2⟩
    rw [this, card_insert_of_notMem (by simp [hnt]), card_erase_add_one hmem,
      card_erase_add_one hbmem.1]

end IsPair

open scoped Classical in
/-- **Removing a pair.** -/
theorem IsDisc.exists_remove (hm : m.IsDisc) {p a : Fin M} {t : ZMod T} (h : IsPair m p a t) :
    ∃ (M' : ℕ) (m' : Movie M' T) (e : Fin M' → Fin M), M' + 2 = M ∧ StrictMono e ∧
      (∀ q, (∃ r, e r = q) ↔ q ∉ ({p, a} : Finset (Fin M))) ∧
      (∀ k r, e (m'.mate k r) = erasePage {p, a} (m.mate k) (e r)) ∧ m'.IsDisc := by
  obtain ⟨M', m', e, hM', he, hrange, hmate⟩ :=
    exists_restrict (fun k => erasePage {p, a} (m.mate k)) {p, a}
      (fun k => involutive_erasePage (m.involutive k))
      (fun k => isNoncrossing_erasePage (m.noncrossing k))
      (fun k q hq => erasePage_of_mem hq) h.isStep (fun q hq => h.exists_active hq)
      fun q hq => h.stop_unique hq
  rw [card_pair h.ne.symm] at hM'
  refine ⟨M', m', e, hM', he, hrange, hmate, ?_⟩
  obtain ⟨u, w, hrest, huw, hc, hev⟩ := h.exists_corners
  obtain ⟨r₀, hr₀⟩ := (hrange w).2 huw.2.2
  refine ⟨?_, ⟨r₀, ?_⟩, ?_⟩
  · -- connected: the pair goes to a corner
    let π : Fin M → Fin M' := fun x =>
      if g : x ∈ ({p, a} : Finset (Fin M)) then r₀ else ((hrange x).2 g).choose
    have hπS : ∀ x ∈ ({p, a} : Finset (Fin M)), e (π x) = w := fun x hx => by
      simp only [π, dif_pos hx]
      exact hr₀
    have hπ' : ∀ x, x ∉ ({p, a} : Finset (Fin M)) → e (π x) = x := fun x hx => by
      simp only [π, dif_neg hx]
      exact ((hrange x).2 hx).choose_spec
    set R := fun x y => ∃ k, erasePage {p, a} (m.mate k) x = y with hR
    have hjoin : Relation.EqvGen R u w := by
      rcases hev with ⟨-, g, -⟩ | ⟨-, g, -⟩
      · exact .rel _ _ ⟨t, by rw [erasePage_of_notMem huw.2.1 (g ▸ huw.2.2), g]⟩
      · exact .rel _ _ ⟨t + 1, by rw [erasePage_of_notMem huw.2.1 (g ▸ huw.2.2), g]⟩
    have hcorner : ∀ x ∈ m.changedAt t, Relation.EqvGen R (e (π x)) w := fun x hx => by
      rw [hrest, mem_insert, mem_insert, ← or_assoc, mem_insert, mem_singleton] at hx
      rcases hx with hx | rfl | rfl
      · rw [hπS _ (by simpa using hx)]; exact .refl _
      · rw [hπ' _ huw.2.1]; exact hjoin
      · rw [hπ' _ huw.2.2]; exact .refl _
    refine isConnected_of_map he.injective (fun k => involutive_erasePage (m.involutive k)) hmate π
      (fun r => he.injective (hπ' _ ((hrange _).1 ⟨r, rfl⟩))) hm.connected fun v x => ?_
    by_cases hx : x ∈ ({p, a} : Finset (Fin M))
    · rw [hπS x hx]
      rcases h.mate_mem_changedAt v hx with g | g
      · rw [g, hπS x hx]; exact .refl _
      · exact .symm _ _ (hcorner _ g)
    by_cases hy : m.mate v x ∈ ({p, a} : Finset (Fin M))
    · rw [hπS _ hy]
      rcases h.mate_mem_changedAt v hy with g | g <;> rw [m.involutive] at g
      · exact absurd (g ▸ hy) hx
      · exact hcorner x g
    rw [hπ' x hx, hπ' _ hy]
    exact .rel _ _ ⟨v, erasePage_of_notMem hx hy⟩
  · have hwc : w ∈ changed (erasePage {p, a} (m.mate t)) (erasePage {p, a} (m.mate (t + 1))) := by
      rw [hc]
      simp
    rcases hev with ⟨-, -, g⟩ | ⟨-, -, g⟩
    · exact mem_linkPts.2 ⟨t + 1, he.injective (by rw [hmate, hr₀, g.2 w hwc])⟩
    · exact mem_linkPts.2 ⟨t, he.injective (by rw [hmate, hr₀, g.2 w hwc])⟩
  · have hχ := hm.eulerChar_eq
    have := h.card_saddles he.injective hrange hmate
    have := h.card_births he.injective hrange hmate
    rw [eulerChar_eq_sub] at hχ ⊢
    omega

end LowDimensionalTopology.Movie
