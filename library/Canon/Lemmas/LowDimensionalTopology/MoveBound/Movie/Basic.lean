/-
Movies of chord systems: one event between two successive pages.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Movies

A movie on `M` points in linear order has `T` pages in cyclic order, each a chord system without
crossings given by an involution whose fixed points are inactive.  From one page to the next
nothing changes, one chord is born or dies, or a saddle joins the four ends of two chords anew.
Every point is active somewhere and stops being active at most once.  The points that are always
active are interior, the others are the vertices of the link.  This is the model of the end game of
Lackenby's bound for the unknot, with one event at a time.

## Main definitions

* `LowDimensionalTopology.Movie.IsNoncrossing`, `LowDimensionalTopology.Movie.IsSaddle`, `LowDimensionalTopology.Movie.IsBirth`.
* `LowDimensionalTopology.Movie`: movies, with `Movie.interior`, `Movie.linkPts`, `Movie.degree`.
* `LowDimensionalTopology.Movie.IsDisc`: connected, with boundary, of Euler characteristic one.
-/

open Finset Function

namespace LowDimensionalTopology.Movie

variable {M : ℕ}

/-- No chord separates the two ends of another. -/
def IsNoncrossing (f : Fin M → Fin M) : Prop :=
  ∀ p q, p < q → q < f p → p < f q ∧ f q < f p

/-- The points whose partner is not the same on two pages. -/
def changed (f g : Fin M → Fin M) : Finset (Fin M) := univ.filter fun p => f p ≠ g p

/-- The points at which two pages differ. -/
@[simp]
theorem mem_changed {f g : Fin M → Fin M} {p : Fin M} : p ∈ changed f g ↔ f p ≠ g p := by
  simp [changed]

/-- A chord starts between two pages. -/
def IsBirth (f g : Fin M → Fin M) : Prop :=
  (changed f g).card = 2 ∧ ∀ p ∈ changed f g, f p = p

/-- A chord stops between two pages. -/
def IsDeath (f g : Fin M → Fin M) : Prop :=
  (changed f g).card = 2 ∧ ∀ p ∈ changed f g, g p = p

/-- Four active points have new partners between two pages. -/
def IsSaddle (f g : Fin M → Fin M) : Prop :=
  (changed f g).card = 4 ∧ ∀ p ∈ changed f g, f p ≠ p ∧ g p ≠ p

instance (f g : Fin M → Fin M) : Decidable (IsBirth f g) := by unfold IsBirth; infer_instance

instance (f g : Fin M → Fin M) : Decidable (IsDeath f g) := by unfold IsDeath; infer_instance

instance (f g : Fin M → Fin M) : Decidable (IsSaddle f g) := by unfold IsSaddle; infer_instance

/-- One event at most happens between two pages. -/
def IsStep (f g : Fin M → Fin M) : Prop :=
  changed f g = ∅ ∨ IsBirth f g ∨ IsDeath f g ∨ IsSaddle f g

variable {f g : Fin M → Fin M}

/-- The changed points are the same read backwards. -/
theorem changed_comm (f g : Fin M → Fin M) : changed g f = changed f g := by
  ext p
  simp [ne_comm]

/-- A death read backwards is a birth. -/
theorem isBirth_swap_iff : IsBirth g f ↔ IsDeath f g := by
  simp only [IsBirth, IsDeath, changed_comm f g]

/-- A saddle read backwards is a saddle. -/
theorem isSaddle_swap_iff : IsSaddle g f ↔ IsSaddle f g := by
  simp only [IsSaddle, changed_comm f g, and_comm]

/-- The old and the new partner of a changed point are changed, if it had or has one. -/
theorem apply_mem_changed (hf : Involutive f) (hg : Involutive g) {p : Fin M}
    (hp : p ∈ changed f g) : f p ∈ changed f g ∧ g p ∈ changed f g := by
  rw [mem_changed] at hp
  simp only [mem_changed, hf p, hg p]
  exact ⟨fun e => hp (by conv_rhs => rw [e, hg]), fun e => hp (by conv_lhs => rw [← e, hf])⟩

/-- A birth starts the chord of each changed point. -/
theorem IsBirth.changed_eq (h : IsBirth f g) (hf : Involutive f) (hg : Involutive g) {p : Fin M}
    (hp : p ∈ changed f g) : changed f g = {p, g p} ∧ g p ≠ p := by
  have hne : g p ≠ p := fun e => mem_changed.1 hp ((h.2 p hp).trans e.symm)
  refine ⟨(eq_of_subset_of_card_le (fun q hq => ?_) ?_).symm, hne⟩
  · rcases mem_insert.1 hq with rfl | hq
    · exact hp
    · exact mem_singleton.1 hq ▸ (apply_mem_changed hf hg hp).2
  · rw [h.1, card_pair hne.symm]

/-- A death stops the chord of each changed point. -/
theorem IsDeath.changed_eq (h : IsDeath f g) (hf : Involutive f) (hg : Involutive g) {p : Fin M}
    (hp : p ∈ changed f g) : changed f g = {p, f p} ∧ f p ≠ p := by
  have := (isBirth_swap_iff.2 h).changed_eq hg hf (by rwa [changed_comm])
  rwa [changed_comm] at this

/-- The four points of a saddle, from one of them. -/
theorem IsSaddle.changed_eq (h : IsSaddle f g) (hf : Involutive f) (hg : Involutive g)
    {p : Fin M} (hp : p ∈ changed f g) :
    changed f g = {p, f p, g p, f (g p)} ∧ g (f p) = f (g p) ∧ f p ≠ g p := by
  have hne : ∀ q ∈ changed f g, f q ≠ q ∧ g q ≠ q := h.2
  obtain ⟨hfp, hgp⟩ := apply_mem_changed hf hg hp
  obtain ⟨hfgp, -⟩ := apply_mem_changed hf hg hgp
  have h₁ := hne p hp
  have h₂ := mem_changed.1 hp
  have h₃ := hne _ hgp
  have h₄ := mem_changed.1 hgp
  have h₅ : f (g p) ≠ p := fun e => h₂ (by conv_lhs => rw [← e, hf])
  have h₆ : f (g p) ≠ f p := fun e => h₁.2 (hf.injective e)
  have hset : changed f g = {p, f p, g p, f (g p)} := by
    refine (eq_of_subset_of_card_le ?_ (le_of_eq ?_)).symm
    · simp [insert_subset_iff, hp, hfp, hgp, hfgp]
    · rw [h.1, card_insert_of_notMem, card_insert_of_notMem, card_pair h₃.1.symm] <;>
        simp [h₁.1.symm, h₁.2.symm, h₅.symm, h₆.symm, h₂]
  refine ⟨hset, ?_, h₂⟩
  have hmem := (apply_mem_changed hf hg hfp).2
  rw [hset] at hmem
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with e | e | e | e
  · exact absurd (by conv_lhs => rw [← hg (f p)]; rw [e]) h₂
  · exact absurd e (hne _ hfp).2
  · exact absurd (hg.injective e) h₁.1
  · exact e

end Movie

/-- A movie: chord systems in cyclic order with one event between two successive ones. -/
structure Movie (M T : ℕ) where
  /-- The partner of a point on a page, the point itself where it is inactive. -/
  mate : ZMod T → Fin M → Fin M
  /-- A chord has two ends, seen from each other. -/
  involutive : ∀ t, Involutive (mate t)
  /-- The chords of a page do not cross. -/
  noncrossing : ∀ t, Movie.IsNoncrossing (mate t)
  /-- One event at most happens between two pages. -/
  step : ∀ t, Movie.IsStep (mate t) (mate (t + 1))
  /-- Every point is active somewhere. -/
  exists_active : ∀ p, ∃ t, mate t p ≠ p
  /-- A point stops being active once at most. -/
  stop_unique : ∀ p t t', mate t p ≠ p → mate (t + 1) p = p → mate t' p ≠ p →
    mate (t' + 1) p = p → t = t'

namespace Movie

variable {M T : ℕ} (m : Movie M T)

/-- The points whose partner changes after a page. -/
def changedAt (t : ZMod T) : Finset (Fin M) := changed (m.mate t) (m.mate (t + 1))

/-- There is a saddle after the page. -/
def IsSaddleAt (t : ZMod T) : Prop := IsSaddle (m.mate t) (m.mate (t + 1))

/-- There is a birth after the page. -/
def IsBirthAt (t : ZMod T) : Prop := IsBirth (m.mate t) (m.mate (t + 1))

/-- There is a death after the page. -/
def IsDeathAt (t : ZMod T) : Prop := IsDeath (m.mate t) (m.mate (t + 1))

instance (t : ZMod T) : Decidable (m.IsSaddleAt t) := by unfold IsSaddleAt; infer_instance

instance (t : ZMod T) : Decidable (m.IsBirthAt t) := by unfold IsBirthAt; infer_instance

variable {m}

/-- The events at a changed point. -/
theorem event_of_mem_changedAt {t : ZMod T} {p : Fin M} (hp : p ∈ m.changedAt t) :
    (m.IsBirthAt t ∧ m.mate t p = p ∧ m.mate (t + 1) p ≠ p) ∨
      (m.IsDeathAt t ∧ m.mate t p ≠ p ∧ m.mate (t + 1) p = p) ∨
      (m.IsSaddleAt t ∧ m.mate t p ≠ p ∧ m.mate (t + 1) p ≠ p) := by
  have hne := mem_changed.1 hp
  rcases m.step t with h | h | h | h
  · exact absurd hp (by simp [changedAt, h])
  · exact Or.inl ⟨h, h.2 p hp, fun e => hne ((h.2 p hp).trans e.symm)⟩
  · exact Or.inr (Or.inl ⟨h, fun e => hne (e.trans (h.2 p hp).symm), h.2 p hp⟩)
  · exact Or.inr (Or.inr ⟨h, h.2 p hp⟩)

/-- The partners of a changed point on both pages are changed. -/
theorem apply_mem_changedAt {t : ZMod T} {p : Fin M} (hp : p ∈ m.changedAt t) :
    m.mate t p ∈ m.changedAt t ∧ m.mate (t + 1) p ∈ m.changedAt t :=
  apply_mem_changed (f := m.mate t) (g := m.mate (t + 1)) (m.involutive t) (m.involutive (t + 1)) hp

/-- A saddle is where a point changes between two partners. -/
theorem isSaddleAt_of_active {t : ZMod T} {p : Fin M} (hp : p ∈ m.changedAt t)
    (h₀ : m.mate t p ≠ p) (h₁ : m.mate (t + 1) p ≠ p) : m.IsSaddleAt t := by
  rcases event_of_mem_changedAt hp with ⟨-, e, -⟩ | ⟨-, -, e⟩ | ⟨h, -⟩
  · exact absurd e h₀
  · exact absurd e h₁
  · exact h

/-- A birth is no saddle. -/
theorem not_isSaddleAt_of_isBirthAt {t : ZMod T} (h : m.IsBirthAt t) : ¬ m.IsSaddleAt t :=
  fun h' => by simpa [h.1] using h'.1

/-- A death is no saddle. -/
theorem not_isSaddleAt_of_isDeathAt {t : ZMod T} (h : m.IsDeathAt t) : ¬ m.IsSaddleAt t :=
  fun h' => by simpa [h.1] using h'.1

variable (m)

/-- Two points are neighbours when a chord joins them on some page. -/
def IsConnected : Prop := ∀ p q, Relation.EqvGen (fun a b => ∃ t, m.mate t a = b) p q

variable [NeZero T]

/-- The points that are always active. -/
def interior : Finset (Fin M) := univ.filter fun p => ∀ t, m.mate t p ≠ p

/-- The points that are inactive somewhere: the vertices of the link. -/
def linkPts : Finset (Fin M) := univ.filter fun p => ∃ t, m.mate t p = p

/-- The pages after which there is a birth. -/
def births : Finset (ZMod T) := univ.filter m.IsBirthAt

/-- The pages after which there is a saddle. -/
def saddles : Finset (ZMod T) := univ.filter m.IsSaddleAt

/-- The pages after which the point is a corner of a saddle. -/
def saddleSteps (p : Fin M) : Finset (ZMod T) := m.saddles.filter fun t => p ∈ m.changedAt t

/-- The number of saddles at a point. -/
def degree (p : Fin M) : ℕ := (m.saddleSteps p).card

/-- The Euler characteristic of the surface of the movie. -/
def eulerChar : ℤ := (m.interior.card : ℤ) + m.births.card - m.saddles.card

/-- The surface of the movie is a disc. -/
structure IsDisc : Prop where
  /-- All points are joined by chords. -/
  connected : m.IsConnected
  /-- There is boundary. -/
  linkPts_nonempty : m.linkPts.Nonempty
  /-- The Euler characteristic is one. -/
  eulerChar_eq : m.eulerChar = 1

variable {m}

/-- The points that are active on all pages. -/
@[simp]
theorem mem_interior {p : Fin M} : p ∈ m.interior ↔ ∀ t, m.mate t p ≠ p := by
  simp [interior]

/-- The points that are inactive somewhere. -/
@[simp]
theorem mem_linkPts {p : Fin M} : p ∈ m.linkPts ↔ ∃ t, m.mate t p = p := by
  simp [linkPts]

/-- The saddles at a point. -/
@[simp]
theorem mem_saddleSteps {p : Fin M} {t : ZMod T} :
    t ∈ m.saddleSteps p ↔ m.IsSaddleAt t ∧ p ∈ m.changedAt t := by
  simp [saddleSteps, saddles]

/-- A point is interior or a vertex of the link. -/
theorem notMem_interior_iff {p : Fin M} : p ∉ m.interior ↔ p ∈ m.linkPts := by
  simp

/-- The interior points and the vertices of the link are all points. -/
theorem card_interior_add_card_linkPts : m.interior.card + m.linkPts.card = M := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
    (fun p => ∀ t, m.mate t p ≠ p)
  simp only [not_forall, not_not, card_univ, Fintype.card_fin] at h
  exact h

/-- A property that is kept from each page to the next holds at all pages once it holds at one. -/
theorem forall_of_succ {P : ZMod T → Prop} (hs : ∀ t, P t → P (t + 1)) {t : ZMod T} (h : P t)
    (u : ZMod T) : P u := by
  have : ∀ j : ℕ, P (t + (j : ZMod T)) := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => simpa [add_assoc] using hs _ ih
  simpa using this (u - t).val

/-- A vertex of the link is born once. -/
theorem existsUnique_start {p : Fin M} (hp : p ∈ m.linkPts) :
    ∃! t, m.mate t p = p ∧ m.mate (t + 1) p ≠ p := by
  obtain ⟨u, hu⟩ := mem_linkPts.1 hp
  obtain ⟨v, hv⟩ := m.exists_active p
  obtain ⟨a, ha⟩ : ∃ a, m.mate a p = p ∧ m.mate (a + 1) p ≠ p := by
    by_contra hne
    push Not at hne
    exact hv (forall_of_succ (P := fun t => m.mate t p = p) hne hu v)
  refine ⟨a, ha, fun b hb => ?_⟩
  -- equally many starts and stops
  set A := (univ : Finset (ZMod T)).filter fun t => m.mate t p ≠ p with hA
  have hshift : (univ.filter fun t => m.mate (t + 1) p ≠ p).card = A.card := by
    refine card_equiv (Equiv.addRight 1) fun t => ?_
    simp [hA]
  have hstop : (A.filter fun t => m.mate (t + 1) p = p).card ≤ 1 :=
    card_le_one.2 fun s hs s' hs' => by
    simp only [hA, mem_filter, mem_univ, true_and] at hs hs'
    exact m.stop_unique p s s' hs.1 hs.2 hs'.1 hs'.2
  have h₁ := card_filter_add_card_filter_not (s := A) fun t => m.mate (t + 1) p = p
  have h₂ := card_filter_add_card_filter_not (s := univ.filter fun t => m.mate (t + 1) p ≠ p)
    fun t => m.mate t p = p
  have h₃ : (A.filter fun t => ¬m.mate (t + 1) p = p) =
      (univ.filter fun t => m.mate (t + 1) p ≠ p).filter fun t => ¬m.mate t p = p := by
    ext t
    simp [hA, and_comm]
  rw [h₃] at h₁
  have h₄ :
      ((univ.filter fun t => m.mate (t + 1) p ≠ p).filter fun t => m.mate t p = p).card ≤ 1 := by
    omega
  exact card_le_one.1 h₄ b (by simp [hb.1, hb.2]) a (by simp [ha.1, ha.2])

/-- The changed points of a birth are two vertices that start there. -/
theorem card_linkPts : m.linkPts.card = 2 * m.births.card := by
  classical
  have h : ((m.births).sigma fun t => m.changedAt t).card = m.linkPts.card := by
    refine card_bij (fun x _ => x.2) (fun x hx => ?_) (fun x hx y hy e => ?_) fun p hp => ?_
    · simp only [mem_sigma, births, mem_filter, mem_univ, true_and] at hx
      exact mem_linkPts.2 ⟨_, hx.1.2 _ hx.2⟩
    · simp only [mem_sigma, births, mem_filter, mem_univ, true_and] at hx hy
      obtain ⟨t, p⟩ := x
      obtain ⟨t', p'⟩ := y
      obtain rfl : p = p' := e
      refine Sigma.ext ?_ HEq.rfl
      refine (existsUnique_start (mem_linkPts.2 ⟨_, hx.1.2 _ hx.2⟩)).unique
        ⟨hx.1.2 _ hx.2, fun e => ?_⟩ ⟨hy.1.2 _ hy.2, fun e => ?_⟩
      · exact mem_changed.1 hx.2 ((hx.1.2 _ hx.2).trans e.symm)
      · exact mem_changed.1 hy.2 ((hy.1.2 _ hy.2).trans e.symm)
    · obtain ⟨t, ⟨h₀, h₁⟩, -⟩ := existsUnique_start hp
      have hc : p ∈ m.changedAt t := by simp [changedAt, h₀, Ne.symm h₁]
      refine ⟨⟨t, p⟩, ?_, rfl⟩
      rcases event_of_mem_changedAt hc with ⟨hb, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
      · simp [births, hb, hc]
      · exact absurd h₀ e
      · exact absurd h₀ e
  rw [← h, card_sigma, sum_const_nat (m := 2) fun t ht => (mem_filter.1 ht).2.1, mul_comm]

/-- **The Euler count.** Every saddle has four corners. -/
theorem sum_degree : ∑ p, m.degree p = 4 * m.saddles.card := by
  have h : ∑ p, m.degree p = ∑ t ∈ m.saddles, (m.changedAt t).card := by
    simp only [degree, saddleSteps, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter]
    congr 1
    ext p
    simp
  rw [h, sum_const_nat (m := 4) fun t ht => (mem_filter.1 ht).2.1, mul_comm]

end Movie

end LowDimensionalTopology
