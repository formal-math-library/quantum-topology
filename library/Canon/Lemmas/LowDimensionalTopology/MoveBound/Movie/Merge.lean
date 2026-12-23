/-
Merging the two partners of an interior point with two saddles.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Basic
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Page
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Prod

/-!
# The merge of a movie

An interior point `p` changes between two partners `s₁`, `s₂`, not both vertices of the link, at
two saddles. The point goes, the partners become one, which has on each page the chord of the
partner that is not at `p`, and the blocks between them are exchanged. The movie keeps its pages,
the two saddles become idle.

## Main definitions

* `LowDimensionalTopology.Movie.IsMergeable`: the hypotheses at `p`, with `s₁ < p < s₂`.
* `LowDimensionalTopology.Movie.partnerSwap`: the exchange of the partners off the pages of the first.
* `LowDimensionalTopology.Movie.blockKey`: the new order of the points.
* `LowDimensionalTopology.Movie.IsMerge`: a merged movie.
* `LowDimensionalTopology.Movie.mergedPoint`: the point of the movie that is active with a merged one.

## Main results

* `LowDimensionalTopology.Movie.IsMergeable.exists_isMerge`
* `LowDimensionalTopology.Movie.IsMerge.isDisc`
-/

open Finset Function

namespace LowDimensionalTopology.Movie

variable {M M' T : ℕ} {m : Movie M T}

/-- A page of a movie has no crossings. -/
theorem isPage (m : Movie M T) (t : ZMod T) : IsPage (m.mate t) :=
  ⟨m.involutive t, fun x y h₁ h₂ h₃ => lt_asymm h₃ (m.noncrossing t x y h₁ h₂).2⟩

/-- The changed points are the images of the changed points of two pages read along a map. -/
theorem changed_eq_image {f f' : Fin M → Fin M} {g g' : Fin M' → Fin M'} {φ : Fin M' → Fin M}
    (hφ : Injective φ) (hg : ∀ x, φ (g x) = f (φ x)) (hg' : ∀ x, φ (g' x) = f' (φ x))
    (hrange : ∀ y ∈ changed f f', ∃ x, φ x = y) : changed f f' = (changed g g').image φ := by
  ext y
  simp only [mem_image, mem_changed]
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hrange y (mem_changed.2 hy)
    exact ⟨x, fun e => hy (by rw [← hg, ← hg', e]), rfl⟩
  · rintro ⟨x, hx, rfl⟩ e
    exact hx (hφ (by rw [hg, hg', e]))

/-- Events read along a map are the same events. -/
theorem events_iff {f f' : Fin M → Fin M} {g g' : Fin M' → Fin M'} {φ : Fin M' → Fin M}
    (hφ : Injective φ) (hg : ∀ x, φ (g x) = f (φ x)) (hg' : ∀ x, φ (g' x) = f' (φ x))
    (hrange : ∀ y ∈ changed f f', ∃ x, φ x = y) :
    (changed g g' = ∅ ↔ changed f f' = ∅) ∧ (IsBirth g g' ↔ IsBirth f f') ∧
      (IsDeath g g' ↔ IsDeath f f') ∧ (IsSaddle g g' ↔ IsSaddle f f') := by
  have e := changed_eq_image hφ hg hg' hrange
  have hcard : (changed f f').card = (changed g g').card := by rw [e, card_image_of_injective _ hφ]
  have fix₀ : ∀ x, f (φ x) = φ x ↔ g x = x := fun x => by rw [← hg, hφ.eq_iff]
  have fix₁ : ∀ x, f' (φ x) = φ x ↔ g' x = x := fun x => by rw [← hg', hφ.eq_iff]
  refine ⟨by rw [e, image_eq_empty], ?_, ?_, ?_⟩ <;>
    simp only [IsBirth, IsDeath, IsSaddle, hcard, ne_eq] <;>
    simp only [e, forall_mem_image, fix₀, fix₁]

/-- An interior point `p` with two saddles between the partners `s₁` before it and `s₂` after it,
one of them interior. -/
structure IsMergeable [NeZero T] (m : Movie M T) (p s₁ s₂ : Fin M) : Prop where
  /-- The first partner is before the point. -/
  lt_left : s₁ < p
  /-- The second partner is after it. -/
  lt_right : p < s₂
  /-- The point has no other partners. -/
  mate_eq : ∀ t, m.mate t p = s₁ ∨ m.mate t p = s₂
  /-- It has two saddles. -/
  degree_eq : m.degree p = 2
  /-- The partners are not both vertices of the link. -/
  interior_or : s₁ ∈ m.interior ∨ s₂ ∈ m.interior

/-- The exchange of the two partners on the pages where the first is not at the point. -/
def partnerSwap (m : Movie M T) (p s₁ s₂ : Fin M) (t : ZMod T) : Equiv.Perm (Fin M) :=
  if m.mate t p = s₁ then 1 else Equiv.swap s₁ s₂

/-- The place of a point in the new order: the block from `p` to `s₂` comes before the block from
`s₁` to `p`. -/
def blockKey (p s₁ s₂ : Fin M) (x : Fin M) : Fin 4 ×ₗ Fin M :=
  toLex (if x < s₁ then 0 else if s₂ < x then 3 else if p < x then 1 else 2, x)

/-- The movie `m'` on the points other than `p` and `s₁`, in the new order, has the chords of `m`
with the two partners made one. -/
structure IsMerge (m : Movie M T) (p s₁ s₂ : Fin M) (m' : Movie M' T) (φ : Fin M' → Fin M) :
    Prop where
  /-- The order is the new one. -/
  strictMono : StrictMono fun x => blockKey p s₁ s₂ (φ x)
  /-- All points but two are there. -/
  exists_iff : ∀ y, (∃ x, φ x = y) ↔ y ≠ p ∧ y ≠ s₁
  /-- The chords are those of `m`, with the partners exchanged where the second is at `p`. -/
  mate_eq : ∀ t x, φ (m'.mate t x) =
    partnerSwap m p s₁ s₂ t (m.mate t (partnerSwap m p s₁ s₂ t (φ x)))

variable {p s₁ s₂ : Fin M}

/-- The point of `m` that is active and inactive with the point `y` of the merged movie: the first
partner stands for the merged one if it is a vertex of the link. -/
def mergedPoint [NeZero T] (m : Movie M T) (s₁ s₂ y : Fin M) : Fin M :=
  if y = s₂ ∧ s₁ ∈ m.linkPts then s₁ else y

/-- The exchange of the partners is undone by itself. -/
theorem partnerSwap_partnerSwap (t : ZMod T) (y : Fin M) :
    partnerSwap m p s₁ s₂ t (partnerSwap m p s₁ s₂ t y) = y := by
  unfold partnerSwap
  split_ifs <;> simp

/-- A saddle at which a point passes from `s₁` to `s₂` is undone by exchanging these two on the
second page, off the point and `s₁`. -/
theorem eq_swap_of_isSaddle {f f' : Fin M → Fin M} (hf : Involutive f) (hf' : Involutive f')
    (hsad : IsSaddle f f') (hp : p ∈ changed f f') (h₁ : f p = s₁) (h₂ : f' p = s₂) {y : Fin M}
    (hy : y ≠ p) (hy' : y ≠ s₁) : f y = Equiv.swap s₁ s₂ (f' (Equiv.swap s₁ s₂ y)) := by
  obtain ⟨hset, hfour, -⟩ := hsad.changed_eq hf hf' hp
  rw [h₁, h₂] at hfour hset
  have hs : s₂ ∈ changed f f' := by rw [hset]; simp
  by_cases hy₂ : y = s₂
  · subst hy₂
    rw [Equiv.swap_apply_right, hfour, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => (hsad.2 p hp).2 (h₂.trans (hf.injective (e.trans h₁.symm)))
    · exact (hsad.2 _ hs).1
  rw [Equiv.swap_apply_of_ne_of_ne hy' hy₂]
  by_cases hyz : y = f s₂
  · subst hyz
    rw [hf, ← hfour, hf', Equiv.swap_apply_left]
  have hun : y ∉ changed f f' := by rw [hset]; simp [hy, hy', hy₂, hyz]
  have he : f y = f' y := by simpa using hun
  rw [← he, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => hy (hf.injective (e.trans h₁.symm))
  · exact fun e => hyz (by rw [← e, hf])

/-- The new order is the old one but between the two blocks. -/
theorem blockKey_lt {a b : Fin M} (hab : blockKey p s₁ s₂ a < blockKey p s₁ s₂ b)
    (h₁ : s₁ < p) (h₂ : p < s₂) (hb : b ≠ p ∧ b ≠ s₁) :
    ((a : ℕ) < b ∧ ¬((s₁ : ℕ) < a ∧ (a : ℕ) < p ∧ (p : ℕ) < b ∧ (b : ℕ) ≤ s₂)) ∨
      ((p : ℕ) < a ∧ (a : ℕ) ≤ s₂ ∧ (s₁ : ℕ) < b ∧ (b : ℕ) < p) := by
  simp only [ne_eq, Fin.ext_iff] at hb
  rw [Fin.lt_def] at h₁ h₂
  simp only [blockKey, Prod.Lex.toLex_lt_toLex] at hab
  split_ifs at hab <;> simp only [Fin.lt_def] at * <;>
    simp at hab <;> omega

/-- The partner of the point on a page changes with it. -/
theorem mate_notMem_changedAt {t : ZMod T} (ht : p ∉ m.changedAt t) :
    m.mate t p ∉ m.changedAt t := fun hc => ht <| by
  simpa [m.involutive t p] using (apply_mem_changedAt hc).1

variable [NeZero T]

/-- A changed interior point is at a saddle. -/
theorem mem_saddleSteps_of_interior (hp : p ∈ m.interior) {t : ZMod T} :
    t ∈ m.saddleSteps p ↔ p ∈ m.changedAt t := by
  rw [mem_saddleSteps]
  exact ⟨fun h => h.2, fun h => ⟨isSaddleAt_of_active h (mem_interior.1 hp t)
    (mem_interior.1 hp _), h⟩⟩

namespace IsMergeable

variable (h : m.IsMergeable p s₁ s₂)
include h

/-- The point is interior. -/
theorem mem_interior_point : p ∈ m.interior := mem_interior.2 fun t => by
  rcases h.mate_eq t with e | e <;> rw [e]
  exacts [h.lt_left.ne, h.lt_right.ne']

/-- Off the first partner is the second. -/
theorem mate_of_ne {t : ZMod T} (ht : m.mate t p ≠ s₁) : m.mate t p = s₂ :=
  (h.mate_eq t).resolve_left ht

/-- The points read through the exchange are the point and its partner of the page. -/
theorem partnerSwap_eq_iff {t : ZMod T} {y : Fin M} :
    (partnerSwap m p s₁ s₂ t y = p ↔ y = p) ∧
      (partnerSwap m p s₁ s₂ t y = m.mate t p ↔ y = s₁) := by
  have h₁ := h.lt_left
  have h₂ := h.lt_right
  rcases h.mate_eq t with e | e
  · simp [partnerSwap, e]
  · rw [partnerSwap, if_neg (by rw [e]; exact (h₁.trans h₂).ne'), e]
    constructor
    · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne]
    · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- The new chords end at the remaining points. -/
theorem swap_mate_swap_ne {t : ZMod T} {y : Fin M} (hp : y ≠ p) (hs : y ≠ s₁) :
    partnerSwap m p s₁ s₂ t (m.mate t (partnerSwap m p s₁ s₂ t y)) ≠ p ∧
      partnerSwap m p s₁ s₂ t (m.mate t (partnerSwap m p s₁ s₂ t y)) ≠ s₁ := by
  constructor <;> intro e
  · have e' := h.partnerSwap_eq_iff.1.1 e
    exact hs (h.partnerSwap_eq_iff.2.1
      ((m.involutive t _).symm.trans (congrArg (m.mate t) e')))
  · have e'' : m.mate t (partnerSwap m p s₁ s₂ t y) = m.mate t p := by
      rw [← partnerSwap_partnerSwap t (m.mate t (partnerSwap m p s₁ s₂ t y)), e]
      exact h.partnerSwap_eq_iff.2.2 rfl
    exact hp (h.partnerSwap_eq_iff.1.1 ((m.involutive t).injective e''))

/-- Where the point changes, the new pages agree. -/
theorem swap_mate_swap_eq {t : ZMod T} (ht : p ∈ m.changedAt t) {y : Fin M} (hp : y ≠ p)
    (hs : y ≠ s₁) :
    partnerSwap m p s₁ s₂ t (m.mate t (partnerSwap m p s₁ s₂ t y)) =
      partnerSwap m p s₁ s₂ (t + 1) (m.mate (t + 1) (partnerSwap m p s₁ s₂ (t + 1) y)) := by
  have hne : m.mate t p ≠ m.mate (t + 1) p := mem_changed.1 ht
  have hsad : IsSaddle (m.mate t) (m.mate (t + 1)) :=
    (mem_saddleSteps.1 ((mem_saddleSteps_of_interior h.mem_interior_point).2 ht)).1
  by_cases hJ : m.mate t p = s₁
  · have hJ' : m.mate (t + 1) p ≠ s₁ := fun e => hne (hJ.trans e.symm)
    simpa [partnerSwap, hJ, hJ'] using eq_swap_of_isSaddle (m.involutive _) (m.involutive _) hsad
      ht hJ (h.mate_of_ne hJ') hp hs
  · have hJ' : m.mate (t + 1) p = s₁ := (h.mate_eq _).resolve_right fun e =>
      hne ((h.mate_of_ne hJ).trans e.symm)
    simpa [partnerSwap, hJ, hJ'] using (eq_swap_of_isSaddle (m.involutive _) (m.involutive _)
      (isSaddle_swap_iff.2 hsad) (by rwa [changed_comm]) hJ' (h.mate_of_ne hJ) hp hs).symm

/-- The point of `m` that is active and inactive with a new point. -/
theorem fixed_iff {t : ZMod T} {y : Fin M} (hs : y ≠ s₁) :
    m.mate t (partnerSwap m p s₁ s₂ t y) = partnerSwap m p s₁ s₂ t y ↔
      m.mate t (mergedPoint m s₁ s₂ y) = mergedPoint m s₁ s₂ y := by
  unfold mergedPoint
  by_cases hy : y = s₂
  swap
  · have e : partnerSwap m p s₁ s₂ t y = y := by
      unfold partnerSwap
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hs hy]
    simp [e, hy]
  subst hy
  by_cases hL : s₁ ∈ m.linkPts
  · rw [if_pos ⟨rfl, hL⟩]
    have hB := (mem_interior.1 (h.interior_or.resolve_left fun hi =>
      notMem_interior_iff.2 hL hi)) t
    by_cases hJ : m.mate t p = s₁
    · have e : m.mate t s₁ = p := by rw [← hJ, m.involutive]
      simp [partnerSwap, hJ, hB, e, h.lt_left.ne']
    · simp [partnerSwap, hJ]
  · rw [if_neg fun g => hL g.2]
    have hB : m.mate t s₁ ≠ s₁ := mem_interior.1 (by simpa using mt notMem_interior_iff.1 hL) t
    by_cases hJ : m.mate t p = s₁
    · simp [partnerSwap, hJ]
    · have e : m.mate t y = p := by rw [← h.mate_of_ne hJ, m.involutive]
      simp [partnerSwap, hJ, hB, e, h.lt_right.ne]

/-- The pages of the merge are pages. -/
theorem isPage_merge {φ : Fin M' → Fin M} (hφ : StrictMono fun x => blockKey p s₁ s₂ (φ x))
    (hne : ∀ x, φ x ≠ p ∧ φ x ≠ s₁) {t : ZMod T} {g : Fin M' → Fin M'}
    (hg : ∀ x, φ (g x) = partnerSwap m p s₁ s₂ t (m.mate t (partnerSwap m p s₁ s₂ t (φ x)))) :
    IsPage g := by
  have h₁ := h.lt_left
  have h₂ := h.lt_right
  have hinj : Injective φ := fun a b e => hφ.injective (congrArg (blockKey p s₁ s₂) e)
  have key : ∀ {x y}, x < y → ((φ x : ℕ) < φ y ∧
      ¬((s₁ : ℕ) < φ x ∧ (φ x : ℕ) < p ∧ (p : ℕ) < φ y ∧ (φ y : ℕ) ≤ s₂)) ∨
      ((p : ℕ) < φ x ∧ (φ x : ℕ) ≤ s₂ ∧ (s₁ : ℕ) < φ y ∧ (φ y : ℕ) < p) := fun hxy =>
    blockKey_lt (hφ hxy) h₁ h₂ (hne _)
  have hn : ∀ x, (φ x : ℕ) ≠ p ∧ (φ x : ℕ) ≠ s₁ := fun x => by
    simpa only [ne_eq, Fin.ext_iff] using hne x
  rw [Fin.lt_def] at h₁ h₂
  by_cases hJ : m.mate t p = s₁
  · refine (m.isPage t).merge_left hJ hinj ⟨fun x hx z hz y hy => ?_⟩ (fun x y hxy hiff => ?_)
      fun x => by simp [hg, partnerSwap, hJ]
    · rcases hy.1.eq_or_lt with rfl | l₁
      · exact hx
      rcases hy.2.eq_or_lt with rfl | l₂
      · exact hz
      have := key l₁
      have := key l₂
      have := hn y
      simp only [Set.mem_preimage, Set.mem_Ioo, Fin.lt_def] at hx hz ⊢
      omega
    · have := key hxy
      have := hn x
      have := hn y
      simp only [Set.mem_Ioo, Fin.lt_def] at hiff ⊢
      omega
  · have hψ : ∀ x, (Equiv.swap s₁ s₂ (φ x) : ℕ) = if (φ x : ℕ) = s₂ then (s₁ : ℕ) else φ x :=
      fun x => by
        split_ifs with e
        · rw [Fin.ext e, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (hne x).2 fun e' => e (congrArg Fin.val e')]
    refine (m.isPage t).merge_right (s₁ := s₁) (h.mate_of_ne hJ) hinj
      ⟨fun x hx z hz y hy => ?_⟩ (fun x y hxy hiff => ?_) fun x => by simp [hg, partnerSwap, hJ]
    · rcases hy.1.eq_or_lt with rfl | l₁
      · exact hx
      rcases hy.2.eq_or_lt with rfl | l₂
      · exact hz
      have := key l₁
      have := key l₂
      have := hn y
      simp only [Set.mem_preimage, comp_apply, Set.mem_Ioo, Fin.lt_def, hψ] at hx hz ⊢
      split_ifs at hx hz ⊢ <;> omega
    · have := key hxy
      have := hn x
      have := hn y
      simp only [Set.mem_Ioo, Fin.lt_def, hψ] at hiff ⊢
      split_ifs at hiff ⊢ <;> omega

section

variable {φ : Fin M' → Fin M} {t : ZMod T} {g g' : Fin M' → Fin M'}
  (hinj : Injective φ) (hex : ∀ y, (∃ x, φ x = y) ↔ y ≠ p ∧ y ≠ s₁)
  (hg : ∀ x, φ (g x) = partnerSwap m p s₁ s₂ t (m.mate t (partnerSwap m p s₁ s₂ t (φ x))))
  (hg' : ∀ x, φ (g' x) =
    partnerSwap m p s₁ s₂ (t + 1) (m.mate (t + 1) (partnerSwap m p s₁ s₂ (t + 1) (φ x))))

include hinj hex hg in
/-- A merged point is inactive with its point of `m`. -/
theorem merge_fixed_iff (x : Fin M') :
    g x = x ↔ m.mate t (mergedPoint m s₁ s₂ (φ x)) = mergedPoint m s₁ s₂ (φ x) := by
  rw [← h.fixed_iff ((hex _).1 ⟨x, rfl⟩).2, ← hinj.eq_iff, hg,
    ← (partnerSwap m p s₁ s₂ t).injective.eq_iff, partnerSwap_partnerSwap]

include hinj hex hg hg' in
/-- The two saddles of the point become idle steps. -/
theorem merge_changed_eq_empty (hc : p ∈ m.changedAt t) : changed g g' = ∅ :=
  eq_empty_of_forall_notMem fun x hx => mem_changed.1 hx <| hinj <| by
    rw [hg, hg']
    exact h.swap_mate_swap_eq hc ((hex _).1 ⟨x, rfl⟩).1 ((hex _).1 ⟨x, rfl⟩).2

include hinj hex hg hg' in
/-- The other steps keep their events. -/
theorem merge_events_iff (hc : p ∉ m.changedAt t) :
    (changed g g' = ∅ ↔ m.changedAt t = ∅) ∧ (IsBirth g g' ↔ m.IsBirthAt t) ∧
      (IsDeath g g' ↔ m.IsDeathAt t) ∧ (IsSaddle g g' ↔ m.IsSaddleAt t) := by
  have e : partnerSwap m p s₁ s₂ (t + 1) = partnerSwap m p s₁ s₂ t := by
    have : m.mate (t + 1) p = m.mate t p := by simpa [changedAt, eq_comm] using hc
    simp [partnerSwap, this]
  refine events_iff ((partnerSwap m p s₁ s₂ t).injective.comp hinj)
    (fun x => by simp only [comp_apply, hg, partnerSwap_partnerSwap])
    (fun x => by simp only [comp_apply, hg', e, partnerSwap_partnerSwap]) fun y hy => ?_
  obtain ⟨x, hx⟩ := (hex (partnerSwap m p s₁ s₂ t y)).2
    ⟨fun g => hc (by rwa [← h.partnerSwap_eq_iff.1.1 g]), fun g => mate_notMem_changedAt hc <| by
      have : y = m.mate t p := by
        rw [← partnerSwap_partnerSwap t y, g]
        exact h.partnerSwap_eq_iff.2.2 rfl
      exact this ▸ hy⟩
  exact ⟨x, by rw [comp_apply, hx, partnerSwap_partnerSwap]⟩

end

/-- **The merged movie.** -/
theorem exists_isMerge : ∃ (M' : ℕ) (m' : Movie M' T) (φ : Fin M' → Fin M),
    M' + 2 = M ∧ IsMerge m p s₁ s₂ m' φ := by
  classical
  have hps : p ≠ s₁ := h.lt_left.ne'
  set K := blockKey p s₁ s₂
  have hK : Injective K := fun a b e => congrArg (fun z => (ofLex z).2) e
  set S : Finset (Fin 4 ×ₗ Fin M) := (univ.filter fun y => y ≠ p ∧ y ≠ s₁).image K with hS
  set e := S.orderEmbOfFin rfl
  set φ : Fin S.card → Fin M := fun i => (ofLex (e i)).2
  have hKφ : ∀ i, K (φ i) = e i := fun i => by
    obtain ⟨y, -, hy⟩ := mem_image.1 (S.orderEmbOfFin_mem rfl i)
    show K (ofLex (S.orderEmbOfFin rfl i)).2 = S.orderEmbOfFin rfl i
    rw [← hy]; rfl
  have hmono : StrictMono fun i => K (φ i) := by simpa only [hKφ] using e.strictMono
  have hinj : Injective φ := fun a b g => hmono.injective (congrArg K g)
  have hex : ∀ y, (∃ x, φ x = y) ↔ y ≠ p ∧ y ≠ s₁ := fun y => by
    constructor
    · rintro ⟨x, rfl⟩
      have hm : K (φ x) ∈ S := hKφ x ▸ S.orderEmbOfFin_mem rfl x
      obtain ⟨z, hz, hzx⟩ := mem_image.1 hm
      rw [← hK hzx]
      exact (mem_filter.1 hz).2
    · intro hy
      have hm : K y ∈ S := mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hy⟩)
      obtain ⟨i, hi⟩ : ∃ i, e i = K y := by
        rw [← Set.mem_range, range_orderEmbOfFin]
        exact hm
      exact ⟨i, hK ((hKφ i).trans hi)⟩
  have hcard : S.card + 2 = M := by
    rw [hS, card_image_of_injective _ hK]
    have e : (univ.filter fun y : Fin M => y ≠ p ∧ y ≠ s₁) = (univ.erase p).erase s₁ := by
      ext y; simp [and_comm]
    rw [e, card_erase_of_mem (by simp [hps.symm]), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    have := Fin.lt_def.1 h.lt_left
    have := p.isLt
    omega
  choose g hg using fun t x => (hex (partnerSwap m p s₁ s₂ t (m.mate t
    (partnerSwap m p s₁ s₂ t (φ x))))).2
    (h.swap_mate_swap_ne ((hex _).1 ⟨x, rfl⟩).1 ((hex _).1 ⟨x, rfl⟩).2)
  have hinv : ∀ t, Involutive (g t) := fun t x => hinj (by
    simp only [hg, partnerSwap_partnerSwap, m.involutive t _])
  have hpage : ∀ t, IsPage (g t) := fun t =>
    h.isPage_merge hmono (fun x => (hex _).1 ⟨x, rfl⟩) fun x => hg t x
  have hstep : ∀ t, IsStep (g t) (g (t + 1)) := fun t => by
    by_cases hc : p ∈ m.changedAt t
    · exact .inl (h.merge_changed_eq_empty hinj hex (hg t) (hg (t + 1)) hc)
    · obtain ⟨e₀, e₁, e₂, e₃⟩ := h.merge_events_iff hinj hex (hg t) (hg (t + 1)) hc
      rcases m.step t with g | g | g | g
      exacts [.inl (e₀.2 g), .inr (.inl (e₁.2 g)), .inr (.inr (.inl (e₂.2 g))),
        .inr (.inr (.inr (e₃.2 g)))]
  refine ⟨S.card, ⟨g, hinv, fun t p q => (hpage t).between, hstep, fun x => ?_,
    fun x t t' a b c d => ?_⟩, φ, hcard, ⟨hmono, hex, hg⟩⟩
  · obtain ⟨t, ht⟩ := m.exists_active (mergedPoint m s₁ s₂ (φ x))
    exact ⟨t, fun e => ht ((h.merge_fixed_iff hinj hex (hg t) x).1 e)⟩
  · simp only [ne_eq, h.merge_fixed_iff hinj hex (hg _) x] at a b c d
    exact m.stop_unique _ t t' a b c d

end IsMergeable

namespace IsMerge

variable {m' : Movie M' T} {φ : Fin M' → Fin M} (hm : IsMerge m p s₁ s₂ m' φ)
include hm

omit [NeZero T] in
/-- The points are told apart in `m`. -/
theorem injective : Injective φ := fun _ _ e =>
  hm.strictMono.injective (congrArg (blockKey p s₁ s₂) e)

omit [NeZero T] in
/-- All points of `m` but two are there. -/
theorem card_add_two (h₁ : s₁ ≠ p) : M' + 2 = M := by
  have e : univ.image φ = univ \ {p, s₁} := by
    ext y
    simp [hm.exists_iff]
  have := congrArg card e
  rw [card_image_of_injective _ hm.injective, card_univ_sdiff, card_pair h₁.symm] at this
  simp only [card_univ, Fintype.card_fin] at this
  have : 2 ≤ M := by
    simpa [card_pair h₁.symm] using card_le_univ ({p, s₁} : Finset (Fin M))
  omega

variable (h : m.IsMergeable p s₁ s₂)
include h

/-- A merged point is inactive with its point of `m`. -/
theorem fixed_iff (t : ZMod T) (x : Fin M') :
    m'.mate t x = x ↔ m.mate t (mergedPoint m s₁ s₂ (φ x)) = mergedPoint m s₁ s₂ (φ x) :=
  h.merge_fixed_iff hm.injective hm.exists_iff (hm.mate_eq t) x

/-- The vertices of the link stand for vertices of the link. -/
theorem mem_linkPts_iff (x : Fin M') :
    x ∈ m'.linkPts ↔ mergedPoint m s₁ s₂ (φ x) ∈ m.linkPts := by
  simp only [mem_linkPts, hm.fixed_iff h]

/-- The births are the same. -/
theorem isBirthAt_iff (t : ZMod T) : m'.IsBirthAt t ↔ m.IsBirthAt t := by
  by_cases hc : p ∈ m.changedAt t
  · have hs := (mem_saddleSteps_of_interior h.mem_interior_point).2 hc
    refine iff_of_false (fun hb => ?_) fun hb =>
      not_isSaddleAt_of_isBirthAt hb (mem_saddleSteps.1 hs).1
    simpa [h.merge_changed_eq_empty hm.injective hm.exists_iff (hm.mate_eq t) (hm.mate_eq _) hc]
      using hb.1
  · exact (h.merge_events_iff hm.injective hm.exists_iff (hm.mate_eq t) (hm.mate_eq _) hc).2.1

/-- The deaths are the same. -/
theorem isDeathAt_iff (t : ZMod T) : m'.IsDeathAt t ↔ m.IsDeathAt t := by
  by_cases hc : p ∈ m.changedAt t
  · have hs := (mem_saddleSteps_of_interior h.mem_interior_point).2 hc
    refine iff_of_false (fun hb => ?_) fun hb =>
      not_isSaddleAt_of_isDeathAt hb (mem_saddleSteps.1 hs).1
    simpa [h.merge_changed_eq_empty hm.injective hm.exists_iff (hm.mate_eq t) (hm.mate_eq _) hc]
      using hb.1
  · exact (h.merge_events_iff hm.injective hm.exists_iff (hm.mate_eq t) (hm.mate_eq _) hc).2.2.1

/-- At a birth or a death a merged point changes with its point of `m`. -/
theorem mem_changedAt_iff {t : ZMod T} (ht : m.IsBirthAt t ∨ m.IsDeathAt t) (x : Fin M') :
    x ∈ m'.changedAt t ↔ mergedPoint m s₁ s₂ (φ x) ∈ m.changedAt t := by
  have aux : ∀ {K} {m₀ : Movie K T}, m₀.IsBirthAt t ∨ m₀.IsDeathAt t → ∀ y,
      y ∈ m₀.changedAt t ↔ ¬(m₀.mate t y = y ↔ m₀.mate (t + 1) y = y) := fun {K m₀} hev y => by
    refine ⟨fun hy => ?_, fun hne => mem_changed.2 fun e => hne (by rw [e])⟩
    rcases event_of_mem_changedAt hy with ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨hs, -⟩
    · simp [e, e']
    · simp [e, e']
    · rcases hev with g | g
      exacts [absurd hs (not_isSaddleAt_of_isBirthAt g), absurd hs (not_isSaddleAt_of_isDeathAt g)]
  rw [aux ht, aux (by rwa [hm.isBirthAt_iff h, hm.isDeathAt_iff h]), hm.fixed_iff h,
    hm.fixed_iff h]

/-- The link keeps its vertices. -/
theorem card_linkPts_eq : m'.linkPts.card = m.linkPts.card := by
  have e : m'.births = m.births := by
    ext t
    simp [births, hm.isBirthAt_iff h]
  rw [m'.card_linkPts, m.card_linkPts, e]

/-- All saddles but the two at the point are left. -/
theorem saddles_eq : m'.saddles = m.saddles \ m.saddleSteps p := by
  ext t
  simp only [saddles, mem_sdiff, mem_filter, mem_univ, true_and,
    mem_saddleSteps_of_interior h.mem_interior_point]
  by_cases hc : p ∈ m.changedAt t
  · refine iff_of_false (fun hs => ?_) fun hs => hs.2 hc
    simpa [h.merge_changed_eq_empty hm.injective hm.exists_iff (hm.mate_eq t) (hm.mate_eq _) hc]
      using hs.1
  · simpa [hc, IsSaddleAt] using
      (h.merge_events_iff hm.injective hm.exists_iff (hm.mate_eq t) (hm.mate_eq _) hc).2.2.2

/-- **The merged movie of a disc is a disc.** -/
theorem isDisc (hd : m.IsDisc) : m'.IsDisc where
  connected a b := by
    classical
    let rep : Fin M → Fin M := fun y => if y = p ∨ y = s₁ then s₂ else y
    have hrep : ∀ y, ∃ x, φ x = rep y := fun y => (hm.exists_iff _).2 <| by
      by_cases hy : y = p ∨ y = s₁
      · simp [rep, hy, h.lt_right.ne', (h.lt_left.trans h.lt_right).ne']
      · simpa only [rep, if_neg hy] using not_or.1 hy
    choose ρ hρ using hrep
    have hback : ∀ x, ρ (φ x) = x := fun x => hm.injective <| by
      have := (hm.exists_iff _).1 ⟨x, rfl⟩
      simp [hρ, rep, this]
    rw [← hback a, ← hback b]
    have key : ∀ t y, Relation.EqvGen (fun a b => ∃ t, m'.mate t a = b)
        (ρ y) (ρ (m.mate t y)) := fun t y => by
      by_cases hy : y = p ∨ m.mate t y = p
      · have e : rep y = rep (m.mate t y) := by
          rcases hy with rfl | hy
          · rcases h.mate_eq t with e | e <;> simp [rep, e]
          · have hy' : y = m.mate t p := by rw [← hy, m.involutive]
            rw [hy]
            rcases h.mate_eq t with e | e <;> simp [rep, hy', e]
        rw [hm.injective ((hρ y).trans (e.trans (hρ _).symm))]
        exact .refl _
      · rw [not_or] at hy
        have hr : ∀ z, z ≠ p → z ≠ m.mate t p → rep z = partnerSwap m p s₁ s₂ t z := by
          intro z hz hz'
          by_cases hJ : m.mate t p = s₁
          · simp [rep, partnerSwap, hJ, hz, hJ ▸ hz']
          · rw [h.mate_of_ne hJ] at hz'
            by_cases hz₁ : z = s₁
            · simp [rep, partnerSwap, hJ, hz₁]
            · simp [rep, partnerSwap, hJ, hz, hz₁, Equiv.swap_apply_of_ne_of_ne hz₁ hz']
        refine .rel _ _ ⟨t, hm.injective ?_⟩
        rw [hm.mate_eq, hρ, hρ,
          hr y hy.1 fun e => hy.2 (by rw [e, m.involutive]),
          hr _ hy.2 fun e => hy.1 ((m.involutive t).injective e), partnerSwap_partnerSwap]
    have lift : ∀ x y, Relation.EqvGen (fun a b => ∃ t, m.mate t a = b) x y →
        Relation.EqvGen (fun a b => ∃ t, m'.mate t a = b) (ρ x) (ρ y) := fun x y hxy => by
      induction hxy with
      | rel x y hxy => obtain ⟨t, rfl⟩ := hxy; exact key t x
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂
    exact lift _ _ (hd.connected _ _)
  linkPts_nonempty := by
    rw [← card_pos, hm.card_linkPts_eq h, card_pos]
    exact hd.linkPts_nonempty
  eulerChar_eq := by
    have hb := hm.card_linkPts_eq h
    have hb' := hb
    rw [m'.card_linkPts, m.card_linkPts] at hb'
    have hs : m'.saddles.card + 2 = m.saddles.card := by
      have hsub : m.saddleSteps p ⊆ m.saddles := filter_subset _ _
      have hle := card_le_card hsub
      have hd₂ : (m.saddleSteps p).card = 2 := h.degree_eq
      rw [hm.saddles_eq h, card_sdiff_of_subset hsub]
      omega
    have := hm.card_add_two h.lt_left.ne
    have := m.card_interior_add_card_linkPts
    have := m'.card_interior_add_card_linkPts
    have := hd.eulerChar_eq
    unfold eulerChar at this ⊢
    omega

end IsMerge

end LowDimensionalTopology.Movie
