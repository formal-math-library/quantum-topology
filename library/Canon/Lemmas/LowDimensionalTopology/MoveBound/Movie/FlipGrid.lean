/-
The flip step of the end game on movies and their grids.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Flip
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridRelabel
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Good

/-!
# The flip step

An interior point of a disc movie with three saddles and at most one chord to the link gets two
saddles and still at most one chord to the link, on a movie of the same points. A grid of the
movie turns into a grid of the new one by a cyclic permutation and commutations of rows.

## Main definitions

* `LowDimensionalTopology.Movie.IsFlippable.flipMovie`: the flipped movie.

## Main results

* `LowDimensionalTopology.Movie.exists_isFlippable`
* `LowDimensionalTopology.Movie.IsFlippable.isDisc`
* `LowDimensionalTopology.Movie.IsDisc.exists_flip`
-/

open Finset Function Grid Grid.Diagram LowDimensionalTopology.GridMoves

noncomputable section

open scoped Classical

namespace LowDimensionalTopology.Movie

/-- A step has the event of another with the same changed points and the same fixed ones there. -/
theorem events_of_eqOn {M : ℕ} {f g f' g' : Fin M → Fin M} (hc : changed f g = changed f' g')
    (he : ∀ z ∈ changed f' g', f z = f' z ∧ g z = g' z) :
    (IsBirth f g ↔ IsBirth f' g') ∧ (IsDeath f g ↔ IsDeath f' g') ∧
      (IsSaddle f g ↔ IsSaddle f' g') := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [IsBirth, IsDeath, IsSaddle, hc, ne_eq] <;>
    refine and_congr_right fun _ => forall₂_congr fun z hz => ?_ <;>
    simp only [(he z hz).1, (he z hz).2]

/-- A step at which a changed point ends up inactive is a death. -/
theorem IsStep.isDeath {M : ℕ} {f g : Fin M → Fin M} (hs : IsStep f g) {z : Fin M}
    (h₁ : f z ≠ z) (h₂ : g z = z) : z ∈ changed f g ∧ IsDeath f g := by
  have hz : z ∈ changed f g := mem_changed.2 fun e => h₁ (e.trans h₂)
  refine ⟨hz, ?_⟩
  rcases hs with e | e | e | e
  · simp [e] at hz
  · exact absurd (e.2 z hz) h₁
  · exact e
  · exact absurd h₂ (e.2 z hz).2

variable {M T : ℕ} {m : Movie M T}

/-- The page `T` from a page is that page. -/
theorem pageFrom_card (x : ZMod T) : m.pageFrom x T = m.pageFrom x 0 := by
  simp [pageFrom]

/-- Every page is a page counted from another. -/
theorem exists_pageFrom [NeZero T] (x t : ZMod T) :
    (t - x).val < T ∧ x + ((t - x).val : ZMod T) = t :=
  ⟨ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩

/-- The new page of an old step. -/
def flipIndex (m : Movie M T) (p s₃ s₄ : Fin M) (x : ZMod T) (j : ℕ) (t : ZMod T) :
    ZMod (T + (j + 1)) :=
  (flipStep m p s₃ s₄ x j (t - x).val : ℕ)

namespace IsFlippable

variable [NeZero T] {p s₂ s₃ s₄ : Fin M} {x : ZMod T} {j : ℕ}
  (h : m.IsFlippable p s₂ s₃ s₄ x j)
include h

/-- The two saddles at the ends go to the two new ones. -/
theorem flipStep_ends :
    flipStep m p s₃ s₄ x j 0 = j ∧ flipStep m p s₃ s₄ x j j = j + 1 :=
  ⟨if_pos rfl, by rw [flipStep, if_neg h.pos.ne', if_pos rfl]⟩

/-- The ends are saddles. -/
theorem isSaddleAt_ends : m.IsSaddleAt x ∧ m.IsSaddleAt (x + (j : ZMod T)) := by
  constructor
  · simpa [IsSaddleAt, pageFrom] using h.first_saddle.1
  · simpa [IsSaddleAt, pageFrom, add_assoc] using h.last_saddle.1

/-- The event at each new step. -/
theorem events_flipPages {i : ℕ} :
    (IsBirth (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i))
        (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i + 1)) ↔
          m.IsBirthAt (x + (i : ZMod T))) ∧
      (IsDeath (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i))
        (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i + 1)) ↔
          m.IsDeathAt (x + (i : ZMod T))) ∧
      (IsSaddle (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i))
        (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i + 1)) ↔
          m.IsSaddleAt (x + (i : ZMod T))) := by
  have hnot : ∀ {t} {f g : Fin M → Fin M}, IsSaddle f g → m.IsSaddleAt t →
      (IsBirth f g ↔ m.IsBirthAt t) ∧ (IsDeath f g ↔ m.IsDeathAt t) ∧
        (IsSaddle f g ↔ m.IsSaddleAt t) := fun {t f g} hs hs' =>
    ⟨iff_of_false (fun b => absurd (b.1.symm.trans hs.1) (by norm_num))
        (fun b => not_isSaddleAt_of_isBirthAt b hs'),
      iff_of_false (fun b => absurd (b.1.symm.trans hs.1) (by norm_num))
        (fun b => not_isSaddleAt_of_isDeathAt b hs'), iff_of_true hs hs'⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h.flipStep_ends.1]
    refine hnot h.isSaddle_middle.1 ?_
    simpa [IsSaddleAt, pageFrom] using h.first_saddle.1
  by_cases hij : i = j
  · subst hij
    rw [h.flipStep_ends.2, show i + 1 + 1 = 1 + (i + 1) by omega]
    refine hnot h.isSaddle_middle.2 ?_
    simpa [IsSaddleAt, pageFrom, add_assoc] using h.last_saddle.1
  obtain ⟨hc, he⟩ := h.changed_flipPages hi hij
  rw [← changed_pageFrom] at hc he
  simpa [IsBirthAt, IsDeathAt, IsSaddleAt, pageFrom, add_assoc] using events_of_eqOn hc he

/-- The flip has one event at most at a step. -/
theorem isStep_flipPages {k : ℕ} (hk : k < T + (j + 1)) :
    IsStep (flipPages m p s₂ s₃ s₄ x j k) (flipPages m p s₂ s₃ s₄ x j (k + 1)) := by
  by_cases hex : ∃ i < T, flipStep m p s₃ s₄ x j i = k
  · obtain ⟨i, -, rfl⟩ := hex
    obtain ⟨e₁, e₂, e₃⟩ := h.events_flipPages (i := i)
    rcases m.step (x + (i : ZMod T)) with g | g | g | g
    · by_cases hi : i = 0 ∨ i = j
      · exfalso
        rcases hi with rfl | rfl
        · have := h.isSaddleAt_ends.1.1
          simp only [Nat.cast_zero, add_zero] at g
          simp [g] at this
        · have := h.isSaddleAt_ends.2.1
          simp [g] at this
      · rw [not_or] at hi
        exact .inl ((h.changed_flipPages (Nat.pos_of_ne_zero hi.1) hi.2).1.trans g)
    exacts [.inr (.inl (e₁.2 g)), .inr (.inr (.inl (e₂.2 g))), .inr (.inr (.inr (e₃.2 g)))]
  · exact .inl (h.flipPages_idle hk fun i hi e => hex ⟨i, hi, e⟩)

/-- A death of the flip is an old death of the same point. -/
theorem exists_death {k : ℕ} (hk : k < T + (j + 1)) {z : Fin M}
    (h₁ : flipPages m p s₂ s₃ s₄ x j k z ≠ z) (h₂ : flipPages m p s₂ s₃ s₄ x j (k + 1) z = z) :
    ∃ i < T, flipStep m p s₃ s₄ x j i = k ∧ m.mate (x + (i : ZMod T)) z ≠ z ∧
      m.mate (x + (i : ZMod T) + 1) z = z := by
  obtain ⟨hz, hd⟩ := (h.isStep_flipPages hk).isDeath h₁ h₂
  obtain ⟨i, hi, rfl⟩ : ∃ i < T, flipStep m p s₃ s₄ x j i = k := by
    by_contra hex
    simp [h.flipPages_idle hk fun i hi e => hex ⟨i, hi, e⟩] at hz
  refine ⟨i, hi, rfl, ?_⟩
  have hd' := h.events_flipPages.2.1.1 hd
  have hne : 0 < i ∧ i ≠ j := by
    refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩ <;> rintro rfl <;>
      refine not_isSaddleAt_of_isDeathAt hd' ?_
    · simpa [IsSaddleAt, pageFrom] using h.first_saddle.1
    · simpa [IsSaddleAt, pageFrom, add_assoc] using h.last_saddle.1
  obtain ⟨hc, he⟩ := h.changed_flipPages hne.1 hne.2
  obtain ⟨a, b⟩ := he z (hc ▸ hz)
  rw [a] at h₁
  rw [b] at h₂
  exact ⟨h₁, by simpa [pageFrom, add_assoc] using h₂⟩

/-- The chords of an old page are chords of the flip, but the middle one. -/
theorem exists_flipPages_eq {i : ℕ} (hi : i < T) (z : Fin M)
    (hz : ¬(0 < i ∧ i ≤ j ∧ (z = p ∨ z = s₃))) :
    ∃ k < T + (j + 1), flipPages m p s₂ s₃ s₄ x j k z = m.pageFrom x i z := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · exact ⟨0, by omega, by simp [flipPages]⟩
  rcases le_or_gt i j with hij | hji
  · simp only [hi₀, hij, true_and, not_or] at hz
    by_cases hB : z ∈ sideSet p s₃ s₄
    · exact ⟨i, by omega, by rw [flipPages_first hi₀ hij, Set.piecewise_eq_of_mem _ _ _ hB]⟩
    · exact ⟨i + (j + 1), by omega, by
        rw [flipPages_second hi₀ hij,
          Set.piecewise_eq_of_mem _ _ _ ((h.mem_side_iff hz.1 hz.2).2 hB)]⟩
  · exact ⟨i + (j + 1), by omega, by rw [flipPages_rest hji]⟩

/-- The page after the last is the first. -/
theorem flipPages_wrap :
    flipPages m p s₂ s₃ s₄ x j (T + (j + 1)) = flipPages m p s₂ s₃ s₄ x j 0 := by
  rw [flipPages_rest (by have := h.lt; omega), pageFrom_card, flipPages, if_pos rfl]

/-- The page after the page of a number. -/
theorem flipPages_val_add_one (t : ZMod (T + (j + 1))) :
    flipPages m p s₂ s₃ s₄ x j (t + 1).val = flipPages m p s₂ s₃ s₄ x j (t.val + 1) := by
  have : Fact (1 < T + (j + 1)) := ⟨by have := h.pos; omega⟩
  by_cases ht : t.val + 1 < T + (j + 1)
  · rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one]
  · have e : t.val + 1 = T + (j + 1) := by have := ZMod.val_lt t; omega
    have e' : t + 1 = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod (T + (j + 1))) e
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, ZMod.natCast_self] at this
    rw [e', ZMod.val_zero, e, h.flipPages_wrap]

/-- **The flipped movie.** -/
def flipMovie : Movie M (T + (j + 1)) where
  mate t := flipPages m p s₂ s₃ s₄ x j t.val
  involutive t := (h.isPage_flipPages _).involutive
  noncrossing t _ _ := (h.isPage_flipPages _).between
  step t := by
    rw [h.flipPages_val_add_one]
    exact h.isStep_flipPages (ZMod.val_lt t)
  exists_active z := by
    obtain ⟨t, ht⟩ := m.exists_active z
    obtain ⟨hi, e⟩ := exists_pageFrom x t
    by_cases hz : 0 < (t - x).val ∧ (t - x).val ≤ j ∧ (z = p ∨ z = s₃)
    · refine ⟨0, ?_⟩
      rw [ZMod.val_zero, flipPages, if_pos rfl]
      rcases hz.2.2 with rfl | rfl
      · exact Movie.mem_interior.1 h.mem_interior _
      · exact (h.first_saddle.1.2 _ (by rw [h.first_saddle.2.1]; simp)).1
    · obtain ⟨k, hk, e'⟩ := h.exists_flipPages_eq hi z hz
      refine ⟨(k : ZMod (T + (j + 1))), ?_⟩
      rw [ZMod.val_natCast_of_lt hk, e', pageFrom, e]
      exact ht
  stop_unique z t t' a b c d := by
    rw [h.flipPages_val_add_one] at b d
    obtain ⟨i, hi, e, a', b'⟩ := h.exists_death (ZMod.val_lt t) a b
    obtain ⟨i', hi', e', c', d'⟩ := h.exists_death (ZMod.val_lt t') c d
    have := congrArg ZMod.val (add_left_cancel (m.stop_unique z _ _ a' b' c' d'))
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hi'] at this
    exact ZMod.val_injective _ (by rw [← e, ← e', this])

/-- The place of an old step. -/
theorem val_flipIndex (t : ZMod T) :
    (flipIndex m p s₃ s₄ x j t).val = flipStep m p s₃ s₄ x j (t - x).val :=
  ZMod.val_natCast_of_lt (flipStep_lt h.lt (ZMod.val_lt _))

/-- Different steps have different places. -/
theorem flipIndex_injective : Injective (flipIndex m p s₃ s₄ x j) := fun t t' e => by
  have := congrArg ZMod.val e
  rw [h.val_flipIndex, h.val_flipIndex] at this
  exact sub_left_injective (ZMod.val_injective _ (flipStep_injective h.pos this))

/-- An event keeps its kind at its new place. -/
theorem events_flipMovie (t : ZMod T) :
    (h.flipMovie.IsBirthAt (flipIndex m p s₃ s₄ x j t) ↔ m.IsBirthAt t) ∧
      (h.flipMovie.IsDeathAt (flipIndex m p s₃ s₄ x j t) ↔ m.IsDeathAt t) ∧
        (h.flipMovie.IsSaddleAt (flipIndex m p s₃ s₄ x j t) ↔ m.IsSaddleAt t) := by
  have := h.events_flipPages (i := (t - x).val)
  rw [(exists_pageFrom x t).2] at this
  simpa only [IsBirthAt, IsDeathAt, IsSaddleAt, flipMovie, h.flipPages_val_add_one,
    h.val_flipIndex] using this

/-- Off the ends an event keeps its points. -/
theorem changedAt_flipMovie {t : ZMod T} (h₀ : (t - x).val ≠ 0) (h₁ : (t - x).val ≠ j) :
    h.flipMovie.changedAt (flipIndex m p s₃ s₄ x j t) = m.changedAt t := by
  have := (h.changed_flipPages (Nat.pos_of_ne_zero h₀) h₁).1
  rw [(exists_pageFrom x t).2] at this
  simpa only [changedAt, flipMovie, h.flipPages_val_add_one, h.val_flipIndex] using this

/-- A step with changed points is the place of an old one. -/
theorem exists_flipIndex {t : ZMod (T + (j + 1))} {z : Fin M}
    (hz : z ∈ h.flipMovie.changedAt t) : ∃ u, flipIndex m p s₃ s₄ x j u = t := by
  by_contra hex
  have := h.flipPages_idle (ZMod.val_lt t) fun i hi e => hex ⟨x + (i : ZMod T), ZMod.val_injective _
    (by rw [h.val_flipIndex, add_sub_cancel_left, ZMod.val_natCast_of_lt hi, e])⟩
  simp only [changedAt, flipMovie, h.flipPages_val_add_one, this] at hz
  simp at hz

/-- A birth or death is off the ends. -/
theorem ne_ends {t : ZMod T} (ht : m.IsBirthAt t ∨ m.IsDeathAt t) :
    (t - x).val ≠ 0 ∧ (t - x).val ≠ j := by
  have hs : ¬ m.IsSaddleAt t := ht.elim not_isSaddleAt_of_isBirthAt not_isSaddleAt_of_isDeathAt
  refine ⟨fun e => hs ?_, fun e => hs ?_⟩ <;> rw [← (exists_pageFrom x t).2, e]
  · simpa using h.isSaddleAt_ends.1
  · exact h.isSaddleAt_ends.2

/-- The births and deaths at their new places. -/
theorem birth_or_death_iff (t : ZMod (T + (j + 1))) :
    h.flipMovie.IsBirthAt t ∨ h.flipMovie.IsDeathAt t ↔
      ∃ u, (m.IsBirthAt u ∨ m.IsDeathAt u) ∧ flipIndex m p s₃ s₄ x j u = t := by
  constructor
  · intro ht
    obtain ⟨z, hz⟩ : (h.flipMovie.changedAt t).Nonempty := card_pos.1 <| by
      rcases ht with e | e <;> exact e.1 ▸ two_pos
    obtain ⟨u, rfl⟩ := h.exists_flipIndex hz
    exact ⟨u, ht.imp (h.events_flipMovie u).1.1 (h.events_flipMovie u).2.1.1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu.imp (h.events_flipMovie u).1.2 (h.events_flipMovie u).2.1.2

/-- The link keeps its vertices. -/
theorem linkPts_flipMovie : h.flipMovie.linkPts = m.linkPts := by
  ext z
  constructor
  · intro hz
    obtain ⟨t, h₀, h₁⟩ := (existsUnique_start hz).exists
    have hc : z ∈ h.flipMovie.changedAt t := mem_changed.2 fun e => h₁ (e ▸ h₀)
    rcases event_of_mem_changedAt hc with ⟨hb, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    · obtain ⟨u, rfl⟩ := h.exists_flipIndex hc
      have hb' := (h.events_flipMovie u).1.1 hb
      obtain ⟨g₀, g₁⟩ := h.ne_ends (.inl hb')
      rw [h.changedAt_flipMovie g₀ g₁] at hc
      exact mem_linkPts.2 ⟨u, hb'.2 z hc⟩
    · exact absurd h₀ e
    · exact absurd h₀ e
  · intro hz
    obtain ⟨t, h₀, h₁⟩ := (existsUnique_start hz).exists
    have hc : z ∈ m.changedAt t := mem_changed.2 fun e => h₁ (e ▸ h₀)
    rcases event_of_mem_changedAt hc with ⟨hb, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    · obtain ⟨g₀, g₁⟩ := h.ne_ends (.inl hb)
      rw [← h.changedAt_flipMovie g₀ g₁] at hc
      exact mem_linkPts.2 ⟨_, ((h.events_flipMovie t).1.2 hb).2 z hc⟩
    · exact absurd h₀ e
    · exact absurd h₀ e

/-- The saddles at their new places. -/
theorem saddles_flipMovie :
    h.flipMovie.saddles = m.saddles.image (flipIndex m p s₃ s₄ x j) := by
  ext t
  simp only [saddles, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro ht
    obtain ⟨z, hz⟩ : (h.flipMovie.changedAt t).Nonempty := card_pos.1 (ht.1 ▸ by norm_num)
    obtain ⟨u, rfl⟩ := h.exists_flipIndex hz
    exact ⟨u, (h.events_flipMovie u).2.2.1 ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (h.events_flipMovie u).2.2.2 hu

/-- **The flipped movie of a disc is a disc.** -/
theorem isDisc (hd : m.IsDisc) : h.flipMovie.IsDisc where
  connected a b := by
    have key : ∀ t y,
        Relation.EqvGen (fun a b => ∃ t, h.flipMovie.mate t a = b) y (m.mate t y) := by
      intro t y
      have hrel : ∀ k, k < T + (j + 1) → ∀ u, Relation.EqvGen
          (fun a b => ∃ t, h.flipMovie.mate t a = b) u (flipPages m p s₂ s₃ s₄ x j k u) :=
        fun k hk u => .rel _ _ ⟨(k : ZMod (T + (j + 1))), by
          simp only [flipMovie, ZMod.val_natCast_of_lt hk]⟩
      obtain ⟨hi, e⟩ := exists_pageFrom x t
      rw [show m.mate t y = m.pageFrom x (t - x).val y by rw [pageFrom, e]]
      by_cases hy : 0 < (t - x).val ∧ (t - x).val ≤ j ∧ (y = p ∨ y = s₃)
      · -- the middle chord is replaced by three
        have hT := h.lt
        have hj := h.pos
        have r₁ := hrel 0 (by omega) p
        have r₂ := hrel (1 + (j + 1)) (by omega) s₂
        have r₃ := hrel 0 (by omega) s₃
        rw [(h.beside_middle).2.2.2.1] at r₂
        simp only [flipPages, if_true, h.first] at r₁ r₃
        have hps : Relation.EqvGen (fun a b => ∃ t, h.flipMovie.mate t a = b) p s₃ :=
          (r₁.trans _ _ _ r₂).trans _ _ _ (.symm _ _ r₃)
        have hm := h.middle _ hy.1 hy.2.1
        rcases hy.2.2 with e₁ | e₁ <;> rw [e₁]
        · rw [hm]; exact hps
        · rw [show m.pageFrom x (t - x).val s₃ = p from hm ▸ (isPage_pageFrom x _).involutive p]
          exact .symm _ _ hps
      · obtain ⟨k, hk, e'⟩ := h.exists_flipPages_eq hi y hy
        exact e' ▸ hrel k hk y
    induction hd.connected a b with
    | rel y z hyz => obtain ⟨t, rfl⟩ := hyz; exact key t y
    | refl y => exact .refl _
    | symm y z _ ih => exact .symm _ _ ih
    | trans y z w _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂
  linkPts_nonempty := by
    rw [h.linkPts_flipMovie]
    exact hd.linkPts_nonempty
  eulerChar_eq := by
    have hb := h.flipMovie.card_linkPts
    rw [h.linkPts_flipMovie, m.card_linkPts] at hb
    have hs : h.flipMovie.saddles.card = m.saddles.card := by
      rw [h.saddles_flipMovie, card_image_of_injective _ h.flipIndex_injective]
    have h₁ := h.flipMovie.card_interior_add_card_linkPts
    rw [h.linkPts_flipMovie] at h₁
    have h₂ := m.card_interior_add_card_linkPts
    have := hd.eulerChar_eq
    unfold eulerChar at this ⊢
    omega

/-- The point stays interior. -/
theorem mem_interior_flipMovie : p ∈ h.flipMovie.interior := by
  rw [← not_not (a := p ∈ h.flipMovie.interior), notMem_interior_iff, h.linkPts_flipMovie,
    ← notMem_interior_iff, not_not]
  exact h.mem_interior

/-- **The point keeps two saddles**: the first new one and the one after the last chord. -/
theorem saddleSteps_flipMovie (hd : m.degree p = 3) : ∃ u : ZMod T,
    m.saddleSteps p = {x, x + (j : ZMod T), u} ∧ u ≠ x ∧ u ≠ x + (j : ZMod T) ∧
      h.flipMovie.saddleSteps p =
        {flipIndex m p s₃ s₄ x j x, flipIndex m p s₃ s₄ x j u} ∧
      h.flipMovie.mate (flipIndex m p s₃ s₄ x j x + 1) p = s₄ ∧
      h.flipMovie.mate (flipIndex m p s₃ s₄ x j u + 1) p = m.mate (u + 1) p := by
  have hj := h.pos
  have hT := h.lt
  have hne : x ≠ x + (j : ZMod T) := fun e => by
    have := congrArg ZMod.val (add_left_cancel (a := x) (b := 0) (by simpa using e))
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at this
    omega
  have hmem : ∀ {t}, m.IsSaddleAt t → p ∈ m.changedAt t → t ∈ m.saddleSteps p := fun a b =>
    mem_saddleSteps.2 ⟨a, b⟩
  have hp₀ : p ∈ m.changedAt x := by
    have := h.first_saddle.2.1
    rw [changed_pageFrom, Nat.cast_zero, add_zero] at this
    simp [this]
  have hp₁ : p ∈ m.changedAt (x + (j : ZMod T)) := by
    have := h.last_saddle.2.1
    rw [changed_pageFrom] at this
    simp [this]
  obtain ⟨u, hu⟩ := card_eq_one.1 (show (m.saddleSteps p \ {x, x + (j : ZMod T)}).card = 1 by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff, hmem h.isSaddleAt_ends.1 hp₀,
      hmem h.isSaddleAt_ends.2 hp₁]), card_pair hne]
    rw [show (m.saddleSteps p).card = 3 from hd])
  have hu' : u ∈ m.saddleSteps p ∧ u ∉ ({x, x + (j : ZMod T)} : Finset (ZMod T)) :=
    mem_sdiff.1 (hu ▸ mem_singleton_self u)
  simp only [mem_insert, mem_singleton, not_or] at hu'
  have hS : m.saddleSteps p = {x, x + (j : ZMod T), u} := by
    ext t
    have := congrArg (t ∈ ·) hu
    simp only [mem_sdiff, mem_insert, mem_singleton, eq_iff_iff] at this
    simp only [mem_insert, mem_singleton]
    by_cases e₁ : t = x
    · simp [e₁, hmem h.isSaddleAt_ends.1 hp₀]
    by_cases e₂ : t = x + (j : ZMod T)
    · simp [e₂, hmem h.isSaddleAt_ends.2 hp₁]
    simp only [e₁, e₂, or_self, not_false_eq_true, and_true, false_or] at this ⊢
    exact this
  have hval : ∀ {t}, t ≠ x → t ≠ x + (j : ZMod T) → (t - x).val ≠ 0 ∧ (t - x).val ≠ j :=
    fun {t} a b => ⟨fun e => a (by rw [← (exists_pageFrom x t).2, e]; simp),
      fun e => b (by rw [← (exists_pageFrom x t).2, e])⟩
  obtain ⟨g₀, g₁⟩ := hval hu'.2.1 hu'.2.2
  have ex : flipStep m p s₃ s₄ x j (x - x).val = j := by
    rw [sub_self, ZMod.val_zero, h.flipStep_ends.1]
  refine ⟨u, hS, hu'.2.1, hu'.2.2, ?_, ?_, ?_⟩
  · ext t
    simp only [mem_saddleSteps, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨w, rfl⟩ := h.exists_flipIndex hc
      by_cases e₁ : w = x
      · exact .inl (by rw [e₁])
      by_cases e₂ : w = x + (j : ZMod T)
      · exfalso
        subst e₂
        have hj' : (x + (j : ZMod T) - x).val = j := by
          rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
        simp only [changedAt, flipMovie, h.flipPages_val_add_one, h.val_flipIndex, hj',
          h.flipStep_ends.2, show j + 1 + 1 = 1 + (j + 1) by omega, h.changed_middle.2] at hc
        have hn := h.nodup_corners
        simp at hn hc
        tauto
      obtain ⟨b₀, b₁⟩ := hval e₁ e₂
      rw [h.changedAt_flipMovie b₀ b₁] at hc
      have : w ∈ m.saddleSteps p := hmem ((h.events_flipMovie w).2.2.1 hs) hc
      simp only [hS, mem_insert, mem_singleton, e₁, e₂, false_or] at this
      exact .inr (by rw [this])
    · rintro (rfl | rfl)
      · refine ⟨(h.events_flipMovie x).2.2.2 h.isSaddleAt_ends.1, ?_⟩
        simp only [changedAt, flipMovie, h.flipPages_val_add_one, h.val_flipIndex, ex,
          h.changed_middle.1]
        simp
      · rw [h.changedAt_flipMovie g₀ g₁]
        exact ⟨(h.events_flipMovie u).2.2.2 (mem_saddleSteps.1 hu'.1).1,
          (mem_saddleSteps.1 hu'.1).2⟩
  · simp only [flipMovie, h.flipPages_val_add_one, h.val_flipIndex, ex, flipPages_middle,
      (h.flipMiddle_eq (z := p)).1]
  · have := ((h.changed_flipPages (Nat.pos_of_ne_zero g₀) g₁).2 p (by
      rw [(exists_pageFrom x u).2]; exact (mem_saddleSteps.1 hu'.1).2)).2
    simp only [flipMovie, h.flipPages_val_add_one, h.val_flipIndex, this, pageFrom,
      Nat.cast_add, Nat.cast_one, ← add_assoc, (exists_pageFrom x u).2]

/-- **The grid of a flip.** -/
theorem exists_grid {n : ℕ} [NeZero n] {G : Diagram n} (c : GridChart G m) :
    ∃ G₁ G₂ : Diagram n, G.IsCyclicPermutation G₁ ∧ CommutesWithin (n * n / 4) G₁ G₂ ∧
      IsGridOf G₂ h.flipMovie := by
  obtain ⟨G₁, G₂, hG₁, hG₂, c', -⟩ := c.exists_partitionRows (ρ := flipIndex m p s₃ s₄ x j)
    (h.flipIndex_injective.injOn) h.linkPts_flipMovie h.birth_or_death_iff
    (fun t ht => h.changedAt_flipMovie (h.ne_ends ht).1 (h.ne_ends ht).2) x 0
    (a := ((min p s₃ : Fin M) : ℕ)) (b := ((max p s₃ : Fin M) : ℕ))
    (side := min p s₃ < s₂ ∧ s₂ < max p s₃) fun t t' ht ht' hlt hgt => by
      rw [sub_zero, sub_zero, h.val_flipIndex, h.val_flipIndex] at hgt
      obtain ⟨a₀, a₁⟩ := h.ne_ends ht
      obtain ⟨b₀, b₁⟩ := h.ne_ends ht'
      simp only [flipStep, a₀, a₁, b₀, b₁, if_false] at hgt
      have hev : ∀ {u : ZMod T}, m.IsBirthAt u ∨ m.IsDeathAt u → ∃ z, z ∈ m.changedAt u :=
        fun hu => card_pos.1 (by rcases hu with e | e <;> exact e.1 ▸ two_pos)
      split_ifs at hgt with gB gA gA <;> try omega
      obtain ⟨hij', hB⟩ := gB
      have hA := ((h.event_side (i := (t - x).val) (by omega) (by omega)).resolve_left
        fun g => gA ⟨by omega, g⟩)
      rw [(exists_pageFrom x t).2] at hA
      rw [(exists_pageFrom x t').2] at hB
      have hin : ∀ z, z ≠ p → z ≠ s₃ → (InBlock ((min p s₃ : Fin M) : ℕ)
          ((max p s₃ : Fin M) : ℕ) z ↔ min p s₃ < z ∧ z < max p s₃) := fun z z₁ z₂ => by
        have : z ≠ min p s₃ := by rcases min_choice p s₃ with e | e <;> rw [e] <;> assumption
        rw [InBlock, ← Fin.le_def, ← Fin.lt_def]
        exact and_congr_left fun _ => ⟨fun g => lt_of_le_of_ne g this.symm, le_of_lt⟩
      have hsep := h.sep
      simp only [sideSet, Set.mem_ofPred_eq, not_and] at hsep
      have hsep' := hsep h.ne_point.1 h.ne₂₃
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · exact (hin z (hA z hz).1 (hA z hz).2.1).trans (hA z hz).2.2
      · exact ((hin z (hB z hz).1 (hB z hz).2.1).trans (hB z hz).2.2).trans
          (not_iff.1 hsep').symm
  exact ⟨G₁, G₂, hG₁, hG₂, ⟨c'⟩⟩

end IsFlippable

variable [NeZero T] {p : Fin M}

/-- **An interior point with three saddles can be flipped**: one of its three chords separates the
other two partners, and it is taken as the middle one. -/
theorem exists_isFlippable (hp : p ∈ m.interior) (hd : m.degree p = 3) :
    ∃ (s₂ s₃ s₄ : Fin M) (x : ZMod T) (j : ℕ), m.IsFlippable p s₂ s₃ s₄ x j ∧
      ∀ u ∈ m.saddleSteps p, u ≠ x → u ≠ x + (j : ZMod T) → m.mate (u + 1) p = s₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := card_eq_three.1 hd
  -- the two other steps in the order of time after the first
  obtain ⟨b, c, hlt, hb₀, hS⟩ : ∃ b c : ZMod T, (b - a).val < (c - a).val ∧ 0 < (b - a).val ∧
      m.saddleSteps p = {a, b, c} := by
    have pos : ∀ {u}, a ≠ u → 0 < (u - a).val := fun {u} g => by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
      exact g.symm
    rcases lt_or_gt_of_ne (fun e => hbc (sub_left_injective (ZMod.val_injective T e)) :
        (b - a).val ≠ (c - a).val) with g | g
    · exact ⟨b, c, g, pos hab, hS⟩
    · exact ⟨c, b, g, pos hac, by rw [hS, pair_comm b c]⟩
  set k := (b - a).val with hk
  set l := (c - a).val - (b - a).val with hl
  have hcT : (c - a).val < T := ZMod.val_lt _
  have eb : a + (k : ZMod T) = b := by rw [hk, ZMod.natCast_zmod_val, add_sub_cancel]
  have ec : b + (l : ZMod T) = c := by
    rw [hl, Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  have ea : c + ((T - k - l : ℕ) : ZMod T) = a := by
    rw [← ec, ← eb, add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add,
      show k + (l + (T - k - l)) = T by omega, ZMod.natCast_self, add_zero]
  -- no change between the offsets
  have hoff : ∀ d : ℕ, d < T → p ∈ m.changedAt (a + (d : ZMod T)) → d = 0 ∨ d = k ∨ d = k + l := by
    intro d hdT hc
    rw [← mem_saddleSteps_of_interior hp, hS] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with e | e | e
    · left
      have := congrArg ZMod.val (add_left_cancel (a := a) (b := (d : ZMod T)) (c := 0)
        (by simpa using e))
      rwa [ZMod.val_natCast_of_lt hdT, ZMod.val_zero] at this
    · right; left
      have := congrArg ZMod.val (add_left_cancel (a := a) (e.trans eb.symm))
      rwa [ZMod.val_natCast_of_lt hdT, ZMod.val_natCast_of_lt (by omega)] at this
    · right; right
      have := congrArg ZMod.val (add_left_cancel (a := a) (b := (d : ZMod T))
        (c := ((k + l : ℕ) : ZMod T)) (by rw [e, Nat.cast_add, ← add_assoc, eb, ec]))
      rwa [ZMod.val_natCast_of_lt hdT, ZMod.val_natCast_of_lt (by omega)] at this
  have hchange : ∀ u ∈ ({a, b, c} : Finset (ZMod T)), m.mate u p ≠ m.mate (u + 1) p :=
    fun u hu => mem_changed.1 (mem_saddleSteps.1 (hS ▸ hu)).2
  have va : ∀ i, 0 < i → i ≤ k → m.mate (a + (i : ZMod T)) p = m.mate (a + 1) p :=
    fun i hi hik => mate_add_eq (fun d hd₁ hd₂ hc => by
      rcases hoff d (by omega) hc with e | e | e <;> omega) hi hik
  have vb : ∀ i, 0 < i → i ≤ l → m.mate (b + (i : ZMod T)) p = m.mate (b + 1) p :=
    fun i hi hik => mate_add_eq (fun d hd₁ hd₂ hc => by
      rw [← eb, add_assoc, ← Nat.cast_add] at hc
      rcases hoff (k + d) (by omega) hc with e | e | e <;> omega) hi hik
  have vc : ∀ i, 0 < i → i ≤ T - k - l → m.mate (c + (i : ZMod T)) p = m.mate (c + 1) p :=
    fun i hi hik => mate_add_eq (fun d hd₁ hd₂ hc => by
      rw [← ec, ← eb, add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add] at hc
      rcases hoff (k + (l + d)) (by omega) hc with e | e | e <;> omega) hi hik
  have wb : m.mate b p = m.mate (a + 1) p := by rw [← eb, va k (by omega) le_rfl]
  have wc : m.mate c p = m.mate (b + 1) p := by rw [← ec, vb l (by omega) le_rfl]
  have wa : m.mate a p = m.mate (c + 1) p := by
    conv_lhs => rw [← ea]
    exact vc _ (by omega) le_rfl
  set u := m.mate (a + 1) p
  set v := m.mate (b + 1) p
  set w := m.mate (c + 1) p
  have huv : u ≠ v := wb ▸ hchange b (by simp)
  have hvw : v ≠ w := wc ▸ hchange c (by simp)
  have hwu : w ≠ u := wa ▸ hchange a (by simp)
  have hu : u ≠ p := Movie.mem_interior.1 hp _
  have hv : v ≠ p := Movie.mem_interior.1 hp _
  have hw : w ≠ p := Movie.mem_interior.1 hp _
  have hmid : w ∉ sideSet p u v ∨ u ∉ sideSet p v w ∨ v ∉ sideSet p w u := by
    simp only [sideSet, Set.mem_ofPred_eq, ne_eq, Fin.ext_iff, Fin.lt_def, Fin.coe_min,
      Fin.coe_max] at huv hvw hwu hu hv hw ⊢
    omega
  have build : ∀ (x y z : ZMod T) (i : ℕ), 0 < i → i + 1 < T → x + (i : ZMod T) = y →
      (∀ q, 0 < q → q ≤ i → m.mate (x + (q : ZMod T)) p = m.mate (x + 1) p) →
      m.mate x p = m.mate (z + 1) p → ({x, y, z} : Finset (ZMod T)) = {a, b, c} →
      m.mate (z + 1) p ≠ m.mate (x + 1) p → m.mate (x + 1) p ≠ m.mate (y + 1) p →
      m.mate (z + 1) p ∉ sideSet p (m.mate (x + 1) p) (m.mate (y + 1) p) →
      ∃ (s₂ s₃ s₄ : Fin M) (x : ZMod T) (j : ℕ), m.IsFlippable p s₂ s₃ s₄ x j ∧
        ∀ u ∈ m.saddleSteps p, u ≠ x → u ≠ x + (j : ZMod T) → m.mate (u + 1) p = s₂ :=
    fun x y z i hi hiT hy hmid₁ hx hset n₁ n₂ hsep =>
    ⟨_, _, _, x, i, ⟨hi, hiT, hp, by simpa [pageFrom] using hx,
      fun q hq hqi => hmid₁ q hq hqi, by simp [pageFrom, ← hy, add_assoc], n₁, n₂, hsep⟩,
      fun t ht t₁ t₂ => by
        rw [hS, ← hset] at ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with e | e | e
        exacts [absurd e t₁, absurd (e.trans hy.symm) t₂, by rw [e]]⟩
  rcases hmid with g | g | g
  · exact build a b c k (by omega) (by omega) eb va wa rfl hwu huv g
  · exact build b c a l (by omega) (by omega) ec vb wb
      (by ext; simp only [mem_insert, mem_singleton]; tauto) huv hvw g
  · exact build c a b (T - k - l) (by omega) (by omega) ea vc wc
      (by ext; simp only [mem_insert, mem_singleton]; tauto) hvw hwu g

/-- **The flip step.** A disc movie with an interior point with three saddles and at most one
chord to the link has the same points as one in which the point has two saddles, again at most one
chord to the link, and whose grids are reached by a cyclic permutation and commutations. -/
theorem IsDisc.exists_flip (hm : m.IsDisc) (hp : p ∈ m.interior) (hd : m.degree p = 3)
    (hL : (linkSteps m p).card ≤ 1) :
    ∃ (T₂ : ℕ) (_ : NeZero T₂) (m₂ : Movie M T₂), m₂.IsDisc ∧ p ∈ m₂.interior ∧
      m₂.degree p = 2 ∧ (linkSteps m₂ p).card ≤ 1 ∧
      ∀ {n : ℕ} [NeZero n] (G : Diagram n), IsGridOf G m → ∃ G₁ G₂ : Diagram n,
        G.IsCyclicPermutation G₁ ∧ CommutesWithin (n * n / 4) G₁ G₂ ∧ IsGridOf G₂ m₂ := by
  obtain ⟨s₂, s₃, s₄, x, j, h, hw⟩ := exists_isFlippable hp hd
  obtain ⟨u, hS, hux, huy, hS₂, e₁, e₂⟩ := h.saddleSteps_flipMovie hd
  have hne : flipIndex m p s₃ s₄ x j x ≠ flipIndex m p s₃ s₄ x j u := fun e =>
    hux (h.flipIndex_injective e).symm
  refine ⟨T + (j + 1), inferInstance, h.flipMovie, h.isDisc hm, h.mem_interior_flipMovie,
    by rw [degree, hS₂, card_pair hne], ?_, fun G ⟨c⟩ => h.exists_grid c⟩
  refine le_trans ?_ hL
  -- the new chords to `s₄` and `s₂` are those after the last two old saddles
  refine card_le_card_of_injOn
    (fun t => if t = flipIndex m p s₃ s₄ x j x then x + (j : ZMod T) else u) (fun t ht => ?_) ?_
  · simp only [linkSteps, coe_filter, Set.mem_ofPred_eq, hS₂, mem_insert, mem_singleton,
      h.linkPts_flipMovie] at ht ⊢
    rw [hS]
    obtain ⟨rfl | rfl, ht⟩ := ht
    · rw [if_pos rfl]
      rw [e₁] at ht
      refine ⟨by simp, ?_⟩
      rw [← h.last] at ht
      simpa [pageFrom, add_assoc] using ht
    · rw [if_neg hne.symm]
      rw [e₂] at ht
      exact ⟨by simp, ht⟩
  · intro t ht t' ht' e
    simp only [linkSteps, coe_filter, Set.mem_ofPred_eq, hS₂, mem_insert, mem_singleton] at ht ht'
    rcases ht.1 with rfl | rfl <;> rcases ht'.1 with rfl | rfl <;>
      simp [hne.symm] at e ⊢
    · exact absurd e.symm huy
    · exact absurd e huy

end LowDimensionalTopology.Movie
