/-
The grid moves of the removal of a pair.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Gather
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Remove
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.MergeRows

/-!
# The grid moves of the removal of a pair

Two vertices `p` and `u` of the link of a movie have their one saddle at the same page `t` and are
joined just before or just after it; `v` is the other partner of `p` and `y` that of `u`.  In a grid
of the movie the three rows of their births and deaths come together at the saddle by commutations,
and two destabilisations leave one row, of `v` and `y`: a grid of the movie without `p` and `u`.

## Main results

* `LowDimensionalTopology.Movie.GridChart.exists_remove`
* `LowDimensionalTopology.Movie.IsPair.exists_grid_remove`
* `LowDimensionalTopology.Movie.IsDisc.exists_step_remove`

This file contains auxiliary lemmas only.
-/

open Finset Function Grid Grid.Diagram

namespace LowDimensionalTopology.Movie

variable {M T M' N : ℕ} [NeZero T] {m : Movie M T} {G : Diagram (N + 1 + 1)} {t : ZMod T}

omit [NeZero T] in
/-- A point is inactive after erasing when it, or its partner, is erased or it was inactive. -/
theorem erasePage_eq_self {S : Finset (Fin M)} {f : Fin M → Fin M} {q : Fin M} :
    erasePage S f q = q ↔ (q ∈ S ∨ f q ∈ S) ∨ f q = q := by
  unfold erasePage
  split_ifs with h <;> simp [h]

/-- The removal of `p` and `u`, from the three rows `A`, `B`, `C` of their events: the first two
of `p`, the last of `u` and `y`. -/
theorem GridChart.exists_remove (c : GridChart G m) {p u v y : Fin M}
    (hpu : u ≠ p) (hyv : y ≠ v) (hp : p ∈ m.linkPts) (hu : u ∈ m.linkPts) {A B C : Fin (N + 1 + 1)}
    (ht : m.IsSaddleAt t)
    (hoA : (c.row A - c.start).val < (t - c.start).val)
    (hoB : (t - c.start).val < (c.row B - c.start).val)
    (hpA : p ∈ m.changedAt (c.row A)) (hpB : p ∈ m.changedAt (c.row B))
    (hAB : ∀ z, z ∈ m.changedAt (c.row A) ∨ z ∈ m.changedAt (c.row B) → z = p ∨ z = u ∨ z = v)
    (hnot₂ : ∀ z, z ∈ m.changedAt (c.row A) → z ∈ m.changedAt (c.row B) → z = p)
    (huAB : u ∈ m.changedAt (c.row A) ∨ u ∈ m.changedAt (c.row B))
    (huC : u ∈ m.changedAt (c.row C)) (hyC : y ∈ m.changedAt (c.row C))
    (hCuy : ∀ z ∈ m.changedAt (c.row C), z = u ∨ z = y)
    (hpC : p ∉ m.changedAt (c.row C))
    (hrest : ∀ r, r ≠ A → r ≠ B → r ≠ C → p ∉ m.changedAt (c.row r) ∧ u ∉ m.changedAt (c.row r))
    (hpage : ∀ r, r = A ∨ r = B ∨ r = C → ∀ w, ((c.row r - c.start).val < (w - c.start).val ∧
        (w - c.start).val ≤ (t - c.start).val) ∨ ((t - c.start).val < (w - c.start).val ∧
        (w - c.start).val ≤ (c.row r - c.start).val) → IsPresent m (c.row r) w)
    {m' : Movie M' T} {e : Fin M' → Fin M} (he : StrictMono e)
    (hL : ∀ r, e r ∈ m.linkPts ∧ e r ≠ p ∧ e r ≠ u ↔ r ∈ m'.linkPts)
    (hsurj : ∀ r, r ≠ p → r ≠ u → ∃ r', e r' = r)
    (hev : ∀ x, m'.IsBirthAt x ∨ m'.IsDeathAt x ↔ x = t ∨
      ((m.IsBirthAt x ∨ m.IsDeathAt x) ∧ p ∉ m.changedAt x ∧ u ∉ m.changedAt x))
    (hkeep : ∀ x, (m.IsBirthAt x ∨ m.IsDeathAt x) → p ∉ m.changedAt x → u ∉ m.changedAt x →
      ∀ r, e r ∈ m.changedAt x → r ∈ m'.changedAt x)
    (hnew : ∀ r, e r = v ∨ e r = y → r ∈ m'.changedAt t) :
    ∃ G' : Diagram N, IsGridOf G' m' ∧
      GridMoves.MovesWithin (N + 1 + 1) ((N + 1 + 1) * (N + 1 + 1)) 0 2 G G' := by
  classical
  set ot := (t - c.start).val with hot
  have hne : A ≠ B ∧ A ≠ C ∧ B ≠ C :=
    ⟨fun h => by subst h; omega, fun h => hpC (h ▸ hpA), fun h => hpC (h ▸ hpB)⟩
  have hoC : (c.row C - c.start).val ≠ ot := fun h => by
    have h' : c.row C = t := sub_left_inj.1 (ZMod.val_injective T h)
    rcases (c.exists_row t).1 ⟨C, h'⟩ with g | g
    · exact not_isSaddleAt_of_isBirthAt g ht
    · exact not_isSaddleAt_of_isDeathAt g ht
  let rank : Fin (N + 1 + 1) → ℕ := fun r => if r = A then 1 else if r = B then 2
    else if (c.row C - c.start).val < ot then 0 else 3
  have rA : rank A = 1 := if_pos rfl
  have rB : rank B = 2 := by simp [rank, hne.1.symm]
  have rC : rank C = if (c.row C - c.start).val < ot then 0 else 3 := by
    simp [rank, hne.2.1.symm, hne.2.2.symm]
  have hrC : ((c.row C - c.start).val < ot ∧ rank C = 0) ∨
      (ot < (c.row C - c.start).val ∧ rank C = 3) := by
    rw [rC]
    split_ifs <;> omega
  obtain ⟨key, ρ, hS, hO, hpos, hcomm⟩ := c.exists_gather_at t ht {A, B, C} rank
    (by simp only [mem_insert, mem_singleton]; rintro r (rfl | rfl | rfl) <;> omega)
    (by
      intro r hr r' hr' h
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr hr'
      rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;>
        first | rfl | omega)
    (by
      simp only [mem_insert, mem_singleton]
      rintro r (rfl | rfl | rfl) r' (rfl | rfl | rfl) h h' <;> omega)
    (by simpa only [mem_insert, mem_singleton] using hpage)
    (by
      simp only [mem_insert, mem_singleton]
      intro r hr r' hne' hsame h
      by_cases hr' : r' = A ∨ r' = B ∨ r' = C
      · rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl
        all_goals
          first
            | exact hne' rfl
            | exact hpC (h ▸ hpA)
            | exact hpC (h ▸ hpB)
            | exact hpC (h.symm ▸ hpA)
            | exact hpC (h.symm ▸ hpB)
            | skip
        all_goals
          rcases huAB with g | g
          · exact hpu (hnot₂ u g (h ▸ g))
          · exact hpu (hnot₂ u (h ▸ g) g)
      · simp only [not_or] at hr'
        obtain ⟨h₁, h₂⟩ := hrest r' hr'.1 hr'.2.1 hr'.2.2
        rcases hr with rfl | rfl | rfl
        · exact h₁ (h ▸ hpA)
        · exact h₁ (h ▸ hpB)
        · exact h₂ (h ▸ huC))
  have kA : key A = 4 * ot + 1 := rA ▸ hS A (by simp)
  have kB : key B = 4 * ot + 2 := rB ▸ hS B (by simp)
  have kC : key C = 4 * ot + rank C := hS C (by simp)
  have hnext : ∀ a b, key b = key a + 1 → (ρ b : ℕ) = ρ a + 1 := fun a b h => by
    have h₁ : ρ a < ρ b := (hpos a b).2 (by omega)
    rw [Fin.lt_def] at h₁
    by_contra g
    have hlt : (ρ a : ℕ) + 1 < N + 1 + 1 := by have := (ρ b).isLt; omega
    obtain ⟨z, hz⟩ := ρ.surjective ⟨_, hlt⟩
    have e₁ : key a < key z := (hpos a z).1 (by rw [hz, Fin.lt_def]; simp)
    have e₂ : key z < key b := (hpos z b).1 (by rw [hz, Fin.lt_def]; simp only; omega)
    omega
  have hBA : (ρ B : ℕ) = ρ A + 1 := hnext A B (by omega)
  obtain ⟨low, hd⟩ : ∃ low, ((ρ C : ℕ) + 1 = ρ A ∧ low = (ρ C : ℕ)) ∨
      ((ρ C : ℕ) = ρ A + 2 ∧ low = (ρ A : ℕ)) := by
    rcases hrC with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨_, .inl ⟨(hnext C A (by omega)).symm, rfl⟩⟩
    · exact ⟨_, .inr ⟨by rw [hnext B C (by omega), hBA], rfl⟩⟩
  obtain ⟨i, hi⟩ := (c.exists_col p).2 hp
  obtain ⟨iu, hiu⟩ := (c.exists_col u).2 hu
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := iu) (y := i) fun g => hpu (by
    rw [← hiu, g, hi])
  have hcol : ∀ a, c.col (i.succAbove a) = u → a = k := fun a g =>
    Fin.succAbove_right_injective (c.strictMono_col.injective (g.trans hiu.symm))
  have hthree : ∀ z, (low ≤ ρ z ∧ (ρ z : ℕ) ≤ low + 2) ↔ (z = A ∨ z = B ∨ z = C) := fun z => by
    constructor
    · intro g
      by_contra g'
      simp only [not_or] at g'
      have e₁ : (ρ z : ℕ) ≠ ρ A := fun e => g'.1 (ρ.injective (Fin.ext e))
      have e₂ : (ρ z : ℕ) ≠ ρ B := fun e => g'.2.1 (ρ.injective (Fin.ext e))
      have e₃ : (ρ z : ℕ) ≠ ρ C := fun e => g'.2.2 (ρ.injective (Fin.ext e))
      omega
    · rintro (rfl | rfl | rfl) <;> omega
  have hrow : ∀ r, (G.O i = r ∨ G.X i = r) → p ∈ m.changedAt (c.row r) := by
    rintro r (rfl | rfl)
    exacts [hi ▸ c.col_mem_O i, hi ▸ c.col_mem_X i]
  have hrowu : ∀ r, (G.O (i.succAbove k) = r ∨ G.X (i.succAbove k) = r) →
      u ∈ m.changedAt (c.row r) := by
    rintro r (rfl | rfl)
    exacts [hiu ▸ c.col_mem_O _, hiu ▸ c.col_mem_X _]
  have hp₂ : ∀ r, p ∈ m.changedAt (c.row r) → r = A ∨ r = B := fun r g => by
    by_contra g'
    simp only [not_or] at g'
    exact (hrest r g'.1 g'.2 fun e => hpC (e ▸ g)).1 g
  have hu₂ : ∀ r, u ∈ m.changedAt (c.row r) → r = A ∨ r = B ∨ r = C := fun r g => by
    by_contra g'
    simp only [not_or] at g'
    exact (hrest r g'.1 g'.2.1 g'.2.2).2 g
  have hi' : (G.O i = A ∧ G.X i = B) ∨ (G.O i = B ∧ G.X i = A) := by
    rcases hp₂ _ (hrow _ (.inl rfl)) with g | g <;> rcases hp₂ _ (hrow _ (.inr rfl)) with g' | g'
    · exact absurd (g.trans g'.symm) (G.O_ne_X i)
    · exact .inl ⟨g, g'⟩
    · exact .inr ⟨g, g'⟩
    · exact absurd (g.trans g'.symm) (G.O_ne_X i)
  have hk' : ((G.O (i.succAbove k) = A ∨ G.O (i.succAbove k) = B) ∧ G.X (i.succAbove k) = C) ∨
      (G.O (i.succAbove k) = C ∧ (G.X (i.succAbove k) = A ∨ G.X (i.succAbove k) = B)) := by
    have hno : ¬ (u ∈ m.changedAt (c.row A) ∧ u ∈ m.changedAt (c.row B)) := fun g =>
      hpu (hnot₂ u g.1 g.2)
    have hO := hrowu _ (.inl rfl)
    have hX := hrowu _ (.inr rfl)
    rcases hu₂ _ hO with g | g | g <;> rcases hu₂ _ hX with g' | g' | g'
    · exact absurd (g.trans g'.symm) (G.O_ne_X _)
    · exact absurd ⟨g ▸ hO, g' ▸ hX⟩ hno
    · exact .inl ⟨.inl g, g'⟩
    · exact absurd ⟨g' ▸ hX, g ▸ hO⟩ hno
    · exact absurd (g.trans g'.symm) (G.O_ne_X _)
    · exact .inl ⟨.inr g, g'⟩
    · exact .inr ⟨g, .inl g'⟩
    · exact .inr ⟨g, .inr g'⟩
    · exact absurd (g.trans g'.symm) (G.O_ne_X _)
  obtain ⟨G', hmoves, hlow, hG'⟩ := GridMoves.exists_merge_three (GridMoves.relabelRows G ρ) i k
    (a := ρ A) (d := ρ C) hd
    (by
      rcases hi' with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
        simp only [GridMoves.relabelRows, Equiv.Perm.coe_mul, Function.comp_apply, g, g',
          true_and, and_true] <;> omega)
    (by
      rcases hk' with ⟨g | g, g'⟩ | ⟨g, g' | g'⟩ <;>
        simp only [GridMoves.relabelRows, Equiv.Perm.coe_mul, Function.comp_apply, g, g', true_and,
          and_true, true_or, or_true] <;> omega)
    (fun b hbi hbk h₁ h₂ h₃ h₄ => by
      have hO : G.O b = A ∨ G.O b = B ∨ G.O b = C := (hthree _).1 ⟨h₁, h₂⟩
      have hX : G.X b = A ∨ G.X b = B ∨ G.X b = C := (hthree _).1 ⟨h₃, h₄⟩
      have hnp : c.col b ≠ p := fun g => hbi (c.strictMono_col.injective (g.trans hi.symm))
      have hnu : c.col b ≠ u := fun g => hbk (c.strictMono_col.injective (g.trans hiu.symm))
      have hC' : c.col b ∈ m.changedAt (c.row C) → c.col b = y := fun g =>
        (hCuy _ g).resolve_left hnu
      have hAB' : c.col b ∈ m.changedAt (c.row A) ∨ c.col b ∈ m.changedAt (c.row B) →
          c.col b = v := fun g => ((hAB _ g).resolve_left hnp).resolve_left hnu
      have mO := c.col_mem_O b
      have mX := c.col_mem_X b
      rcases hO with g | g | g <;> rcases hX with g' | g' | g' <;> rw [g] at mO <;> rw [g'] at mX
      · exact G.O_ne_X b (g.trans g'.symm)
      · exact hnp (hnot₂ _ mO mX)
      · exact hyv ((hC' mX).symm.trans (hAB' (.inl mO)))
      · exact hnp (hnot₂ _ mX mO)
      · exact G.O_ne_X b (g.trans g'.symm)
      · exact hyv ((hC' mX).symm.trans (hAB' (.inr mO)))
      · exact hyv ((hC' mO).symm.trans (hAB' (.inl mX)))
      · exact hyv ((hC' mO).symm.trans (hAB' (.inr mX)))
      · exact G.O_ne_X b (g.trans g'.symm))
  -- the rows of the new diagram
  have hside : ∀ z, z ≠ A → z ≠ B → z ≠ C → (((ρ z : ℕ) < low ∧
      (c.row z - c.start).val < ot) ∨ (low + 2 < (ρ z : ℕ) ∧ ot < (c.row z - c.start).val)) :=
    fun z h₁ h₂ h₃ => by
    obtain ⟨kz, oz⟩ := hO z (by simp [h₁, h₂, h₃])
    have hz := (hthree z).not.2 (by simp [h₁, h₂, h₃])
    have e₁ := hpos z A
    have e₂ := hpos A z
    rw [Fin.lt_def] at e₁ e₂
    omega
  let up : Fin N → Fin (N + 1 + 1) := fun r =>
    if h : (r : ℕ) < low then ⟨r, by omega⟩ else ⟨(r : ℕ) + 2, by omega⟩
  let row : Fin N → ZMod T := fun r => if (r : ℕ) = low then t else c.row (ρ.symm (up r))
  have hup : ∀ r : Fin N, (r : ℕ) ≠ low → ∃ z, z ≠ A ∧ z ≠ B ∧ z ≠ C ∧ row r = c.row z ∧
      (ρ z : ℕ) = if (r : ℕ) < low then (r : ℕ) else (r : ℕ) + 2 := fun r hr => by
    have hv : (up r : ℕ) = if (r : ℕ) < low then (r : ℕ) else (r : ℕ) + 2 := by
      simp only [up]; split_ifs <;> rfl
    refine ⟨ρ.symm (up r), ?_, ?_, ?_, if_neg hr, by rw [Equiv.apply_symm_apply, hv]⟩
    all_goals
      intro g
      have := (hthree (ρ.symm (up r))).2
        (by first | exact .inl g | exact .inr (.inl g) | exact .inr (.inr g))
      rw [Equiv.apply_symm_apply, hv] at this
      split_ifs at this <;> omega
  have hdown : ∀ (z : Fin (N + 1 + 1)) (r : Fin N),
      ((r : ℕ) = if (ρ z : ℕ) ≤ low then (ρ z : ℕ) else if (ρ z : ℕ) ≤ low + 2 then low
        else (ρ z : ℕ) - 2) →
      ((z = A ∨ z = B ∨ z = C) ∧ row r = t) ∨
        ((z ≠ A ∧ z ≠ B ∧ z ≠ C) ∧ row r = c.row z) := fun z r hr => by
    by_cases g : z = A ∨ z = B ∨ z = C
    · have := (hthree z).2 g
      exact .inl ⟨g, if_pos (by split_ifs at hr <;> omega)⟩
    · have hz := (hthree z).not.2 g
      simp only [not_or] at g
      have hne : (r : ℕ) ≠ low := by split_ifs at hr <;> omega
      obtain ⟨z', -, -, -, e, e'⟩ := hup r hne
      refine .inr ⟨g, ?_⟩
      rw [e, ρ.injective (Fin.ext (a := ρ z') (b := ρ z) (by split_ifs at hr e' <;> omega))]
  choose col hcole using fun a => hsurj (c.col (i.succAbove (k.succAbove a)))
    (fun g => Fin.succAbove_ne i _ (c.strictMono_col.injective (g.trans hi.symm)))
    fun g => Fin.succAbove_ne k a (hcol _ g)
  refine ⟨G', ⟨⟨col, row, c.start, fun a b hab => ?_, fun r => ?_, fun a b hab => ?_, fun z => ?_,
    fun a => ?_, fun a => ?_⟩⟩, ((GridMoves.MovesWithin.of_commutesWithin le_rfl hcomm).trans
      hmoves).mono le_rfl le_rfl le_rfl⟩
  · rw [← he.lt_iff_lt, hcole, hcole]
    exact c.strictMono_col (Fin.strictMono_succAbove i (Fin.strictMono_succAbove k hab))
  · rw [← hL]
    constructor
    · rintro ⟨a, rfl⟩
      rw [hcole]
      exact ⟨(c.exists_col _).1 ⟨_, rfl⟩,
        fun g => Fin.succAbove_ne i _ (c.strictMono_col.injective (g.trans hi.symm)),
        fun g => Fin.succAbove_ne k a (hcol _ g)⟩
    · rintro ⟨g, g₁, g₂⟩
      obtain ⟨a, ha⟩ := (c.exists_col _).2 g
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (x := a) (y := i) fun e => g₁ (by
        rw [← ha, e, hi])
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (x := b) (y := k) fun e => g₂ (by
        rw [← ha, e, hiu])
      exact ⟨b', he.injective (by rw [hcole, ha])⟩
  · change (row a - c.start).val < (row b - c.start).val
    rw [Fin.lt_def] at hab
    by_cases ga : (a : ℕ) = low <;> by_cases gb : (b : ℕ) = low
    · omega
    · obtain ⟨z, z₁, z₂, z₃, e, e'⟩ := hup b gb
      simp only [row, if_pos ga]
      rw [show (if (b : ℕ) = low then t else c.row (ρ.symm (up b))) = c.row z from e]
      have := hside z z₁ z₂ z₃
      split_ifs at e' <;> omega
    · obtain ⟨z, z₁, z₂, z₃, e, e'⟩ := hup a ga
      simp only [row, if_pos gb]
      rw [show (if (a : ℕ) = low then t else c.row (ρ.symm (up a))) = c.row z from e]
      have := hside z z₁ z₂ z₃
      split_ifs at e' <;> omega
    · obtain ⟨z, z₁, z₂, z₃, e, e'⟩ := hup a ga
      obtain ⟨w, w₁, w₂, w₃, d, d'⟩ := hup b gb
      obtain ⟨kz, -⟩ := hO z (by simp [z₁, z₂, z₃])
      obtain ⟨kw, -⟩ := hO w (by simp [w₁, w₂, w₃])
      have hlt : key z < key w := (hpos z w).1 (by
        rw [Fin.lt_def, e', d']; split_ifs <;> omega)
      rw [e, d]
      omega
  · rw [hev]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases g : (r : ℕ) = low
      · exact .inl (if_pos g)
      · obtain ⟨z, z₁, z₂, z₃, e, -⟩ := hup r g
        rw [e]
        exact .inr ⟨(c.exists_row _).1 ⟨z, rfl⟩, hrest z z₁ z₂ z₃⟩
    · rintro (rfl | ⟨g, g₁, g₂⟩)
      · exact ⟨⟨low, hlow⟩, if_pos rfl⟩
      · obtain ⟨w, rfl⟩ := (c.exists_row z).2 g
        have n₁ : w ≠ A := fun e => g₁ (e ▸ hpA)
        have n₂ : w ≠ B := fun e => g₁ (e ▸ hpB)
        have n₃ : w ≠ C := fun e => g₂ (e ▸ huC)
        have hw := hside w n₁ n₂ n₃
        have := (ρ w).isLt
        refine ⟨⟨if (ρ w : ℕ) < low then ρ w else ρ w - 2, by split_ifs <;> omega⟩, ?_⟩
        rcases hdown w ⟨if (ρ w : ℕ) < low then ρ w else ρ w - 2, by split_ifs <;> omega⟩
          (by simp only; split_ifs <;> omega) with ⟨g', -⟩ | ⟨-, e⟩
        · exact absurd g' (by simp [n₁, n₂, n₃])
        · exact e
  all_goals
    have key' : ∀ (z : Fin (N + 1 + 1)) (r : Fin N),
        c.col (i.succAbove (k.succAbove a)) ∈ m.changedAt (c.row z) →
        ((r : ℕ) = if (ρ z : ℕ) ≤ low then (ρ z : ℕ) else if (ρ z : ℕ) ≤ low + 2 then low
          else (ρ z : ℕ) - 2) → col a ∈ m'.changedAt (row r) := fun z r hz hr => by
      rcases hdown z r hr with ⟨g, e⟩ | ⟨⟨g₁, g₂, g₃⟩, e⟩
      · rw [e]
        refine hnew _ ?_
        rw [hcole]
        have n₁ : c.col (i.succAbove (k.succAbove a)) ≠ p := fun g =>
          Fin.succAbove_ne i _ (c.strictMono_col.injective (g.trans hi.symm))
        have n₂ : c.col (i.succAbove (k.succAbove a)) ≠ u := fun g =>
          Fin.succAbove_ne k a (hcol _ g)
        rcases g with rfl | rfl | rfl
        · exact .inl (((hAB _ (.inl hz)).resolve_left n₁).resolve_left n₂)
        · exact .inl (((hAB _ (.inr hz)).resolve_left n₁).resolve_left n₂)
        · exact .inr ((hCuy _ hz).resolve_left n₂)
      · rw [e]
        exact hkeep _ ((c.exists_row _).1 ⟨z, rfl⟩) (hrest z g₁ g₂ g₃).1 (hrest z g₁ g₂ g₃).2 _
          (hcole a ▸ hz)
    first
      | exact key' _ _ (c.col_mem_O _) (hG' a).1
      | exact key' _ _ (c.col_mem_X _) (hG' a).2

/-- The vertices of the link and the events of a movie with a pair erased. -/
theorem IsPair.exists_erased {p a : Fin M} (h : IsPair m p a t) {m' : Movie M' T}
    {e : Fin M' → Fin M} (he : Injective e)
    (hrange : ∀ q, (∃ r, e r = q) ↔ q ∉ ({p, a} : Finset (Fin M)))
    (hmate : ∀ k r, e (m'.mate k r) = erasePage {p, a} (m.mate k) (e r)) :
    (∀ r, e r ∈ m.linkPts ∧ e r ≠ p ∧ e r ≠ a ↔ r ∈ m'.linkPts) ∧
      (∀ x, m'.IsBirthAt x ∨ m'.IsDeathAt x ↔ x = t ∨
        ((m.IsBirthAt x ∨ m.IsDeathAt x) ∧ p ∉ m.changedAt x ∧ a ∉ m.changedAt x)) ∧
      (∀ x, (m.IsBirthAt x ∨ m.IsDeathAt x) → p ∉ m.changedAt x → a ∉ m.changedAt x →
        ∀ r, e r ∈ m.changedAt x → r ∈ m'.changedAt x) ∧
      ∀ r, e r ∈ m.changedAt t → r ∈ m'.changedAt t := by
  have hS : ∀ r, e r ≠ p ∧ e r ≠ a := fun r => by simpa [not_or] using (hrange _).1 ⟨r, rfl⟩
  have hchanged : ∀ x r, r ∈ m'.changedAt x ↔
      e r ∈ changed (erasePage {p, a} (m.mate x)) (erasePage {p, a} (m.mate (x + 1))) :=
    fun x r => by
    rw [mem_changed, changedAt, mem_changed, ← hmate, ← hmate, he.ne_iff]
  have hkeep : ∀ x, p ∉ m.changedAt x → a ∉ m.changedAt x →
      ∀ q ∈ ({p, a} : Finset (Fin M)), m.mate x q = m.mate (x + 1) q := fun x h₁ h₂ q hq => by
    rw [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · simpa [changedAt] using h₁
    · simpa [changedAt] using h₂
  obtain ⟨u, w, hrest, huw, hc, hev⟩ := h.exists_corners
  refine ⟨fun r => ⟨fun ⟨hr, _, _⟩ => ?_, fun hr => ⟨?_, hS r⟩⟩, fun x => ?_,
    fun x _ h₁ h₂ r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨k, hk⟩ := Movie.mem_linkPts.1 hr
    exact Movie.mem_linkPts.2 ⟨k, he (by
      rw [hmate]; exact erasePage_eq_self.2 (.inr hk))⟩
  · obtain ⟨k, hk⟩ := Movie.mem_linkPts.1 hr
    have hk' := congrArg e hk
    rw [hmate] at hk'
    rcases erasePage_eq_self.1 hk' with g | g
    · have hx : ∀ q, q ∈ m.linkPts → m.saddleSteps q = {t} → m.mate k (e r) = q → e r ≠ q →
          e r ∈ m.linkPts := fun q hq hsq e' hne => by
        obtain ⟨b, d, hbc, hb, hdc, hd, hbv, hdv, -, hall⟩ := exists_birth_saddle_death hsq hq
        have e'' : m.mate k q = e r := by rw [← e', m.involutive k]
        rcases hall k with g | g | g <;> rw [e''] at g
        · exact absurd g hne
        · exact Movie.mem_linkPts.2 ⟨b, hb.2 _ (g ▸ hbv ▸ (apply_mem_changedAt hbc).2)⟩
        · exact Movie.mem_linkPts.2 ⟨d + 1, hd.2 _ (g ▸ hdv ▸ (apply_mem_changedAt hdc).1)⟩
      rw [mem_insert, mem_singleton, mem_insert, mem_singleton] at g
      rcases g with (g | g) | g | g
      · exact absurd g (hS r).1
      · exact absurd g (hS r).2
      · exact hx p h.mem_linkPts h.saddleSteps_eq g (hS r).1
      · exact hx a h.mem_linkPts' h.saddleSteps_eq' g (hS r).2
    · exact Movie.mem_linkPts.2 ⟨k, g⟩
  · obtain ⟨-, hb', hd', -⟩ := events_iff he (hmate x) (hmate (x + 1)) fun q hq => (hrange q).2
      fun g => mem_changed.1 hq (by rw [erasePage_of_mem g, erasePage_of_mem g])
    rw [show m'.IsBirthAt x ↔ _ from hb', show m'.IsDeathAt x ↔ _ from hd']
    by_cases hx : x = t
    · subst hx
      refine iff_of_true ?_ (.inl rfl)
      exact hev.elim (fun g => .inr g.2.2) fun g => .inl g.2.2
    by_cases hq : p ∈ m.changedAt x ∨ a ∈ m.changedAt x
    · obtain ⟨q, hq', hqx⟩ : ∃ q ∈ ({p, a} : Finset (Fin M)), q ∈ m.changedAt x :=
        hq.elim (fun g => ⟨p, by simp, g⟩) fun g => ⟨a, by simp, g⟩
      refine iff_of_false ?_ (by tauto)
      rintro (g | g) <;> simpa [h.changed_eq_empty hx hq' hqx] using g.1
    · push Not at hq
      obtain ⟨h₁, h₂, -⟩ := event_erasePage_of_eq (m.involutive x) (m.involutive (x + 1))
        (hkeep x hq.1 hq.2)
      rw [h₁, h₂]
      simp only [hx, false_or]
      exact ⟨fun g => ⟨g, hq⟩, And.left⟩
  · rw [hchanged, (changed_erasePage_of_eq (m.involutive x) (m.involutive (x + 1))
      (hkeep x h₁ h₂)).1]
    exact hr
  · rw [hchanged, hc]
    rw [hrest, mem_insert, mem_insert] at hr
    exact (hr.resolve_left (hS r).1).resolve_left (hS r).2

/-- **The grid of a removed pair.** A grid of `m` gives a grid of the movie without a pair by a
cyclic permutation, at most `(N + 2) ^ 2` commutations and two destabilisations. -/
theorem IsPair.exists_grid_remove {p a : Fin M} (h : IsPair m p a t) {m' : Movie M' T}
    {e : Fin M' → Fin M} (he : StrictMono e)
    (hrange : ∀ q, (∃ r, e r = q) ↔ q ∉ ({p, a} : Finset (Fin M)))
    (hmate : ∀ k r, e (m'.mate k r) = erasePage {p, a} (m.mate k) (e r)) (hG : IsGridOf G m) :
    ∃ G' : Diagram N, IsGridOf G' m' ∧
      GridMoves.MovesWithin (N + 1 + 1) ((N + 1 + 1) * (N + 1 + 1)) 1 2 G G' := by
  obtain ⟨c₀⟩ := hG
  obtain ⟨hst, htp, hta⟩ := h.isSaddleAt
  obtain ⟨hL, hev, hkeep, hnew⟩ := h.exists_erased he.injective hrange hmate
  have hsurj : ∀ r, r ≠ p → r ≠ a → ∃ r', e r' = r := fun r h₁ h₂ =>
    (hrange r).2 (by simp [h₁, h₂])
  have hne₁₂ : m.mate t p ≠ m.mate (t + 1) p := mem_changed.1 htp
  have hpne := hst.2 p htp
  have hane := hst.2 a hta
  -- a page at which both are inactive
  obtain ⟨s, hps, has⟩ : ∃ s, m.mate s p = p ∧ m.mate s a = a := by
    obtain ⟨s₀, hs₀⟩ := Movie.mem_linkPts.1 h.mem_linkPts
    obtain ⟨b, d, hb, hd, hbp, hdp, -, -, -, -, -, hmb, hmd⟩ :=
      exists_life_from h.mem_linkPts h.saddleSteps_eq hs₀
    rcases h.eq_or_eq with rfl | rfl
    · refine ⟨b, hbp, ?_⟩
      rcases event_of_mem_changedAt hb with ⟨g, -⟩ | ⟨-, g, -⟩ | ⟨-, g, -⟩
      exacts [g.2 _ hmb, absurd hbp g, absurd hbp g]
    · refine ⟨d + 1, hdp, ?_⟩
      rcases event_of_mem_changedAt hd with ⟨-, -, g⟩ | ⟨g, -⟩ | ⟨-, -, g⟩
      exacts [absurd hdp g, g.2 _ hmd, absurd hdp g]
  obtain ⟨G₁, hcyc, c, hc, -⟩ := c₀.exists_rotate s
  obtain ⟨bp, dp, hbp, hdp, -, -, hbp', hdp', hallp, segp₀, segp₁, hmbp, hmdp⟩ :=
    exists_life_from h.mem_linkPts h.saddleSteps_eq hps
  obtain ⟨ba, da, hba, hda, -, -, hba', hda', halla, sega₀, sega₁, hmba, hmda⟩ :=
    exists_life_from h.mem_linkPts' h.saddleSteps_eq' has
  rw [← hc] at hbp' hdp' segp₀ segp₁ hba' hda' sega₀ sega₁
  have hev' : ∀ x, x ≠ t → ∀ q, m.saddleSteps q = {t} → q ∈ m.changedAt x →
      m.IsBirthAt x ∨ m.IsDeathAt x := fun x hx q hq hqx => by
    rcases event_of_mem_changedAt hqx with ⟨g, -⟩ | ⟨g, -⟩ | ⟨g, -⟩
    · exact .inl g
    · exact .inr g
    · exact absurd (mem_singleton.1 (hq ▸ mem_saddleSteps.2 ⟨g, hqx⟩)) hx
  have hnet : ∀ x, ((x - c.start).val < (t - c.start).val ∨
      (t - c.start).val < (x - c.start).val) → x ≠ t := by
    rintro x g rfl
    omega
  have ebp := hev' bp (hnet _ (.inl hbp')) p h.saddleSteps_eq hbp
  have edp := hev' dp (hnet _ (.inr hdp')) p h.saddleSteps_eq hdp
  have eba := hev' ba (hnet _ (.inl hba')) a h.saddleSteps_eq' hba
  have eda := hev' da (hnet _ (.inr hda')) a h.saddleSteps_eq' hda
  obtain ⟨A, hA⟩ := (c.exists_row bp).2 ebp
  obtain ⟨B, hB⟩ := (c.exists_row dp).2 edp
  have hother : ∀ x, (m.IsBirthAt x ∨ m.IsDeathAt x) → ∀ q, (∀ z, q ∈ m.changedAt z →
      z = bp ∨ z = t ∨ z = dp) → q ∈ m.changedAt x → x = bp ∨ x = dp := fun x hx q hq hqx => by
    rcases hq x hqx with g | g | g
    · exact .inl g
    · rcases hx with g' | g'
      exacts [absurd (g ▸ hst) (not_isSaddleAt_of_isBirthAt g'),
        absurd (g ▸ hst) (not_isSaddleAt_of_isDeathAt g')]
    · exact .inr g
  obtain ⟨hset, hcross, -⟩ := IsSaddle.changed_eq hst (m.involutive t) (m.involutive (t + 1)) htp
  -- the third event, by the side of the partner
  obtain ⟨x, v, y, hxe, hvy, hax, hyx, hpx, hxside, hxseg, hvA, hshare⟩ :
      ∃ x v y, (m.IsBirthAt x ∨ m.IsDeathAt x) ∧ (y ≠ v ∧ v ∈ m.changedAt t ∧ y ∈ m.changedAt t) ∧
        a ∈ m.changedAt x ∧ y ∈ m.changedAt x ∧ p ∉ m.changedAt x ∧
        (∀ z, a ∈ m.changedAt z → z = bp ∨ z = t ∨ z = dp ∨ z = x) ∧
        (∀ w, ((x - c.start).val < (w - c.start).val ∧ (w - c.start).val ≤ (t - c.start).val) ∨
          ((t - c.start).val < (w - c.start).val ∧ (w - c.start).val ≤ (x - c.start).val) →
            m.mate w a = y) ∧
        ((a = m.mate t p ∧ v = m.mate (t + 1) p) ∨ (a = m.mate (t + 1) p ∧ v = m.mate t p)) ∧
        a ≠ y := by
    obtain ⟨h₁, h₂⟩ := apply_mem_changedAt htp
    obtain ⟨ha₁, ha₂⟩ := apply_mem_changedAt hta
    rcases h.eq_or_eq with ha | ha
    · have hbb : bp = ba := by
        rcases halla bp (ha ▸ hmbp) with g | g | g <;> subst g
        · rfl
        all_goals omega
      refine ⟨da, m.mate (t + 1) p, m.mate (t + 1) a, eda, ⟨?_, h₂, ha₂⟩, hda, hmda, fun g => ?_,
        fun z g => ?_, fun w g => ?_, .inl ⟨ha, rfl⟩, hane.2.symm⟩
      · exact fun g => h.ne ((m.involutive (t + 1)).injective g)
      · rcases hother da eda p hallp g with g' | g'
        · subst g'
          omega
        · rcases eq_or_eq_of_pair edp hdp hmdp hpne.2.symm (g' ▸ hda) with e₁ | e₁
          exacts [h.ne e₁, hne₁₂ (ha.symm.trans e₁)]
      · rcases halla z g with g' | g' | g'
        exacts [.inl (g'.trans hbb.symm), .inr (.inl g'), .inr (.inr (.inr g'))]
      · rcases g with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
        · omega
        · exact sega₁ w g₁ g₂
    · have hdd : dp = da := by
        rcases halla dp (ha ▸ hmdp) with g | g | g <;> subst g
        rotate_left 2
        · rfl
        all_goals omega
      refine ⟨ba, m.mate t p, m.mate t a, eba, ⟨?_, h₁, ha₁⟩, hba, hmba, fun g => ?_,
        fun z g => ?_, fun w g => ?_, .inr ⟨ha, rfl⟩, hane.1.symm⟩
      · exact fun g => h.ne ((m.involutive t).injective g)
      · rcases hother ba eba p hallp g with g' | g'
        · rcases eq_or_eq_of_pair ebp hbp hmbp hpne.1.symm (g' ▸ hba) with e₁ | e₁
          exacts [h.ne e₁, hne₁₂ (e₁.symm.trans ha)]
        · subst g'
          omega
      · rcases halla z g with g' | g' | g'
        exacts [.inr (.inr (.inr g')), .inr (.inl g'), .inr (.inr (.inl (g'.trans hdd.symm)))]
      · rcases g with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
        · exact sega₀ w g₁ g₂
        · omega
  obtain ⟨C, hC⟩ := (c.exists_row x).2 hxe
  have pairA := fun z hz => eq_or_eq_of_pair ebp hbp hmbp hpne.1.symm (z := z) hz
  have pairB := fun z hz => eq_or_eq_of_pair edp hdp hmdp hpne.2.symm (z := z) hz
  obtain ⟨G', hG', hmoves⟩ := c.exists_remove (p := p) (u := a) (v := v) (y := y) (t := t)
    (A := A) (B := B) (C := C) h.ne hvy.1 h.mem_linkPts h.mem_linkPts' hst
    (hA ▸ hbp') (hB ▸ hdp') (hA ▸ hbp) (hB ▸ hdp)
    (by
      rw [hA, hB]
      rintro z (g | g) <;> rcases hvA with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact (pairA z g).elim .inl fun g => .inr (.inl (g.trans e₁.symm))
      · exact (pairA z g).elim .inl fun g => .inr (.inr (g.trans e₂.symm))
      · exact (pairB z g).elim .inl fun g => .inr (.inr (g.trans e₂.symm))
      · exact (pairB z g).elim .inl fun g => .inr (.inl (g.trans e₁.symm)))
    (by
      rw [hA, hB]
      intro z g g'
      rcases pairA z g with e₁ | e₁
      · exact e₁
      · exact (pairB z g').elim id fun e₂ => absurd (e₁.symm.trans e₂) hne₁₂)
    (by
      rw [hA, hB]
      rcases hvA with ⟨e₁, -⟩ | ⟨e₁, -⟩
      exacts [.inl (e₁ ▸ hmbp), .inr (e₁ ▸ hmdp)])
    (hC ▸ hax) (hC ▸ hyx)
    (fun z hz => eq_or_eq_of_pair hxe hax hyx hshare (hC ▸ hz)) (hC ▸ hpx)
    (fun r h₁ h₂ h₃ => by
      have hr := (c.exists_row _).1 ⟨r, rfl⟩
      refine ⟨fun g => ?_, fun g => ?_⟩
      · rcases hother _ hr p hallp g with g' | g'
        exacts [h₁ (c.row_injective (g'.trans hA.symm)), h₂ (c.row_injective (g'.trans hB.symm))]
      · rcases hxside _ g with g' | g' | g' | g'
        · exact h₁ (c.row_injective (g'.trans hA.symm))
        · rcases hr with g'' | g''
          exacts [not_isSaddleAt_of_isBirthAt g'' (g' ▸ hst),
            not_isSaddleAt_of_isDeathAt g'' (g' ▸ hst)]
        · exact h₂ (c.row_injective (g'.trans hB.symm))
        · exact h₃ (c.row_injective (g'.trans hC.symm)))
    (by
      rintro r (rfl | rfl | rfl) w g
      · rw [hA] at g ⊢
        exact isPresent_of_mate ebp hbp hmbp hpne.1.symm (segp₀ w (by omega) (by omega))
      · rw [hB] at g ⊢
        exact isPresent_of_mate edp hdp hmdp hpne.2.symm (segp₁ w (by omega) (by omega))
      · rw [hC] at g ⊢
        exact isPresent_of_mate hxe hax hyx hshare (hxseg w g))
    he hL hsurj hev hkeep
    fun r g => hnew r (g.elim (fun g => g ▸ hvy.2.1) fun g => g ▸ hvy.2.2)
  exact ⟨G', hG', .cyclicPermutation hcyc hmoves⟩

/-- **The step that removes a pair from a disc**, with its grid moves. -/
theorem IsDisc.exists_step_remove (hm : m.IsDisc) {p a : Fin M} (h : IsPair m p a t) {n : ℕ}
    {G : Diagram n} (hG : IsGridOf G m) :
    ∃ (M' : ℕ) (m' : Movie M' T) (k : ℕ) (G' : Diagram k), M' + 2 = M ∧ k + 2 = n ∧ m'.IsDisc ∧
      IsGridOf G' m' ∧ GridMoves.MovesWithin n (n * n) 1 2 G G' := by
  obtain ⟨c⟩ := hG
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := by
    refine ⟨n - 2, ?_⟩
    have := c.card_linkPts
    have : 1 < m.linkPts.card :=
      one_lt_card.2 ⟨a, h.mem_linkPts', p, h.mem_linkPts, h.ne⟩
    omega
  obtain ⟨M', m', e, hM', he, hrange, hmate, hdisc⟩ := hm.exists_remove h
  obtain ⟨G', hG', hmoves⟩ := h.exists_grid_remove he hrange hmate ⟨c⟩
  exact ⟨M', m', k, G', hM', by omega, hdisc, hG', hmoves⟩

end LowDimensionalTopology.Movie
