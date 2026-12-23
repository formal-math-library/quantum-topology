/-
Putting a copy of one part of a surface in the place of another.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Basic

/-!
# Replacement

Some chords of a surface are copied just beside themselves, each copied point on a chosen side,
and some chords are left out.  A copied point either becomes a new point or takes the place of the
neighbouring point at which chords are left out; a new point and that neighbour may also be joined
by a short chord.  The result is again a surface given by chord systems.

## Main definitions

* `LowDimensionalTopology.Matching.shift`: a point in the refined places.
* `LowDimensionalTopology.Matching.Sheet.Replacement`: the data.
* `LowDimensionalTopology.Matching.Sheet.Replacement.result`: the new surface.

## Main results

* `LowDimensionalTopology.Matching.Sheet.Replacement.weight_result`: its weight.
-/

namespace LowDimensionalTopology.Matching

variable {n : ℕ}

/-- A point in places three times finer, moved by `r` if it is an interior point. -/
def shift : Point n → ℤ → Point n
  | .inl x, r => .inl (x.1, 3 * x.2 + r)
  | .inr x, _ => .inr x

/-- The point from which a point in finer places comes. -/
def unshift : Point n → Point n
  | .inl x => .inl (x.1, (x.2 + 1) / 3)
  | .inr x => .inr x

/-- The amount by which a point was moved. -/
def shiftBy : Point n → ℤ
  | .inl x => x.2 - 3 * ((x.2 + 1) / 3)
  | .inr _ => 0

/-- Moving back. -/
theorem unshift_shift (p : Point n) {r : ℤ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) :
    unshift (shift p r) = p := by
  rcases p with ⟨g, i⟩ | x
  · simp only [shift, unshift, Sum.inl.injEq, Prod.mk.injEq, true_and]
    omega
  · rfl

/-- The amount of a move of an interior point. -/
theorem shiftBy_shift (x : Fin n × ℤ) {r : ℤ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) :
    shiftBy (shift (.inl x) r) = r := by
  simp only [shift, shiftBy]
  omega

namespace Rim

variable (R : Rim n)

/-- The order in the finer places. -/
theorem key_shift_lt_iff (p q : Point n) {r r' : ℤ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) (h₃ : -1 ≤ r')
    (h₄ : r' ≤ 1) (hne : p ≠ q) :
    R.key (shift p r) < R.key (shift q r') ↔ R.key p < R.key q := by
  rcases p with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases q with ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [shift, Rim.key, Prod.Lex.toLex_lt_toLex]
  · have hij : a = b → i ≠ j := fun e e' => hne (by rw [e, e'])
    constructor <;> rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · have := hij (Fin.ext (by omega))
      exact Or.inr ⟨h, by omega⟩
    · exact Or.inl h
    · have := hij (Fin.ext (by omega))
      exact Or.inr ⟨h, by omega⟩
  · constructor <;> rintro (h | ⟨h, -⟩) <;> omega
  · constructor <;> rintro (h | ⟨h, -⟩) <;> omega

end Rim

namespace Sheet

variable {R : Rim n}

/-- What is copied, what is left out, and where the copies go. -/
structure Replacement (S : Sheet R) where
  /-- The points whose chord at a level is copied. -/
  copied : ZMod n → Finset (Fin n × ℤ)
  /-- The points whose chord at a level is left out. -/
  removed : ZMod n → Finset (Fin n × ℤ)
  /-- The copied points that become new points. -/
  fresh : Finset (Fin n × ℤ)
  /-- The points that are left out. -/
  gone : Finset (Fin n × ℤ)
  /-- The levels at which a new point is joined to the neighbour. -/
  turns : ZMod n → Finset (Fin n × ℤ)
  /-- The place of a copied point that does not become a new point, and the end of a short chord. -/
  target : Fin n × ℤ → Fin n × ℤ
  /-- The copied point of a place. -/
  source : Fin n × ℤ → Fin n × ℤ
  /-- The side on which a copy is put. -/
  dir : Fin n × ℤ → ℤ
  /-- New points are points of the surface. -/
  fresh_subset : fresh ⊆ S.pts
  /-- Left out points are points of the surface. -/
  gone_subset : gone ⊆ S.pts
  /-- Copied points are points of the surface. -/
  copied_subset : ∀ k, copied k ⊆ S.pts
  /-- Copied chords end at copied points. -/
  mate_copied : ∀ k, ∀ x ∈ copied k, ∃ y ∈ copied k, S.mate k (.inl x) = .inl y
  /-- Chords are left out at both ends. -/
  mate_removed : ∀ k, ∀ x ∈ removed k, ∃ y ∈ removed k, S.mate k (.inl x) = .inl y
  /-- All chords at a point that is left out are left out. -/
  gone_removed : ∀ k, gone ⊆ removed k
  /-- Only chords of the surface are left out. -/
  removed_subset : ∀ k, removed k ⊆ S.pts
  /-- A short chord starts at a new point. -/
  turns_subset : ∀ k, turns k ⊆ fresh
  /-- A new point has one chord at each level. -/
  fresh_copied : ∀ k, ∀ x ∈ fresh, (x ∈ copied k ↔ x ∉ turns k)
  /-- The points taken over are kept points whose chord is left out. -/
  target_mem : ∀ k x, x ∈ turns k ∨ (x ∈ copied k ∧ x ∉ fresh) →
    target x ∈ removed k ∧ target x ∉ gone ∧ source (target x) = x
  /-- A kept point whose chord is left out is taken over. -/
  source_mem : ∀ k, ∀ q ∈ removed k, q ∉ gone →
    (source q ∈ turns k ∨ (source q ∈ copied k ∧ source q ∉ fresh)) ∧ target (source q) = q
  /-- A side is one step up or down. -/
  dir_eq : ∀ k, ∀ x ∈ copied k ∪ turns k, dir x = 1 ∨ dir x = -1
  /-- The ends of a copied chord are put on opposite sides. -/
  dir_mate : ∀ k, ∀ x ∈ copied k, ∀ y, S.mate k (.inl x) = .inl y → dir y = -dir x
  /-- The place taken over is the neighbour on the side of the copy. -/
  adjacent : ∀ k x, x ∈ turns k ∨ (x ∈ copied k ∧ x ∉ fresh) →
    (target x).1 = x.1 ∧ 0 < dir x * ((target x).2 - x.2) ∧
      ∀ i, (x.1, i) ∈ S.pts → ¬ (0 < dir x * (i - x.2) ∧ 0 < dir x * ((target x).2 - i))
  /-- The copy of the neighbour is put beyond it. -/
  dir_target : ∀ k k' x, x ∈ turns k ∨ (x ∈ copied k ∧ x ∉ fresh) →
    target x ∈ copied k' ∪ turns k' →
    dir (target x) = dir x

namespace Replacement

variable {S : Sheet R} (D : S.Replacement)

/-- The place of the copy of an interior point. -/
def image (x : Fin n × ℤ) : Point n :=
  if x ∈ D.fresh then shift (.inl x) (D.dir x) else shift (.inl (D.target x)) 0

/-- The copy of a point. -/
def copy : Point n → Point n
  | .inl x => D.image x
  | .inr x => .inr x

/-- The new pairing at an interior point of the finer places coming from `x`. -/
def newMateInl (k : ZMod n) (x : Fin n × ℤ) (r : ℤ) : Point n :=
  if r = 0 then
    if x ∈ D.removed k then
      if D.source x ∈ D.turns k then shift (.inl (D.source x)) (D.dir (D.source x))
      else D.copy (S.mate k (.inl (D.source x)))
    else shift (S.mate k (.inl x)) 0
  else if x ∈ D.turns k then shift (.inl (D.target x)) 0
  else D.copy (S.mate k (.inl x))

/-- The new pairing. -/
def newMate (k : ZMod n) : Point n → Point n
  | .inl z => D.newMateInl k (z.1, (z.2 + 1) / 3) (shiftBy (.inl z : Point n))
  | .inr z => shift (S.mate k (.inr z)) 0

/-- The new interior points. -/
def newPts : Finset (Fin n × ℤ) :=
  ((S.pts \ D.gone).image fun x => (x.1, 3 * x.2)) ∪
    D.fresh.image fun x => (x.1, 3 * x.2 + D.dir x)

/-- The three kinds of chords of the new level: kept, copied and short. -/
inductive IsChord (k : ZMod n) : Point n → Point n → Prop
  | kept (p : Point n) (hp : p ∈ R.levelPts S.pts k) (h : ∀ x ∈ D.removed k, p ≠ .inl x) :
      IsChord k (shift p 0) (shift (S.mate k p) 0)
  | copied (x y : Fin n × ℤ) (hx : x ∈ D.copied k) (hy : y ∈ D.copied k)
      (h : S.mate k (.inl x) = .inl y) : IsChord k (D.image x) (D.image y)
  | turn (x : Fin n × ℤ) (hx : x ∈ D.turns k) :
      IsChord k (shift (.inl x) (D.dir x)) (shift (.inl (D.target x)) 0)
  | turn' (x : Fin n × ℤ) (hx : x ∈ D.turns k) :
      IsChord k (shift (.inl (D.target x)) 0) (shift (.inl x) (D.dir x))

variable {D}

/-- A side is small. -/
theorem dir_bounds {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ D.copied k ∪ D.turns k) :
    -1 ≤ D.dir x ∧ D.dir x ≤ 1 ∧ D.dir x ≠ 0 := by
  rcases D.dir_eq k x hx with h | h <;> omega

/-- A new point has a copied or a short chord. -/
theorem fresh_mem (k : ZMod n) {x : Fin n × ℤ} (hx : x ∈ D.fresh) :
    x ∈ D.copied k ∪ D.turns k := by
  by_cases h : x ∈ D.turns k
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ ((D.fresh_copied k x hx).2 h)

/-- The chords are symmetric. -/
theorem IsChord.symm {k : ZMod n} {P Q : Point n} (h : D.IsChord k P Q) : D.IsChord k Q P := by
  cases h with
  | kept p hp h =>
    have := IsChord.kept (D := D) (S.mate k p) (S.mate_mem k p hp) fun x hx e => by
      obtain ⟨y, hy, hxy⟩ := D.mate_removed k x hx
      exact h y hy (by rw [← hxy, ← e, S.mate_mate k p hp])
    rwa [S.mate_mate k p hp] at this
  | copied x y hx hy h =>
    exact IsChord.copied y x hy hx (by
      rw [← h, S.mate_mate k _ ((R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hx))])
  | turn x hx => exact IsChord.turn' x hx
  | turn' x hx => exact IsChord.turn x hx

/-- The new pairing at a moved point. -/
theorem newMate_shift (k : ZMod n) (x : Fin n × ℤ) {r : ℤ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) :
    D.newMate k (shift (.inl x) r) = D.newMateInl k x r := by
  obtain ⟨g, i⟩ := x
  simp only [shift, newMate, shiftBy]
  rw [show (3 * i + r + 1) / 3 = i by omega, show 3 * i + r - 3 * i = r by omega]

/-- The pairing follows the chords. -/
theorem IsChord.newMate_eq {k : ZMod n} {P Q : Point n} (h : D.IsChord k P Q) :
    D.newMate k P = Q := by
  cases h with
  | kept p hp h =>
    rcases p with x | x
    · rw [newMate_shift k x (by omega) (by omega), newMateInl, if_pos rfl,
        if_neg fun e => h x e rfl]
    · rfl
  | copied x y hx hy h =>
    by_cases hf : x ∈ D.fresh
    · obtain ⟨b₁, b₂, b₃⟩ := dir_bounds (Finset.mem_union_left _ hx)
      rw [image, if_pos hf, newMate_shift k x b₁ b₂, newMateInl, if_neg b₃,
        if_neg ((D.fresh_copied k x hf).1 hx), h]
      rfl
    · obtain ⟨t₁, t₂, t₃⟩ := D.target_mem k x (Or.inr ⟨hx, hf⟩)
      rw [image, if_neg hf, newMate_shift k _ (by omega) (by omega), newMateInl, if_pos rfl,
        if_pos t₁, t₃, if_neg fun e => hf (D.turns_subset k e), h]
      rfl
  | turn x hx =>
    obtain ⟨b₁, b₂, b₃⟩ := dir_bounds (Finset.mem_union_right _ hx)
    rw [newMate_shift k x b₁ b₂, newMateInl, if_neg b₃, if_pos hx]
  | turn' x hx =>
    obtain ⟨t₁, t₂, t₃⟩ := D.target_mem k x (Or.inl hx)
    rw [newMate_shift k _ (by omega) (by omega), newMateInl, if_pos rfl, if_pos t₁, t₃,
      if_pos hx]

/-- The new points of a level. -/
theorem mem_levelPts_newPts {k : ZMod n} {P : Point n} :
    P ∈ R.levelPts D.newPts k ↔
      (∃ p ∈ R.levelPts S.pts k, (∀ x ∈ D.gone, p ≠ .inl x) ∧ P = shift p 0) ∨
        ∃ x ∈ D.fresh, P = shift (.inl x) (D.dir x) := by
  rcases P with z | z
  · rw [Rim.inl_mem_levelPts, newPts, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, hg⟩ := Finset.mem_sdiff.1 hx
      exact ⟨.inl x, (R.inl_mem_levelPts S.pts k).2 hx, fun y hy e =>
        hg (Sum.inl_injective e ▸ hy), by simp [shift]⟩
    · rintro ⟨p, hp, hg, e⟩
      rcases p with x | x
      · refine ⟨x, Finset.mem_sdiff.2 ⟨(R.inl_mem_levelPts S.pts k).1 hp, fun h => hg x h rfl⟩, ?_⟩
        simpa [shift] using (Sum.inl_injective e).symm
      · simp [shift] at e
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, (Sum.inl_injective e).symm⟩
  · constructor
    · intro h
      refine Or.inl ⟨.inr z, ?_, fun x _ => by simp, rfl⟩
      rw [Rim.inr_mem_levelPts] at h ⊢
      exact h
    · rintro (⟨p, hp, -, e⟩ | ⟨x, -, e⟩)
      · rcases p with x | x
        · simp [shift] at e
        · obtain rfl : z = x := Sum.inr_injective e
          rw [Rim.inr_mem_levelPts] at hp ⊢
          exact hp
      · simp [shift] at e

/-- Every new point has a chord. -/
theorem exists_isChord {k : ZMod n} {P : Point n} (hP : P ∈ R.levelPts D.newPts k) :
    ∃ Q, D.IsChord k P Q := by
  rcases mem_levelPts_newPts.1 hP with ⟨p, hp, hg, rfl⟩ | ⟨x, hx, rfl⟩
  · by_cases h : ∀ x ∈ D.removed k, p ≠ .inl x
    · exact ⟨_, IsChord.kept p hp h⟩
    push Not at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨hs, ht⟩ := D.source_mem k q hq fun e => hg q e rfl
    rcases hs with hs | ⟨hs, hf⟩
    · exact ⟨_, ht ▸ IsChord.turn' (D.source q) hs⟩
    · obtain ⟨y, hy, hxy⟩ := D.mate_copied k _ hs
      refine ⟨D.image y, ?_⟩
      have := IsChord.copied (D := D) _ y hs hy hxy
      rwa [image, if_neg hf, ht] at this
  · by_cases ht : x ∈ D.turns k
    · exact ⟨_, IsChord.turn x ht⟩
    · obtain ⟨y, hy, hxy⟩ := D.mate_copied k x ((D.fresh_copied k x hx).2 ht)
      refine ⟨D.image y, ?_⟩
      have := IsChord.copied (D := D) x y ((D.fresh_copied k x hx).2 ht) hy hxy
      rwa [image, if_pos hx] at this

/-- The copy of a copied point is a new point. -/
theorem image_mem {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ D.copied k) :
    D.image x ∈ R.levelPts D.newPts k := by
  unfold image
  split
  · exact mem_levelPts_newPts.2 (Or.inr ⟨x, ‹_›, rfl⟩)
  · obtain ⟨t₁, t₂, -⟩ := D.target_mem k x (Or.inr ⟨hx, ‹_›⟩)
    exact mem_levelPts_newPts.2 (Or.inl ⟨.inl (D.target x),
      (R.inl_mem_levelPts S.pts k).2 (D.removed_subset k t₁),
      fun y hy e => t₂ (Sum.inl_injective e ▸ hy), rfl⟩)

/-- Chords join new points. -/
theorem IsChord.mem {k : ZMod n} {P Q : Point n} (h : D.IsChord k P Q) :
    P ∈ R.levelPts D.newPts k := by
  cases h with
  | kept p hp h =>
    exact mem_levelPts_newPts.2 (Or.inl ⟨p, hp, fun x hx => h x (D.gone_removed k hx), rfl⟩)
  | copied x y hx hy h => exact image_mem hx
  | turn x hx => exact mem_levelPts_newPts.2 (Or.inr ⟨x, D.turns_subset k hx, rfl⟩)
  | turn' x hx =>
    obtain ⟨t₁, t₂, -⟩ := D.target_mem k x (Or.inl hx)
    exact mem_levelPts_newPts.2 (Or.inl ⟨.inl (D.target x),
      (R.inl_mem_levelPts S.pts k).2 (D.removed_subset k t₁),
      fun y hy e => t₂ (Sum.inl_injective e ▸ hy), rfl⟩)

/-- Points moved differently differ. -/
theorem shift_ne {x : Fin n × ℤ} {p : Point n} {r : ℤ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) (h₀ : r ≠ 0) :
    shift (.inl x) r ≠ shift p 0 := fun e => by
  rcases p with y | y
  · have := congrArg shiftBy e
    rw [shiftBy_shift x h₁ h₂, shiftBy_shift y (by omega) (by omega)] at this
    exact h₀ this
  · simp [shift] at e

end Replacement

end Sheet

end LowDimensionalTopology.Matching
