import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.DepthOrder
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words

/-!
# Parallels of tracks

A track is spread when two of its strands closer than one unit along the first coordinate differ in
the second one. A spread track can be replaced by `q` parallels of each of its strands, one unit
apart, the parallels of the strand in position `j` taking the positions `q j, …, q j + q - 1`. The
tracks of words are spread.

## Main definitions

* `Canon.StrandSystem.Track.IsSpread`: spread tracks.
* `Canon.StrandSystem.Track.cabled`: the parallels of a spread track.

## Main results

* `Canon.BraidWord.isSpread_track`: the tracks of words are spread.
* `Canon.StrandSystem.Track.cabled_point_appendAt`: parallels of tracks in a row.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)
open Canon.BraidWord (layerBump layerBump_pos layerBump_outside)

namespace Canon

namespace StrandSystem.Track

variable {n : ℕ}

/-- Two strands closer than one unit along the first coordinate differ in the second one. -/
def IsSpread (T : Track n) : Prop :=
  ∀ t p p', p ≠ p' → |(T.point p t).1 - (T.point p' t).1| < 1 →
    (T.point p t).2 ≠ (T.point p' t).2

/-- Spread tracks run one after the other make a spread track. -/
theorem IsSpread.appendAt {T S : Track n} (hT : T.IsSpread) (hS : S.IsSpread) {d : ℝ}
    (hd : T.len ≤ d) : (T.appendAt S d hd).IsSpread := by
  intro t p p' hne h
  rcases le_or_gt t d with ht | ht
  · rw [T.appendAt_point_of_le S hd ht, T.appendAt_point_of_le S hd ht] at h ⊢
    exact hT t p p' hne h
  · rw [T.appendAt_point_of_ge S hd ht.le, T.appendAt_point_of_ge S hd ht.le] at h ⊢
    exact hS _ _ _ (T.perm.injective.ne hne) h

/-- The parallels of a spread track: `q` of each strand, one unit apart. -/
def cabled (T : Track n) (hT : T.IsSpread) (q : ℕ) : Track (n * q) where
  perm := (finProdFinEquiv.symm.trans (T.perm.prodCongr (Equiv.refl (Fin q)))).trans finProdFinEquiv
  len := T.len
  point p t :=
    ((q : ℝ) * ((T.point (finProdFinEquiv.symm p).1 t).1 - 1) +
        (((finProdFinEquiv.symm p).2 : ℕ) + 1),
      (q : ℝ) * (T.point (finProdFinEquiv.symm p).1 t).2)
  len_nonneg := T.len_nonneg
  contDiff p := by
    have h := T.contDiff (finProdFinEquiv.symm p).1
    fun_prop
  injective t p p' h := by
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective p'
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at h
    have hq : (0 : ℝ) < q := by exact_mod_cast i.pos
    obtain rfl : j = j' := by
      by_contra hne
      refine hT t j j' hne ?_ (mul_left_cancel₀ hq.ne' h.2)
      have hi : ((i : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
      have hi' : ((i' : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast i'.isLt
      have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have h0' : (0 : ℝ) ≤ (i' : ℕ) := Nat.cast_nonneg _
      rw [abs_lt]
      constructor <;> nlinarith [h.1]
    obtain rfl : i = i' :=
        Fin.ext (by exact_mod_cast (by linarith [h.1] : ((i : ℕ) : ℝ) = (i' : ℕ)))
    rfl
  before p t ht := by
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp [T.before j t ht, base]
    ring
  after p t ht := by
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp [T.after j t ht, base]
    ring

/-- The permutation of the parallels moves the blocks. -/
lemma cabled_perm_apply (T : Track n) (hT : T.IsSpread) (q : ℕ) (j : Fin n) (i : Fin q) :
    (T.cabled hT q).perm (finProdFinEquiv (j, i)) = finProdFinEquiv (T.perm j, i) := by
  simp [cabled]

/-- Parallels of tracks in a row are parallels in a row. -/
lemma cabled_point_appendAt (T S : Track n) (hT : T.IsSpread) (hS : S.IsSpread) (q : ℕ) {d : ℝ}
    (hd : T.len ≤ d) (p : Fin (n * q)) (t : ℝ) :
    ((T.appendAt S d hd).cabled (hT.appendAt hS hd) q).point p t =
      ((T.cabled hT q).appendAt (S.cabled hS q) d hd).point p t := by
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [cabled, appendAt, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.symm_apply_apply, base, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.ext_iff, finProdFinEquiv_apply_val]
  push_cast
  constructor <;> ring

end StrandSystem.Track

namespace BraidWord

open BraidGroup StrandSystem

variable {n : ℕ}

/-- In the track of one letter only its two strands come closer than one unit, inside its layer. -/
lemma eq_of_close_track_singleton (l : Fin (n - 1) × Bool) {p p' : Fin n} {t : ℝ} (hne : p ≠ p')
    (h : |((track [l]).point p t).1 - ((track [l]).point p' t).1| < 1) :
    0 < t ∧ t < 1 ∧
      (p = left l.1 ∧ p' = right l.1 ∨ p = right l.1 ∧ p' = left l.1) := by
  have hS₀ := smoothTransition.nonneg t
  have hS₁ := smoothTransition.le_one t
  have hsep : ∀ {a b : Fin n}, a ≠ b → 1 ≤ |(a : ℝ) - b| := by
    intro a b hab
    have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by
      exact_mod_cast fun e => hab (Fin.ext e)))
    exact_mod_cast this
  simp only [track, strandX] at h
  rcases le_or_gt t 0 with h0 | h0
  · rw [smoothTransition.zero_of_nonpos h0] at h
    have := hsep hne
    exact absurd h (not_lt.2 (le_of_le_of_eq this (by congr 1; ring)))
  rcases le_or_gt 1 t with h1 | h1
  · rw [smoothTransition.one_of_one_le h1] at h
    have := hsep ((Equiv.swap (left l.1) (right l.1)).injective.ne hne)
    exact absurd h (not_lt.2 (le_of_le_of_eq this (by congr 1; ring)))
  refine ⟨h0, h1, ?_⟩
  by_contra hc
  refine absurd h (not_lt.2 ?_)
  have hab : ((right l.1 : Fin n) : ℝ) = (left l.1 : Fin n) + 1 := by simp [left, right]
  have hcases : ∀ c : Fin n, c = left l.1 ∨ c = right l.1 ∨
      (((c : ℝ) + 1 ≤ (left l.1 : Fin n) ∨ ((right l.1 : Fin n) : ℝ) + 1 ≤ c) ∧
        Equiv.swap (left l.1) (right l.1) c = c) := fun c => by
    by_cases e : c = left l.1
    · exact Or.inl e
    by_cases e' : c = right l.1
    · exact Or.inr (Or.inl e')
    refine Or.inr (Or.inr ⟨?_, Equiv.swap_apply_of_ne_of_ne e e'⟩)
    simp only [left, right, Fin.ext_iff] at e e'
    rcases Nat.lt_or_ge (c : ℕ) l.1 with g | g
    · exact Or.inl (by simp only [left]; exact_mod_cast g)
    · refine Or.inr (by simp only [right]; exact_mod_cast (by omega : (l.1 : ℕ) + 1 + 1 ≤ c))
  rcases hcases p with rfl | rfl | ⟨gp, ep⟩ <;> rcases hcases p' with rfl | rfl | ⟨gp', ep'⟩
  · exact absurd rfl hne
  · exact absurd (Or.inl ⟨rfl, rfl⟩) hc
  · simp only [Equiv.swap_apply_left, ep']
    rw [le_abs]
    rcases gp' with g | g
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  · exact absurd (Or.inr ⟨rfl, rfl⟩) hc
  · exact absurd rfl hne
  · simp only [Equiv.swap_apply_right, ep']
    rw [le_abs]
    rcases gp' with g | g
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  · simp only [Equiv.swap_apply_left, ep]
    rw [le_abs]
    rcases gp with g | g
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)
  · simp only [Equiv.swap_apply_right, ep]
    rw [le_abs]
    rcases gp with g | g
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)
  · simp only [ep, ep']
    exact le_of_le_of_eq (hsep hne) (by congr 1; ring)

/-- The heights of the two strands of a letter inside its layer. -/
lemma track_singleton_snd (l : Fin (n - 1) × Bool) (t : ℝ) :
    ((track [l]).point (left l.1) t).2 = (if l.2 then -1 else 1) * (layerBump t / 2) ∧
      ((track [l]).point (right l.1) t).2 = (if l.2 then 1 else -1) * (layerBump t / 2) := by
  have hne : right l.1 ≠ left l.1 := fun h => by simp [left, right, Fin.ext_iff] at h
  constructor <;> simp [track, strandY, hne] <;> split_ifs <;> ring

/-- The tracks of words are spread. -/
theorem isSpread_track : ∀ w : BraidWord n, (track w).IsSpread
  | [] => fun t p p' hne h => by
    simp [track, strandX] at h
    have : (1 : ℤ) ≤ |(p : ℤ) - p'| := Int.one_le_abs (sub_ne_zero.2 (by
      exact_mod_cast fun e => hne (Fin.ext e)))
    exact absurd h (not_lt.2 (by exact_mod_cast this))
  | l :: w => by
    intro t p p' hne h
    have e := track_append_point [l] w
    simp only [List.singleton_append] at e
    rw [e, e] at h ⊢
    refine Track.IsSpread.appendAt (fun t p p' hne h => ?_) (isSpread_track w) _ t p p' hne h
    obtain ⟨h0, h1, hp⟩ := eq_of_close_track_singleton l hne h
    have hb := layerBump_pos h0 h1
    obtain ⟨hl, hr⟩ := track_singleton_snd l t
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hl, hr] <;> split_ifs <;> intro e <;> linarith

end BraidWord

end Canon
