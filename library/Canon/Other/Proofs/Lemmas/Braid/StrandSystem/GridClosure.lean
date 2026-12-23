import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Cabled
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Satellite

/-!
# The parallels of a closed braid are the closure of its cable word

A letter cabled by `q` parallels is drawn with the same order in depth as the grid of `q ²` letters
between its two blocks, and has the same permutation. So inside a closed braid the parallels of a
word may be exchanged, letter by letter, for the cable word.

## Main results

* `Canon.CableFormula.isIsotopic_close_cabled`: a word followed by the parallels of a second one
  closes to the closed link of the first word followed by the cable word of the second.
-/

noncomputable section

open Set Function
open Canon.BraidWord (layerBump layerBump_pos layerBump_outside)

namespace Canon

namespace BraidWord

open BraidGroup StrandSystem

variable {n : ℕ}

/-- A product is ordered in depth when its two factors are, the order being carried along. -/
lemma FrontOrdered.append : ∀ {u v : BraidWord n} {r : Fin n → ℤ}, FrontOrdered u r →
    FrontOrdered v (r ∘ toPerm (ofWord u)) → FrontOrdered (u ++ v) r
  | [], v, r, _, hv => by simpa using hv
  | l :: u, v, r, hu, hv => ⟨hu.1, hu.2.append (by
      rwa [toPerm_ofWord_cons, Equiv.Perm.coe_mul, ← comp_assoc] at hv)⟩

end BraidWord

namespace CableFormula

open BraidGroup BraidWord StrandSystem

variable {n q : ℕ}

/-- The permutation of a word given by its numbered letters. -/
lemma toPerm_ofWord_toWord {N : ℕ} {v : List (ℕ × Bool)} (hv : ∀ a ∈ v, a.1 + 2 ≤ N) (p : Fin N) :
    ((toPerm (ofWord (toWord N v)) p : Fin N) : ℕ) = natPerm (v.map Prod.fst) p := by
  rw [toPerm_ofWord_eq, natLetters_toWord hv]

/-- Numbered letters in a row give words in a row. -/
lemma toWord_append (N : ℕ) (u v : List (ℕ × Bool)) :
    toWord N (u ++ v) = toWord N u ++ toWord N v :=
  List.filterMap_append

/-- The rank relation at a letter: the strand from the right is in front at a positive one. -/
def IsInFront (s : Bool) (x y : ℤ) : Prop := if s then x < y else y < x

/-- A row is ordered when each strand it passes is on the side given by the sign. -/
lemma frontOrdered_rowLetters {N : ℕ} (s : Bool) : ∀ (b o : ℕ) (r : Fin N → ℤ) (hb : o + b < N),
    (∀ j : Fin N, o < (j : ℕ) → (j : ℕ) ≤ o + b → IsInFront s (r j) (r ⟨o, by omega⟩)) →
      FrontOrdered (toWord N ((rowLetters b).map fun i => (o + i, s))) r
  | 0, o, r, _, _ => by simp [rowLetters, toWord, FrontOrdered]
  | b + 1, o, r, hb, h => by
    have e : (rowLetters (b + 1)).map (fun i => (o + i, s)) =
        (o, s) :: (rowLetters b).map fun i => (o + 1 + i, s) := by
      simp [rowLetters, List.range_succ_eq_map, Function.comp_def]
      intro a _
      omega
    rw [e, toWord, List.filterMap_cons]
    simp only [dif_pos (show o < N - 1 by omega)]
    refine ⟨?_, ?_⟩
    · have := h ⟨o + 1, by omega⟩ (by simp) (by simp)
      cases s <;> simpa [IsInFront, left, right] using this
    · refine frontOrdered_rowLetters s b (o + 1) _ (by omega) fun j hj hj' => ?_
      have e1 : Equiv.swap (left ⟨o, by omega⟩) (right ⟨o, by omega⟩) j = j :=
        Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff]; omega)
          (by simp [right, Fin.ext_iff]; omega)
      have e2 : Equiv.swap (left ⟨o, by omega⟩) (right ⟨o, by omega⟩) (⟨o + 1, by omega⟩ : Fin N) =
          ⟨o, by omega⟩ := by
        simp only [left, right]
        exact Equiv.swap_apply_right _ _
      simp only [comp_apply, e1, e2]
      exact h j (by omega) (by omega)

/-- A grid is ordered when the right block is on the side given by the sign. -/
lemma frontOrdered_gridLetters {N : ℕ} (s : Bool) {b : ℕ} : ∀ (a o : ℕ) (r : Fin N → ℤ),
    o + a + b ≤ N →
    (∀ i j : Fin N, o ≤ (i : ℕ) → (i : ℕ) < o + a → o + a ≤ (j : ℕ) → (j : ℕ) < o + a + b →
      IsInFront s (r j) (r i)) →
      FrontOrdered (toWord N ((gridLetters a b).map fun i => (o + i, s))) r
  | 0, o, r, _, _ => by simp [gridLetters, toWord, FrontOrdered]
  | a + 1, o, r, hb, h => by
    have e : (gridLetters (a + 1) b).map (fun i => (o + i, s)) =
        ((gridLetters a b).map fun i => (o + 1 + i, s)) ++
          (rowLetters b).map fun i => (o + i, s) := by
      simp [gridLetters, Function.comp_def, add_assoc]
    rw [e, toWord_append]
    refine FrontOrdered.append (frontOrdered_gridLetters s a (o + 1) r (by omega)
      fun i j h₁ h₂ h₃ h₄ => h i j (by omega) (by omega) (by omega) (by omega)) ?_
    have hperm : ∀ p : Fin N,
        ((toPerm (ofWord (toWord N ((gridLetters a b).map fun i => (o + 1 + i, s)))) p : Fin N) :
          ℕ) = if o + 1 ≤ (p : ℕ) then o + 1 + natPerm (gridLetters a b) (p - (o + 1)) else p := by
      intro p
      rw [toPerm_ofWord_toWord ?_, List.map_map]
      · exact natPerm_shift (o + 1) _ _
      · rintro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have := add_two_le_of_mem_gridLetters hi
        simp only
        omega
    refine frontOrdered_rowLetters s b o _ (by omega) fun j hj hj' => h _ _ ?_ ?_ ?_ ?_
    all_goals
      rw [hperm]
      simp only [natPerm_gridLetters]
      split_ifs <;> omega

/-- The grid of one cabled letter. -/
abbrev gridWord (q : ℕ) (l : Fin (n - 1) × Bool) : BraidWord (n * q) :=
  toWord (n * q) (cableLetters q (natLetters [l]))

/-- The rank that orders a cabled letter in depth: the front block first. -/
def blockRank (q : ℕ) (l : Fin (n - 1) × Bool) (p : Fin (n * q)) : ℤ :=
  if (finProdFinEquiv.symm p).1 = (if l.2 then right l.1 else left l.1) then
    (p : ℕ) - (n * q : ℕ) else (p : ℕ)

lemma blockRank_injective (q : ℕ) (l : Fin (n - 1) × Bool) : Injective (blockRank q l) := by
  intro p p' h
  have := p.isLt
  have := p'.isLt
  unfold blockRank at h
  split_ifs at h <;> exact Fin.ext (by omega)

/-- A front parallel has the smaller rank. -/
lemma blockRank_lt {l : Fin (n - 1) × Bool} {j : Fin n} (i i' : Fin q)
    (hj : j ≠ if l.2 then right l.1 else left l.1) :
    blockRank q l (finProdFinEquiv ((if l.2 then right l.1 else left l.1), i')) <
      blockRank q l (finProdFinEquiv (j, i)) := by
  simp only [blockRank, Equiv.symm_apply_apply, if_neg hj, if_true]
  have := (finProdFinEquiv ((if l.2 then right l.1 else left l.1), i')).isLt
  omega

/-- The grid of a letter is ordered by the rank of its blocks. -/
lemma frontOrdered_gridWord (q : ℕ) (l : Fin (n - 1) × Bool) :
    FrontOrdered (gridWord q l) (blockRank q l) := by
  have hl := l.1.isLt
  have e : cableLetters q (natLetters [l]) =
      (gridLetters q q).map fun i => (q * (l.1 : ℕ) + i, l.2) := by
    simp [cableLetters, natLetters, Function.comp_def]
  have hN : q * (l.1 : ℕ) + q + q ≤ n * q := by
    have := Nat.mul_le_mul_right q (show (l.1 : ℕ) + 2 ≤ n by omega)
    nlinarith
  rw [gridWord, e]
  refine frontOrdered_gridLetters l.2 q (q * (l.1 : ℕ)) _ hN fun i j h₁ h₂ h₃ h₄ => ?_
  obtain ⟨⟨a, i₀⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, j₀⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hi₀ := i₀.isLt
  have hj₀ := j₀.isLt
  simp only [finProdFinEquiv_apply_val] at h₁ h₂ h₃ h₄
  obtain rfl : a = left l.1 := Fin.ext <| by
    show (a : ℕ) = l.1
    rcases lt_trichotomy (a : ℕ) l.1 with g | g | g
    · have := Nat.mul_le_mul_left q (show (a : ℕ) + 1 ≤ l.1 from g); nlinarith
    · exact g
    · have := Nat.mul_le_mul_left q (show (l.1 : ℕ) + 1 ≤ a from g); nlinarith
  obtain rfl : c = right l.1 := Fin.ext <| by
    show (c : ℕ) = (l.1 : ℕ) + 1
    rcases lt_trichotomy (c : ℕ) ((l.1 : ℕ) + 1) with g | g | g
    · have := Nat.mul_le_mul_left q (show (c : ℕ) + 1 ≤ l.1 + 1 from g); nlinarith
    · exact g
    · have := Nat.mul_le_mul_left q (show (l.1 : ℕ) + 1 + 1 ≤ c from g); nlinarith
  have hne : left l.1 ≠ right l.1 := left_ne_right _
  unfold IsInFront
  cases hs : l.2
  · simpa [hs] using blockRank_lt (l := l) j₀ i₀ (by simpa [hs] using hne.symm)
  · simpa [hs] using blockRank_lt (l := l) i₀ j₀ (by simpa [hs] using hne)

/-- A cabled letter is ordered by the rank of its blocks. -/
lemma isDepthOrdered_cabled_letter (q : ℕ) (l : Fin (n - 1) × Bool) :
    ((track [l]).cabled (isSpread_track [l]) q).IsDepthOrdered fun p => -blockRank q l p := by
  intro t p p' hne h
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective p'
  simp only [Track.cabled, Equiv.symm_apply_apply] at h ⊢
  have hq : (0 : ℝ) < q := by exact_mod_cast i.pos
  have hi : ((i : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
  have hi' : ((i' : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast i'.isLt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ (i' : ℕ) := Nat.cast_nonneg _
  have hjj : j ≠ j' := by
    rintro rfl
    exact hne (congrArg _ (Prod.ext rfl (Fin.ext (by exact_mod_cast
      (by linarith : ((i : ℕ) : ℝ) = (i' : ℕ))))))
  obtain ⟨t0, t1, hp⟩ := eq_of_close_track_singleton l hjj (t := t) (by
    rw [abs_lt]; constructor <;> nlinarith)
  have hb := layerBump_pos t0 t1
  obtain ⟨hl, hr⟩ := track_singleton_snd l t
  rw [← mul_sub, mul_assoc]
  refine mul_pos hq ?_
  push_cast
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hl, hr]
  · cases hs : l.2
    · have := blockRank_lt (l := l) i' i (j := right l.1)
        (by simpa [hs] using (left_ne_right _).symm)
      simp only [hs, Bool.false_eq_true, if_false] at this ⊢
      have : ((_ : ℤ) : ℝ) < _ := Int.cast_lt.2 this
      nlinarith
    · have := blockRank_lt (l := l) i i' (j := left l.1) (by simpa [hs] using left_ne_right _)
      simp only [hs, if_true] at this ⊢
      have : ((_ : ℤ) : ℝ) < _ := Int.cast_lt.2 this
      nlinarith
  · cases hs : l.2
    · have := blockRank_lt (l := l) i i' (j := right l.1)
        (by simpa [hs] using (left_ne_right _).symm)
      simp only [hs, Bool.false_eq_true, if_false] at this ⊢
      have : ((_ : ℤ) : ℝ) < _ := Int.cast_lt.2 this
      nlinarith
    · have := blockRank_lt (l := l) i' i (j := left l.1) (by simpa [hs] using left_ne_right _)
      simp only [hs, if_true] at this ⊢
      have : ((_ : ℤ) : ℝ) < _ := Int.cast_lt.2 this
      nlinarith

/-- A cabled letter and its grid move the positions alike. -/
lemma perm_track_gridWord (q : ℕ) (l : Fin (n - 1) × Bool) :
    (track (gridWord q l)).perm = ((track [l]).cabled (isSpread_track [l]) q).perm := by
  have hb : ∀ a ∈ cableLetters q (natLetters [l]), a.1 + 2 ≤ n * q := fun a =>
    add_two_le_of_mem_cableLetters fun b hb => add_two_le_of_mem_natLetters hb
  have key : ∀ j i, toPerm (ofWord (gridWord q l)) (finProdFinEquiv (j, i)) =
      finProdFinEquiv (Equiv.swap (left l.1) (right l.1) j, i) := fun j i => Fin.ext <| by
    rw [toPerm_ofWord_toWord hb, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    simp only
    rw [add_comm (i : ℕ), natPerm_cableLetters _ _ _ i.isLt, ← toPerm_ofWord_eq,
      toPerm_ofWord_cons]
    simp [add_comm]
  refine Equiv.ext fun p => ?_
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  show (toPerm (ofWord (gridWord q l)))⁻¹ _ = _
  have e : (track [l]).perm = Equiv.swap (left l.1) (right l.1) := by
    show (toPerm (ofWord [l]))⁻¹ = _
    rw [toPerm_cons]
    simp
  rw [Track.cabled_perm_apply, Equiv.Perm.inv_eq_iff_eq, key, e, Equiv.swap_apply_self]

/-- A word followed by the parallels of a second one closes to the closed link of the first word
followed by the cable word of the second. -/
theorem isIsotopic_close_cabled (q : ℕ) : ∀ (v : BraidWord n) (x : BraidWord (n * q)) {L : ℝ}
    (hL : (x.length : ℝ) + v.length ≤ L) (hL₀ : 0 < L),
    (((track x).appendAt ((track v).cabled (isSpread_track v) q) x.length le_rfl).close L hL
      hL₀).toLink.IsIsotopic (closedLink (x ++ toWord (n * q) (cableLetters q (natLetters v))))
  | [], x, L, hL, hL₀ => by
    have e : x ++ toWord (n * q) (cableLetters q (natLetters ([] : BraidWord n))) = x := by
      simp [natLetters, cableLetters, toWord]
    have hpt : ∀ p t, ((track x).appendAt ((track ([] : BraidWord n)).cabled (isSpread_track []) q)
        x.length le_rfl).point p t = (track x).point p t := by
      intro p t
      generalize hp' : (track x).perm p = p'
      obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p'
      simp only [Track.appendAt, hp', Track.cabled, Equiv.symm_apply_apply]
      simp [track, strandX, strandY, base]
      ring
    have hperm : ((track x).appendAt ((track ([] : BraidWord n)).cabled (isSpread_track []) q)
        x.length le_rfl).perm = (track x).perm := by
      refine Equiv.ext fun p => base_injective ?_
      rw [← Track.after _ p L hL, hpt, (track x).after p L ((show ((x.length : ℕ) : ℝ) ≤
        x.length + ([] : BraidWord n).length by simp).trans hL)]
    rw [e]
    exact (x.isIsotopic_closedLink_close hperm hpt hL (le_trans (by simp [track]) hL) hL₀).symm
  | l :: v, x, L, hL, hL₀ => by
    set C₁ := (track [l]).cabled (isSpread_track [l]) q
    set C := (track v).cabled (isSpread_track v) q
    set G := gridWord q l with hG
    set E : ℝ := (G.length : ℝ) + 1 with hE
    have hx0 : (0 : ℝ) ≤ x.length := Nat.cast_nonneg _
    have hv0 : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
    have hG0 : (0 : ℝ) ≤ G.length := Nat.cast_nonneg _
    have hC₁ : C₁.len = 1 := by simp [C₁, Track.cabled, track]
    have hC : C.len = v.length := rfl
    have hGlen : (track G).len = G.length := rfl
    set M : ℝ := L + E with hM
    have hlen : ((l :: v).length : ℝ) = v.length + 1 := by simp
    -- the parallels of the first letter and of the rest, one after the other
    have hd : (x.length : ℝ) + 1 + v.length ≤ L := by linarith
    set T₁ := (track x).appendAt C₁ x.length le_rfl
    have hpt : ∀ p t, ((track x).appendAt ((track (l :: v)).cabled (isSpread_track _) q) x.length
        le_rfl).point p t =
            (T₁.appendAt C (x.length + 1) (add_le_add le_rfl hC₁.le)).point p t := by
      intro p t
      have e : ∀ p' t', ((track (l :: v)).cabled (isSpread_track _) q).point p' t' =
          (C₁.appendAt C 1 hC₁.le).point p' t' := by
        intro p' t'
        rw [← Track.cabled_point_appendAt (track [l]) (track v) (isSpread_track _)
          (isSpread_track _) q (d := 1) (by simp [track])]
        simp only [Track.cabled]
        have := track_append_point [l] v (finProdFinEquiv.symm p').1 t'
        simp only [List.singleton_append, List.length_singleton, Nat.cast_one] at this
        rw [this]
      simp only [Track.appendAt, T₁] at e ⊢
      rw [e, sub_sub]
      simp only [Equiv.Perm.mul_apply]
      abel
    have hperm : ((track x).appendAt ((track (l :: v)).cabled (isSpread_track _) q) x.length
        le_rfl).perm = (T₁.appendAt C (x.length + 1) (add_le_add le_rfl hC₁.le)).perm := by
      refine Equiv.ext fun p => base_injective ?_
      rw [← Track.after _ p L hL, hpt, Track.after _ p L]
      show (x.length : ℝ) + 1 + v.length ≤ L
      exact hd
    rw [Track.close_congr hperm hpt hL hd hL₀]
    have hA : C₁.len ≤ E := by rw [hC₁]; linarith
    have hB : (track G).len ≤ E := by rw [hGlen]; linarith
    have hMlen : (x.length : ℝ) + E + C.len ≤ M := by rw [hC]; linarith
    have hM₀ : 0 < M := by linarith
    have hGM : (x.length : ℝ) + G.length + v.length ≤ M := by linarith
    -- more time for the parallels, then their grid, then less time
    refine ((track x).isIsotopic_close_replace C (U := C₁) (U' := C₁) le_rfl hC₁.le hA hd hL₀
      hMlen hM₀ rfl (fun _ => C₁.point) (fun p => (C₁.contDiff p).comp contDiff_snd)
      (fun _ _ => C₁.before) (fun u hu p t ht => C₁.after p t (le_trans ?_ ht))
      (fun _ _ => C₁.injective) (fun _ _ => rfl) (fun _ _ => rfl)).trans ?_
    · rw [hC₁]; nlinarith [hu.1, hu.2]
    refine ((track x).isIsotopic_close_of_isDepthOrdered C
      (fun a b e => blockRank_injective q l (by simpa using e))
      (isDepthOrdered_cabled_letter q l) (isDepthOrdered_track (frontOrdered_gridWord q l))
      (perm_track_gridWord q l) le_rfl (by linarith) hA hB hMlen hM₀).trans ?_
    refine ((track x).isIsotopic_close_replace C (U := track G) (U' := track G)
      (a := (x.length : ℝ)) (e := E) (e' := (G.length : ℝ)) le_rfl hB le_rfl
      hMlen hM₀ (show (x.length : ℝ) + G.length + C.len ≤ M by rw [hC]; exact hGM) hM₀ rfl
      (fun _ => (track G).point) (fun p => ((track G).contDiff p).comp contDiff_snd)
      (fun _ _ => (track G).before) (fun u hu p t ht => (track G).after p t (le_trans ?_ ht))
      (fun _ _ => (track G).injective) (fun _ _ => rfl) (fun _ _ => rfl)).trans ?_
    · rw [hGlen]; nlinarith [hu.1, hu.2]
    have hxG : ((x ++ G).length : ℝ) = x.length + G.length := by simp
    have hfin : ((x ++ G).length : ℝ) + v.length ≤ M := hxG ▸ hGM
    refine (congrArg (fun P : StrandSystem (n * q) => P.toLink.IsIsotopic _)
      (Track.close_congr (S := (track (x ++ G)).appendAt C (x ++ G).length le_rfl) ?_ ?_ _ hfin
        hM₀)).mpr ?_
    · simp [Track.appendAt, track_append_perm]
    · intro p t
      show _ = (track (x ++ G)).point p t + (C.point ((track (x ++ G)).perm p) _ - _)
      rw [track_append_point, track_append_perm, hxG]
      simp [Track.appendAt]
    have := isIsotopic_close_cabled q v (x ++ G) hfin hM₀
    rwa [show x ++ toWord (n * q) (cableLetters q (natLetters (l :: v))) =
      x ++ G ++ toWord (n * q) (cableLetters q (natLetters v)) by
        rw [List.append_assoc, hG, gridWord, ← toWord_append]
        simp [cableLetters, natLetters]]

end CableFormula

end Canon
