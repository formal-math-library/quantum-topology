/-
The flat discs that separate two classes of corners in each tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatFibres
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.LabelledNumbers

/-!
# Discs given by signs

A sign at each corner of each tetrahedron gives at most one disc there: the one between the two
classes of corners.  It meets exactly the edges with different signs, each once, and its flat
version is where the weights of the two classes are equal.

## Main definitions and results

* `NormalSurfaces.Haken.signCoords`.
* `NormalSurfaces.Haken.edgeGaps_signCoords`, `NormalSurfaces.Haken.mem_flatBand_signCoords`.
* `NormalSurfaces.Haken.isLabelledNumbers_signCoords`.
-/

open Set NormalSurface Function TetrahedralGluing NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken

/-- Whether the piece of the type `k` separates exactly the corners with different signs. -/
def separatesSigns (s : Fin 4 → Bool) (k : Fin 7) : Bool :=
  decide (∀ a b, (s a = s b) ↔ ((a ∈ separatedCorners k) ↔ (b ∈ separatedCorners k)))

/-- The number of pieces of the type `k` given by signs at the corners. -/
def signType (s : Fin 4 → Bool) (k : Fin 10) : ℕ :=
  if h : k.val < 7 then (if separatesSigns s ⟨k.val, h⟩ then 1 else 0) else 0

variable {τ : Type}

/-- The coordinates given by signs at the corners of tetrahedra. -/
def signCoords (s : τ → Fin 4 → Bool) : τ × Fin 10 → ℕ := fun p => signType (s p.1) p.2

variable (s : τ → Fin 4 → Bool)

/-- The edges crossed by the disc of given signs. -/
theorem arcNumber_signType : ∀ (u : Fin 4 → Bool) (a b c : Fin 4), a ≠ b → c ≠ a → c ≠ b →
    (∑ k, arcNumber k c a * signType u k) + (∑ k, arcNumber k c b * signType u k) =
      if u a = u b then 0 else 1 := by
  decide

/-- **An edge has one point when its ends have different signs, and else none.** -/
theorem edgeGaps_signCoords (t : τ) (a b : Fin 4) :
    edgeGaps (signCoords s) t a b = if a = b then 0 else if s t a = s t b then 1 else 2 := by
  unfold edgeGaps
  split_ifs with h h'
  · rfl
  all_goals
    have e := arcNumber_signType (s t) a b (thirdCorner a b) h (thirdCorner_ne a b).1
      (thirdCorner_ne a b).2
    simp only [edgeCount, arcSum, signCoords]
    simp only [h', if_true, if_false] at e
    omega

/-- At most one piece of a middle type. -/
theorem signType_middle : ∀ (u : Fin 4 → Bool) (k l : Fin 10), IsMiddleType k → IsMiddleType l →
    k ≠ l → signType u k = 0 ∨ signType u l = 0 := by
  unfold IsMiddleType
  decide

/-- The signs give numbers of discs. -/
theorem isDiscNumbers_signCoords : IsDiscNumbers (signCoords s) where
  compatible t k l hk hl hne := signType_middle (s t) k l hk hl hne
  octagon t k hk := by
    simp [signCoords, signType, not_lt.2 hk]

/-- The points of the edges at a separated corner. -/
theorem gaps_of_separatesSigns : ∀ (u : Fin 4 → Bool) (a b : Fin 4),
    separatesSigns u (a.castLE (by norm_num)) = true →
      (if a = b then 0 else if u a = u b then 1 else 2) =
        if b ∈ separatedCorners (a.castLE (by norm_num)) then 0 else 2 := by
  decide

/-- The numbers of the pieces beside a separating square. -/
theorem signType_of_separatesSigns : ∀ (u : Fin 4 → Bool) (l : Fin 3) (b : Fin 4),
    separatesSigns u ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ = true →
      signType u (b.castLE (by norm_num)) = 0 ∧ signType u ⟨l.val + 4, by omega⟩ = 1 := by
  decide

/-- The weights of the level of the only disc. -/
theorem discWeight_signCoords (t : τ) (k : Fin 7) (hk : separatesSigns (s t) k = true) (b : Fin 4) :
    discWeight (signCoords s) t k b = if b ∈ separatedCorners k then 0 else 2 := by
  obtain ⟨k, hk7⟩ := k
  unfold discWeight
  by_cases hk4 : k < 4
  · rw [dif_pos hk4, edgeGaps_signCoords]
    exact_mod_cast gaps_of_separatesSigns (s t) ⟨k, hk4⟩ b hk
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    obtain ⟨h0, h1⟩ := signType_of_separatesSigns (s t) l b hk
    rw [dif_neg hk4]
    simp only [Nat.add_sub_cancel, mem_separatedCorners_square, triangles, squares, signCoords]
    rw [show signType (s t) (b.castLE (by norm_num)) = 0 from h0,
      show signType (s t) ⟨l.val + 4, by omega⟩ = 1 from h1]
    norm_num

/-- A type separating given signs exists exactly for signs that differ somewhere. -/
theorem exists_separatesSigns : ∀ u : Fin 4 → Bool,
    (∃ k, separatesSigns u k = true) ↔ ∃ a b, u a ≠ u b := by
  decide

/-- The corners separated by a type are one of the two classes of signs. -/
theorem mem_separatedCorners_of_separatesSigns : ∀ (u : Fin 4 → Bool) (k : Fin 7),
    separatesSigns u k = true → (∀ b, b ∈ separatedCorners k ↔ u b = false) ∨
      ∀ b, b ∈ separatedCorners k ↔ u b = true := by
  decide

/-- **Near the disc of signs the weights of the two classes are nearly equal.** -/
theorem mem_flatBand_signCoords {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R) (t : τ)
    (y : stdSimplex ℝ (Fin 4)) : y ∈ flatBand (signCoords s) t R ↔
      (∃ a b, s t a ≠ s t b) ∧
        2 * (∑ b, if s t b = true then (y : Fin 4 → ℝ) b else 0) - 1 ∈ R := by
  have hlev : ∀ k, separatesSigns (s t) k = true →
      (discLevel (signCoords s) t k y - 1 ∈ R ↔
        2 * (∑ b, if s t b = true then (y : Fin 4 → ℝ) b else 0) - 1 ∈ R) := by
    intro k hk
    have hsum : discLevel (signCoords s) t k y =
        2 * ∑ b, if b ∈ separatedCorners k then 0 else (y : Fin 4 → ℝ) b := by
      rw [discLevel_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [discWeight_signCoords s t k hk]
      split_ifs <;> ring
    rcases mem_separatedCorners_of_separatesSigns (s t) k hk with h | h
    · rw [hsum]
      refine iff_of_eq (congrArg (fun z : ℝ => 2 * z - 1 ∈ R) (Finset.sum_congr rfl fun b _ => ?_))
      cases hb : s t b <;> simp [h b, hb]
    · have e : (∑ b, if b ∈ separatedCorners k then 0 else (y : Fin 4 → ℝ) b) =
          1 - ∑ b, if s t b = true then (y : Fin 4 → ℝ) b else 0 := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← coord_sum y]
        refine Finset.sum_congr rfl fun b _ => ?_
        cases hb : s t b <;> simp [h b, hb]
      rw [hsum, e]
      constructor <;> intro hR <;> have := hneg _ hR
      · convert this using 1; ring
      · convert this using 1; ring
  simp only [flatBand, mem_ofPred_eq]
  constructor
  · rintro ⟨k, j, hj, hR⟩
    simp only [signCoords, signType, Fin.val_castLE, k.isLt, dite_true, Fin.eta] at hj
    have hk : separatesSigns (s t) k = true := by
      by_contra h
      simp [h] at hj
    obtain rfl : j = 0 := by simpa [hk] using hj
    exact ⟨(exists_separatesSigns _).1 ⟨k, hk⟩, (hlev k hk).1 (by simpa using hR)⟩
  · rintro ⟨hne, hR⟩
    obtain ⟨k, hk⟩ := (exists_separatesSigns _).2 hne
    refine ⟨k, 0, ?_, by simpa using (hlev k hk).2 hR⟩
    simp [signCoords, signType, k.isLt, hk]

/-- **Signs that differ alike on common edges give numbers on labelled tetrahedra.** -/
theorem isLabelledNumbers_signCoords {N : ℕ} {V : τ → Fin 4 → Fin N}
    (hV : ∀ t, Injective (V t)) (hrange : ∀ t u, range (V t) = range (V u) → t = u)
    (hs : ∀ t u b c b' c', V t b = V u b' → V t c = V u c' →
      (s t b = s t c ↔ s u b' = s u c')) : IsLabelledNumbers V (signCoords s) where
  numbers := isDiscNumbers_signCoords s
  label_injective := hV
  eq_of_range_eq := hrange
  edgeGaps_eq t u b c b' c' hb hc := by
    rw [edgeGaps_signCoords, edgeGaps_signCoords]
    have hiff : b = c ↔ b' = c' :=
      ⟨fun e => hV u (by rw [← hb, ← hc, e]), fun e => hV t (by rw [hb, hc, e])⟩
    simp only [hiff, hs t u b c b' c' hb hc]

end NormalSurfaces.Haken
