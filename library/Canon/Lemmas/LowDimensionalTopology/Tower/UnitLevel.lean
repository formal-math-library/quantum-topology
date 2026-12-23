/-
The flat discs of numbers that cross each edge at most once.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBase
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers

/-!
# Flat discs crossing edges once

Let a face of a tetrahedron have a cocycle of values at most one whose size on each edge is the
number of points of the numbers there.  Then at most one flat disc meets the face, it puts the
classes of the cocycle on its two sides, and it is the middle level of the cocycle: the weights of
the two classes are one half each.  So the flat discs of a list are that level wherever this holds.

## Main results

* `LowDimensionalTopology.Tower.mem_flatBand_zero_iff_middle`: on one tetrahedron.
* `LowDimensionalTopology.Tower.mem_flatSet_iff_middle`: in the space of a list.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing
  NormalSurfaces.Haken.Hierarchy Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ}

/-- **The points of an edge belong to the types of disc that separate its ends.** -/
theorem edgeGaps_eq_sum_types (hx : IsDiscNumbers x) {a b : Fin 4} (hab : a ≠ b) :
    edgeGaps x t a b = 1 + ∑ k : Fin 7,
      if a ∈ separatedCorners k ↔ b ∈ separatedCorners k then 0
      else x (t, k.castLE (by norm_num)) := by
  have key : ∀ (k : Fin 7) (a b c : Fin 4), a ≠ b → c ≠ a → c ≠ b →
      arcNumber (k.castAdd 3) c a + arcNumber (k.castAdd 3) c b =
        if a ∈ separatedCorners k ↔ b ∈ separatedCorners k then 0 else 1 := by decide
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  rw [edgeGaps, dif_neg hab, edgeCount_eq x ⟨(t, a, b), hab⟩ hca hcb, add_comm]
  simp only [arcSum, ← Finset.sum_add_distrib, ← add_mul]
  rw [Fin.sum_univ_add (a := 7) (b := 3), Finset.sum_eq_zero (s := Finset.univ (α := Fin 3))
    fun k _ => by rw [hx.octagon t _ (by simp), mul_zero], add_zero]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [key k a b c hab hca hcb, ite_mul, zero_mul, one_mul]
  rfl

/-- An edge with a point is crossed by a disc. -/
theorem exists_type_of_one_lt_edgeGaps (hx : IsDiscNumbers x) {a b : Fin 4}
    (h : 1 < edgeGaps x t a b) :
    ∃ k : Fin 7, 0 < x (t, k.castLE (by norm_num)) ∧
      ¬(a ∈ separatedCorners k ↔ b ∈ separatedCorners k) := by
  have hab : a ≠ b := fun e => by simp [e, edgeGaps_self] at h
  rw [edgeGaps_eq_sum_types hx hab] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_of_lt_add_right h).ne'
  obtain ⟨hsep, hk⟩ := ite_ne_left_iff.1 hk
  exact ⟨k, Nat.pos_of_ne_zero (Ne.symm hk), hsep⟩

/-- **A face with a cocycle of the size of the numbers is met in its middle level.** -/
theorem mem_flatBand_zero_iff_middle (hx : IsDiscNumbers x) (y : stdSimplex ℝ (Fin 4))
    {z : Fin 4 → Fin 4 → ℤ}
    (hcoc : ∀ a b c, (y : Fin 4 → ℝ) a ≠ 0 → (y : Fin 4 → ℝ) b ≠ 0 → (y : Fin 4 → ℝ) c ≠ 0 →
      z a b + z b c = z a c)
    (hcount : ∀ a b, (y : Fin 4 → ℝ) a ≠ 0 → (y : Fin 4 → ℝ) b ≠ 0 → a ≠ b →
      |z a b| ≤ 1 ∧ (edgeGaps x t a b : ℤ) = |z a b| + 1) :
    y ∈ flatBand x t {0} ↔
      ∃ o, (y : Fin 4 → ℝ) o ≠ 0 ∧ |∑ v, (y : Fin 4 → ℝ) v * (z o v : ℝ)| = 1 / 2 := by
  -- a type of disc that splits the face has one disc, in the middle
  have key : ∀ k : Fin 7, 0 < x (t, k.castLE (by norm_num)) →
      ∀ a, a ∈ separatedCorners k → (y : Fin 4 → ℝ) a ≠ 0 →
      ∀ b, b ∉ separatedCorners k → (y : Fin 4 → ℝ) b ≠ 0 →
        x (t, k.castLE (by norm_num)) = 1 ∧ |z a b| = 1 ∧ discWeight x t k a = 0 ∧
          discWeight x t k b = 2 := fun k hk a ha hya b hb hyb => by
    have hab : a ≠ b := fun e => hb (e ▸ ha)
    obtain ⟨hle, hg⟩ := hcount a b hya hyb hab
    have e := discWeight_sub_eq_edgeGaps hx hk ⟨(a, b), ha, hb⟩
    have h0 := (isLevelSplit_discWeight hx t k).nonpos a ha
    have h1 := (isLevelSplit_discWeight hx t k).le b hb
    have hk' : (1 : ℝ) ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hk
    simp only at e
    have hg2 : (edgeGaps x t a b : ℝ) ≤ 2 := by
      exact_mod_cast (show (edgeGaps x t a b : ℤ) ≤ 2 by omega)
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · exact_mod_cast (show (x (t, k.castLE (by norm_num)) : ℝ) = 1 by linarith)
    · have : (edgeGaps x t a b : ℤ) = 2 := by
        exact_mod_cast (show (edgeGaps x t a b : ℝ) = 2 by linarith)
      omega
  -- then the level and the turns are read from the weight of the far side
  have hmain : ∀ k : Fin 7, 0 < x (t, k.castLE (by norm_num)) →
      ∀ a, a ∈ separatedCorners k → (y : Fin 4 → ℝ) a ≠ 0 →
      ∀ b, b ∉ separatedCorners k → (y : Fin 4 → ℝ) b ≠ 0 →
        x (t, k.castLE (by norm_num)) = 1 ∧
          discLevel x t k y = 2 * ∑ v ∈ (separatedCorners k)ᶜ, (y : Fin 4 → ℝ) v ∧
          ∀ o, (y : Fin 4 → ℝ) o ≠ 0 → |∑ v, (y : Fin 4 → ℝ) v * (z o v : ℝ)| =
            if o ∈ separatedCorners k then ∑ v ∈ (separatedCorners k)ᶜ, (y : Fin 4 → ℝ) v
            else ∑ v ∈ separatedCorners k, (y : Fin 4 → ℝ) v := by
    intro k hk a ha hya b hb hyb
    refine ⟨(key k hk a ha hya b hb hyb).1, ?_, fun o ho => ?_⟩
    · rw [discLevel_eq_sum, Finset.mul_sum, ← Finset.sum_add_sum_compl (separatedCorners k),
        Finset.sum_eq_zero (s := separatedCorners k) fun v hv => ?_, zero_add]
      · refine Finset.sum_congr rfl fun v hv => ?_
        by_cases hyv : (y : Fin 4 → ℝ) v = 0
        · simp [hyv]
        · rw [(key k hk a ha hya v (Finset.mem_compl.1 hv) hyv).2.2.2, mul_comm]
      · by_cases hyv : (y : Fin 4 → ℝ) v = 0
        · simp [hyv]
        · rw [(key k hk v hv hyv b hb hyb).2.2.1, mul_zero]
    -- turns across have size one, turns along vanish
    have hz0 : ∀ c, (y : Fin 4 → ℝ) c ≠ 0 → z c c = 0 := fun c hc => by
      have := hcoc c c c hc hc hc
      omega
    have hanti : ∀ c e, (y : Fin 4 → ℝ) c ≠ 0 → (y : Fin 4 → ℝ) e ≠ 0 → z c e = -z e c :=
      fun c e hc he => by
        have := hcoc c e c hc he hc
        have := hz0 c hc
        omega
    have hcross : ∀ c e, (y : Fin 4 → ℝ) c ≠ 0 → (y : Fin 4 → ℝ) e ≠ 0 →
        ¬(c ∈ separatedCorners k ↔ e ∈ separatedCorners k) → |z c e| = 1 := fun c e hc he hne => by
      by_cases hce : c ∈ separatedCorners k
      · exact (key k hk c hce hc e (fun h => hne (iff_of_true hce h)) he).2.1
      · rw [hanti c e hc he, abs_neg]
        exact (key k hk e (by_contra fun h => hne (iff_of_false hce h)) he c hce hc).2.1
    have hsame : ∀ c e, (y : Fin 4 → ℝ) c ≠ 0 → (y : Fin 4 → ℝ) e ≠ 0 →
        (c ∈ separatedCorners k ↔ e ∈ separatedCorners k) → z c e = 0 := fun c e hc he heq => by
      by_cases hce : c = e
      · exact hce ▸ hz0 c hc
      obtain ⟨f, hf, hfc⟩ : ∃ f, (y : Fin 4 → ℝ) f ≠ 0 ∧
          ¬(c ∈ separatedCorners k ↔ f ∈ separatedCorners k) := by
        by_cases hca : c ∈ separatedCorners k
        · exact ⟨b, hyb, fun h => hb (h.1 hca)⟩
        · exact ⟨a, hya, fun h => hca (h.2 ha)⟩
      have h1 := hcross c f hc hf hfc
      have h2 := hcross e f he hf fun h => hfc (heq.trans h)
      have h3 := hcoc c e f hc he hf
      have h4 := (hcount c e hc he hce).1
      rcases (abs_eq (by norm_num)).1 h1 with h1 | h1 <;>
        rcases (abs_eq (by norm_num)).1 h2 with h2 | h2 <;>
        rw [abs_le] at h4 <;> omega
    obtain ⟨f, hf, hfo⟩ : ∃ f, (y : Fin 4 → ℝ) f ≠ 0 ∧
        ¬(o ∈ separatedCorners k ↔ f ∈ separatedCorners k) := by
      by_cases hoa : o ∈ separatedCorners k
      · exact ⟨b, hyb, fun h => hb (h.1 hoa)⟩
      · exact ⟨a, hya, fun h => hoa (h.2 ha)⟩
    have hv : ∀ v, (y : Fin 4 → ℝ) v * (z o v : ℝ) =
        (z o f : ℝ) * if (o ∈ separatedCorners k ↔ v ∈ separatedCorners k) then 0
          else (y : Fin 4 → ℝ) v := fun v => by
      by_cases hyv : (y : Fin 4 → ℝ) v = 0
      · simp [hyv]
      split_ifs with h
      · simp [hsame o v ho hyv h]
      · have hfv := hsame f v hf hyv (by tauto)
        have := hcoc o f v ho hf hyv
        rw [show z o v = z o f by omega, mul_comm]
    rw [Finset.sum_congr rfl fun v _ => hv v, ← Finset.mul_sum, abs_mul, ← Int.cast_abs,
      hcross o f ho hf hfo, Int.cast_one, one_mul, abs_of_nonneg (Finset.sum_nonneg fun v _ => by
        split_ifs <;> simp [coord_nonneg y v]),
      ← Finset.sum_add_sum_compl (separatedCorners k)]
    split_ifs with hoa
    · rw [Finset.sum_eq_zero (s := separatedCorners k) fun v hv => if_pos (iff_of_true hoa hv),
        zero_add]
      exact Finset.sum_congr rfl fun v hv =>
        if_neg fun h => Finset.mem_compl.1 hv (h.1 hoa)
    · rw [Finset.sum_eq_zero (s := (separatedCorners k)ᶜ) fun v hv =>
        if_pos (iff_of_false hoa (Finset.mem_compl.1 hv)), add_zero]
      exact Finset.sum_congr rfl fun v hv => if_neg fun h => hoa (h.2 hv)
  have htot : ∀ k : Fin 7, ∑ v ∈ separatedCorners k, (y : Fin 4 → ℝ) v +
      ∑ v ∈ (separatedCorners k)ᶜ, (y : Fin 4 → ℝ) v = 1 := fun k => by
    rw [Finset.sum_add_sum_compl, coord_sum]
  constructor
  · rintro ⟨k, j, hj, hR⟩
    have hlev : discLevel x t k y = j + 1 := sub_eq_zero.1 hR
    have hsplit := isLevelSplit_discWeight hx t k
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hj1 : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
    obtain ⟨a, ha, hya⟩ : ∃ a ∈ separatedCorners k, (y : Fin 4 → ℝ) a ≠ 0 := by
      by_contra hno
      push Not at hno
      have : (x (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ discLevel x t k y := by
        rw [discLevel_eq_sum]
        calc (x (t, k.castLE (by norm_num)) : ℝ) + 1
            = ∑ v, (y : Fin 4 → ℝ) v * ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := by
              rw [← Finset.sum_mul, coord_sum, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun v _ => by
            by_cases hv : v ∈ separatedCorners k
            · simp [hno v hv]
            · exact mul_le_mul_of_nonneg_left (hsplit.le v hv) (coord_nonneg y v)
      linarith
    obtain ⟨b, hb, hyb⟩ : ∃ b, b ∉ separatedCorners k ∧ (y : Fin 4 → ℝ) b ≠ 0 := by
      by_contra hno
      push Not at hno
      have : discLevel x t k y ≤ 0 := by
        rw [discLevel_eq_sum]
        refine Finset.sum_nonpos fun v _ => ?_
        by_cases hv : v ∈ separatedCorners k
        · exact mul_nonpos_of_nonneg_of_nonpos (coord_nonneg y v) (hsplit.nonpos v hv)
        · simp [hno v hv]
      linarith
    obtain ⟨hx1, hlev', habs⟩ := hmain k (Nat.zero_lt_of_lt hj) a ha hya b hb hyb
    obtain rfl : j = 0 := by omega
    refine ⟨a, hya, ?_⟩
    rw [habs a hya, if_pos ha]
    push_cast at hlev
    linarith
  · rintro ⟨o, ho, habs⟩
    obtain ⟨v, hyv, hzv⟩ : ∃ v, (y : Fin 4 → ℝ) v ≠ 0 ∧ z o v ≠ 0 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_zero fun v _ => ?_, abs_zero] at habs
      · norm_num at habs
      · by_cases hyv : (y : Fin 4 → ℝ) v = 0
        · simp [hyv]
        · simp [hno v hyv]
    have hov : o ≠ v := by
      rintro rfl
      have := hcoc o o o ho ho ho
      omega
    obtain ⟨hle, hg⟩ := hcount o v ho hyv hov
    obtain ⟨k, hk, hsep⟩ := exists_type_of_one_lt_edgeGaps (t := t) (a := o) (b := v) hx (by
      have := abs_pos.2 hzv
      omega)
    obtain ⟨a, ha, hya, b, hb, hyb⟩ : ∃ a ∈ separatedCorners k, (y : Fin 4 → ℝ) a ≠ 0 ∧
        ∃ b, b ∉ separatedCorners k ∧ (y : Fin 4 → ℝ) b ≠ 0 := by
      by_cases hos : o ∈ separatedCorners k
      · exact ⟨o, hos, ho, v, fun h => hsep (iff_of_true hos h), hyv⟩
      · exact ⟨v, by_contra fun h => hsep (iff_of_false hos h), hyv, o, hos, ho⟩
    obtain ⟨hx1, hlev, habs'⟩ := hmain k hk a ha hya b hb hyb
    refine ⟨k, 0, hk, sub_eq_zero.2 ?_⟩
    have := htot k
    have := habs' o ho
    push_cast
    rw [hlev]
    split_ifs at this <;> linarith

/-- **The flat discs of a list are the middle level of a cocycle of their size.** -/
theorem mem_flatSet_iff_middle {n : ℕ} {d : ℕ × List (List ℕ)}
    {V : Fin n → Fin 4 → Fin (d.1 + 1)} {y : Fin n × Fin 10 → ℕ} (hV : ∀ t, Injective (V t))
    (hy : IsLabelledNumbers V y) (p : tetrahedraSpace d)
    (hspace : ∃ t, ∃ v : stdSimplex ℝ (Fin 4), placeMap V t v = (p : Fin (d.1 + 1) → ℝ))
    {z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ}
    (hcoc : ∀ a b c, (p : Fin (d.1 + 1) → ℝ) a ≠ 0 → (p : Fin (d.1 + 1) → ℝ) b ≠ 0 →
      (p : Fin (d.1 + 1) → ℝ) c ≠ 0 → z a b + z b c = z a c)
    (hcount : ∀ t a b, a ≠ b → (p : Fin (d.1 + 1) → ℝ) (V t a) ≠ 0 →
      (p : Fin (d.1 + 1) → ℝ) (V t b) ≠ 0 →
        |z (V t a) (V t b)| ≤ 1 ∧ (edgeGaps y t a b : ℤ) = |z (V t a) (V t b)| + 1) :
    p ∈ flatSet V y ↔ ∃ o, (p : Fin (d.1 + 1) → ℝ) o ≠ 0 ∧
      |∑ v, (p : Fin (d.1 + 1) → ℝ) v * (z o v : ℝ)| = 1 / 2 := by
  have hp : ∀ t (v : stdSimplex ℝ (Fin 4)), placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
      (v ∈ flatBand y t {0} ↔ ∃ o, (p : Fin (d.1 + 1) → ℝ) o ≠ 0 ∧
        |∑ w, (p : Fin (d.1 + 1) → ℝ) w * (z o w : ℝ)| = 1 / 2) := fun t v hv => by
    have hval : ∀ a, (p : Fin (d.1 + 1) → ℝ) (V t a) = (v : Fin 4 → ℝ) a := fun a => by
      rw [← hv, placeMap_apply_label hV]
    have hsum : ∀ g : Fin (d.1 + 1) → ℝ, ∑ w, (p : Fin (d.1 + 1) → ℝ) w * g w =
        ∑ a, (v : Fin 4 → ℝ) a * g (V t a) := fun g => by
      rw [show ∑ a, (v : Fin 4 → ℝ) a * g (V t a) =
          ∑ w ∈ Finset.univ.image (V t), (p : Fin (d.1 + 1) → ℝ) w * g w by
        rw [Finset.sum_image (hV t).injOn]; simp only [hval]]
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      rw [← hv, placeMap_apply_of_notMem t _ fun b hb =>
        hw (Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩), zero_mul]
    rw [mem_flatBand_zero_iff_middle hy.numbers v (z := fun a b => z (V t a) (V t b))
      (fun a b c ha hb hc => hcoc _ _ _ (by rwa [hval]) (by rwa [hval]) (by rwa [hval]))
      fun a b ha hb hab => hcount t a b hab (by rwa [hval]) (by rwa [hval])]
    constructor
    · rintro ⟨o, ho, h⟩
      exact ⟨V t o, by rwa [hval], by rwa [hsum]⟩
    · rintro ⟨o, ho, h⟩
      obtain ⟨a, rfl⟩ : ∃ a, V t a = o := by
        by_contra hno
        push Not at hno
        exact ho (by rw [← hv, placeMap_apply_of_notMem t _ hno])
      exact ⟨a, by rwa [← hval], by rwa [← hsum fun w => (z (V t a) w : ℝ)]⟩
  constructor
  · rintro ⟨t, v, hv, hvp⟩
    exact (hp t v hvp).1 hv
  · intro h
    obtain ⟨t, v, hv⟩ := hspace
    exact ⟨t, v, (hp t v hv).2 h, hv⟩

end LowDimensionalTopology.Tower
