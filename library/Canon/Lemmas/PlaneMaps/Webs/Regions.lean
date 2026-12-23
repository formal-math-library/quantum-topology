/-
Every region of a drawing comes to a row.
-/
import Canon.Lemmas.PlaneMaps.Deform.Beside
import Canon.Lemmas.PlaneMaps.Germs
import Mathlib.Analysis.Complex.Convex

/-!
# The regions of a drawing

A point off the figure of a drawing is joined, off the figure, to a point of a row between two ends.

## Main results

* `CategoryTheory.PivotalCategoryB.exists_gap`
-/

open CategoryTheory MonoidalCategory StringDiagram Set

universe t v u

namespace CategoryTheory.PivotalCategoryB

open GraphMarks

/-- Between the lines from the ends of a row to their places half way, a point is joined to a point
between two ends. -/
theorem exists_gap_of_lines (p m n : ℕ) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : ∀ i < n, x ≠ (1 - t) * i + t * midPlace p m i) : ∃ k ≤ n, ∀ r ∈ Icc (0 : ℝ) 1, ∀ i < n,
      (1 - r) * x + r * (k - 1 / 2) ≠ (1 - (1 - r) * t) * i + (1 - r) * t * midPlace p m i := by
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, (k = n ∨ x < (1 - t) * k + t * midPlace p m k) ∧
      ∀ i < k, ¬(i = n ∨ x < (1 - t) * i + t * midPlace p m i) :=
    have h : ∃ k, k = n ∨ x < (1 - t) * k + t * midPlace p m k := ⟨n, .inl rfl⟩
    ⟨Nat.find h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩
  refine ⟨k, not_lt.1 fun h => hmin n h (.inl rfl), fun r hr i hi => ?_⟩
  have e : (1 - (1 - r) * t) * i + (1 - r) * t * midPlace p m i =
      (1 - r) * ((1 - t) * i + t * midPlace p m i) + r * i := by ring
  rw [e]
  have hlt : ∀ {a b c d : ℝ}, a < b → c < d → (1 - r) * a + r * c < (1 - r) * b + r * d := by
    intro a b c d hab hcd
    obtain rfl | hr₀ := hr.1.eq_or_lt
    · linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hr.2))
        (mul_lt_mul_of_pos_left hcd hr₀)
  obtain hik | hik := lt_or_ge i k
  · have h₂ : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    exact ne_of_gt (hlt ((not_lt.1 fun h => hmin i hik (.inr h)).lt_of_ne (hx i hi).symm)
      (by linarith))
  · have h₁ := hk.resolve_left (hik.trans_lt hi).ne
    have h₂ : (k : ℝ) ≤ i := Nat.cast_le.2 hik
    have h₃ : (midPlace p m k : ℝ) ≤ midPlace p m i := by
      refine Nat.cast_le.2 ?_
      unfold midPlace
      split_ifs <;> omega
    exact ne_of_lt (hlt (h₁.trans_le (add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 ht.2))
      (mul_le_mul_of_nonneg_left h₃ ht.1))) (by linarith))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {K : Empty → SignedCoupon obj}

/-- The highest points of a figure are the ends of its last row. -/
theorem exists_eq_of_mem_picture {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {x : ℂ},
    x ∈ picture K d → x.im = d.length → ∃ i < (ends K b).length, x = ⟨i, d.length⟩
  | _, .nil, _, hx, _ => absurd hx (notMem_empty _)
  | _, .cons d l, x, hx, h => by
    have h' : x.im = d.length + 1 := h.trans (Nat.cast_succ _)
    obtain hx | (rfl | hx) | hx := hx
    · linarith [im_le_of_mem_picture d hx]
    · norm_num at h'
    · obtain ⟨i, -, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨r, hr, rfl⟩ := mem_lower_iff.1 hx
      linarith [show (d.length : ℝ) + r / 2 = d.length + 1 from h', hr.2]
    · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨r, hr, rfl⟩ := mem_upper_iff.1 hx
      have hr₀ : r = 0 := by linarith [show (d.length : ℝ) + 1 - r / 2 = d.length + 1 from h']
      exact ⟨i, hi, Complex.ext (by simp [hr₀]) h⟩

/-- The ends of the last row of a drawing that begins with nothing lie on its figure. -/
theorem mem_picture_of_lt : ∀ {b : Drawings K} (d : drawingRow K [] ⟶ b) {i : ℕ},
    i < (ends K b).length → (⟨i, d.length⟩ : ℂ) ∈ picture K d
  | _, .nil, _, h => absurd h (Nat.not_lt_zero _)
  | _, .cons d l, i, h => .inr (.inr (mem_biUnion h (by
      have e : ((Quiver.Path.cons d l).length : ℝ) = d.length + 1 := Nat.cast_succ _
      rw [e]
      exact right_mem_segment ℝ _ _)))

/-- A point off the figure of a part of a drawing is joined to a point of a row between two ends. -/
theorem exists_gap_of_le : ∀ {b : Drawings K} (d : drawingRow K [] ⟶ b) {z : ℂ}, z ∉ picture K d →
    z.im ≤ d.length → ∃ (p q : List (L × Bool)) (A : drawingRow K [] ⟶ drawingRow K (p ++ q))
      (B : drawingRow K (p ++ q) ⟶ b), d = A ≫ B ∧
        Disjoint (segment ℝ z ⟨p.length - 1 / 2, A.length⟩) (picture K d)
  | _, .nil, z, _, _ => ⟨[], [], 𝟙 _, 𝟙 _, rfl, disjoint_bot_right⟩
  | c, .cons (b := b) d l, z, hz, h => by
    have hlen : ((Quiver.Path.cons d l).length : ℝ) = d.length + 1 := Nat.cast_succ _
    rw [hlen] at h
    have hseg : ∀ {k g : ℝ} {w : ℂ}, w ∈ segment ℝ z ⟨k, g⟩ → ∃ r ∈ Icc (0 : ℝ) 1,
        w.re = (1 - r) * z.re + r * k ∧ w.im = (1 - r) * z.im + r * g := by
      intro k g w hw
      rw [segment_eq_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      exact ⟨r, hr, by simp, by simp⟩
    have hsplit : ∀ {a : List (L × Bool)} {k : ℕ}, k ≤ a.length →
        ∃ p q, a = p ++ q ∧ k = p.length := fun {a k} hk =>
      ⟨a.take k, a.drop k, (List.take_append_drop k a).symm, (List.length_take_of_le hk).symm⟩
    obtain h₀ | h₀ := le_or_gt z.im d.length
    · obtain ⟨p, q, A, B, rfl, hS⟩ := exists_gap_of_le d (fun h' => hz (.inl h')) h₀
      refine ⟨p, q, A, .cons B l, rfl,
        disjoint_union_right.2 ⟨hS, disjoint_left.2 fun w hw hw' => ?_⟩⟩
      obtain ⟨r, hr, -, him⟩ := hseg hw
      have hA : (A.length : ℝ) ≤ (A ≫ B).length :=
        Nat.cast_le.2 ((Nat.le_add_right _ _).trans_eq (Quiver.Path.length_comp A B).symm)
      have hle : w.im ≤ (A ≫ B).length := by
        rw [him]
        nlinarith [hr.1, hr.2, mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hr.2),
          mul_le_mul_of_nonneg_left hA hr.1]
      obtain (rfl | hw') | hw' := hw'
      · norm_num at hle
      · obtain ⟨i, hi, hw'⟩ := mem_iUnion₂.1 hw'
        obtain ⟨s, hs, rfl⟩ := mem_lower_iff.1 hw'
        have hs₀ : s = 0 := by
          have : (A ≫ B).length + s / 2 ≤ ((A ≫ B).length : ℝ) := hle
          linarith [hs.1]
        subst hs₀
        refine disjoint_left.1 hS hw ?_
        convert mem_picture_of_lt (A ≫ B) hi using 2 <;> simp
      · obtain ⟨i, -, hw'⟩ := mem_iUnion₂.1 hw'
        obtain ⟨s, hs, rfl⟩ := mem_upper_iff.1 hw'
        have : ((A ≫ B).length : ℝ) + 1 - s / 2 ≤ (A ≫ B).length := hle
        linarith [hs.2]
    obtain h₁ | h₁ := le_or_gt z.im (d.length + 1 / 2)
    · obtain ⟨k, hk, hline⟩ := exists_gap_of_lines l.1.1.length (pieceDom K l.1.2.1).length
        (ends K b).length (x := z.re) (t := 2 * (z.im - d.length)) ⟨by linarith, by linarith⟩
        fun i hi e => hz (.inr (.inl (.inr (mem_biUnion hi (mem_lower_iff.2
          ⟨_, ⟨by linarith, by linarith⟩, Complex.ext e (by simp)⟩)))))
      obtain ⟨p, q, rfl, rfl⟩ := hsplit hk
      refine ⟨p, q, d, .cons .nil l, rfl, disjoint_left.2 fun w hw hw' => ?_⟩
      obtain ⟨r, hr, hre, him⟩ := hseg hw
      change w.im = (1 - r) * z.im + r * d.length at him
      have hwz : d.length + 1 / 2 ≤ w.im → False := by
        intro h₂
        have hr₀ : r = 0 := by
          by_contra hne
          nlinarith [mul_pos (hr.1.lt_of_ne' hne) (sub_pos.2 h₀)]
        subst hr₀
        exact hz (Complex.ext (z := w) (w := z) (by simpa using hre) (by simpa using him) ▸ hw')
      obtain hw' | (rfl | hw') | hw' := hw'
      · have hr₁ : r = 1 := by
          by_contra hne
          nlinarith [mul_pos (sub_pos.2 (hr.2.lt_of_ne hne)) (sub_pos.2 h₀),
            im_le_of_mem_picture d hw']
        subst hr₁
        obtain ⟨i, hi, rfl⟩ := exists_eq_of_mem_picture d hw' (by rw [him]; ring)
        exact hline 1 hr i hi (hre.symm.trans (by simp))
      · exact hwz le_rfl
      · obtain ⟨i, hi, hw'⟩ := mem_iUnion₂.1 hw'
        obtain ⟨s, hs, rfl⟩ := mem_lower_iff.1 hw'
        have hs₀ : s = (1 - r) * (2 * (z.im - d.length)) := by
          linarith [show (d.length : ℝ) + s / 2 = (1 - r) * z.im + r * d.length from him]
        exact hline r hr i hi (hre.symm.trans (by rw [← hs₀]))
      · obtain ⟨i, hi, hw'⟩ := mem_iUnion₂.1 hw'
        obtain ⟨s, hs, rfl⟩ := mem_upper_iff.1 hw'
        exact hwz (by linarith [hs.2])
    · obtain ⟨k, hk, hline⟩ := exists_gap_of_lines l.1.1.length (pieceCod K l.1.2.1).length
        (ends K c).length (x := z.re) (t := 2 * (d.length + 1 - z.im)) ⟨by linarith, by linarith⟩
        fun i hi e => hz (.inr (.inr (mem_biUnion hi (mem_upper_iff.2
          ⟨_, ⟨by linarith, by linarith⟩, Complex.ext e (by simp)⟩))))
      obtain ⟨p, q, rfl, rfl⟩ := hsplit hk
      refine ⟨p, q, .cons d l, .nil, rfl, disjoint_left.2 fun w hw hw' => ?_⟩
      obtain ⟨r, hr, hre, him⟩ := hseg hw
      change w.im = (1 - r) * z.im + r * (Quiver.Path.cons d l).length at him
      rw [hlen] at him
      have hwz : d.length + 1 / 2 < w.im := by
        rw [him]
        nlinarith [mul_nonneg hr.1 (sub_nonneg.2 h)]
      obtain hw' | (rfl | hw') | hw' := hw'
      · linarith [im_le_of_mem_picture d hw']
      · exact hwz.false
      · obtain ⟨i, hi, hw'⟩ := mem_iUnion₂.1 hw'
        obtain ⟨s, hs, rfl⟩ := mem_lower_iff.1 hw'
        linarith [show (d.length : ℝ) + 1 / 2 < d.length + s / 2 from hwz, hs.2]
      · obtain ⟨i, hi, hw'⟩ := mem_iUnion₂.1 hw'
        obtain ⟨s, hs, rfl⟩ := mem_upper_iff.1 hw'
        have hs₀ : s = (1 - r) * (2 * (d.length + 1 - z.im)) := by
          linarith [show (d.length : ℝ) + 1 - s / 2 = (1 - r) * z.im + r * (d.length + 1) from him]
        exact hline r hr i hi (hre.symm.trans (by rw [← hs₀]))

/-- **A point off the figure of a drawing is joined to a point of a row between two ends.** -/
theorem exists_gap (D : drawingRow K [] ⟶ drawingRow K []) {z : ℂ} (hz : z ∉ picture K D) :
    ∃ (p q : List (L × Bool)) (A : drawingRow K [] ⟶ drawingRow K (p ++ q))
      (B : drawingRow K (p ++ q) ⟶ drawingRow K []), D = A ≫ B ∧
        Disjoint (segment ℝ z ⟨p.length - 1 / 2, A.length⟩) (picture K D) := by
  obtain h | h := le_or_gt z.im D.length
  · exact exists_gap_of_le D hz h
  refine ⟨[], [], D, 𝟙 _, rfl, disjoint_left.2 fun w hw hw' => ?_⟩
  have h₁ : w.im = D.length := (im_le_of_mem_picture D hw').antisymm
    ((convex_halfSpace_im_ge (D.length : ℝ)).segment_subset h.le (le_refl (D.length : ℝ)) hw)
  obtain ⟨i, hi, -⟩ := exists_eq_of_mem_picture D hw' h₁
  exact absurd hi (Nat.not_lt_zero i)

end CategoryTheory.PivotalCategoryB
