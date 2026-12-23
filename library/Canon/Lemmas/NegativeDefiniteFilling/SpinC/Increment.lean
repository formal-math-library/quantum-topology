/-
The growth of continuous logarithms between two parameters in either order and round rectangles.
-/
import Canon.Lemmas.Topology.RectangleArgumentPrinciple
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Increments of logarithms

The increment of a function without zeros from one parameter to another is the difference of the
values of a continuous logarithm, whichever parameter is the larger, so that it is additive.  Its
sum round a rectangle with corners in any order is additive in both pairs of sides, unchanged by
monotone or other changes of the two parameters, a multiple of `2 π i`, and so unchanged along a
deformation without zeros on the edges.

## Main definitions

* `FloerAnalysis.Increment.increment`: from one parameter to another.
* `FloerAnalysis.Increment.rectIncrement`: round a rectangle.

## Main results

* `FloerAnalysis.Increment.increment_diagonal`: along the diagonal of a square without zeros.
* `FloerAnalysis.Increment.rectIncrement_comp`: change of the two parameters.
* `FloerAnalysis.Increment.rectIncrement_eq_of_homotopy`: invariance.
-/

noncomputable section

open Set Filter Topology Complex

namespace FloerAnalysis.Increment

variable {f g : ℝ → ℂ} {a b c d : ℝ}

/-- The difference of the values at `b` and at `a` of a continuous logarithm of `f` between
them. -/
def increment (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  if a ≤ b then logIncrement f a b else -logIncrement f b a

/-- The increment from any logarithm. -/
theorem increment_eq {L : ℝ → ℂ} (hL : ContinuousOn L (uIcc a b))
    (he : ∀ x ∈ uIcc a b, exp (L x) = f x) : increment f a b = L b - L a := by
  unfold increment
  split_ifs with h
  · rw [uIcc_of_le h] at hL he
    exact logIncrement_eq h hL he
  · rw [uIcc_of_ge (not_le.1 h).le] at hL he
    rw [logIncrement_eq (not_le.1 h).le hL he, neg_sub]

/-- A function without zeros between two parameters has a logarithm there. -/
theorem exists_log (hf : ContinuousOn f (uIcc a b)) (h0 : ∀ x ∈ uIcc a b, f x ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (uIcc a b) ∧ ∀ x ∈ uIcc a b, exp (L x) = f x :=
  exists_log_Icc inf_le_sup hf h0

/-- The exponential of an increment is the ratio of the values. -/
theorem exp_increment (hf : ContinuousOn f (uIcc a b)) (h0 : ∀ x ∈ uIcc a b, f x ≠ 0) :
    exp (increment f a b) = f b / f a := by
  obtain ⟨L, hL, he⟩ := exists_log hf h0
  rw [increment_eq hL he, exp_sub, he b right_mem_uIcc, he a left_mem_uIcc]

/-- The increment over nothing is zero. -/
theorem increment_self : increment f a a = 0 := by
  unfold increment logIncrement
  rw [if_pos le_rfl]
  split_ifs <;> simp

/-- Increments add, in any order of the parameters. -/
theorem increment_add {p q : ℝ} (hf : ContinuousOn f (Icc p q)) (h0 : ∀ x ∈ Icc p q, f x ≠ 0)
    (ha : a ∈ Icc p q) (hb : b ∈ Icc p q) (hc : c ∈ Icc p q) :
    increment f a b + increment f b c = increment f a c := by
  obtain ⟨L, hL, he⟩ := exists_log_Icc (ha.1.trans ha.2) hf h0
  have key : ∀ {u w : ℝ}, u ∈ Icc p q → w ∈ Icc p q → increment f u w = L w - L u :=
    fun hu hw => increment_eq (hL.mono (uIcc_subset_Icc hu hw))
      fun x hx => he x (uIcc_subset_Icc hu hw hx)
  rw [key ha hb, key hb hc, key ha hc]
  ring

/-- The increment depends only on the values between the parameters. -/
theorem increment_congr (h : EqOn f g (uIcc a b)) : increment f a b = increment g a b := by
  unfold increment
  split_ifs with hab
  · exact logIncrement_congr' fun x hx => h (by rwa [uIcc_of_le hab])
  · rw [logIncrement_congr' fun x hx => h (by rwa [uIcc_of_ge (not_le.1 hab).le])]

/-- The increment of a product is the sum of the increments. -/
theorem increment_mul (hf : ContinuousOn f (uIcc a b)) (hf0 : ∀ x ∈ uIcc a b, f x ≠ 0)
    (hg : ContinuousOn g (uIcc a b)) (hg0 : ∀ x ∈ uIcc a b, g x ≠ 0) :
    increment (fun x => f x * g x) a b = increment f a b + increment g a b := by
  obtain ⟨L, hL, he⟩ := exists_log hf hf0
  obtain ⟨K, hK, hk⟩ := exists_log hg hg0
  rw [increment_eq hL he, increment_eq hK hk, increment_eq (L := fun x => L x + K x) (hL.add hK)
    fun x hx => by rw [exp_add, he x hx, hk x hx]]
  ring

/-- A change of parameter. -/
theorem increment_comp {p q : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (uIcc a b))
    (hm : MapsTo α (uIcc a b) (Icc p q)) (hf : ContinuousOn f (Icc p q))
    (h0 : ∀ x ∈ Icc p q, f x ≠ 0) :
    increment (fun x => f (α x)) a b = increment f (α a) (α b) := by
  have ha := hm left_mem_uIcc
  obtain ⟨L, hL, he⟩ := exists_log_Icc (ha.1.trans ha.2) hf h0
  rw [increment_eq (L := fun x => L (α x)) (hL.comp hα hm) fun x hx => he _ (hm hx)]
  exact (increment_eq (hL.mono (uIcc_subset_Icc ha (hm right_mem_uIcc)))
    fun x hx => he x (uIcc_subset_Icc ha (hm right_mem_uIcc) hx)).symm

/-! ### Rectangles -/

variable {F G : ℝ × ℝ → ℂ}

/-- The increment round the rectangle with the corners `a`, `b` and `c`, `d` in either order. -/
def rectIncrement (F : ℝ × ℝ → ℂ) (a b c d : ℝ) : ℂ :=
  increment (fun x => F (x, c)) a b + increment (fun t => F (b, t)) c d -
    increment (fun x => F (x, d)) a b - increment (fun t => F (a, t)) c d

/-- The four edges of a rectangle. -/
def rectEdges (a b c d : ℝ) : Set (ℝ × ℝ) :=
  uIcc a b ×ˢ {c, d} ∪ {a, b} ×ˢ uIcc c d

/-- The edges lie in the rectangle. -/
theorem rectEdges_subset : rectEdges a b c d ⊆ uIcc a b ×ˢ uIcc c d :=
  union_subset (prod_mono Subset.rfl (pair_subset_iff.2 ⟨left_mem_uIcc, right_mem_uIcc⟩))
    (prod_mono (pair_subset_iff.2 ⟨left_mem_uIcc, right_mem_uIcc⟩) Subset.rfl)

/-- The horizontal edges. -/
theorem mapsTo_horizontal {t : ℝ} (ht : t = c ∨ t = d) :
    MapsTo (fun x => (x, t)) (uIcc a b) (rectEdges a b c d) :=
  fun _ hx => Or.inl ⟨hx, ht⟩

/-- The vertical edges. -/
theorem mapsTo_vertical {x : ℝ} (hx : x = a ∨ x = b) :
    MapsTo (fun t => (x, t)) (uIcc c d) (rectEdges a b c d) :=
  fun _ ht => Or.inr ⟨hx, ht⟩

/-- With the corners in order this is the growth along the boundary. -/
theorem rectIncrement_eq_boundaryIncrement (hab : a ≤ b) (hcd : c ≤ d) :
    rectIncrement F a b c d = boundaryIncrement F a b c d := by
  simp only [rectIncrement, boundaryIncrement, increment, if_pos hab, if_pos hcd]

/-- The increment depends only on the values on the edges. -/
theorem rectIncrement_congr (h : EqOn F G (rectEdges a b c d)) :
    rectIncrement F a b c d = rectIncrement G a b c d := by
  unfold rectIncrement
  rw [increment_congr fun x hx => h (mapsTo_horizontal (Or.inl rfl) hx),
    increment_congr fun x hx => h (mapsTo_horizontal (Or.inr rfl) hx),
    increment_congr fun x hx => h (mapsTo_vertical (Or.inl rfl) hx),
    increment_congr fun x hx => h (mapsTo_vertical (Or.inr rfl) hx)]

/-- The increment of a product is the sum of the increments. -/
theorem rectIncrement_mul (hF : ContinuousOn F (rectEdges a b c d))
    (hF0 : ∀ p ∈ rectEdges a b c d, F p ≠ 0) (hG : ContinuousOn G (rectEdges a b c d))
    (hG0 : ∀ p ∈ rectEdges a b c d, G p ≠ 0) :
    rectIncrement (fun p => F p * G p) a b c d =
      rectIncrement F a b c d + rectIncrement G a b c d := by
  have hor : ∀ {t : ℝ}, t = c ∨ t = d → increment (fun x => F (x, t) * G (x, t)) a b =
      increment (fun x => F (x, t)) a b + increment (fun x => G (x, t)) a b := fun {t} ht => by
    have hm := mapsTo_horizontal (a := a) (b := b) (c := c) (d := d) ht
    exact increment_mul (hF.comp (by fun_prop) hm) (fun x hx => hF0 _ (hm hx))
      (hG.comp (by fun_prop) hm) fun x hx => hG0 _ (hm hx)
  have ver : ∀ {x : ℝ}, x = a ∨ x = b → increment (fun t => F (x, t) * G (x, t)) c d =
      increment (fun t => F (x, t)) c d + increment (fun t => G (x, t)) c d := fun {x} hx => by
    have hm := mapsTo_vertical (a := a) (b := b) (c := c) (d := d) hx
    exact increment_mul (hF.comp (by fun_prop) hm) (fun t ht => hF0 _ (hm ht))
      (hG.comp (by fun_prop) hm) fun t ht => hG0 _ (hm ht)
  unfold rectIncrement
  rw [hor (Or.inl rfl), hor (Or.inr rfl), ver (Or.inl rfl), ver (Or.inr rfl)]
  ring

/-- Without zeros on the rectangle the increment vanishes. -/
theorem rectIncrement_eq_zero (hF : ContinuousOn F (uIcc a b ×ˢ uIcc c d))
    (h0 : ∀ p ∈ uIcc a b ×ˢ uIcc c d, F p ≠ 0) : rectIncrement F a b c d = 0 := by
  obtain ⟨L, hL, he⟩ := exists_continuousOn_log_of_starConvex
    (((convex_uIcc a b).prod (convex_uIcc c d)).starConvex
      (show ((a, c) : ℝ × ℝ) ∈ uIcc a b ×ˢ uIcc c d from ⟨left_mem_uIcc, left_mem_uIcc⟩))
    ⟨left_mem_uIcc, left_mem_uIcc⟩ hF h0
  have hor : ∀ {t : ℝ}, t ∈ uIcc c d → increment (fun x => F (x, t)) a b = L (b, t) - L (a, t) :=
    fun {t} ht => increment_eq (hL.comp (by fun_prop) fun x hx => ⟨hx, ht⟩)
      fun x hx => he _ ⟨hx, ht⟩
  have ver : ∀ {x : ℝ}, x ∈ uIcc a b → increment (fun t => F (x, t)) c d = L (x, d) - L (x, c) :=
    fun {x} hx => increment_eq (hL.comp (by fun_prop) fun t ht => ⟨hx, ht⟩)
      fun t ht => he _ ⟨hx, ht⟩
  unfold rectIncrement
  rw [hor left_mem_uIcc, hor right_mem_uIcc, ver left_mem_uIcc, ver right_mem_uIcc]
  ring

/-- **Along the diagonal of a square without zeros** the increment is that along two sides. -/
theorem increment_diagonal (hF : ContinuousOn F (uIcc a b ×ˢ uIcc a b))
    (h0 : ∀ p ∈ uIcc a b ×ˢ uIcc a b, F p ≠ 0) :
    increment (fun x => F (x, x)) a b =
      increment (fun x => F (x, a)) a b + increment (fun t => F (b, t)) a b := by
  obtain ⟨L, hL, he⟩ := exists_continuousOn_log_of_starConvex
    (((convex_uIcc a b).prod (convex_uIcc a b)).starConvex
      (show ((a, a) : ℝ × ℝ) ∈ uIcc a b ×ˢ uIcc a b from ⟨left_mem_uIcc, left_mem_uIcc⟩))
    ⟨left_mem_uIcc, left_mem_uIcc⟩ hF h0
  rw [increment_eq (L := fun x => L (x, x)) (hL.comp (by fun_prop) fun x hx => ⟨hx, hx⟩)
      fun x hx => he _ ⟨hx, hx⟩,
    increment_eq (L := fun x => L (x, a)) (hL.comp (by fun_prop) fun x hx => ⟨hx, left_mem_uIcc⟩)
      fun x hx => he _ ⟨hx, left_mem_uIcc⟩,
    increment_eq (L := fun t => L (b, t)) (hL.comp (by fun_prop) fun t ht => ⟨right_mem_uIcc, ht⟩)
      fun t ht => he _ ⟨right_mem_uIcc, ht⟩]
  ring

/-- The increment round a rectangle is a multiple of `2 π i`. -/
theorem exp_rectIncrement (hF : ContinuousOn F (rectEdges a b c d))
    (h0 : ∀ p ∈ rectEdges a b c d, F p ≠ 0) : exp (rectIncrement F a b c d) = 1 := by
  have hor : ∀ {t : ℝ}, t = c ∨ t = d →
      exp (increment (fun x => F (x, t)) a b) = F (b, t) / F (a, t) := fun {t} ht =>
    exp_increment (hF.comp (by fun_prop) (mapsTo_horizontal ht))
      fun x hx => h0 _ (mapsTo_horizontal ht hx)
  have ver : ∀ {x : ℝ}, x = a ∨ x = b →
      exp (increment (fun t => F (x, t)) c d) = F (x, d) / F (x, c) := fun {x} hx =>
    exp_increment (hF.comp (by fun_prop) (mapsTo_vertical hx))
      fun t ht => h0 _ (mapsTo_vertical hx ht)
  have h1 := h0 _ (mapsTo_horizontal (a := a) (b := b) (c := c) (d := d) (Or.inl rfl) left_mem_uIcc)
  have h2 := h0 _ (mapsTo_horizontal (a := a) (b := b) (c := c) (d := d) (Or.inl rfl) right_mem_uIcc)
  have h3 := h0 _ (mapsTo_horizontal (a := a) (b := b) (c := c) (d := d) (Or.inr rfl) left_mem_uIcc)
  have h4 := h0 _ (mapsTo_horizontal (a := a) (b := b) (c := c) (d := d) (Or.inr rfl) right_mem_uIcc)
  unfold rectIncrement
  rw [exp_sub, exp_sub, exp_add, hor (Or.inl rfl), hor (Or.inr rfl), ver (Or.inl rfl),
    ver (Or.inr rfl)]
  field_simp

/-- Rectangles add along the first parameter. -/
theorem rectIncrement_split_fst {p q e : ℝ} (hF : ∀ t, t = c ∨ t = d →
      ContinuousOn (fun x => F (x, t)) (Icc p q) ∧ ∀ x ∈ Icc p q, F (x, t) ≠ 0)
    (ha : a ∈ Icc p q) (he : e ∈ Icc p q) (hb : b ∈ Icc p q) :
    rectIncrement F a e c d + rectIncrement F e b c d = rectIncrement F a b c d := by
  unfold rectIncrement
  rw [← increment_add (hF c (Or.inl rfl)).1 (hF c (Or.inl rfl)).2 ha he hb,
    ← increment_add (hF d (Or.inr rfl)).1 (hF d (Or.inr rfl)).2 ha he hb]
  ring

/-- Rectangles add along the second parameter. -/
theorem rectIncrement_split_snd {p q e : ℝ} (hF : ∀ x, x = a ∨ x = b →
      ContinuousOn (fun t => F (x, t)) (Icc p q) ∧ ∀ t ∈ Icc p q, F (x, t) ≠ 0)
    (hc : c ∈ Icc p q) (he : e ∈ Icc p q) (hd : d ∈ Icc p q) :
    rectIncrement F a b c e + rectIncrement F a b e d = rectIncrement F a b c d := by
  unfold rectIncrement
  rw [← increment_add (hF a (Or.inl rfl)).1 (hF a (Or.inl rfl)).2 hc he hd,
    ← increment_add (hF b (Or.inr rfl)).1 (hF b (Or.inr rfl)).2 hc he hd]
  ring

/-- **Changes of the two parameters** that keep the edges free of zeros. -/
theorem rectIncrement_comp {p q r s : ℝ} {α β : ℝ → ℝ} (hα : ContinuousOn α (uIcc a b))
    (hαm : MapsTo α (uIcc a b) (Icc p q)) (hβ : ContinuousOn β (uIcc c d))
    (hβm : MapsTo β (uIcc c d) (Icc r s)) (hF : ContinuousOn F (Icc p q ×ˢ Icc r s))
    (hh : ∀ t, t = β c ∨ t = β d → ∀ x ∈ Icc p q, F (x, t) ≠ 0)
    (hv : ∀ x, x = α a ∨ x = α b → ∀ t ∈ Icc r s, F (x, t) ≠ 0) :
    rectIncrement (fun z => F (α z.1, β z.2)) a b c d =
      rectIncrement F (α a) (α b) (β c) (β d) := by
  have hor : ∀ {t : ℝ}, t ∈ uIcc c d → (β t = β c ∨ β t = β d) →
      increment (fun x => F (α x, β t)) a b = increment (fun x => F (x, β t)) (α a) (α b) :=
    fun {t} ht h => increment_comp (f := fun x => F (x, β t)) hα hαm
      (hF.comp (by fun_prop) fun x hx => ⟨hx, hβm ht⟩) (hh _ h)
  have ver : ∀ {x : ℝ}, x ∈ uIcc a b → (α x = α a ∨ α x = α b) →
      increment (fun t => F (α x, β t)) c d = increment (fun t => F (α x, t)) (β c) (β d) :=
    fun {x} hx h => increment_comp (f := fun t => F (α x, t)) hβ hβm
      (hF.comp (by fun_prop) fun t ht => ⟨hαm hx, ht⟩) (hv _ h)
  unfold rectIncrement
  rw [hor left_mem_uIcc (Or.inl rfl), hor right_mem_uIcc (Or.inr rfl),
    ver left_mem_uIcc (Or.inl rfl), ver right_mem_uIcc (Or.inr rfl)]

/-- A translation of the two parameters. -/
theorem rectIncrement_translate (u w : ℝ)
    (hF : ContinuousOn F (uIcc (a + u) (b + u) ×ˢ uIcc (c + w) (d + w)))
    (h0 : ∀ p ∈ rectEdges (a + u) (b + u) (c + w) (d + w), F p ≠ 0) :
    rectIncrement (fun z => F (z.1 + u, z.2 + w)) a b c d =
      rectIncrement F (a + u) (b + u) (c + w) (d + w) := by
  refine rectIncrement_comp (α := fun x => x + u) (β := fun t => t + w) (by fun_prop) ?_
    (by fun_prop) ?_ hF (fun t ht x hx => h0 _ (Or.inl ⟨hx, ht⟩))
    fun x hx t ht => h0 _ (Or.inr ⟨hx, ht⟩)
  · intro x hx
    rcases mem_uIcc.1 hx with h | h
    · exact mem_uIcc.2 (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
  · intro x hx
    rcases mem_uIcc.1 hx with h | h
    · exact mem_uIcc.2 (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- **Invariance under deformations** without zeros on the edges. -/
theorem rectIncrement_eq_of_homotopy {H : ℝ × ℝ × ℝ → ℂ}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ (uIcc a b ×ˢ uIcc c d)))
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ rectEdges a b c d, H (r, p) ≠ 0) :
    rectIncrement (fun p => H (0, p)) a b c d = rectIncrement (fun p => H (1, p)) a b c d := by
  have side : ∀ (γ : ℝ → ℝ × ℝ) (p q : ℝ), Continuous γ → MapsTo γ (uIcc p q) (rectEdges a b c d) →
      ContinuousOn (fun r => increment (fun x => H (r, γ x)) p q) (Icc 0 1) := by
    intro γ p q hγ hm
    obtain ⟨L, hL, he⟩ := exists_continuousOn_log_of_starConvex
      (F := fun z : ℝ × ℝ => H (z.1, γ z.2))
      (((convex_Icc (0 : ℝ) 1).prod (convex_uIcc p q)).starConvex
        (show ((0 : ℝ), p) ∈ Icc (0 : ℝ) 1 ×ˢ uIcc p q from
          ⟨left_mem_Icc.2 zero_le_one, left_mem_uIcc⟩))
      ⟨left_mem_Icc.2 zero_le_one, left_mem_uIcc⟩
      (hH.comp (by fun_prop) fun z hz => ⟨hz.1, rectEdges_subset (hm hz.2)⟩)
      fun z hz => h0 _ hz.1 _ (hm hz.2)
    refine ((hL.comp (by fun_prop : ContinuousOn (fun r : ℝ => (r, q)) (Icc 0 1))
      fun r hr => ⟨hr, right_mem_uIcc⟩).sub
      (hL.comp (by fun_prop : ContinuousOn (fun r : ℝ => (r, p)) (Icc 0 1))
        fun r hr => ⟨hr, left_mem_uIcc⟩)).congr fun r hr => ?_
    exact increment_eq (hL.comp (by fun_prop) fun x hx => ⟨hr, hx⟩) fun x hx => he _ ⟨hr, hx⟩
  have hcont : ContinuousOn (fun r => rectIncrement (fun p => H (r, p)) a b c d) (Icc 0 1) :=
    (((side (fun x => (x, c)) a b (by fun_prop) (mapsTo_horizontal (Or.inl rfl))).add
      (side (fun t => (b, t)) c d (by fun_prop) (mapsTo_vertical (Or.inr rfl)))).sub
      (side (fun x => (x, d)) a b (by fun_prop) (mapsTo_horizontal (Or.inr rfl)))).sub
      (side (fun t => (a, t)) c d (by fun_prop) (mapsTo_vertical (Or.inl rfl)))
  have h := log_sub_log_eq_of_isPreconnected (ℓ₁ := fun r => rectIncrement (fun p => H (r, p)) a b c d)
    (ℓ₂ := fun _ => (0 : ℂ)) isPreconnected_Icc hcont continuousOn_const
    (fun r hr => by
      rw [exp_zero]
      exact exp_rectIncrement (hH.comp (by fun_prop) fun p hp => ⟨hr, rectEdges_subset hp⟩)
        fun p hp => h0 r hr p hp)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [sub_self] at h
  exact (sub_eq_zero.1 h).symm

end FloerAnalysis.Increment

end
