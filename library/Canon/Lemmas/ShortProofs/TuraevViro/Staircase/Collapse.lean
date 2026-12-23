/-
The staircase on a product with an interval, collapsed over part of the vertices.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# The collapsed staircase

For a complex on `Fin n` and a set `c` of its vertices, every vertex outside `c` has a copy at the
bottom and one at the top and a vertex in `c` has one copy.  The simplices are those over simplices
in which, outside `c`, no bottom copy follows a top one.  They are numbered so that both ends
keep the order of the vertices.  The weights of a point with coordinates `x` at height `t` put
`t` times the total weight outside `c` on the top copies, taking the last vertices first, so that
a simplex with all vertices in `c` does not grow.

## Main definitions

* `ShortProofs.TuraevViroExtended.collapseCount`, `bottomCopy`, `topCopy`, `copyBase`,
  `copyLevel`: the copies.
* `ShortProofs.TuraevViroExtended.collapseFaces`, `collapseComplex`: the simplices.
* `ShortProofs.TuraevViroExtended.collapseWeight`: the weights of a point at a height.

## Main results

* `ShortProofs.TuraevViroExtended.collapseWeight_mem`: the weights lie in a simplex over any
  simplex that carries the point.
* `ShortProofs.TuraevViroExtended.exists_collapseWeight_eq`: every point of a simplex is taken.
* `ShortProofs.TuraevViroExtended.eq_of_collapseWeight_eq`: the point, and, when it has weight
  outside `c`, the height are fixed by the weights.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} (c : Finset (Fin n))

/-- A copy of a vertex: at the bottom, or at the top when the vertex is outside `c`. -/
abbrev CollapseVertex : Type :=
  {u : Fin n ×ₗ Bool // (ofLex u).1 ∈ c → (ofLex u).2 = false}

/-- The number of copies. -/
def collapseCount : ℕ := Fintype.card (CollapseVertex c)

/-- The numbering of the copies: by the vertices, the bottom one first. -/
def collapseIso : Fin (collapseCount c) ≃o CollapseVertex c :=
  Fintype.orderIsoFinOfCardEq (CollapseVertex c) rfl

/-- The vertex of a copy. -/
def copyBase (v : Fin (collapseCount c)) : Fin n := (ofLex (collapseIso c v).1).1

/-- Whether a copy is at the top. -/
def copyLevel (v : Fin (collapseCount c)) : Bool := (ofLex (collapseIso c v).1).2

/-- The copy at the bottom. -/
def bottomCopy (a : Fin n) : Fin (collapseCount c) :=
  (collapseIso c).symm ⟨toLex (a, false), fun _ => rfl⟩

/-- The copy at the top, the only copy for a vertex of `c`. -/
def topCopy (a : Fin n) : Fin (collapseCount c) :=
  (collapseIso c).symm ⟨toLex (a, decide (a ∉ c)), fun h => by simpa using h⟩

variable {c}

theorem copyBase_bottomCopy (a : Fin n) : copyBase c (bottomCopy c a) = a := by
  simp [copyBase, bottomCopy]

theorem copyLevel_bottomCopy (a : Fin n) : copyLevel c (bottomCopy c a) = false := by
  simp [copyLevel, bottomCopy]

theorem copyBase_topCopy (a : Fin n) : copyBase c (topCopy c a) = a := by
  simp [copyBase, topCopy]

theorem copyLevel_topCopy (a : Fin n) : copyLevel c (topCopy c a) = decide (a ∉ c) := by
  simp [copyLevel, topCopy]

theorem copyLevel_of_mem {v : Fin (collapseCount c)} (h : copyBase c v ∈ c) :
    copyLevel c v = false :=
  (collapseIso c v).2 h

theorem notMem_of_copyLevel {v : Fin (collapseCount c)} (h : copyLevel c v = true) :
    copyBase c v ∉ c := fun h' => Bool.false_ne_true ((copyLevel_of_mem h').symm.trans h)

/-- A copy is fixed by its vertex and its level. -/
theorem copy_ext {v w : Fin (collapseCount c)} (h₁ : copyBase c v = copyBase c w)
    (h₂ : copyLevel c v = copyLevel c w) : v = w :=
  (collapseIso c).injective (Subtype.ext (ofLex.injective (Prod.ext h₁ h₂)))

/-- A copy is the bottom or the top copy of its vertex. -/
theorem eq_bottomCopy_or_topCopy (v : Fin (collapseCount c)) :
    v = bottomCopy c (copyBase c v) ∨ v = topCopy c (copyBase c v) := by
  rcases Bool.eq_false_or_eq_true (copyLevel c v) with h | h
  · refine Or.inr (copy_ext (copyBase_topCopy _).symm ?_)
    rw [h, copyLevel_topCopy, decide_eq_true (notMem_of_copyLevel h)]
  · exact Or.inl (copy_ext (copyBase_bottomCopy _).symm (h.trans (copyLevel_bottomCopy _).symm))

theorem topCopy_of_mem {a : Fin n} (h : a ∈ c) : topCopy c a = bottomCopy c a :=
  copy_ext ((copyBase_topCopy a).trans (copyBase_bottomCopy a).symm)
    (by rw [copyLevel_topCopy, copyLevel_bottomCopy, decide_eq_false (not_not.2 h)])

theorem strictMono_bottomCopy : StrictMono (bottomCopy c) := fun _ _ h =>
  (collapseIso c).symm.strictMono (Subtype.mk_lt_mk.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl h)))

theorem strictMono_topCopy : StrictMono (topCopy c) := fun _ _ h =>
  (collapseIso c).symm.strictMono (Subtype.mk_lt_mk.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl h)))

/-- A top copy is a bottom copy only for a vertex of `c`. -/
theorem mem_of_bottomCopy_eq_topCopy {a b : Fin n} (h : bottomCopy c a = topCopy c b) :
    a = b ∧ b ∈ c := by
  refine ⟨(copyBase_bottomCopy a).symm.trans ((congrArg (copyBase c) h).trans (copyBase_topCopy b)),
    by_contra fun hb => ?_⟩
  have := congrArg (copyLevel c) h
  rw [copyLevel_bottomCopy, copyLevel_topCopy, decide_eq_true hb] at this
  exact Bool.false_ne_true this

variable (c)

/-- The simplices: over simplices of `F`, outside `c` no bottom copy after a top one. -/
def collapseFaces (F : Set (Finset (Fin n))) : Set (Finset (Fin (collapseCount c))) :=
  {s | s.image (copyBase c) ∈ F ∧ ∀ u ∈ s, ∀ w ∈ s, copyBase c u ∉ c → copyLevel c u = false →
    copyLevel c w = true → copyBase c u ≤ copyBase c w}

variable {c} {F : Set (Finset (Fin n))}

/-- A bottom simplex. -/
theorem image_bottomCopy_mem {a : Finset (Fin n)} (ha : a ∈ F) :
    a.image (bottomCopy c) ∈ collapseFaces c F := by
  refine ⟨?_, fun u _ w hw _ _ h => ?_⟩
  · rwa [Finset.image_image, show copyBase c ∘ bottomCopy c = id from funext copyBase_bottomCopy,
      Finset.image_id]
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
    rw [copyLevel_bottomCopy] at h
    exact absurd h Bool.false_ne_true

/-- A top simplex. -/
theorem image_topCopy_mem {a : Finset (Fin n)} (ha : a ∈ F) :
    a.image (topCopy c) ∈ collapseFaces c F := by
  refine ⟨?_, fun u hu w _ hc h _ => ?_⟩
  · rwa [Finset.image_image, show copyBase c ∘ topCopy c = id from funext copyBase_topCopy,
      Finset.image_id]
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hu
    rw [copyBase_topCopy] at hc
    rw [copyLevel_topCopy, decide_eq_true hc] at h
    exact absurd h Bool.noConfusion

variable (c)

/-- The weight of a point outside `c`. -/
def outerWeight (x : Fin n → ℝ) : Fin n → ℝ := fun a => if a ∈ c then 0 else x a

/-- The total weight of a point outside `c`. -/
def outerTotal (x : Fin n → ℝ) : ℝ := ∑ a, outerWeight c x a

/-- The top part of the weight at `a`: what lies above the level `(1 - t) · (weight outside c)`
when the weights outside `c` are stacked in the order of the vertices. -/
def topPart (x : Fin n → ℝ) (t : ℝ) (a : Fin n) : ℝ :=
  max 0 ((∑ b ∈ Finset.Iic a, outerWeight c x b) - (1 - t) * outerTotal c x) -
    max 0 ((∑ b ∈ Finset.Iio a, outerWeight c x b) - (1 - t) * outerTotal c x)

/-- The weights of the point `x` at the height `t`. -/
def collapseWeight (x : Fin n → ℝ) (t : ℝ) (v : Fin (collapseCount c)) : ℝ :=
  if copyLevel c v then topPart c x t (copyBase c v)
  else x (copyBase c v) - topPart c x t (copyBase c v)

variable {c} {x : Fin n → ℝ} {t : ℝ}

theorem sum_Iic_eq_add (y : Fin n → ℝ) (a : Fin n) :
    ∑ b ∈ Finset.Iic a, y b = (∑ b ∈ Finset.Iio a, y b) + y a := by
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]

theorem outerWeight_nonneg (hx : ∀ a, 0 ≤ x a) (a : Fin n) : 0 ≤ outerWeight c x a := by
  unfold outerWeight
  split_ifs
  exacts [le_rfl, hx a]

theorem topPart_mem (hx : ∀ a, 0 ≤ x a) (a : Fin n) :
    0 ≤ topPart c x t a ∧ topPart c x t a ≤ outerWeight c x a := by
  have hy := outerWeight_nonneg (c := c) hx a
  rw [topPart, sum_Iic_eq_add]
  refine ⟨sub_nonneg.2 (max_le_max le_rfl (by linarith)), ?_⟩
  rw [sub_le_iff_le_add]
  refine max_le (add_nonneg hy (le_max_left _ _)) ?_
  have := le_max_right (0 : ℝ) ((∑ b ∈ Finset.Iio a, outerWeight c x b) - (1 - t) * outerTotal c x)
  linarith

theorem topPart_of_mem (hx : ∀ a, 0 ≤ x a) {a : Fin n} (h : a ∈ c) : topPart c x t a = 0 := by
  obtain ⟨h₁, h₂⟩ := topPart_mem (c := c) (t := t) hx a
  rw [outerWeight, if_pos h] at h₂
  exact le_antisymm h₂ h₁

/-- The top parts add up to `t` times the weight outside `c`. -/
theorem sum_topPart (hx : ∀ a, 0 ≤ x a) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ a, topPart c x t a = t * outerTotal c x := by
  set θ := (1 - t) * outerTotal c x
  let P : ℕ → ℝ := fun i =>
    ∑ b ∈ Finset.univ.filter (fun b : Fin n => (b : ℕ) < i), outerWeight c x b
  have h : ∀ a : Fin n, topPart c x t a = max 0 (P (a + 1) - θ) - max 0 (P a - θ) := fun a => by
    have h₁ : Finset.univ.filter (fun b : Fin n => (b : ℕ) < a + 1) = Finset.Iic a := by ext; simp
    have h₂ : Finset.univ.filter (fun b : Fin n => (b : ℕ) < a) = Finset.Iio a := by ext; simp
    simp only [topPart, P, h₁, h₂, θ]
  have h0 : 0 ≤ outerTotal c x := Finset.sum_nonneg fun a _ => outerWeight_nonneg hx a
  have hP : P n = outerTotal c x := Finset.sum_congr (by ext b; simp) fun _ _ => rfl
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range fun i => max 0 (P (i + 1) - θ) - max 0 (P i - θ),
    Finset.sum_range_sub fun i => max 0 (P i - θ), hP]
  have h1 : P 0 = 0 := Finset.sum_eq_zero fun b hb => by simp at hb
  have hθ : 0 ≤ θ := mul_nonneg (by linarith [ht.2]) h0
  rw [h1, max_eq_right (by nlinarith [ht.1] : (0 : ℝ) ≤ outerTotal c x - θ),
    max_eq_left (by linarith : 0 - θ ≤ (0 : ℝ))]
  simp only [θ]
  ring

theorem collapseWeight_nonneg (hx : ∀ a, 0 ≤ x a) (v : Fin (collapseCount c)) :
    0 ≤ collapseWeight c x t v := by
  obtain ⟨h₁, h₂⟩ := topPart_mem (c := c) (t := t) hx (copyBase c v)
  unfold collapseWeight
  split_ifs
  · exact h₁
  · unfold outerWeight at h₂
    split_ifs at h₂ <;> linarith [hx (copyBase c v)]

theorem collapseWeight_bottomCopy (a : Fin n) :
    collapseWeight c x t (bottomCopy c a) = x a - topPart c x t a := by
  simp [collapseWeight, copyLevel_bottomCopy, copyBase_bottomCopy]

theorem collapseWeight_topCopy {a : Fin n} (h : a ∉ c) :
    collapseWeight c x t (topCopy c a) = topPart c x t a := by
  simp [collapseWeight, copyLevel_topCopy, copyBase_topCopy, h]

/-- The weights of the copies of a vertex add up to its weight. -/
theorem sum_collapseWeight_base (hx : ∀ a, 0 ≤ x a) (a : Fin n) :
    ∑ v ∈ Finset.univ.filter (fun v => copyBase c v = a), collapseWeight c x t v = x a := by
  by_cases h : a ∈ c
  · have hs : Finset.univ.filter (fun v => copyBase c v = a) = {bottomCopy c a} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hv => ?_, fun hv => hv ▸ copyBase_bottomCopy a⟩
      rcases eq_bottomCopy_or_topCopy v with e | e <;> rw [e, hv]
      exact topCopy_of_mem h
    rw [hs, Finset.sum_singleton, collapseWeight_bottomCopy, topPart_of_mem hx h, sub_zero]
  · have hne : bottomCopy c a ≠ topCopy c a := fun e => h (mem_of_bottomCopy_eq_topCopy e).2
    have hs : Finset.univ.filter (fun v => copyBase c v = a) =
        {bottomCopy c a, topCopy c a} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hv => ?_, ?_⟩
      · rcases eq_bottomCopy_or_topCopy v with e | e <;> rw [hv] at e
        exacts [Or.inl e, Or.inr e]
      · rintro (rfl | rfl)
        exacts [copyBase_bottomCopy a, copyBase_topCopy a]
    rw [hs, Finset.sum_pair hne, collapseWeight_bottomCopy, collapseWeight_topCopy h]
    ring

theorem collapseWeight_mem_stdSimplex (hx : x ∈ stdSimplex ℝ (Fin n)) :
    collapseWeight c x t ∈ stdSimplex ℝ (Fin (collapseCount c)) := by
  refine ⟨collapseWeight_nonneg hx.1, ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ (copyBase c)]
  simp only [sum_collapseWeight_base hx.1]
  exact hx.2

/-- The copies with positive weight lie over vertices with positive weight, and outside `c` no
bottom one follows a top one. -/
theorem collapseWeight_support (hx : ∀ a, 0 ≤ x a) :
    (∀ v, collapseWeight c x t v ≠ 0 → x (copyBase c v) ≠ 0) ∧
      ∀ u w, collapseWeight c x t u ≠ 0 → collapseWeight c x t w ≠ 0 → copyBase c u ∉ c →
        copyLevel c u = false → copyLevel c w = true → copyBase c u ≤ copyBase c w := by
  refine ⟨fun v hv h0 => ?_, fun u w hu hw hcu hlu hlw => ?_⟩
  · obtain ⟨h₁, h₂⟩ := topPart_mem (c := c) (t := t) hx (copyBase c v)
    have : outerWeight c x (copyBase c v) = 0 := by
      unfold outerWeight; split_ifs <;> simp [h0]
    rw [this] at h₂
    refine hv ?_
    unfold collapseWeight
    rw [h0, le_antisymm h₂ h₁]
    simp
  · by_contra hlt
    rw [not_le] at hlt
    rw [collapseWeight, hlu, if_neg Bool.false_ne_true] at hu
    rw [collapseWeight, hlw, if_pos rfl] at hw
    set θ := (1 - t) * outerTotal c x
    have hpos : θ < ∑ b ∈ Finset.Iic (copyBase c w), outerWeight c x b := by
      by_contra hle
      rw [not_lt] at hle
      have := outerWeight_nonneg (c := c) hx (copyBase c w)
      refine hw ?_
      rw [topPart, max_eq_left (by linarith), max_eq_left (by
        rw [sum_Iic_eq_add] at hle; linarith), sub_self]
    have hmono : ∑ b ∈ Finset.Iic (copyBase c w), outerWeight c x b ≤
        ∑ b ∈ Finset.Iio (copyBase c u), outerWeight c x b :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => Finset.mem_Iio.2 ((Finset.mem_Iic.1 hb).trans_lt hlt))
        fun b _ _ => outerWeight_nonneg hx b
    have := outerWeight_nonneg (c := c) hx (copyBase c u)
    refine hu ?_
    rw [topPart, sum_Iic_eq_add, max_eq_right (by linarith), max_eq_right (by linarith),
      outerWeight, if_neg hcu]
    ring

/-- **The weights lie in a simplex** over any simplex that carries the point. -/
theorem collapseWeight_mem (hF : ∀ s ∈ F, ∀ r ⊆ s, r.Nonempty → r ∈ F)
    {a : Finset (Fin n)} (ha : a ∈ F) (hx : x ∈ stdSimplex ℝ (Fin n))
    (hxa : ∀ b, b ∉ a → x b = 0) :
    Finset.univ.filter (fun v => collapseWeight c x t v ≠ 0) ∈ collapseFaces c F := by
  obtain ⟨h₁, h₂⟩ := collapseWeight_support (c := c) (t := t) hx.1
  refine ⟨hF a ha _ (fun b hb => ?_) ?_, fun u hu w hw => h₂ u w (Finset.mem_filter.1 hu).2
    (Finset.mem_filter.1 hw).2⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
    exact by_contra fun h => h₁ v (Finset.mem_filter.1 hv).2 (hxa _ h)
  · obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((collapseWeight_mem_stdSimplex (c := c) (t := t) hx).2.symm ▸ one_ne_zero)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hne⟩)⟩

/-- The bottom end. -/
theorem collapseWeight_zero (hx : ∀ a, 0 ≤ x a) (v : Fin (collapseCount c)) :
    collapseWeight c x 0 v = if copyLevel c v then 0 else x (copyBase c v) := by
  have h : topPart c x 0 (copyBase c v) = 0 := le_antisymm
    ((Finset.single_le_sum (fun a _ => (topPart_mem hx a).1) (Finset.mem_univ _)).trans_eq
      ((sum_topPart hx ⟨le_rfl, zero_le_one⟩).trans (zero_mul _))) (topPart_mem hx _).1
  simp [collapseWeight, h]

/-- The top end. -/
theorem collapseWeight_one (hx : ∀ a, 0 ≤ x a) (v : Fin (collapseCount c)) :
    collapseWeight c x 1 v =
      if copyLevel c v then x (copyBase c v) else if copyBase c v ∈ c then x (copyBase c v) else 0 :=
    by
  have hnn : ∀ s : Finset (Fin n), 0 ≤ ∑ b ∈ s, outerWeight c x b := fun s =>
    Finset.sum_nonneg fun b _ => outerWeight_nonneg hx b
  have h : ∀ a, topPart c x 1 a = outerWeight c x a := fun a => by
    rw [topPart, sub_self, zero_mul, sub_zero, sub_zero, max_eq_right (hnn _),
      max_eq_right (hnn _), sum_Iic_eq_add]
    ring
  unfold collapseWeight
  rw [h, outerWeight]
  by_cases hc : copyBase c v ∈ c
  · simp [hc, copyLevel_of_mem hc]
  · simp [hc]

/-- **The weights fix the point, and the height where it has weight outside `c`.** -/
theorem eq_of_collapseWeight_eq {x' : Fin n → ℝ} {t' : ℝ} (hx : ∀ a, 0 ≤ x a)
    (hx' : ∀ a, 0 ≤ x' a) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (h : collapseWeight c x t = collapseWeight c x' t') :
    x = x' ∧ (outerTotal c x ≠ 0 → t = t') := by
  obtain rfl : x = x' := funext fun a => by
    rw [← sum_collapseWeight_base (c := c) (t := t) hx a, h, sum_collapseWeight_base hx' a]
  refine ⟨rfl, fun hne => mul_right_cancel₀ hne ?_⟩
  rw [← sum_topPart hx ht, ← sum_topPart hx ht']
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ c
  · rw [topPart_of_mem hx ha, topPart_of_mem hx ha]
  · rw [← collapseWeight_topCopy ha, h, collapseWeight_topCopy ha]

/-- **Every point of a simplex is taken.** -/
theorem exists_collapseWeight_eq {s : Finset (Fin (collapseCount c))}
    (hs : s ∈ collapseFaces c F) {w : Fin (collapseCount c) → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin (collapseCount c))) (hws : ∀ v, v ∉ s → w v = 0) :
    ∃ (y : Fin n → ℝ) (u : ℝ), y ∈ stdSimplex ℝ (Fin n) ∧
      (∀ b, b ∉ s.image (copyBase c) → y b = 0) ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧
      collapseWeight c y u = w := by
  set lo : Fin n → ℝ := fun a => w (bottomCopy c a)
  set hi : Fin n → ℝ := fun a => if a ∈ c then 0 else w (topCopy c a)
  set y : Fin n → ℝ := fun a => lo a + hi a
  have hlo : ∀ a, 0 ≤ lo a := fun a => hw.1 _
  have hhi : ∀ a, 0 ≤ hi a := fun a => by simp only [hi]; split_ifs; exacts [le_rfl, hw.1 _]
  have hy0 : ∀ a, 0 ≤ y a := fun a => add_nonneg (hlo a) (hhi a)
  have hsum : ∀ a, ∑ v ∈ Finset.univ.filter (fun v => copyBase c v = a), w v = y a := by
    intro a
    by_cases h : a ∈ c
    · rw [show Finset.univ.filter (fun v => copyBase c v = a) = {bottomCopy c a} from ?_]
      · simp [y, lo, hi, h]
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hv => ?_, fun hv => hv ▸ copyBase_bottomCopy a⟩
      rcases eq_bottomCopy_or_topCopy v with e | e <;> rw [e, hv]
      exact topCopy_of_mem h
    · rw [show Finset.univ.filter (fun v => copyBase c v = a) = {bottomCopy c a, topCopy c a}
          from ?_, Finset.sum_pair fun e => h (mem_of_bottomCopy_eq_topCopy e).2]
      · simp [y, lo, hi, h]
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hv => ?_, ?_⟩
      · rcases eq_bottomCopy_or_topCopy v with e | e <;> rw [hv] at e
        exacts [Or.inl e, Or.inr e]
      · rintro (rfl | rfl)
        exacts [copyBase_bottomCopy a, copyBase_topCopy a]
  have hy : y ∈ stdSimplex ℝ (Fin n) :=
    ⟨hy0, by rw [← hw.2, ← Finset.sum_fiberwise Finset.univ (copyBase c) w]; simp only [hsum]⟩
  have hys : ∀ b, b ∉ s.image (copyBase c) → y b = 0 := fun b hb => by
    rw [← hsum b]
    exact Finset.sum_eq_zero fun v hv => hws v fun hvs =>
      hb (Finset.mem_image.2 ⟨v, hvs, (Finset.mem_filter.1 hv).2⟩)
  set σ := outerTotal c y
  set yl : Fin n → ℝ := fun a => if a ∈ c then 0 else lo a
  have hout : ∀ a, outerWeight c y a = yl a + hi a := fun a => by
    simp only [outerWeight, y, yl, hi]
    split_ifs <;> simp
  have hσ : σ = (∑ a, yl a) + ∑ a, hi a := by
    simp only [σ, outerTotal, hout, Finset.sum_add_distrib]
  have hyl : ∀ a, 0 ≤ yl a := fun a => by simp only [yl]; split_ifs; exacts [le_rfl, hlo a]
  have hH : 0 ≤ ∑ a, hi a := Finset.sum_nonneg fun a _ => hhi a
  have hL : 0 ≤ ∑ a, yl a := Finset.sum_nonneg fun a _ => hyl a
  set u := if σ = 0 then 0 else (∑ a, hi a) / σ
  have huσ : (1 - u) * σ = ∑ a, yl a := by
    simp only [u]
    split_ifs with h0
    · rw [h0, mul_zero]
      linarith
    · rw [one_sub_mul, div_mul_cancel₀ _ h0]
      linarith
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [u]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have : 0 < σ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      exact ⟨div_nonneg hH this.le, by rw [div_le_one this]; linarith⟩
  -- under a vertex with top weight is all bottom weight outside `c`
  have hclamp : ∀ D : Finset (Fin n), (∀ b ∈ D, ∀ a ≤ b, a ∈ D) →
      max 0 ((∑ b ∈ D, outerWeight c y b) - (1 - u) * σ) = ∑ b ∈ D, hi b := by
    intro D hD
    have hle : ∑ b ∈ D, yl b ≤ ∑ b, yl b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun b _ _ => hyl b
    simp only [hout, Finset.sum_add_distrib, huσ]
    by_cases h : ∀ b ∈ D, hi b = 0
    · rw [Finset.sum_eq_zero h, max_eq_left (by linarith)]
    · push Not at h
      obtain ⟨b, hb, hb0⟩ := h
      have hbc : b ∉ c := fun hbc => hb0 (by simp [hi, hbc])
      have hfull : ∑ a ∈ D, yl a = ∑ a, yl a :=
        Finset.sum_subset (Finset.subset_univ D) fun a _ haD => by_contra fun ha => haD (hD b hb a ?_)
      · rw [hfull, max_eq_right (by linarith [Finset.sum_nonneg fun a (_ : a ∈ D) => hhi a])]
        ring
      · have hac : a ∉ c := fun hac => ha (by simp [yl, hac])
        have h₁ : bottomCopy c a ∈ s := by_contra fun h => ha (by simp [yl, hac, lo, hws _ h])
        have h₂ : topCopy c b ∈ s := by_contra fun h => hb0 (by simp [hi, hbc, hws _ h])
        have := hs.2 _ h₁ _ h₂ (by rwa [copyBase_bottomCopy]) (copyLevel_bottomCopy a)
          (by rw [copyLevel_topCopy, decide_eq_true hbc])
        rwa [copyBase_bottomCopy, copyBase_topCopy] at this
  refine ⟨y, u, hy, hys, hu, funext fun v => ?_⟩
  have htp : topPart c y u (copyBase c v) = hi (copyBase c v) := by
    rw [topPart, hclamp _ fun b hb a ha => Finset.mem_Iic.2 (ha.trans (Finset.mem_Iic.1 hb)),
      hclamp _ fun b hb a ha => Finset.mem_Iio.2 (ha.trans_lt (Finset.mem_Iio.1 hb)),
      sum_Iic_eq_add]
    ring
  rw [collapseWeight, htp]
  rcases eq_bottomCopy_or_topCopy v with e | e
  · rw [e, copyBase_bottomCopy, copyLevel_bottomCopy, if_neg Bool.false_ne_true]
    simp [y, lo]
  · by_cases hc : copyBase c v ∈ c
    · rw [copyLevel_of_mem hc, if_neg Bool.false_ne_true, e, copyBase_topCopy]
      simp [y, lo, hi, hc, topCopy_of_mem hc]
    · rw [e, copyBase_topCopy, copyLevel_topCopy, decide_eq_true hc, if_pos rfl]
      simp [hi, hc]

/-- The collapsed staircase over a complex. -/
def collapsePre (c : Finset (Fin n)) (K : PreAbstractSimplicialComplex (Fin n)) :
    PreAbstractSimplicialComplex (Fin (collapseCount c)) where
  faces := collapseFaces c K.faces
  isRelLowerSet_faces := fun _ hs =>
    ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces hs.1).1, fun _ hts ht =>
      ⟨(K.isRelLowerSet_faces hs.1).2 (Finset.image_subset_image hts) (ht.image _),
        fun u hu w hw => hs.2 u (hts hu) w (hts hw)⟩⟩

/-- A copy is a simplex over a vertex. -/
theorem singleton_mem_collapsePre {c : Finset (Fin n)} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : ∀ a, {a} ∈ K.faces) (v : Fin (collapseCount c)) : {v} ∈ (collapsePre c K).faces :=
  ⟨by rw [Finset.image_singleton]; exact hK _, fun u hu w hw _ _ _ =>
    (Finset.mem_singleton.1 hu ▸ (Finset.mem_singleton.1 hw).symm : u = w) ▸ le_rfl⟩

/-- The collapsed staircase over an abstract simplicial complex. -/
def collapseComplex (c : Finset (Fin n)) (K : AbstractSimplicialComplex (Fin n)) :
    AbstractSimplicialComplex (Fin (collapseCount c)) where
  toPreAbstractSimplicialComplex := collapsePre c K.toPreAbstractSimplicialComplex
  singleton_mem := singleton_mem_collapsePre K.singleton_mem

end ShortProofs.TuraevViroExtended
