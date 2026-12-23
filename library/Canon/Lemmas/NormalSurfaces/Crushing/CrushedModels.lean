/-
The cells to which the central cells are carried.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CentralModels

/-!
# Shrunk cores, layers and the standard prism

After crushing a central region without squares becomes the core of a tetrahedron shrunk away
from some of its faces, and a prism a layer parallel to a face between the shrunk core and the
face.  A prism of a closed chain becomes the product of a truncated triangle and an interval.
These three have their corners where the central cells have them.

## Main definitions and results

* `NormalSurfaces.shrunkForm`, `NormalSurfaces.layerForm`, `NormalSurfaces.productForm`.
* `NormalSurfaces.crushedPoint`, `NormalSurfaces.productPoint`: their corners.
* `NormalSurfaces.isCornerModel_shrunk`, `NormalSurfaces.isCornerModel_layer`,
  `NormalSurfaces.isCornerModel_product`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

/-- The forms of the core of a crushed tetrahedron shrunk by `d` from its faces. -/
noncomputable def shrunkForm (d : Fin 4 → ℝ) : CoreSide → (Fin 4 → ℝ) → ℝ
  | .inl a, y => y a - d a
  | .inr i, y => crushedForm (.inr i) y

/-- The forms of the layer at the distances between `lo` and `hi` from the face `c`, the end
further inside coming first. -/
noncomputable def layerForm (c : Fin 4) (lo hi : ℝ) : PrismSide → (Fin 4 → ℝ) → ℝ
  | .inl e, y => if e then y c - lo else hi - y c
  | .inr (.inl b), y => if b = c then 1 else 3 / 4 - y b
  | .inr (.inr b), y => if b = c then 1 else y c + y b - 1 / 16

/-- The forms of the product of a truncated triangle and an interval, the coordinate `c` being
the interval. -/
noncomputable def productForm (c : Fin 4) : PrismSide → (Fin 4 → ℝ) → ℝ
  | .inl e, y => if e then 1 - y c else y c
  | .inr (.inl b), y => if b = c then 1 else 3 / 4 - y b
  | .inr (.inr b), y => if b = c then 1 else y b

/-- The plane of the product. -/
def productPlane (c : Fin 4) : Set (Fin 4 → ℝ) := {y | ∑ i, y i - y c = 1}

/-- The corner of the hexagon at the distance `d` from the face `e 0` where the cut corner `e 1`
meets the cut edge from `e 1` to `e 3`. -/
noncomputable def crushedPoint (d : ℝ) (e : Perm (Fin 4)) : Fin 4 → ℝ :=
  fun i => ![d, 3 / 4, 1 / 16 - d, 3 / 16] (e.symm i)

/-- The corner of the product at the time `s`. -/
noncomputable def productPoint (s : ℝ) (e : Perm (Fin 4)) : Fin 4 → ℝ :=
  fun i => ![s, 3 / 4, 0, 1 / 4] (e.symm i)

/-- The coordinates of a corner of a crushed region. -/
theorem crushedPoint_apply (d : ℝ) (e : Perm (Fin 4)) (i : Fin 4) :
    crushedPoint d e (e i) = ![d, 3 / 4, 1 / 16 - d, 3 / 16] i := by simp [crushedPoint]

/-- The coordinates of a corner of the product. -/
theorem productPoint_apply (s : ℝ) (e : Perm (Fin 4)) (i : Fin 4) :
    productPoint s e (e i) = ![s, 3 / 4, 0, 1 / 4] i := by simp [productPoint]

/-- Relabelling a corner permutes its coordinates. -/
theorem crushedPoint_mul (d : ℝ) (π e : Perm (Fin 4)) (i : Fin 4) :
    crushedPoint d (π * e) (π i) = crushedPoint d e i := by
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [show π (e j) = (π * e) j from rfl, crushedPoint_apply, crushedPoint_apply]

/-- The coordinates of a corner add up to one. -/
theorem sum_crushedPoint (d : ℝ) (e : Perm (Fin 4)) : crushedPoint d e ∈ sumOne := by
  show ∑ i, crushedPoint d e i = 1
  rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  simp only [crushedPoint_apply, Matrix.cons_val]
  ring

/-- The coordinates of a shallow corner are not negative. -/
theorem crushedPoint_nonneg {d : ℝ} (h : 0 ≤ d) (h' : d ≤ 1 / 16) (e : Perm (Fin 4)) (i : Fin 4) :
    0 ≤ crushedPoint d e i := by
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [crushedPoint_apply]
  fin_cases j <;> simp <;> linarith

/-- The forms of a shrunk core are affine. -/
theorem isAffineForm_shrunkForm (d : Fin 4 → ℝ) (i : CoreSide) :
    IsAffineForm (shrunkForm d i) := by
  intro y z r
  rcases i with a | a | P <;>
    simp only [shrunkForm, crushedForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] <;> ring

/-- The forms of a layer are affine. -/
theorem isAffineForm_layerForm (c : Fin 4) (lo hi : ℝ) (i : PrismSide) :
    IsAffineForm (layerForm c lo hi i) := by
  intro y z r
  rcases i with a | a | a <;>
    simp only [layerForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> split_ifs <;> ring

/-- The forms of the product are affine. -/
theorem isAffineForm_productForm (c : Fin 4) (i : PrismSide) :
    IsAffineForm (productForm c i) := by
  intro y z r
  rcases i with a | a | a <;>
    simp only [productForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> split_ifs <;> ring

/-- Coordinates of sum one, all but one small. -/
theorem coord_gt_of_small {y : Fin 4 → ℝ} (hsum : y ∈ sumOne) {f : Fin 4}
    (h : ∀ i, i ≠ f → y i ≤ 1 / 16) : 3 / 4 < y f := by
  have hterm : ∀ i, y i ≤ if i = f then y f else 1 / 16 := fun i => by
    split_ifs with e
    exacts [e ▸ le_rfl, h i e]
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  have h2 : ∀ f : Fin 4, (Finset.univ.filter fun i => ¬i = f).card = 3 ∧
      (Finset.univ.filter fun i => i = f).card = 1 := by decide
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, (h2 f).1, (h2 f).2, one_nsmul,
    nsmul_eq_mul, show ∑ i, y i = 1 from hsum] at h1
  push_cast at h1
  linarith

/-- Sides of a shrunk core meet only as those of a core. -/
theorem coreMeets_of_shrunk {d : Fin 4 → ℝ} (hd : ∀ a, 0 ≤ d a ∧ d a ≤ 1 / 64) {y : Fin 4 → ℝ}
    (hsum : y ∈ sumOne) (hy : ∀ i, 0 ≤ shrunkForm d i y) {i i' : CoreSide}
    (hi : shrunkForm d i y = 0) (hi' : shrunkForm d i' y = 0) (hne : i ≠ i') : CoreMeets i i' := by
  have hnn : ∀ a, 0 ≤ y a := fun a => by
    have h : 0 ≤ y a - d a := hy (.inl a)
    linarith [(hd a).1]
  have hface : ∀ a, shrunkForm d (.inl a) y = 0 → y a ≤ 1 / 64 := fun a h => by
    simp only [shrunkForm] at h; linarith [(hd a).2]
  have hsmall : ∀ P : {P : Finset (Fin 4) // P.card = 2}, shrunkForm d (.inr (.inr P)) y = 0 →
      ∀ a ∈ P.1, y a ≤ 1 / 16 := fun P hP a ha => by
    simp only [shrunkForm, crushedForm] at hP
    linarith [Finset.single_le_sum (fun i _ => hnn i) ha]
  have hfour : ∀ f, (∀ a, a ≠ f → y a ≤ 1 / 16) → False := fun f hf => by
    have h := hy (.inr (.inl f))
    simp only [shrunkForm, crushedForm] at h
    linarith [coord_gt_of_small hsum hf]
  have hcorner : ∀ b, shrunkForm d (.inr (.inl b)) y = 0 → ¬y b ≤ 1 / 16 := fun b hb hle => by
    simp only [shrunkForm, crushedForm] at hb
    linarith
  have hface_strip : ∀ a P, shrunkForm d (.inl a) y = 0 →
      shrunkForm d (.inr (.inr P)) y = 0 → a ∈ P.1 := fun a P h h' => by
    refine by_contra fun hn => ?_
    obtain ⟨f, hf⟩ := (by decide : ∀ (P : Finset (Fin 4)) (a : Fin 4), P.card = 2 → a ∉ P →
      ∃ f, ∀ i, i ≠ f → i = a ∨ i ∈ P) P.1 a P.2 hn
    refine hfour f fun c hc => ?_
    rcases hf c hc with rfl | hc'
    exacts [(hface c h).trans (by norm_num), hsmall P h' c hc']
  rcases i with a | a | P <;> rcases i' with b | b | P'
  · have hab : a ≠ b := fun h => hne (congrArg _ h)
    have h := hy (.inr (.inr ⟨{a, b}, Finset.card_pair hab⟩))
    simp only [shrunkForm, crushedForm, Finset.sum_pair hab] at h
    linarith [hface a hi, hface b hi']
  · exact fun h => hcorner b hi' (h ▸ (hface a hi).trans (by norm_num))
  · exact hface_strip a P' hi hi'
  · exact fun h => hcorner a hi (h ▸ (hface b hi').trans (by norm_num))
  · simp only [shrunkForm, crushedForm] at hi hi'
    have hab : a ≠ b := fun h => hne (by rw [h])
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset (Fin 4)))
      fun i _ _ => hnn i
    rw [Finset.sum_pair hab, show ∑ i, y i = 1 from hsum] at h2
    linarith
  · exact fun h => hcorner a hi (hsmall P' hi' a h)
  · exact hface_strip b P hi' hi
  · exact fun h => hcorner b hi' (hsmall P hi b h)
  · obtain ⟨f, hf⟩ := (by decide : ∀ P P' : Finset (Fin 4), P.card = 2 → P'.card = 2 → P ≠ P' →
      ∃ f, ∀ i, i ≠ f → i ∈ P ∨ i ∈ P') P.1 P'.1 P.2 P'.2
      fun h => hne (by rw [Subtype.ext h])
    exact (hfour f fun c hc => (hf c hc).elim (hsmall P hi c) (hsmall P' hi' c)).elim

/-- **The corners of a shrunk core.** -/
theorem isCornerModel_shrunk {d : Fin 4 → ℝ} (hd : ∀ a, 0 ≤ d a ∧ d a ≤ 1 / 64) :
    IsCornerModel coreCorner (shrunkForm d) sumOne fun e => crushedPoint (d (e 0)) e where
  affine := isAffineForm_shrunkForm d
  line_mem := sumOne_line_mem
  compact := isCompact_cut (isAffineForm_shrunkForm d) fun y _ h a => by
    have : 0 ≤ y a - d a := h (.inl a)
    linarith [(hd a).1]
  corner_mem e := sum_crushedPoint _ e
  corner_zero e i hi := by
    simp only [coreCorner, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp [shrunkForm, crushedForm, stripPair, crushedPoint_apply,
        Finset.sum_pair (e.injective.ne (by decide : (0 : Fin 4) ≠ 2))]
  corner_pos e i hi := by
    simp only [coreCorner, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases i with a | a | P
    · obtain ⟨j, rfl⟩ := e.surjective a
      have := hd (e j)
      have := hd (e 0)
      simp only [shrunkForm, crushedPoint_apply]
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
      exacts [absurd rfl hi.1, by simp; linarith, by simp; linarith, by simp; linarith]
    · obtain ⟨j, rfl⟩ := e.surjective a
      have := hd (e 0)
      simp only [shrunkForm, crushedForm, crushedPoint_apply]
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
      exacts [by simp; linarith, absurd rfl hi.2.1, by simp; linarith, by simp; norm_num]
    · obtain ⟨b, hb, hbP⟩ : ∃ b, (b = 1 ∨ b = 3) ∧ e b ∈ P.1 := by
        by_contra h
        push Not at h
        refine hi.2.2 (congrArg (fun Q => Sum.inr (Sum.inr Q)) (Subtype.ext ?_))
        refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [P.2, (stripPair e).2])
        obtain ⟨j, rfl⟩ := e.surjective a
        rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
        exacts [by simp [stripPair], absurd ha (h 1 (.inl rfl)), by simp [stripPair],
          absurd ha (h 3 (.inr rfl))]
      have h0 := hd (e 0)
      have := Finset.single_le_sum
        (fun i _ => crushedPoint_nonneg h0.1 (h0.2.trans (by norm_num)) e i) hbP
      simp only [shrunkForm, crushedForm]
      rw [crushedPoint_apply] at this
      rcases hb with rfl | rfl <;> simp only [Matrix.cons_val] at this <;> linarith
  exists_corner y hsum hy := by
    classical
    obtain ⟨e, he⟩ := exists_coreCorner (S := Finset.univ.filter fun i => shrunkForm d i y = 0)
      fun i hi i' hi' hne => coreMeets_of_shrunk hd hsum hy (Finset.mem_filter.1 hi).2
        (Finset.mem_filter.1 hi').2 hne
    exact ⟨e, fun i hi => he (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
  pattern := coreCorner_pattern

/-- Forms on the sides of a prism, with the conditions that give it its corners. -/
theorem isCornerModel_prism {c : Fin 4} {H : PrismSide → (Fin 4 → ℝ) → ℝ} {W : Set (Fin 4 → ℝ)}
    {v : PrismLabel c → Fin 4 → ℝ} (haff : ∀ i, IsAffineForm (H i))
    (hline : ∀ y ∈ W, ∀ z ∈ W, ∀ r : ℝ, (1 - r) • y + r • z ∈ W)
    (hcomp : IsCompact {y | y ∈ W ∧ ∀ i, 0 ≤ H i y}) (hmem : ∀ j, v j ∈ W)
    (hzero : ∀ j, ∀ i ∈ prismCorner c j, H i (v j) = 0)
    (hpos : ∀ j i, i ∉ prismCorner c j → 0 < H i (v j))
    (hok : ∀ y i, H i y = 0 → IsPrismSide c i)
    (hends : ∀ y ∈ W, H (.inl false) y = 0 → H (.inl true) y ≠ 0)
    (hcorners : ∀ y ∈ W, (∀ i, 0 ≤ H i y) → ∀ a b, a ≠ c → b ≠ c → a ≠ b →
      H (.inr (.inl a)) y = 0 → H (.inr (.inl b)) y ≠ 0)
    (hstrips : ∀ y ∈ W, (∀ i, 0 ≤ H i y) → ∀ a b, a ≠ c → b ≠ c → a ≠ b →
      H (.inr (.inr a)) y = 0 → H (.inr (.inr b)) y ≠ 0)
    (hcross : ∀ y ∈ W, (∀ i, 0 ≤ H i y) → ∀ a, a ≠ c →
      H (.inr (.inl a)) y = 0 → H (.inr (.inr a)) y ≠ 0) :
    IsCornerModel (prismCorner c) H W v where
  affine := haff
  line_mem := hline
  compact := hcomp
  corner_mem := hmem
  corner_zero := hzero
  corner_pos := hpos
  exists_corner y hW hy := by
    classical
    obtain ⟨j, hj⟩ := exists_prismCorner c (S := Finset.univ.filter fun i => H i y = 0)
      (fun i hi => hok y i (Finset.mem_filter.1 hi).2) fun i hi i' hi' hne => by
        replace hi := (Finset.mem_filter.1 hi).2
        replace hi' := (Finset.mem_filter.1 hi').2
        have h := hok y i hi
        have h' := hok y i' hi'
        rcases i with a | a | a <;> rcases i' with b | b | b
        · cases a <;> cases b
          exacts [hne rfl, hends y hW hi hi', hends y hW hi' hi, hne rfl]
        · exact h'
        · exact h'
        · exact h
        · exact hcorners y hW hy a b h h' (fun e => hne (by rw [e])) hi hi'
        · exact ⟨fun e => hcross y hW hy a h hi (e ▸ hi'), h, h'⟩
        · exact h
        · exact ⟨fun e => hcross y hW hy b h' hi' (e ▸ hi), h', h⟩
        · exact hstrips y hW hy a b h h' (fun e => hne (by rw [e])) hi hi'
    exact ⟨j, fun i hi => hj (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
  pattern := prismCorner_pattern c

/-- **The corners of a layer.** -/
theorem isCornerModel_layer (c : Fin 4) {lo hi : ℝ} (hlo : 0 ≤ lo) (hlt : lo < hi)
    (hhi : hi ≤ 1 / 64) :
    IsCornerModel (prismCorner c) (layerForm c lo hi) sumOne fun j : PrismLabel c =>
      crushedPoint (if j.1 then lo else hi) j.2.1 := by
  have hnn : ∀ y : Fin 4 → ℝ, (∀ i, 0 ≤ layerForm c lo hi i y) →
      y c ≤ 1 / 64 ∧ ∀ a, 0 ≤ y a := fun y hy => by
    have h1 : 0 ≤ hi - y c := hy (.inl false)
    have h2 : 0 ≤ y c - lo := hy (.inl true)
    refine ⟨by linarith, fun a => ?_⟩
    rcases eq_or_ne a c with rfl | ha
    · linarith
    · have h := hy (.inr (.inr a))
      simp only [layerForm, if_neg ha] at h
      linarith
  refine isCornerModel_prism (isAffineForm_layerForm c lo hi) sumOne_line_mem
    (isCompact_cut (isAffineForm_layerForm c lo hi) fun y _ hy => (hnn y hy).2)
    (fun j => sum_crushedPoint _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, e, rfl⟩ i hi
    simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> cases b <;>
      simp [layerForm, crushedPoint_apply, e.injective.eq_iff]
  · rintro ⟨b, e, rfl⟩ i hi
    simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases i with a | a | a
    · cases a <;> cases b <;> simp [layerForm, crushedPoint_apply] at hi ⊢ <;> linarith
    all_goals
      obtain ⟨j, rfl⟩ := e.surjective a
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with
        rfl | rfl | rfl | rfl <;> cases b <;>
        simp [layerForm, crushedPoint_apply, e.injective.eq_iff] at hi ⊢ <;> linarith
  · intro y i h
    rcases i with a | a | a
    · trivial
    all_goals intro e; subst e; simp [layerForm] at h
  · intro y _ h h'
    simp only [layerForm, if_true, Bool.false_eq_true, if_false] at h h'
    linarith
  · intro y hsum hy a b ha hb hab h h'
    simp only [layerForm, if_neg ha, if_neg hb] at h h'
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset (Fin 4)))
      fun i _ _ => (hnn y hy).2 i
    rw [Finset.sum_pair hab, show ∑ i, y i = 1 from hsum] at h2
    linarith
  · intro y hsum hy a b ha hb hab h h'
    simp only [layerForm, if_neg ha, if_neg hb] at h h'
    obtain ⟨f, hfc, hf⟩ := (by decide : ∀ c a b : Fin 4, a ≠ c → b ≠ c → a ≠ b →
      ∃ f, f ≠ c ∧ ∀ i, i ≠ f → i = c ∨ i = a ∨ i = b) c a b ha hb hab
    have hf' := hy (.inr (.inl f))
    simp only [layerForm, if_neg hfc] at hf'
    obtain ⟨hc, hn⟩ := hnn y hy
    linarith [coord_gt_of_small hsum (f := f) fun i hi' => by
      rcases hf i hi' with e | e | e <;> rw [e] <;> linarith [hn c]]
  · intro y _ hy a ha h h'
    simp only [layerForm, if_neg ha] at h h'
    linarith [(hnn y hy).2 c]

/-- A corner of the product lies in its plane. -/
theorem sum_productPoint (s : ℝ) (e : Perm (Fin 4)) : productPoint s e ∈ productPlane (e 0) := by
  show ∑ i, productPoint s e i - productPoint s e (e 0) = 1
  rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  simp only [productPoint_apply, Matrix.cons_val]
  ring

/-- **The corners of the product.** -/
theorem isCornerModel_product (c : Fin 4) :
    IsCornerModel (prismCorner c) (productForm c) (productPlane c) fun j : PrismLabel c =>
      productPoint (if j.1 then 1 else 0) j.2.1 := by
  have hnn : ∀ y : Fin 4 → ℝ, (∀ i, 0 ≤ productForm c i y) → ∀ a, 0 ≤ y a := fun y hy a => by
    rcases eq_or_ne a c with rfl | ha
    · simpa [productForm] using hy (.inl false)
    · simpa [productForm, ha] using hy (.inr (.inr a))
  have hthree : ∀ {y}, y ∈ productPlane c → ∀ {a b f}, a ≠ c → b ≠ c → f ≠ c → a ≠ b → a ≠ f →
      b ≠ f → y a + y b + y f = 1 := by
    intro y hy a b f ha hb hf hab haf hbf
    have h := (by decide : ∀ c a b f : Fin 4, a ≠ c → b ≠ c → f ≠ c → a ≠ b → a ≠ f → b ≠ f →
      (Finset.univ : Finset (Fin 4)) = {c, a, b, f}) c a b f ha hb hf hab haf hbf
    have hy' : ∑ i, y i - y c = 1 := hy
    rw [h, Finset.sum_insert (by simp [ha.symm, hb.symm, hf.symm]),
      Finset.sum_insert (by simp [hab, haf]), Finset.sum_pair hbf] at hy'
    linarith
  refine isCornerModel_prism (isAffineForm_productForm c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy z hz r
    simp only [productPlane, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (1 - r) * hy + r * hz
  · refine (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      |>.of_isClosed_subset ?_ fun y hy a _ => ⟨hnn y hy.2 a, ?_⟩
    · simp only [Set.ofPred_and, Set.ofPred_forall, productPlane, Set.mem_ofPred_eq]
      exact (isClosed_eq ((continuous_finsetSum _ fun i _ => continuous_apply i).sub
        (continuous_apply c)) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le continuous_const
          (isAffineForm_productForm c i).continuous)
    · rcases eq_or_ne a c with rfl | ha
      · simpa [productForm] using hy.2 (.inl true)
      · have h := hy.2 (.inr (.inl a))
        simp only [productForm, if_neg ha] at h
        linarith
  · rintro ⟨b, e, rfl⟩; exact sum_productPoint _ e
  · rintro ⟨b, e, rfl⟩ i hi
    simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> cases b <;>
      simp [productForm, productPoint_apply, e.injective.eq_iff]
  · rintro ⟨b, e, rfl⟩ i hi
    simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases i with a | a | a
    · cases a <;> cases b <;> simp [productForm, productPoint_apply] at hi ⊢
    all_goals
      obtain ⟨j, rfl⟩ := e.surjective a
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with
        rfl | rfl | rfl | rfl <;> cases b <;>
        simp [productForm, productPoint_apply, e.injective.eq_iff] at hi ⊢ <;> norm_num
  · intro y i h
    rcases i with a | a | a
    · trivial
    all_goals intro e; subst e; simp [productForm] at h
  · intro y _ h h'
    simp only [productForm, if_true, Bool.false_eq_true, if_false] at h h'
    linarith
  · intro y hW hy a b ha hb hab h h'
    simp only [productForm, if_neg ha, if_neg hb] at h h'
    obtain ⟨f, hf, haf, hbf⟩ := (by decide : ∀ c a b : Fin 4,
      ∃ f, f ≠ c ∧ a ≠ f ∧ b ≠ f) c a b
    linarith [hthree hW ha hb hf hab haf hbf, hnn y hy f]
  · intro y hW hy a b ha hb hab h h'
    simp only [productForm, if_neg ha, if_neg hb] at h h'
    obtain ⟨f, hf, haf, hbf⟩ := (by decide : ∀ c a b : Fin 4,
      ∃ f, f ≠ c ∧ a ≠ f ∧ b ≠ f) c a b
    have hf' := hy (.inr (.inl f))
    simp only [productForm, if_neg hf] at hf'
    linarith [hthree hW ha hb hf hab haf hbf]
  · intro y _ _ a ha h h'
    simp only [productForm, if_neg ha] at h h'
    linarith

end NormalSurfaces
