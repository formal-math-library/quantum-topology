/-
A convex block is pushed into a convex body, and in the middle of the block the push is a product.
-/
import Canon.Lemmas.Topology.ConvexBump

/-!
# Pushing in a block

Over a convex body `A` stands the column `A × ℝ`, and beside it a block over a convex body `P`.  The
block is pushed into the column by a homeomorphism which, at the levels in the middle of the block,
moves all levels in the same way.

## Main results

* `exists_homeomorph_push`
-/

open Set Metric Topology

/-- The part of the level `t` beyond the distance `a` from the level `s`. -/
private def excess (s a t : ℝ) : ℝ := max (t - s - a) 0 + min (t - s + a) 0

/-- A level near `s` has no excess. -/
private theorem excess_eq_zero {s a t : ℝ} (h : |t - s| ≤ a) : excess s a t = 0 := by
  rw [abs_le] at h
  rw [excess, max_eq_right (by linarith), min_eq_right (by linarith), add_zero]

/-- The levels within the distance `b` of `s` have an excess of at most `b - a`. -/
private theorem abs_excess_le_iff {s a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |excess s a t| ≤ b - a ↔ |t - s| ≤ b := by
  simp only [excess, abs_le]
  grind

/-- A level whose excess is replaced by one of the same sign. -/
private theorem excess_sub_add {s a t u : ℝ} (ha : 0 ≤ a) (h : 0 < u ↔ 0 < excess s a t)
    (h' : u < 0 ↔ excess s a t < 0) : excess s a (t - excess s a t + u) = u := by
  simp only [excess] at *
  grind

/-- The map `g` of the space over `E`, with a product inserted between the levels `s - a` and
`s + a`. -/
private def insertProduct {E : Type*} (s a : ℝ) (g : E × ℝ → E × ℝ) (p : E × ℝ) : E × ℝ :=
  ((g (p.1, excess s a p.2)).1, p.2 - excess s a p.2 + (g (p.1, excess s a p.2)).2)

/-- Maps that are inverse to each other stay so when a product is inserted. -/
private theorem insertProduct_insertProduct {E : Type*} {s a : ℝ} (ha : 0 ≤ a)
    {g g' : E × ℝ → E × ℝ} (hg : ∀ p, g' (g p) = p) (h : ∀ p, 0 < (g p).2 ↔ 0 < p.2)
    (h' : ∀ p, (g p).2 < 0 ↔ p.2 < 0) (p : E × ℝ) :
    insertProduct s a g' (insertProduct s a g p) = p := by
  have h1 := excess_sub_add ha (h (p.1, excess s a p.2)) (h' (p.1, excess s a p.2))
  simp only [insertProduct, h1, Prod.mk.eta, hg]
  exact Prod.ext rfl (by ring)

/-- **Pushing in a block**: the block over `P` between the levels `s - b` and `s + b` is pushed into
the column over `A` by a homeomorphism which is a product near the level `s`. -/
theorem exists_homeomorph_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A P N : Set E}
    (hA : Convex ℝ A) (hP : Convex ℝ P) (hN : Convex ℝ N) (hAc : IsClosed A) (hPc : IsCompact P)
    (hNc : IsCompact N) (hAN : A ⊆ N) (hPN : P ⊆ interior N) {o : E} (hoA : A ∈ 𝓝 o)
    (hoP : P ∈ 𝓝 o) (s : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    ∃ (k : E ≃ₜ E) (G : (E × ℝ) ≃ₜ (E × ℝ)), (∀ x t, |t - s| ≤ a → G (x, t) = (k x, t)) ∧
      (∀ p ∉ N ×ˢ Icc (s - c) (s + c), G p = p) ∧
        ∀ x t, (G (x, t)).1 ∈ A ↔ x ∈ A ∨ x ∈ P ∧ |t - s| ≤ b := by
  have hm : 0 < c - a := by linarith
  have hb : 0 < b - a := by linarith
  have hnhds : ∀ {d : ℝ}, 0 < d → Icc (-d) d ∈ 𝓝 (0 : ℝ) := fun hd =>
    Icc_mem_nhds (neg_lt_zero.2 hd) hd
  obtain ⟨h, hr, hoff, himg⟩ := exists_homeomorph_image_union_eq
    (A := A ×ˢ Icc (-(c - a)) (c - a)) (P := P ×ˢ Icc (-(b - a)) (b - a))
    (N := N ×ˢ Icc (-(c - a)) (c - a)) (o := (o, 0)) (hA.prod (convex_Icc _ _))
    (hP.prod (convex_Icc _ _)) (hN.prod (convex_Icc _ _)) (hAc.prod isClosed_Icc)
    (hPc.prod isCompact_Icc) (hNc.prod isCompact_Icc) (prod_mono hAN le_rfl) (by
      rw [interior_prod_eq, interior_Icc]
      exact prod_mono hPN (Icc_subset_Ioo (by linarith) (by linarith)))
    (prod_mem_nhds hoA (hnhds hm)) (prod_mem_nhds hoP (hnhds hb))
  have h2 : ∀ p, ∃ r : ℝ, 0 < r ∧ (h p).2 = r * p.2 := fun p => by
    obtain ⟨r, hr0, hr⟩ := hr p
    refine ⟨r, hr0, ?_⟩
    have h1 : (h p).2 - 0 = r * (p.2 - 0) := congrArg Prod.snd hr
    rwa [sub_zero, sub_zero] at h1
  have hpos : ∀ p, 0 < (h p).2 ↔ 0 < p.2 := fun p => by
    obtain ⟨r, hr0, hr⟩ := h2 p
    rw [hr, mul_pos_iff_of_pos_left hr0]
  have hneg : ∀ p, (h p).2 < 0 ↔ p.2 < 0 := fun p => by
    obtain ⟨r, hr0, hr⟩ := h2 p
    rw [hr, mul_neg_iff, and_iff_right hr0, or_iff_left fun h => hr0.not_gt h.1]
  have hpos' : ∀ p, 0 < (h.symm p).2 ↔ 0 < p.2 := fun p => by
    rw [← hpos, h.apply_symm_apply]
  have hneg' : ∀ p, (h.symm p).2 < 0 ↔ p.2 < 0 := fun p => by
    rw [← hneg, h.apply_symm_apply]
  have hcont : ∀ g : (E × ℝ) ≃ₜ (E × ℝ), Continuous (insertProduct s a g) := fun g => by
    unfold insertProduct excess
    fun_prop
  have hzero : ∀ x, (h (x, 0)).2 = 0 := fun x => by
    obtain ⟨r, -, hr⟩ := h2 (x, 0)
    rw [hr, mul_zero]
  have hzero' : ∀ x, (h.symm (x, 0)).2 = 0 := fun x =>
    le_antisymm (not_lt.1 fun h1 => lt_irrefl _ ((hpos' _).1 h1))
      (not_lt.1 fun h1 => lt_irrefl _ ((hneg' _).1 h1))
  let k : E ≃ₜ E :=
    { toFun := fun x => (h (x, 0)).1
      invFun := fun x => (h.symm (x, 0)).1
      left_inv := fun x => by
        dsimp only
        rw [show ((h (x, 0)).1, (0 : ℝ)) = h (x, 0) from Prod.ext rfl (hzero x).symm,
          h.symm_apply_apply]
      right_inv := fun x => by
        dsimp only
        rw [show ((h.symm (x, 0)).1, (0 : ℝ)) = h.symm (x, 0) from Prod.ext rfl (hzero' x).symm,
          h.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let G : (E × ℝ) ≃ₜ (E × ℝ) :=
    { toFun := insertProduct s a h
      invFun := insertProduct s a h.symm
      left_inv := insertProduct_insertProduct ha h.symm_apply_apply hpos hneg
      right_inv := insertProduct_insertProduct ha h.apply_symm_apply hpos' hneg'
      continuous_toFun := hcont h
      continuous_invFun := hcont h.symm }
  have hN' : ∀ x t, (x, excess s a t) ∈ N ×ˢ Icc (-(c - a)) (c - a) ↔
      (x, t) ∈ N ×ˢ Icc (s - c) (s + c) := fun x t => by
    refine and_congr_right' ?_
    rw [mem_Icc, ← abs_le, abs_excess_le_iff ha (by linarith), abs_le, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨k, G, fun x t ht => ?_, ?_, fun x t => ?_⟩
  · change insertProduct s a h (x, t) = _
    simp only [insertProduct, excess_eq_zero ht, hzero]
    exact Prod.ext rfl (by ring)
  · rintro ⟨x, t⟩ hp
    change insertProduct s a h (x, t) = _
    simp only [insertProduct, hoff _ fun h1 => hp ((hN' x t).1 h1)]
    exact Prod.ext rfl (by ring)
  · change (h (x, excess s a t)).1 ∈ A ↔ _
    by_cases hp : (x, excess s a t) ∈ N ×ˢ Icc (-(c - a)) (c - a)
    · have h1 : h (x, excess s a t) ∈ N ×ˢ Icc (-(c - a)) (c - a) := by
        by_contra h1
        exact h1 ((h.injective (hoff _ h1)).symm ▸ hp)
      have h3 : (h (x, excess s a t)).1 ∈ A ↔
          h (x, excess s a t) ∈ A ×ˢ Icc (-(c - a)) (c - a) := (and_iff_left h1.2).symm
      rw [h3, ← himg, h.injective.mem_set_image, mem_union, mem_prod, mem_prod, and_iff_left hp.2,
        mem_Icc, ← abs_le, abs_excess_le_iff ha hab.le]
    · rw [hoff _ hp]
      refine (or_iff_left fun h1 => hp ((hN' x t).2 ⟨interior_subset (hPN h1.1), ?_⟩)).symm
      have h3 := abs_le.1 h1.2
      exact ⟨by linarith, by linarith⟩
