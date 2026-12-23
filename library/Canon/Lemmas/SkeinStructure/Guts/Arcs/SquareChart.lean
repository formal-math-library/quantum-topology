/-
The disc of a block as a square.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Canon.Lemmas.SkeinStructure.Guts.ChordStrip

/-!
# The disc as a square

The disc is the square, its bottom and its top affine arcs of the rim.

## Main results

* `SkeinStructure.Guts.exists_squareChart_rimArc`
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- A point of a real segment over a parameter. -/
private theorem exists_lineMap_eq_of_mem_uIcc {a b c : ℝ} (h : c ∈ uIcc a b) :
    ∃ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b s = c := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at h
  exact h

/-- **The disc as a square** with its bottom and top affine arcs of the rim. -/
theorem exists_squareChart_rimArc :
    ∃ ψ : I × I ≃ₜ closedBall (0 : ℂ) 1,
      (∀ a, ψ (a, 0) = rimArc 0 (π / 2) a) ∧ (∀ a, ψ (a, 1) = rimArc (3 * π / 2) π a) ∧
      ∀ p, ‖(ψ p : ℂ)‖ = 1 ↔ (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1 := by
  have hπ := Real.pi_pos
  let e : ℝ → ℝ → ℝ → ℂ := fun a b s => Circle.exp (AffineMap.lineMap a b s)
  have hlin : ∀ a b s : ℝ, AffineMap.lineMap a b s = a + s * (b - a) := fun a b s => by
    rw [AffineMap.lineMap_apply_module', smul_eq_mul, add_comm]
  have hmem : ∀ {a b c : ℝ}, (∃ s ∈ Icc (0 : ℝ) 1, e a b s = Circle.exp c) → a ≤ b →
      ∃ θ ∈ Icc a b, (Circle.exp θ : ℂ) = Circle.exp c := fun ⟨s, hs, h⟩ hab =>
    ⟨_, lineMap_mem_Icc hab hs, h⟩
  -- two arcs meet where they should
  have hmeet : ∀ {a b c d s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      a ∈ Icc 0 (2 * π) → b ∈ Icc 0 (2 * π) → c ∈ Icc 0 (2 * π) → d ∈ Icc 0 (2 * π) →
      e a b s = e c d t → AffineMap.lineMap a b s = AffineMap.lineMap c d t ∨
        (AffineMap.lineMap a b s = 0 ∧ AffineMap.lineMap c d t = 2 * π) ∨
        (AffineMap.lineMap a b s = 2 * π ∧ AffineMap.lineMap c d t = 0) := by
    intro a b c d s t hs ht ha hb hc hd h
    have hu := (convex_Icc 0 (2 * π)).lineMap_mem ha hb hs
    have hv := (convex_Icc 0 (2 * π)).lineMap_mem hc hd ht
    by_cases h1 : AffineMap.lineMap a b s = 2 * π <;> by_cases h2 : AffineMap.lineMap c d t = 2 * π
    · exact Or.inl (h1.trans h2.symm)
    · refine Or.inr (Or.inr ⟨h1, ?_⟩)
      rw [show e a b s = (Circle.exp 0 : ℂ) by simp [e, h1]] at h
      exact (eq_of_coe_exp_eq h (by linarith [hv.1]) (by
        linarith [lt_of_le_of_ne hv.2 h2])).symm
    · refine Or.inr (Or.inl ⟨?_, h2⟩)
      rw [show e c d t = (Circle.exp 0 : ℂ) by simp [e, h2]] at h
      exact eq_of_coe_exp_eq h (by linarith [lt_of_le_of_ne hu.2 h1]) (by linarith [hu.1])
    · exact Or.inl (eq_of_coe_exp_eq h (by linarith [lt_of_le_of_ne hu.2 h1, hv.1])
        (by linarith [lt_of_le_of_ne hv.2 h2, hu.1]))
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hA : ∀ c ∈ ({0, π / 2, π, 3 * π / 2, 2 * π} : Set ℝ), c ∈ Icc 0 (2 * π) := by
    rintro c (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨G, hG, hb, hl, hr, ht⟩ := exists_homeomorph_square_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
    (b := e 0 (π / 2)) (l := e (2 * π) (3 * π / 2)) (r := e (π / 2) π) (t := e (3 * π / 2) π)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (injOn_exp_lineMap (by linarith) (by linarith) (by linarith))
    (injOn_exp_lineMap (by linarith) (by linarith) (by linarith))
    (injOn_exp_lineMap (by linarith) (by linarith) (by linarith))
    (injOn_exp_lineMap (by linarith) (by linarith) (by linarith))
    (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e])
    (by
      rw [disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
      rcases hmeet ht hs (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) h
        with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [hlin] at h <;>
        (try rw [hlin] at h) <;> nlinarith [hs.1, hs.2, ht.1, ht.2])
    (by
      rw [disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
      rcases hmeet ht hs (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) h
        with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [hlin] at h <;>
        (try rw [hlin] at h) <;> nlinarith [hs.1, hs.2, ht.1, ht.2])
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hI0, 0, hI0, by simp [e]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h⟩
      obtain rfl : s = 0 := by
        rcases hmeet ht hs (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) h
          with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [hlin, hlin] at h; nlinarith [hs.1, hs.2, ht.1, ht.2]
        · rw [hlin] at h; nlinarith [ht.1, ht.2]
        · rw [hlin] at h'; nlinarith [hs.1]
      rfl)
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hI1, 0, hI0, by simp [e]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h⟩
      obtain rfl : s = 1 := by
        rcases hmeet ht hs (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) h
          with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [hlin, hlin] at h; nlinarith [hs.1, hs.2, ht.1, ht.2]
        · rw [hlin] at h; nlinarith [ht.1, ht.2]
        · rw [hlin] at h; nlinarith [ht.1, ht.2]
      rfl)
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hI0, 1, hI1, by simp [e]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h⟩
      obtain rfl : s = 0 := by
        rcases hmeet ht hs (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) h
          with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [hlin, hlin] at h; nlinarith [hs.1, hs.2, ht.1, ht.2]
        · rw [hlin] at h; nlinarith [ht.1, ht.2]
        · rw [hlin] at h'; nlinarith [hs.1, hs.2]
      rfl)
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hI1, 1, hI1, by simp [e]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h⟩
      obtain rfl : s = 1 := by
        rcases hmeet ht hs (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) (hA _ (by simp)) h
          with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [hlin, hlin] at h; nlinarith [hs.1, hs.2, ht.1, ht.2]
        · rw [hlin] at h'; nlinarith [hs.1, hs.2]
        · rw [hlin] at h; nlinarith [ht.1, ht.2]
      rfl)
    (by
      rw [frontier_closedBall _ one_ne_zero]
      refine Subset.antisymm (fun z hz => ?_) ?_
      · obtain ⟨θ, hθ, hθz⟩ := exists_anglePoint_eq
          (z := ⟨z, sphere_subset_closedBall hz⟩) (mem_sphere_zero_iff_norm.1 hz) 0
        have hθz' : (Circle.exp θ : ℂ) = z := congrArg Subtype.val hθz
        rw [← hθz']
        rcases le_total θ (π / 2) with h1 | h1
        · obtain ⟨s, hs, h⟩ := exists_lineMap_eq_of_mem_uIcc
            (show θ ∈ uIcc 0 (π / 2) by rw [uIcc_of_le (by linarith)]; exact ⟨hθ.1, h1⟩)
          exact Or.inl (Or.inl (Or.inl ⟨s, hs, by simp only [e, h]⟩))
        rcases le_total θ π with h2 | h2
        · obtain ⟨s, hs, h⟩ := exists_lineMap_eq_of_mem_uIcc
            (show θ ∈ uIcc (π / 2) π by rw [uIcc_of_le (by linarith)]; exact ⟨h1, h2⟩)
          exact Or.inl (Or.inr ⟨s, hs, by simp only [e, h]⟩)
        rcases le_total θ (3 * π / 2) with h3 | h3
        · obtain ⟨s, hs, h⟩ := exists_lineMap_eq_of_mem_uIcc
            (show θ ∈ uIcc (3 * π / 2) π by rw [uIcc_of_ge (by linarith)]; exact ⟨h2, h3⟩)
          exact Or.inr ⟨s, hs, by simp only [e, h]⟩
        · obtain ⟨s, hs, h⟩ := exists_lineMap_eq_of_mem_uIcc
            (show θ ∈ uIcc (2 * π) (3 * π / 2) by
              rw [uIcc_of_ge (by linarith)]; exact ⟨h3, by linarith [hθ.2]⟩)
          exact Or.inl (Or.inl (Or.inr ⟨s, hs, by simp only [e, h]⟩))
      · rintro _ (((⟨s, -, rfl⟩ | ⟨s, -, rfl⟩) | ⟨s, -, rfl⟩) | ⟨s, -, rfl⟩) <;>
          exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))
  have hsq : ∀ p : I × I, (⟨p.1, p.2⟩ : ℂ) ∈ Jordan.unitSquare := fun p =>
    ⟨p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2⟩
  let f : I × I → closedBall (0 : ℂ) 1 := fun p =>
    ⟨G ⟨p.1, p.2⟩, hG.subset (mem_image_of_mem G (hsq p))⟩
  have hf : Continuous f := (G.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop))).subtype_mk _
  have hinj : Function.Injective f := fun p q h => by
    have := G.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Complex.re this))
      (Subtype.ext (congrArg Complex.im this))
  have hsurj : Function.Surjective f := fun z => by
    obtain ⟨w, ⟨h1, h2, h3, h4⟩, hw⟩ := hG.symm.subset z.2
    exact ⟨(⟨w.re, h1, h2⟩, ⟨w.im, h3, h4⟩), Subtype.ext hw⟩
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩),
    fun a => Subtype.ext ?_, fun a => Subtype.ext ?_, fun p => ?_⟩
  · show G ⟨a, 0⟩ = _
    rw [hb a a.2]
    simp only [e, rimArc, anglePoint, hlin]
  · show G ⟨a, 1⟩ = _
    rw [ht a a.2]
    simp only [e, rimArc, anglePoint, hlin]
  · show ‖G ⟨p.1, p.2⟩‖ = 1 ↔ _
    rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : ℂ) one_ne_zero, ← hG,
      ← G.image_frontier, G.injective.mem_set_image, Jordan.frontier_unitSquare]
    simp only [mem_ofPred_eq, and_iff_right (hsq p)]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inl (Subtype.ext h)), Or.inl (Or.inl (Subtype.ext h)),
        Or.inl (Or.inr (Subtype.ext h)), Or.inr (Or.inr (Subtype.ext h))]
    · rintro ((h | h) | h | h) <;> rw [h] <;> simp

end SkeinStructure.Guts

end
