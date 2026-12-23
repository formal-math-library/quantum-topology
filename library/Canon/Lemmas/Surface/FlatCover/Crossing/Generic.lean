/-
A long segment moves to a complete leaf.
-/
import Canon.Lemmas.Surface.FlatCover.CompleteLeaves

/-!
# Long segments in general position

The segment of a long deck transformation moves inside its strip to a height at which the
horizontal leaf is complete; it still joins the same two vertical leaves.

* `Surface.FlatCover.HLong.exists_leaf`: the separated leaves on one complete horizontal leaf.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X} {γ : G}

/-- **A long transformation separates two vertical leaves crossing one complete horizontal
leaf.** -/
theorem HLong.exists_leaf [T2Space X] {c : ℝ} (hc : 0 ≤ c) (h : D.HLong γ c) :
    ∃ l m₀ m₁ a, c ≤ a ∧ D.IsHSeg l univ ∧ D.IsVSeg m₀ univ ∧ D.IsVSeg m₁ univ ∧
      m₀ 0 = l 0 ∧ m₁ 0 = l a ∧ Separates γ (range m₀) ∧ Separates γ (range m₁) := by
  obtain ⟨g, a, m₀, m₁, ha, hg, h₀, h₁, e₀, e₁, s₀, s₁⟩ := h
  have ha0 : 0 ≤ a := hc.trans ha
  obtain ⟨δ, hδ, F, hF, hFg⟩ := hg.exists_strip ha0
  have hmem : ∀ x u : ℝ, x ∈ Icc 0 a → u ∈ Ioo (-δ) δ →
      (x : ℂ) + u * I ∈ {z : ℂ | z.re ∈ Ioo (0 - δ) (a + δ) ∧ |z.im| < δ} := fun x u hx hu => by
    simp [abs_lt, hu.1, hu.2]
    constructor <;> linarith [hx.1, hx.2]
  -- the two ends of the strip are pieces of the vertical leaves
  have hend : ∀ (x : ℝ) (m : ℝ → X), x ∈ Icc 0 a → D.IsVSeg m univ → m 0 = g x →
      D.IsVSeg (fun u : ℝ => F ((x : ℂ) + u * I)) (Ioo (-δ) δ) ∧
        ∀ u ∈ Ioo (-δ) δ, F ((x : ℂ) + u * I) ∈ range m := by
    intro x m hx hm em
    have hv : D.IsVSeg (fun u : ℝ => F ((x : ℂ) + u * I)) (Ioo (-δ) δ) := by
      refine (isVSeg_comp hF 1 (x : ℂ) (s := Ioo (-δ) δ) fun u hu => ?_).congr fun u _ => ?_
      · simpa [add_comm] using hmem x u hx hu
      · simp [add_comm]
    refine ⟨hv, fun u hu => hm.image_subset_range hv isPreconnected_Ioo (t₀ := 0)
      ⟨neg_lt_zero.2 hδ, hδ⟩ ⟨0, ?_⟩ (mem_image_of_mem _ hu)⟩
    simpa [em] using (hFg x hx).symm
  obtain ⟨hv, hv₀⟩ := hend 0 m₀ ⟨le_rfl, ha0⟩ h₀ e₀
  obtain ⟨-, hv₁⟩ := hend a m₁ ⟨ha0, le_rfl⟩ h₁ e₁
  -- a height with a complete leaf
  obtain ⟨u, hu, l, hl, el⟩ :
      ∃ u ∈ Ioo (-δ) δ, ∃ l, D.IsHSeg l univ ∧ l 0 = F ((0 : ℝ) + u * I) := by
    by_contra hcon
    refine Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 (neg_lt_self hδ))
      (hv.countable_not_complete.mono ?_)
    exact fun u hu => by
      simp only [mem_ofPred_eq]
      exact ⟨hu, fun ⟨l, hl, el⟩ => hcon ⟨u, hu, l, hl, el⟩⟩
  have hline : D.IsHSeg (fun t : ℝ => F ((t : ℂ) + u * I)) (Icc 0 a) := by
    refine (isHSeg_comp hF 1 ((u : ℂ) * I) (s := Icc 0 a) fun t ht => ?_).congr fun t _ => ?_
    · simpa using hmem t u ht hu
    · simp
  obtain ⟨σ, hσ⟩ := hl.exists_reparam hline isPreconnected_Icc (t₀ := 0) (u₀ := 0) ⟨le_rfl, ha0⟩
    el.symm
  obtain ⟨r₀, hr₀⟩ := hv₀ u hu
  obtain ⟨r₁, hr₁⟩ := hv₁ u hu
  refine ⟨fun t => l (((σ : ℤ) : ℝ) * t + 0), fun t => m₀ (t + r₀), fun t => m₁ (t + r₁), a, ha,
    hl.comp_affine σ 0 (mapsTo_univ _ _), h₀.comp_add_const r₀ (mapsTo_univ _ _),
    h₁.comp_add_const r₁ (mapsTo_univ _ _), ?_, ?_, ?_, ?_⟩
  · simpa [hr₀] using el.symm
  · simpa [hr₁] using hσ ⟨ha0, le_rfl⟩
  · exact (Function.Surjective.range_comp (add_right_surjective r₀) m₀).symm ▸ s₀
  · exact (Function.Surjective.range_comp (add_right_surjective r₁) m₁).symm ▸ s₁

end Surface.FlatCover
