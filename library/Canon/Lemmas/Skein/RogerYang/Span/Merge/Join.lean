/-
The image and injectivity of the band joining two strands at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Window

/-!
# The image and injectivity of the band joining two strands at a puncture

If two ends of a parametrised link are the standard strands in a puncture ball, the joining band
and the remaining components are disjoint and sweep out the link outside the ball and the
resolution in it.

## Main statement

* `Skein.RogerYang.Merge.IsStrandPair.joinBand_inj`, `disjoint_joinBand`,
  `union_image_joinBand`, `joinBand_fst_mem`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Merge

open Straighten RibbonSurgery

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ} {j₁ j₂ : Fin m} {c₁ c₂ l : ℝ} {X : ℝ → ℝ}
  {K : Set (EuclideanSpace ℝ (Fin 3))} {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsPairIn

variable (h : IsPairIn o V v φ K c a j₁ j₂ c₁ c₂)
include h

/-- Outside the window the joining band is outside the ball, and is one of the two arcs. -/
theorem joinBand_outside (hX : IsWindowScale c₁ c₂ X)
    (hl : (l = 1 ∧ j₁ ≠ j₂) ∨ (l = 1 / 2 ∧ j₁ = j₂)) (hW : IsInnerBand K W) {u s : ℝ}
    (hu : u ∈ Icc (-l) l) (hs : s ∈ Icc (-1 : ℝ) 1) (hout : u ∉ Icc (-(3 * c₁)) (3 * c₂)) :
    joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) ∉ φ '' K ∧
      ((u < 0 ∧ ((1 + u, s) : ℝ × ℝ) ∈ bandRect ∧
          joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) = a j₁ (1 + u, s)) ∨
        (0 < u ∧ ((u, s) : ℝ × ℝ) ∈ bandRect ∧
          joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) = a j₂ (u, s))) := by
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  obtain ⟨hl₀, hl₁⟩ : 1 / 2 ≤ l ∧ l ≤ 1 := by
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  rw [mem_Icc, not_and_or, not_le, not_le] at hout
  rcases hout with hu' | hu'
  · have hp : ((1 + u, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨show 0 ≤ 1 + u by linarith [hu.1],
        show 1 + u ≤ 1 by linarith [hc₁.1]⟩, hs⟩
    rw [h.joinBand_left hX hW (by linarith [hc₁.1]) hs]
    refine ⟨fun hb => ?_, Or.inl ⟨by linarith [hc₁.1], hp, rfl⟩⟩
    rcases h.mem_strand hp hb with ⟨-, h'⟩ | ⟨h', h''⟩
    · linarith [show 1 - 3 * c₁ ≤ 1 + u from h']
    · rcases hl with ⟨-, hne⟩ | ⟨rfl, -⟩
      · exact hne h'
      · linarith [show 1 + u ≤ 3 * c₂ from h'', hu.1, hc₂.2]
  · have hp : ((u, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨show 0 ≤ u by linarith [hc₂.1], show u ≤ 1 by linarith [hu.2]⟩, hs⟩
    rw [h.joinBand_right hX hW (by linarith [hc₂.1]) hs]
    refine ⟨fun hb => ?_, Or.inr ⟨by linarith [hc₂.1], hp, rfl⟩⟩
    rcases h.mem_strand hp hb with ⟨h', h''⟩ | ⟨-, h'⟩
    · rcases hl with ⟨-, hne⟩ | ⟨rfl, -⟩
      · exact hne h'.symm
      · linarith [show 1 - 3 * c₁ ≤ u from h'', hu.2, hc₁.2]
    · linarith [show u ≤ 3 * c₂ from h']

/-- The window of the joining band lies in the ball. -/
theorem joinBand_mem_ball (hX : IsWindowScale c₁ c₂ X) (hW : IsInnerBand K W) {u s : ℝ}
    (hu : u ∈ Icc (-(3 * c₁)) (3 * c₂)) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((X u, s) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 ∧
      joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) = φ (W (X u, s)) ∧
      joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) ∈ φ '' K := by
  have hx : ((X u, s) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨hX.image_Icc.subset (mem_image_of_mem X hu), hs⟩
  refine ⟨hx, h.joinBand_mid hX hW hu hs, ?_⟩
  rw [h.joinBand_mid hX hW hu hs]
  exact mem_image_of_mem φ (hW.mem _ hx).1

/-- Two parameters of the joining band give one point only if they are equal, or, when the two
strands belong to one arc, differ by one. -/
theorem joinBand_inj (hX : IsWindowScale c₁ c₂ X)
    (hl : (l = 1 ∧ j₁ ≠ j₂) ∨ (l = 1 / 2 ∧ j₁ = j₂)) (hW : IsInnerBand K W) {u s u' s' : ℝ}
    (hu : u ∈ Icc (-l) l) (hs : s ∈ Icc (-1 : ℝ) 1) (hu' : u' ∈ Icc (-l) l)
    (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (heq : joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s) =
      joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u', s')) :
    s = s' ∧ (u = u' ∨ (j₁ = j₂ ∧ (u' = u + 1 ∨ u = u' + 1))) := by
  have h5 := h.isLinkParam.2.2.2.2.1
  by_cases hw : u ∈ Icc (-(3 * c₁)) (3 * c₂) <;> by_cases hw' : u' ∈ Icc (-(3 * c₁)) (3 * c₂)
  · obtain ⟨hx, e₁, -⟩ := h.joinBand_mem_ball hX hW hw hs
    obtain ⟨hx', e₂, -⟩ := h.joinBand_mem_ball hX hW hw' hs'
    rw [e₁, e₂] at heq
    have e₃ := hW.injOn hx hx' (h.isOrientedBall.2.2 (hW.mem _ hx).2 (hW.mem _ hx').2 heq)
    obtain ⟨e₄, e₅⟩ := Prod.ext_iff.1 e₃
    exact ⟨e₅, Or.inl (hX.strictMono.injective e₄)⟩
  · exact absurd (heq ▸ (h.joinBand_mem_ball hX hW hw hs).2.2)
      (h.joinBand_outside hX hl hW hu' hs' hw').1
  · exact absurd (heq ▸ (h.joinBand_mem_ball hX hW hw' hs').2.2)
      (h.joinBand_outside hX hl hW hu hs hw).1
  · rcases (h.joinBand_outside hX hl hW hu hs hw).2 with ⟨-, hp, e₁⟩ | ⟨-, hp, e₁⟩ <;>
      rcases (h.joinBand_outside hX hl hW hu' hs' hw').2 with ⟨-, hp', e₂⟩ | ⟨-, hp', e₂⟩ <;>
      rw [e₁, e₂] at heq <;> obtain ⟨hj, e₃⟩ := h5 _ _ _ hp _ hp' heq <;>
      obtain ⟨e₄, e₅⟩ := Prod.ext_iff.1 e₃ <;> refine ⟨e₅, ?_⟩
    · exact Or.inl (add_left_cancel e₄)
    · exact Or.inr ⟨hj, Or.inl (e₄.symm.trans (add_comm _ _))⟩
    · exact Or.inr ⟨hj.symm, Or.inr (e₄.trans (add_comm _ _))⟩
    · exact Or.inl e₄

/-- The joining band and the components other than the two arcs are disjoint. -/
theorem disjoint_joinBand (hX : IsWindowScale c₁ c₂ X)
    (hl : (l = 1 ∧ j₁ ≠ j₂) ∨ (l = 1 / 2 ∧ j₁ = j₂)) (hW : IsInnerBand K W) {m' : ℕ}
    {k : Fin m' → Fin m} (hk : range k = {j | j ≠ j₁ ∧ j ≠ j₂}) :
    Disjoint (bandSystemSet c fun j => a (k j))
      (joinBand φ W X c₁ c₂ (a j₁) (a j₂) '' (Icc (-l) l ×ˢ Icc (-1) 1)) := by
  obtain ⟨-, -, -, -, h5, -, -, -, h9⟩ := h.isLinkParam
  have hrest : ∀ j : Fin m', k j ≠ j₁ ∧ k j ≠ j₂ := fun j => hk.subset (mem_range_self j)
  rw [disjoint_left]
  rintro _ hx ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
  by_cases hw : u ∈ Icc (-(3 * c₁)) (3 * c₂)
  · have hb := (h.joinBand_mem_ball hX hW hw hs).2.2
    rcases hx with hx | hx
    · exact h.notMem_ball_of_mem_bandSet hx hb
    · obtain ⟨j, p, hp, e'⟩ := mem_iUnion.1 hx
      rcases h.mem_strand hp (e'.symm ▸ hb) with ⟨h', -⟩ | ⟨h', -⟩
      exacts [(hrest j).1 h', (hrest j).2 h']
  · rcases (h.joinBand_outside hX hl hW hu hs hw).2 with ⟨-, hp, e'⟩ | ⟨-, hp, e'⟩ <;>
      rw [e'] at hx <;> rcases hx with hx | hx
    · exact disjoint_left.1 h9 hx (mem_iUnion.2 ⟨j₁, mem_image_of_mem _ hp⟩)
    · obtain ⟨j, p, hp', e''⟩ := mem_iUnion.1 hx
      exact (hrest j).1 (h5 _ _ p hp' _ hp e'').1
    · exact disjoint_left.1 h9 hx (mem_iUnion.2 ⟨j₂, mem_image_of_mem _ hp⟩)
    · obtain ⟨j, p, hp', e''⟩ := mem_iUnion.1 hx
      exact (hrest j).2 (h5 _ _ p hp' _ hp e'').1

/-- The joining band and the other components sweep out the link outside the ball and the
resolution in it. -/
theorem union_image_joinBand (hX : IsWindowScale c₁ c₂ X)
    (hl : (l = 1 ∧ j₁ ≠ j₂) ∨ (l = 1 / 2 ∧ j₁ = j₂)) (hW : IsInnerBand K W) {m' : ℕ}
    {k : Fin m' → Fin m} (hk : range k = {j | j ≠ j₁ ∧ j ≠ j₂}) :
    (bandSystemSet c fun j => a (k j)) ∪
        joinBand φ W X c₁ c₂ (a j₁) (a j₂) '' (Icc (-l) l ×ˢ Icc (-1) 1) =
      (bandSystemSet c a \ φ '' K) ∪ φ '' (W '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  obtain ⟨hl₀, hl₁⟩ : 1 / 2 ≤ l ∧ l ≤ 1 := by
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  ext x
  constructor
  · rintro ((hx | hx) | ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩)
    · exact Or.inl ⟨Or.inl hx, h.notMem_ball_of_mem_bandSet hx⟩
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      refine Or.inl ⟨Or.inr (mem_iUnion.2 ⟨k j, mem_image_of_mem _ hp⟩), fun hb => ?_⟩
      have hj := hk.subset (mem_range_self j)
      rcases h.mem_strand hp hb with ⟨h', -⟩ | ⟨h', -⟩
      exacts [hj.1 h', hj.2 h']
    · by_cases hw : u ∈ Icc (-(3 * c₁)) (3 * c₂)
      · obtain ⟨hx, e', -⟩ := h.joinBand_mem_ball hX hW hw hs
        exact Or.inr (e' ▸ mem_image_of_mem φ (mem_image_of_mem _ hx))
      · obtain ⟨hn, h'⟩ := h.joinBand_outside hX hl hW hu hs hw
        refine Or.inl ⟨Or.inr ?_, hn⟩
        rcases h' with ⟨-, hp, e'⟩ | ⟨-, hp, e'⟩ <;> rw [e']
        exacts [mem_iUnion.2 ⟨j₁, mem_image_of_mem _ hp⟩, mem_iUnion.2 ⟨j₂, mem_image_of_mem _ hp⟩]
  · rintro (⟨hx | hx, hn⟩ | ⟨_, ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · obtain ⟨j, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hx
      by_cases hj : j ≠ j₁ ∧ j ≠ j₂
      · obtain ⟨i, rfl⟩ := hk.symm.subset hj
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨ht, hs⟩⟩))
      · have hout₁ : j = j₁ → t < 1 - 3 * c₁ := by
          rintro rfl
          by_contra hle
          refine hn (h.inter_ball.symm.subset
            ⟨!₂[(t - 1) / c₁, 0, 1 + s / 4], ⟨Or.inl ⟨rfl, ?_, ?_⟩, ?_⟩, ?_⟩).2
          · simp [div_le_iff₀ hc₁.1]
            linarith [ht.2]
          · simp [abs_le]
            constructor <;> linarith [hs.1, hs.2]
          · intro i
            fin_cases i
            · simp only [abs_le]
              simp [le_div_iff₀ hc₁.1, div_le_iff₀ hc₁.1]
              constructor <;> linarith [not_lt.1 hle, ht.2]
            · simp
            · simp [abs_le]
              constructor <;> linarith [hs.1, hs.2]
          · rw [← h.upper ((t - 1) / c₁) ⟨(le_div_iff₀ hc₁.1).2 (by linarith [not_lt.1 hle]),
              (div_le_iff₀ hc₁.1).2 (by linarith [ht.2])⟩ s hs]
            congr 2
            field_simp [hc₁.1.ne']
            ring
        have hout₂ : j = j₂ → 3 * c₂ < t := by
          rintro rfl
          by_contra hle
          refine hn (h.inter_ball.symm.subset
            ⟨!₂[t / c₂, 0, -1 + s / 4], ⟨Or.inr ⟨rfl, ?_, ?_⟩, ?_⟩, ?_⟩).2
          · simp [le_div_iff₀ hc₂.1]
            linarith [ht.1]
          · simp [abs_le]
            constructor <;> linarith [hs.1, hs.2]
          · intro i
            fin_cases i
            · simp only [abs_le]
              simp [le_div_iff₀ hc₂.1, div_le_iff₀ hc₂.1]
              constructor <;> linarith [not_lt.1 hle, ht.1]
            · simp
            · simp [abs_le]
              constructor <;> linarith [hs.1, hs.2]
          · rw [← h.lower (t / c₂) ⟨(le_div_iff₀ hc₂.1).2 (by linarith [ht.1]),
              (div_le_iff₀ hc₂.1).2 (by linarith [not_lt.1 hle])⟩ s hs]
            congr 2
            exact mul_div_cancel₀ t hc₂.1.ne'
        refine Or.inr ?_
        rcases hl with ⟨rfl, hne⟩ | ⟨rfl, rfl⟩
        · rcases not_and_or.1 hj with hj | hj <;> rw [not_not] at hj <;> subst hj
          · refine ⟨(t - 1, s), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs⟩, ?_⟩
            rw [h.joinBand_left hX hW (by linarith [hout₁ rfl, hc₁.1]) hs, add_sub_cancel]
          · refine ⟨(t, s), ⟨⟨by linarith [ht.1], ht.2⟩, hs⟩, ?_⟩
            rw [h.joinBand_right hX hW (by linarith [hout₂ rfl, hc₂.1]) hs]
        · rw [and_self, not_not] at hj
          subst hj
          rcases le_or_gt t (1 / 2) with h' | h'
          · refine ⟨(t, s), ⟨⟨by linarith [ht.1], h'⟩, hs⟩, ?_⟩
            rw [h.joinBand_right hX hW (by linarith [hout₂ rfl, hc₂.1]) hs]
          · refine ⟨(t - 1, s), ⟨⟨by linarith, by linarith [ht.2]⟩, hs⟩, ?_⟩
            rw [h.joinBand_left hX hW (by linarith [hout₁ rfl, hc₁.1]) hs, add_sub_cancel]
    · obtain ⟨u, hu, rfl⟩ := hX.image_Icc.symm.subset hy
      refine Or.inr ⟨(u, s), ⟨⟨?_, ?_⟩, hs⟩, h.joinBand_mid hX hW hu hs⟩
      · linarith [hu.1, hc₁.2]
      · linarith [hu.2, hc₂.2]

/-- The joining band is over a puncture only where it is the far end of one of the arcs. -/
theorem joinBand_fst_mem (hX : IsWindowScale c₁ c₂ X)
    (hl : (l = 1 ∧ j₁ ≠ j₂) ∨ (l = 1 / 2 ∧ j₁ = j₂)) (hW : IsInnerBand K W) {u s : ℝ}
    (hu : u ∈ Icc (-l) l) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hV : (joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, s)).1 ∈ V) : u = -1 ∨ u = 1 := by
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  by_cases hw : u ∈ Icc (-(3 * c₁)) (3 * c₂)
  · obtain ⟨hx, e', -⟩ := h.joinBand_mem_ball hX hW hw hs
    have hax := h.mem_iff
    rw [e'] at hV
    exact absurd ((hax _ (hW.mem _ hx).1).1 hV) (hW.ne_axis _ hx)
  · rcases (h.joinBand_outside hX hl hW hu hs hw).2 with ⟨hs', hp, e'⟩ | ⟨hs', hp, e'⟩ <;>
      rw [e'] at hV <;>
      rcases (h.isLinkParam.2.2.2.2.2.1 _ _ hp).1 hV with h' | h' <;>
      simp only at h'
    · exact Or.inl (by linarith)
    · linarith
    · linarith
    · exact Or.inr h'

end IsPairIn

end Skein.RogerYang.Merge
