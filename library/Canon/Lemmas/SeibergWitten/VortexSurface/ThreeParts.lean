/-
Charts and operators on a strip that are given in three parts.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion

/-!
# Strips in three parts

The linearised equation on a strip may be given by different formulas near the left edge, near the
right edge and between. We put the parts together.

## Main definition

* `SeibergWitten.VortexSurface.threeParts`: functions that are given in three parts.

## Main results

* `SeibergWitten.VortexSurface.IsSurfaceChart.threeParts`: **charts in three parts**.
* `SeibergWitten.VortexSurface.isWallOperator_threeParts`: **operators in three parts**.
-/

open Complex Set
open SeibergWitten.DiscSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {X : Type*} {f g h : ℂ → X} {x y x' : ℝ} {V : Set ℂ}

/-- The function `f` near the left edge of the strip `0 ≤ re z ≤ 1`, `h` near the right edge, and
`g` between. -/
def threeParts (y : ℝ) (f g h : ℂ → X) (z : ℂ) : X :=
  if z.re ≤ y then f z else if z.re ≤ 1 - y then g z else h z

/-- The part near the left edge. -/
theorem threeParts_left (hxy : x < y) (hx : x' ≤ 1 / 2)
    (hfg : ∀ z ∈ V, z.re ∈ Ioo x x' → f z = g z) {z : ℂ} (hz : z ∈ V) (hz' : z.re < x') :
    threeParts y f g h z = f z := by
  rw [threeParts]
  split_ifs with h1 h2
  · rfl
  · exact (hfg z hz ⟨hxy.trans (not_le.1 h1), hz'⟩).symm
  · linarith [not_le.1 h2]

/-- The part between the edges. -/
theorem threeParts_middle (hyx : y < x') (hfg : ∀ z ∈ V, z.re ∈ Ioo x x' → f z = g z)
    (hhg : ∀ z ∈ V, 1 - z.re ∈ Ioo x x' → h z = g z) {z : ℂ} (hz : z ∈ V)
    (hz' : z.re ∈ Ioo x (1 - x)) : threeParts y f g h z = g z := by
  rw [threeParts]
  split_ifs with h1 h2
  · exact hfg z hz ⟨hz'.1, h1.trans_lt hyx⟩
  · rfl
  · exact hhg z hz ⟨by linarith [hz'.2], by linarith⟩

/-- The part near the right edge. -/
theorem threeParts_right (hxy : x < y) (hyx : y < x') (hx : x' ≤ 1 / 2)
    (hhg : ∀ z ∈ V, 1 - z.re ∈ Ioo x x' → h z = g z) {z : ℂ} (hz : z ∈ V) (hz' : 1 - z.re < x') :
    threeParts y f g h z = h z := by
  rw [threeParts]
  split_ifs with h1 h2
  · linarith
  · exact (hhg z hz ⟨by linarith, hz'⟩).symm
  · rfl

/-- A map of a strip is injective if it is so near both edges and between them, and if the images of
the parts behind the edges do not meet the others. -/
theorem injOn_strip {F : ℂ → X} {l : ℝ} {A Z Z' : Set X} (hl : l ∈ Ioc 0 (1 / 2))
    (h₁ : InjOn F {z ∈ V | z.re ∈ Ioo x l})
    (h₂ : InjOn F {z ∈ V | z.re ∈ Icc 0 1}) (h₃ : InjOn F {z ∈ V | 1 - z.re ∈ Ioo x' l})
    (hA : ∀ z ∈ V, (z.re ∈ Ioo x 0 → F z ∈ A) ∧ (z.re ∈ Ioo 0 1 → F z ∉ A) ∧
      (1 - z.re ∈ Ioo x' 0 → F z ∈ A))
    (hZ : ∀ z ∈ V, (z.re ∈ Ioc x 0 → F z ∈ Z) ∧ (1 - z.re ∈ Ioc x' 0 → F z ∈ Z'))
    (hZZ : Disjoint Z Z') : InjOn F {z ∈ V | z.re ∈ Ioo x (1 - x')} := by
  rintro z ⟨hz, hzx⟩ z' ⟨hz', hzx'⟩ h
  wlog hzz : z.re ≤ z'.re generalizing z z'
  · exact (this hz' hzx' hz hzx h.symm (le_of_not_ge hzz)).symm
  have hx' := hzx.2
  have hx'' := hzx'.2
  rcases lt_or_ge z'.re l with h1 | h1
  · exact h₁ ⟨hz, hzx.1, by linarith⟩ ⟨hz', hzx'.1, h1⟩ h
  rcases lt_or_ge (1 - z.re) l with h2 | h2
  · exact h₃ ⟨hz, by linarith, h2⟩ ⟨hz', by linarith, by linarith⟩ h
  have hl1 := hl.1
  have hl2 := hl.2
  rcases lt_or_ge z'.re 1 with h3 | h3
  · rcases lt_or_ge z.re 0 with h4 | h4
    · exact absurd (h ▸ (hA z hz).1 ⟨hzx.1, h4⟩) ((hA z' hz').2.1 ⟨by linarith, h3⟩)
    · exact h₂ ⟨hz, h4, by linarith⟩ ⟨hz', by linarith, h3.le⟩ h
  have h5 := (hZ z' hz').2 ⟨by linarith, by linarith⟩
  rcases le_or_gt z.re 0 with h4 | h4
  · exact (disjoint_left.1 hZZ ((hZ z hz).1 ⟨hzx.1, h4⟩) (h ▸ h5)).elim
  rcases h3.eq_or_lt with h6 | h6
  · exact h₂ ⟨hz, h4.le, by linarith⟩ ⟨hz', by linarith, h6.ge⟩ h
  · exact absurd (h ▸ (hA z' hz').2.2 ⟨by linarith, by linarith⟩) ((hA z hz).2.1 ⟨h4, by linarith⟩)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {K s s' : ℝ}

/-- **Charts in three parts.** -/
theorem IsSurfaceChart.threeParts {F₁ F₂ F₃ : ℂ → ℝ × Y} {E₁ E₂ E₃ : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A₁ A₂ A₃ A₁' A₂' A₃' C₁ C₂ C₃ : ℂ → ℂ →L[ℝ] ℂ}
    (h₁ : IsSurfaceChart he v K {z ∈ V | z.re ∈ Ioo s x'} F₁ E₁ A₁ A₁' C₁)
    (h₂ : IsSurfaceChart he v K {z ∈ V | z.re ∈ Ioo x (1 - x)} F₂ E₂ A₂ A₂' C₂)
    (h₃ : IsSurfaceChart he v K {z ∈ V | 1 - z.re ∈ Ioo s' x'} F₃ E₃ A₃ A₃' C₃)
    (hV : IsOpen V) (hxy : x < y) (hyx : y < x') (hx : x' ≤ 1 / 2) (h₁₂ : ∀ z ∈ V, z.re ∈ Ioo x x' →
      F₁ z = F₂ z ∧ E₁ z = E₂ z ∧ A₁ z = A₂ z ∧ A₁' z = A₂' z ∧ C₁ z = C₂ z)
    (h₃₂ : ∀ z ∈ V, 1 - z.re ∈ Ioo x x' →
      F₃ z = F₂ z ∧ E₃ z = E₂ z ∧ A₃ z = A₂ z ∧ A₃' z = A₂' z ∧ C₃ z = C₂ z)
    (hi : InjOn (threeParts y F₁ F₂ F₃) {z ∈ V | z.re ∈ Ioo s (1 - s')}) :
    IsSurfaceChart he v K {z ∈ V | z.re ∈ Ioo s (1 - s')} (threeParts y F₁ F₂ F₃)
      (threeParts y E₁ E₂ E₃) (threeParts y A₁ A₂ A₃) (threeParts y A₁' A₂' A₃')
      (threeParts y C₁ C₂ C₃) := by
  have g₁ : IsSurfaceChart he v K {z ∈ V | z.re ∈ Ioo s x'} (VortexSurface.threeParts y F₁ F₂ F₃)
      (VortexSurface.threeParts y E₁ E₂ E₃) (VortexSurface.threeParts y A₁ A₂ A₃)
      (VortexSurface.threeParts y A₁' A₂' A₃') (VortexSurface.threeParts y C₁ C₂ C₃) := by
    refine h₁.congr fun z hz => ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      refine threeParts_left hxy hx (fun z hz h => ?_) hz.1 hz.2.2
    exacts [(h₁₂ z hz h).1, (h₁₂ z hz h).2.1, (h₁₂ z hz h).2.2.1, (h₁₂ z hz h).2.2.2.1,
      (h₁₂ z hz h).2.2.2.2]
  have g₂ : IsSurfaceChart he v K {z ∈ V | z.re ∈ Ioo x (1 - x)}
      (VortexSurface.threeParts y F₁ F₂ F₃) (VortexSurface.threeParts y E₁ E₂ E₃)
      (VortexSurface.threeParts y A₁ A₂ A₃) (VortexSurface.threeParts y A₁' A₂' A₃')
      (VortexSurface.threeParts y C₁ C₂ C₃) := by
    refine h₂.congr fun z hz => ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      refine threeParts_middle hyx (fun z hz h => ?_) (fun z hz h => ?_) hz.1 hz.2
    exacts [(h₁₂ z hz h).1, (h₃₂ z hz h).1, (h₁₂ z hz h).2.1, (h₃₂ z hz h).2.1,
      (h₁₂ z hz h).2.2.1, (h₃₂ z hz h).2.2.1, (h₁₂ z hz h).2.2.2.1, (h₃₂ z hz h).2.2.2.1,
      (h₁₂ z hz h).2.2.2.2, (h₃₂ z hz h).2.2.2.2]
  have g₃ : IsSurfaceChart he v K {z ∈ V | 1 - z.re ∈ Ioo s' x'}
      (VortexSurface.threeParts y F₁ F₂ F₃) (VortexSurface.threeParts y E₁ E₂ E₃)
      (VortexSurface.threeParts y A₁ A₂ A₃) (VortexSurface.threeParts y A₁' A₂' A₃')
      (VortexSurface.threeParts y C₁ C₂ C₃) := by
    refine h₃.congr fun z hz => ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      refine threeParts_right hxy hyx hx (fun z hz h => ?_) hz.1 hz.2.2
    exacts [(h₃₂ z hz h).1, (h₃₂ z hz h).2.1, (h₃₂ z hz h).2.2.1, (h₃₂ z hz h).2.2.2.1,
      (h₃₂ z hz h).2.2.2.2]
  have hU : IsOpen {z ∈ V | z.re ∈ Ioo s (1 - s')} := hV.inter (isOpen_Ioo.preimage continuous_re)
  have hUV : {z ∈ V | z.re ∈ Ioo s (1 - s')} ⊆ {z ∈ V | z.re ∈ Ioo s x'} ∪
      ({z ∈ V | z.re ∈ Ioo x (1 - x)} ∪ {z ∈ V | 1 - z.re ∈ Ioo s' x'}) := by
    rintro z ⟨hz, h⟩
    rcases lt_or_ge z.re x' with h4 | h4
    · exact .inl ⟨hz, h.1, h4⟩
    rcases lt_or_ge z.re (1 - x) with h5 | h5
    · exact .inr (.inl ⟨hz, hxy.trans (hyx.trans_le h4), h5⟩)
    · exact .inr (.inr ⟨hz, by linarith [h.2], by linarith⟩)
  rw [← inter_eq_left.2 hUV, inter_union_distrib_left, inter_union_distrib_left] at hi ⊢
  exact (g₁.mono (hU.inter g₁.isOpen) inter_subset_right le_rfl).union
    ((g₂.mono (hU.inter g₂.isOpen) inter_subset_right le_rfl).union
      (g₃.mono (hU.inter g₃.isOpen) inter_subset_right le_rfl) (hi.mono subset_union_right)) hi

/-- **Operators in three parts.** -/
theorem isWallOperator_threeParts {κ r τ : ℝ} {p q : ℂ} {B₁ B₂ B₃ : Set ℝ}
    {m₁ m₂ m₃ c₁ c₂ c₃ : ℂ → ℝ} {A₁ A₂ A₃ A₁' A₂' A₃' C₁ C₂ C₃ : ℂ → ℂ →L[ℝ] ℂ}
    (h₁ : IsWallOperator K κ 1 r τ p q {z ∈ V | z.re < x'} B₁ m₁ c₁ A₁ A₁' C₁)
    (h₂ : IsWallOperator K κ 1 r τ p q {z ∈ V | z.re ∈ Ioo x (1 - x)} B₂ m₂ c₂ A₂ A₂' C₂)
    (h₃ : IsWallOperator K κ 1 r τ p q {z ∈ V | 1 - z.re < x'} B₃ m₃ c₃ A₃ A₃' C₃)
    (hxy : x < y) (hyx : y < x') (hx : x' ≤ 1 / 2) (hV : IsOpen V) (hK : 0 ≤ K) (hr : 0 < r)
    (hκ : 0 ≤ κ) (h₁₂ : ∀ z ∈ V, z.re ∈ Ioo x x' →
      m₁ z = m₂ z ∧ c₁ z = c₂ z ∧ A₁ z = A₂ z ∧ A₁' z = A₂' z ∧ C₁ z = C₂ z)
    (h₃₂ : ∀ z ∈ V, 1 - z.re ∈ Ioo x x' →
      m₃ z = m₂ z ∧ c₃ z = c₂ z ∧ A₃ z = A₂ z ∧ A₃' z = A₂' z ∧ C₃ z = C₂ z) :
    IsWallOperator (4 * K) κ 1 r τ p q V
      ({t ∈ B₁ | t ≤ y} ∪ {t ∈ {t ∈ B₂ | t ≤ 1 - y} ∪ {t ∈ B₃ | 1 - y < t} | y < t})
      (threeParts y m₁ m₂ m₃) (threeParts y c₁ c₂ c₃) (threeParts y A₁ A₂ A₃)
      (threeParts y A₁' A₂' A₃') (threeParts y C₁ C₂ C₃) := by
  have e₁ : {z ∈ V | 1 - z.re < x'} = {z ∈ {z ∈ V | x < z.re} | 1 - x' < z.re} := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨⟨hz, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hz, -⟩, h⟩
      exact ⟨hz, by linarith⟩
  have e₂ : {z ∈ V | z.re ∈ Ioo x (1 - x)} = {z ∈ {z ∈ V | x < z.re} | z.re < 1 - x} := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e₁] at h₃
  rw [e₂] at h₂
  have hV' : IsOpen {z ∈ V | x < z.re} := hV.inter (isOpen_lt continuous_const continuous_re)
  have g := h₃.union h₂ (y := 1 - y) (by linarith) (by linarith) hV' hK hr (fun _ _ => hκ)
    fun z hz h => h₃₂ z hz.1 ⟨by linarith [h.2], by linarith [h.1]⟩
  have g₁ := h₁.mono (K' := 2 * K) (ℓ' := 1) subset_rfl (by linarith) hr le_rfl
    fun z hz => ⟨by linarith [hz.2], hκ⟩
  have h4 : 4 * K = 2 * (2 * K) := by ring
  rw [h4]
  refine g.union g₁ hxy hyx hV (by linarith) hr (fun _ _ => hκ) fun z hz h => ?_
  have h5 : z.re ≤ 1 - y := by linarith [h.2]
  simp only [if_pos h5]
  obtain ⟨i1, i2, i3, i4, i5⟩ := h₁₂ z hz h
  exact ⟨i1.symm, i2.symm, i3.symm, i4.symm, i5.symm⟩

end SeibergWitten.VortexSurface
