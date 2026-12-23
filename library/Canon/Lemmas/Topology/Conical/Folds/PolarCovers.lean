import Canon.Lemmas.Topology.Conical.Folds.Covers
import Canon.Lemmas.Topology.Conical.Folds.RayCharts

/-!
# Covers with polar coordinates

The charts of a cover of a fold have polar coordinates of a common size.

## Main results

* `Topology.Fold.IsCover.exists_isPolarCover`
-/

open Set Filter Topology

noncomputable section

namespace Topology.Fold

variable {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {U A : Set V} {p : V → V'}
  {s s₀ Q : Set ℤˣ} {δ₀ δ η η' : ℝ} {c₀ : E × ℝ → V'} {S : E × ℝ × ℝ → ℝ}

omit [NormedSpace ℝ E] in
theorem region_mono (h : η' ≤ η) : region E s Q η' δ ⊆ region E s Q η δ := fun _ hx =>
  ⟨hx.1.trans_le h, hx.2.1, hx.2.2.1.trans_le h, hx.2.2.2.1, fun ε hε =>
    ⟨(hx.2.2.2.2 ε hε).1, fun hQ => ((hx.2.2.2.2 ε hε).2.1 hQ).trans_le h,
      (hx.2.2.2.2 ε hε).2.2⟩⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The size of polar coordinates may be made smaller. -/
theorem IsPolar.mono {C : Chart E V} (h : IsPolar C Q S η δ) (h₀ : 0 < η') (hη : η' ≤ η) :
    IsPolar C Q S η' δ where
  pos := h₀
  lt := hη.trans_lt h.lt
  subset := h.subset
  height_eq := h.height_eq
  height_ne := h.height_ne
  mem x hx := h.mem x (region_mono hη hx)
  eq u r t hr hx := h.eq u r t hr (region_mono hη hx)
  contDiffOn := h.contDiffOn.mono (region_mono hη)
  tendsto ε hε u hu := (h.tendsto ε hε u (hu.trans_le hη)).mono_left
    (nhdsWithin_mono _ fun _ hx => ⟨region_mono hη hx.1, hx.2⟩)

/-- **The charts of a cover have polar coordinates** of a common size. -/
theorem IsCover.exists_isPolarCover [FiniteDimensional ℝ E] {X₀ A₀ : Set V'}
    {φ₀ : V' → E × ℝ} {J : Type} {C : J → Chart E V}
    (h : IsCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C δ) :
    ∃ Q S η, IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η := by
  have := h.finite
  choose Q S η hη using fun j => (h.isFoldChart j).exists_isPolar h.pos
  obtain ⟨η₀, hη₀, hcov⟩ := h.covers
  obtain ⟨η', ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₀⟩ : ∃ η', ((η' ≤ η₀ ∧ η' ≤ 1) ∧ η' < δ ∧ ∀ j, η' ≤ η j) ∧
      0 < η' :=
    (((((eventually_le_nhds hη₀).and (eventually_le_nhds one_pos)).and
      ((eventually_lt_nhds h.pos).and (eventually_all.2 fun j =>
        eventually_le_nhds (hη j).pos))).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨Q, S, η', h, fun j => (hη j).mono h₀ (h₄ j), h₀, h₂, h₃, fun y hy hpy => hcov y hy ?_⟩
  obtain ⟨z, hz, e⟩ := hpy
  exact ⟨z, ⟨⟨hz.1.1.trans_le h₁, hz.1.2.trans_le h₁⟩, hz.2⟩, e⟩

end Topology.Fold

end
