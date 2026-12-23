/-
The Wess–Zumino–Witten lines with simplices that may leave the boundary transversally.
-/
import Canon.FurtherTheory.WessZuminoWitten
import Canon.Lemmas.Manifold.CornerSimplices.Action
import Canon.Lemmas.Manifold.CornerSimplices.NullIntegrals

/-!
# The Wess–Zumino–Witten lines and simplices smooth on the closed simplex

The surfaces of the Wess–Zumino–Witten lines have a boundary.  The lines, their products and the
cocycle are the same with the fundamental chains of all simplices which are smooth on the closed
standard simplex: the flattening of such a chain extends to an open set, and keeps boundaries,
images and integrals.

## Main results

* `FurtherTheory.WessZuminoWitten.mem_line_iff_closedSmoothChains`
* `FurtherTheory.WessZuminoWitten.isProduct_iff_closedSmoothChains`
* `FurtherTheory.WessZuminoWitten.isCocycle_iff_closedSmoothChains`
-/

open Manifold Manifold.DeRhamPeriods FurtherNotions SingularSubdivision StatementNotions.CurveArea
open LieGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.WessZuminoWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : LieGroup.InvariantQuadraticForm I G}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold J ∞ Y] {S : Type} {o : Manifold.Orientation J Y} {i : S → Y}

variable (o) in
/-- The fundamental chains of simplices which are smooth on the closed simplex. -/
def closedFundamentalCycles (n : ℕ) : Set (SChain Y n) :=
  {y | y ∈ closedSmoothChains J Y n ∧ IsFundamentalCycle o ((schainEquiv Y n).symm y)}

/-- The fundamental chains of smooth simplices are among them. -/
theorem toSChain_mem_closedFundamentalCycles {n : ℕ} (y : SmoothFundamentalCycle o n) :
    toSChain n y.chain ∈ closedFundamentalCycles o n := by
  refine ⟨smoothChains_le_closedSmoothChains (toSChain_mem y.chain), ?_⟩
  rw [← schainEquiv_toSingularChain, LinearEquiv.symm_apply_apply]
  exact y.isFundamentalCycle

/-- The flattening of one is a fundamental chain of smooth simplices. -/
theorem exists_toSChain_eq_flattenChain {n : ℕ} {y : SChain Y (n + 1)}
    (hy : y ∈ closedFundamentalCycles o (n + 1)) :
    ∃ y' : SmoothFundamentalCycle o (n + 1),
      toSChain (n + 1) y'.chain = flattenChain Y (n + 1) y := by
  obtain ⟨d, hd⟩ := exists_toSChain_eq (flattenChain_mem_smoothChains hy.1)
  have : IsManifold J 1 Y := .of_le (n := ∞) (by simp)
  refine ⟨⟨d, ?_⟩, hd⟩
  have h := hy.2.flattenChain
  rwa [← hd, ← schainEquiv_toSingularChain, LinearEquiv.symm_apply_apply] at h

variable [Fact (CoversBoundary J i)]

/-- **The Wess–Zumino–Witten line with simplices smooth on the closed simplex.**  A function of the
extensions lies in the line exactly when it changes by the phases of all chains of such simplices,
which may leave the boundary transversally. -/
theorem mem_line_iff_closedSmoothChains {γ : S → G} {τ : lp (fun _ : Extension I J i γ => ℂ) ⊤} :
    τ ∈ line P o i γ ↔ ∀ (Γ₀ Γ₁ : Extension I J i γ), ∀ y ∈ closedFundamentalCycles o 2,
      ∀ c ∈ closedSmoothChains I G 3,
        sbdry G 2 c = push ⟨Γ₀.1, Γ₀.2.1.continuous⟩ 2 y - push ⟨Γ₁.1, Γ₁.2.1.continuous⟩ 2 y →
          τ Γ₁ = phase (formIntegral I (form P) c) * τ Γ₀ := by
  refine ⟨fun h Γ₀ Γ₁ y hy c hc hyc => ?_, fun h Γ₀ Γ₁ y c hyc => ?_⟩
  · obtain ⟨y', hy'⟩ := exists_toSChain_eq_flattenChain hy
    obtain ⟨d, hd⟩ := exists_toSChain_eq (flattenChain_mem_smoothChains hc)
    have h' := h Γ₀ Γ₁ y' d (toSChain_injective (by
      rw [← sbdry_toSChain, hd, sbdry_flattenChain, hyc, map_sub, map_sub, toSChain_pushChain,
        toSChain_pushChain, hy', push_flattenChain, push_flattenChain]))
    rwa [← formIntegral_toSChain, hd, formIntegral_flattenChain hc] at h'
  · have h' := h Γ₀ Γ₁ _ (toSChain_mem_closedFundamentalCycles y) (toSChain 3 c)
      (smoothChains_le_closedSmoothChains (toSChain_mem c)) (by
        rw [sbdry_toSChain, hyc, map_sub, toSChain_pushChain, toSChain_pushChain])
    rwa [formIntegral_toSChain] at h'

/-- **Products in the lines with simplices smooth on the closed simplex.**  The formula for the
product holds for all fundamental chains of such simplices if it holds for those of smooth ones. -/
theorem isProduct_iff_closedSmoothChains {γ₁ γ₂ γ : S → G} {κ₁ : line P o i γ₁}
    {κ₂ : line P o i γ₂} {κ : line P o i γ} :
    IsProduct P κ₁ κ₂ κ ↔ γ = γ₁ * γ₂ ∧ ∀ (Γ₁ : Extension I J i γ₁) (Γ₂ : Extension I J i γ₂)
      (Γ : Extension I J i γ), ∀ y ∈ closedFundamentalCycles o 2, Γ.1 = Γ₁.1 * Γ₂.1 →
        κ.1 Γ = phase (-formIntegral J
          (gaugeForm P (pullback J I Γ₁.1 (leftMaurerCartan I)) Γ₂.1) y) * (κ₁.1 Γ₁ * κ₂.1 Γ₂) := by
  refine and_congr_right fun _ => ⟨fun h Γ₁ Γ₂ Γ y hy hΓ => ?_, fun h Γ₁ Γ₂ Γ y hΓ => ?_⟩
  · obtain ⟨y', hy'⟩ := exists_toSChain_eq_flattenChain hy
    have h' := h Γ₁ Γ₂ Γ y' hΓ
    rwa [← formIntegral_toSChain, hy', formIntegral_flattenChain hy.1] at h'
  · have h' := h Γ₁ Γ₂ Γ _ (toSChain_mem_closedFundamentalCycles y) hΓ
    rwa [formIntegral_toSChain] at h'

/-- **The cocycle with simplices smooth on the closed simplex.**  The formula for the cocycle holds
for all chains of such simplices if it holds for those of smooth ones. -/
theorem isCocycle_iff_closedSmoothChains {a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E}
    {g : Y → G} (hg : ContMDiff J I ∞ g) {κ : line P o i (g ∘ i)} :
    IsCocycle P a hg κ ↔ ∀ (Γ : Extension I J i (g ∘ i)), ∀ y ∈ closedFundamentalCycles o 2,
      ∀ c ∈ closedSmoothChains I G 3,
        sbdry G 2 c = push ⟨g, hg.continuous⟩ 2 y - push ⟨Γ.1, Γ.2.1.continuous⟩ 2 y →
          κ.1 Γ = phase (formIntegral J (gaugeForm P a g) y) *
            phase (formIntegral I (form P) c) := by
  refine ⟨fun h Γ y hy c hc hyc => ?_, fun h Γ y c hyc => ?_⟩
  · obtain ⟨y', hy'⟩ := exists_toSChain_eq_flattenChain hy
    obtain ⟨d, hd⟩ := exists_toSChain_eq (flattenChain_mem_smoothChains hc)
    have h' := h Γ y' d (toSChain_injective (by
      rw [← sbdry_toSChain, hd, sbdry_flattenChain, hyc, map_sub, map_sub, toSChain_pushChain,
        toSChain_pushChain, hy', push_flattenChain, push_flattenChain]))
    rwa [← formIntegral_toSChain, ← formIntegral_toSChain, hd, hy', formIntegral_flattenChain hc,
      formIntegral_flattenChain hy.1] at h'
  · have h' := h Γ _ (toSChain_mem_closedFundamentalCycles y) (toSChain 3 c)
      (smoothChains_le_closedSmoothChains (toSChain_mem c)) (by
        rw [sbdry_toSChain, hyc, map_sub, toSChain_pushChain, toSChain_pushChain])
    rwa [formIntegral_toSChain, formIntegral_toSChain] at h'

end FurtherTheory.WessZuminoWitten
