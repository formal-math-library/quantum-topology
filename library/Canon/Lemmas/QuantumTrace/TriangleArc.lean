/-
Vertical arcs in the ideal triangle with its charts.
-/
import Canon.Lemmas.QuantumTrace.TriangleCurve
import Canon.Skein.VerticalArc

/-!
# Vertical arcs in the ideal triangle

A regular curve of the ideal triangle with its charts, given in barycentric coordinates, which
meets the sides exactly at its two end points, is the projection of vertical arcs with any two
different heights and any labels at their ends.  For the segment around the corner between the
sides `k + 1` and `k`, and for the arc of parabola that leaves the side `k` and returns to it,
these are the arcs of the Elementary Cases of Bonahon and Wong.

## Main results

* `Skein.exists_isVerticalArc_triangle`: vertical arcs over a regular curve of the triangle.
* `Skein.exists_isVerticalArc_corner`, `Skein.exists_isVerticalArc_return`: the vertical arcs
  of the Elementary Cases exist in the ideal triangle.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Surface

variable {L : Type*} {F E : Type*} {side : F → Fin 3 → E}

/-- **Vertical arcs over a regular curve of the ideal triangle.**  Let `x` be a curve of the
ideal triangle, given by its barycentric coordinates, which is smooth with a nonzero velocity
and injective on `[0, 1]` and which meets the sides of the triangle exactly at the times `0` and
`1`.  Then for any two different heights `h₀`, `h₁` and any labels `ε₁`, `ε₂` there is a stated
tangle of the thickened triangle which is a vertical arc from the point over `x 0` at the height
`h₀`, with label `ε₁`, to the point over `x 1` at the height `h₁`, with label `ε₂`. -/
theorem exists_isVerticalArc_triangle [Fact (SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ fun τ => x τ i)
    (hsum : ∀ τ, x τ 0 + x τ 1 + x τ 2 = 1) (hmem : ∀ τ ∈ Icc (0 : ℝ) 1, x τ ∈ idealTriangle)
    (hx' : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ i, deriv (fun s => x s i) τ ≠ 0) (hinj : InjOn x (Icc 0 1))
    (hbd : ∀ τ ∈ Icc (0 : ℝ) 1, (∃ j, x τ j = 0) ↔ τ = 0 ∨ τ = 1) {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁)
    (ε₁ ε₂ : L) (y₀ y₁ : idealTriangle) (hy₀ : (y₀ : Fin 3 → ℝ) = x 0)
    (hy₁ : (y₁ : Fin 3 → ℝ) = x 1) :
    ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side)) L,
      K.IsVerticalArc (IdealRealization.mk side f y₀, h₀)
        (IdealRealization.mk side f y₁, h₁) ε₁ ε₂ := by
  obtain ⟨γ, hγ, hinjγ, h⟩ := exists_isTangleParam_triangle hside f hx hsum hmem hx' hinj hbd hne
  have hr : 0 < |h₀ - h₁| / 3 := div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨arcTangle h ε₁ ε₂, verticalBand γ _ (|h₀ - h₁| / 3), h, rfl, fun t _ s _ => rfl,
    fun t _ s _ s' _ hss' => ?_, hinjγ, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left hss' hr
    simpa using this
  · have e : y₀ = ⟨x 0, hmem 0 h0mem⟩ := Subtype.ext hy₀
    simp only [verticalBand_apply, mul_zero, add_zero, hγ 0 h0mem, e]
  · have e : y₁ = ⟨x 1, hmem 1 h1mem⟩ := Subtype.ext hy₁
    simp only [verticalBand_apply, mul_zero, add_zero, hγ 1 h1mem, e]
    congr 1
    ring

/-- **The corner arcs of the Elementary Cases exist.**  In the thickened ideal triangle, for
every `k`, any two different heights and any labels there is a stated tangle which is a vertical
arc from the middle of the side `k + 1`, at the height `h₀` with label `ε₁`, to the middle of the
side `k`, at the height `h₁` with label `ε₂`. -/
theorem exists_isVerticalArc_corner [Fact (SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F) (k : Fin 3) {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁)
    (ε₁ ε₂ : L) :
    ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side)) L,
      K.IsVerticalArc
        (IdealRealization.mk side f
          ⟨sideAt (k + 1) (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₀)
        (IdealRealization.mk side f
          ⟨sideAt k (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₁) ε₁ ε₂ :=
  exists_isVerticalArc_triangle hside f (contDiff_cornerPath k) (cornerPath_sum k)
    (fun _ hτ => cornerPath_mem k hτ) (fun τ _ => deriv_cornerPath_ne_zero k τ)
    (injective_cornerPath k).injOn (fun τ _ => cornerPath_eq_zero_iff k τ) hne ε₁ ε₂ _ _
    (sideAt_eq_cornerPath_zero k) (sideAt_eq_cornerPath_one k)

/-- **The returning arcs of the Elementary Cases exist.**  In the thickened ideal triangle, for
every `k`, any two different heights and any labels there is a stated tangle which is a vertical
arc from the point of the side `k` at the parameter `1 / 3`, at the height `h₀` with label
`ε₁`, to the point of the same side at the parameter `2 / 3`, at the height `h₁` with label
`ε₂`. -/
theorem exists_isVerticalArc_return [Fact (SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F) (k : Fin 3) {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁)
    (ε₁ ε₂ : L) :
    ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side)) L,
      K.IsVerticalArc
        (IdealRealization.mk side f
          ⟨sideAt k (1 / 3), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₀)
        (IdealRealization.mk side f
          ⟨sideAt k (2 / 3), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₁) ε₁ ε₂ :=
  exists_isVerticalArc_triangle hside f (contDiff_returnPath k) (returnPath_sum k)
    (fun _ hτ => returnPath_mem k hτ) (fun τ _ => deriv_returnPath_ne_zero k τ)
    (injective_returnPath k).injOn (fun _ hτ => returnPath_eq_zero_iff k hτ) hne ε₁ ε₂ _ _
    (sideAt_eq_returnPath_zero k) (sideAt_eq_returnPath_one k)

end Skein
