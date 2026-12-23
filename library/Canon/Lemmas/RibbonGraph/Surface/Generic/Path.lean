/-
Smooth paths of ribbon diagrams over a surface, by their ribbons and coupons.
-/
import Canon.RibbonGraph.Surface.Diagram

/-!
# Paths of diagrams

A path of diagrams over an open subset `U` of an oriented surface is given by smooth curves
`γ t r` and squares `κ t c`, for the ribbons `r` and the coupons `c` of a ribbon graph `Γ`, which
at each time `t ∈ [0, 1]` are the ribbons and coupons of a diagram, without their framings: the
curves are immersed and do not meet each other, the squares are upward embeddings, the curves meet
them only at the attached bases, where they leave them across the base, in the order of the graph,
and the free bases are vertical and stand still.

## Main definitions

* `RibbonGraphB.IsDiagramPath`: paths of diagrams.

## Main statements

* `RibbonGraphB.IsDiagramPath.leg`: a single attached base.
-/

open Set TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The curves `γ t r` and the squares `κ t c` form a path of diagrams of the ribbon graph `Γ`
over the open set `U`. -/
structure IsDiagramPath (Γ : RibbonGraphB) (U : Opens M)
    (γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ) (κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ) : Prop where
  strand_contMDiff : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
    (fun z : ℝ × ℝ => γ z.1 r z.2)
  plaque_contMDiff : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
    (fun z : ℝ × ℝ × ℝ => κ z.1 c z.2)
  velocity_ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, spaceDeriv (γ t r) s 1 ≠ 0
  annular_periodic : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, Γ.annular r = true → Function.Periodic (γ t r) 1
  strand_injective : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    γ t r s = γ t r' s' → r = r' ∧ (s = s' ∨ Γ.annular r = true ∧ |s - s'| = 1)
  plaque_upward : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
    0 < (spaceDeriv (κ t c) q (0, 1)).2.2
  plaque_immersion : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
    Function.Injective (spaceDeriv (κ t c) q)
  plaque_injective : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    κ t c q = κ t c' q' → c = c' ∧ q = q'
  strand_plaque : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
    γ t r s = κ t c q → ∃ e top, (r, e) ∈ Γ.legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧
    (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => γ t b.1 (level b.2) = κ t c (x, level top) ∧
        ∃ a : ℝ, ∃ d > 0, -outward b.2 • spaceDeriv (γ t b.1) (level b.2) 1 =
          a • spaceDeriv (κ t c) (x, level top) (1, 0) +
            (d * outward top) • spaceDeriv (κ t c) (x, level top) (0, 1)) (Γ.legs c top) xs
  strand_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ e, Γ.IsFree (r, e) → s ≠ level e) → (γ t r s).1 ∈ U ∧ (γ t r s).2 ∈ Ioo (0 : ℝ) 1
  plaque_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
    (κ t c q).1 ∈ U ∧ (κ t c q).2 ∈ Ioo (0 : ℝ) 1
  free_end : ∀ b, Γ.IsFree b → ∃ top, ∃ m ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
    γ t b.1 (level b.2) = (m, level top) ∧ deriv (fun s => (γ t b.1 s).2) (level b.2) ≠ 0
  vertical_end : ∀ b, Γ.IsFree b → ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), (γ t b.1 s).1 = (γ t b.1 (level b.2)).1

/-- At every time each attached base has a position on the base of its coupon, where the ribbon
leaves the coupon across the base. -/
theorem IsDiagramPath.leg {Γ : RibbonGraphB} {U : Opens M} {γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ}
    {κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ} (h : IsDiagramPath Γ U γ κ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ c top, ∀ b ∈ Γ.legs c top, ∃ x ∈ Ioo (0 : ℝ) 1,
      γ t b.1 (level b.2) = κ t c (x, level top) ∧
        ∃ a : ℝ, ∃ d > 0, -outward b.2 • spaceDeriv (γ t b.1) (level b.2) 1 =
          a • spaceDeriv (κ t c) (x, level top) (1, 0) +
            (d * outward top) • spaceDeriv (κ t c) (x, level top) (0, 1) := by
  intro t ht c top b hb
  obtain ⟨xs, -, hxs, h2⟩ := h.legs_attached t ht c top
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < xs.length := h2.length_eq ▸ hi
  exact ⟨xs[i], hxs _ (List.getElem_mem hi'), h2.get hi hi'⟩

end RibbonGraphB

end
