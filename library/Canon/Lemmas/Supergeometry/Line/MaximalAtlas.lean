/-
Families of super Euclidean lines as supermanifolds with a maximal atlas.
-/
import Canon.Lemmas.Supergeometry.Line.IsometryData

/-!
# Families of super Euclidean lines and their transition functions

Stolz and Teichner define a family of super Euclidean lines as a supermanifold over the parameters
with a maximal atlas and transition functions, which are isometries of the line that depend on the
parameters of the whole overlap of two charts. These are the families `Supermanifold.LineFamily`
with their maximal atlas.

## Main result

* `Supermanifold.LineFamily.exists_maximalAtlas_eq_iff`
-/

open TopologicalSpace Set SuperCommAlgebra

namespace Supermanifold

variable {M S : Supermanifold.{0}}

/-- **The families are the supermanifolds over the parameters with transition functions.** Charts
`A` of a supermanifold `M` over `S` are the maximal atlas of a family if and only if they are all
charts that differ, near each point, by isometries from the charts of a set `B` which covers `M` and
has transition functions: any two charts in `B` differ, on the whole of their overlap, by exactly
one isometry of the line that depends on the parameters of the overlap. -/
theorem LineFamily.exists_maximalAtlas_eq_iff {p : Hom M S} {A : Set (LineChart M)} :
    (∃ Y : LineFamily S, (⟨Y.total, Y.proj, Y.maximalAtlas⟩ :
      Σ M : Supermanifold.{0}, Hom M S × Set (LineChart M)) = ⟨M, p, A⟩) ↔
    ∃ B : Set (LineChart M), (∀ c ∈ B, c.IsOpenEmbedding p) ∧ (∀ y, ∃ c ∈ B, y ∈ c.domain) ∧
      (∀ c ∈ B, ∀ c' ∈ B, ∀ (U : Opens S.space)
        (hU : (U : Set S.space) = p '' (c.domain ⊓ c'.domain : Opens M.space)),
        ∃! g : LineIsometry (S.functions U), c'.coords.map (M.restrict inf_le_right) =
          (g.map (p.pullTo fun y hy => hU.ge ⟨y, hy, rfl⟩)).apply
            (c.coords.map (M.restrict inf_le_left))) ∧
      A = {c | c.IsOpenEmbedding p ∧
        ∀ d ∈ B, ∀ y ∈ c.domain, y ∈ d.domain → c.IsometricAt p d y} := by
  constructor
  · rintro ⟨Y, h⟩
    cases h
    obtain ⟨B, hB, h, hg⟩ := Y.exists_transition
    refine ⟨B, fun c hc => (hB hc).1, h, hg, Set.ext fun c => and_congr_right fun _ => ?_⟩
    refine ⟨fun hc b hb y hy hy' => ?_, fun hc d hd y hy hy' => ?_⟩
    · obtain ⟨d, hd, hyd⟩ := Y.exists_chart y
      exact (hc d hd y hy hyd).trans ((hB hb).2 d hd y hy' hyd).symm
    · obtain ⟨b, hb, hyb⟩ := h y
      exact (hc b hb y hy hyb).trans ((hB hb).2 d hd y hyb hy')
  · rintro ⟨B, hB, h, hg, rfl⟩
    refine ⟨⟨M, p, B, hB, h, fun c hc c' hc' y hy hy' => ?_⟩, rfl⟩
    obtain ⟨g, e, -⟩ := hg c hc c' hc' ⟨_, (hB c hc).isOpen_image
      (c.domain ⊓ c'.domain).2 inter_subset_left⟩ rfl
    exact ⟨_, g, _, inf_le_left, inf_le_right, fun z hz => ⟨z, hz, rfl⟩, ⟨hy, hy'⟩, e⟩

end Supermanifold
