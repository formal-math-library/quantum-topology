/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling
import Canon.Lemmas.Manifold.UnionDiffeomorph
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SumParts
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# The conditions of the surgery theory with anomaly are never empty

Every weighted cobordism glues to every extended filling of its incoming surface, and every two
extended fillings have a union.  These are the data over which the gluing and union clauses of
`DefectTQFT.IsSurgeryExtendedHQFT` range.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isGluing_extendedFilling`: the gluing, with its Maslov weight.
* `ShortProofs.SurgeryHQFT.exists_union_extendedFilling`: the union, with the sum of the weights.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT AlgebraicTopology FieldTheoryResults.SurgeryHQFT
  FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Every weighted cobordism glues to every extended filling of its incoming surface**: some
extended filling has the glued manifold, graph, map, Lagrangian subspace and weight. -/
theorem exists_isGluing_extendedFilling (P : ExtendedFilling S φ) (W : WeightedXCobordism X x)
    (f : P.surface.Iso W.base₀) :
    ∃ (Q : ExtendedFilling S φ)
      (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
        (P.attachIso W f).toXHomeomorph)
      (e : W.base₁.Iso Q.surface) (F : P.toFilling.GraphImage Q.toFilling g.j₀),
      (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) ∧
      Function.Bijective F.index ∧
      (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) ∧
      WeightedXCobordism.IsGluing P.bare W.forgetTarget Q.bare (P.attachIso W f) g := by
  obtain ⟨Q, g, e, F, he, hb, hmap⟩ :=
    exists_filling_glued P.toFilling W.toXCobordism f.toXHomeomorph
  obtain ⟨β, hβ, -⟩ := P.bare.isLagrangian₁
  let c : C(W.toXCobordism.xBase₁.M, Q.surface.M) := ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩
  have hL : (toClosedSurface Q.surface).IsLagrangianB
      (W.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 c)) :=
    FieldTheoryResults.RTDefect.isLagrangianB_comap (S := toClosedSurface W.toXCobordism.xBase₁)
      (S' := toClosedSurface Q.surface) e.toDiffeomorph
      ((ManifoldOrientation.isPreserving_iff_preservesAt ..).1 e.isPreserving) W.isLagrangian₁
  let Q' : ExtendedFilling S φ := ⟨Q, _, hL,
      P.weight + W.weight - β.maslovIndexB P.bare.pushLagrangian P.bare.lagrangian₁
        (W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          ⟨(P.attachIso W f).toXHomeomorph.toDiffeomorph,
            (P.attachIso W f).toXHomeomorph.toDiffeomorph.continuous⟩))⟩
  have heq : Q'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 c) = W.lagrangian₁ :=
    Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse c
      ⟨e.toDiffeomorph.symm, e.toDiffeomorph.symm.continuous⟩
      e.toDiffeomorph.symm_apply_apply) _
  refine ⟨Q', g, ⟨e, heq⟩, F, he, hb, hmap, Submodule.map_bot _, ?_, β, hβ, rfl⟩
  have hc : (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ :
      C(W.toXCobordism.xBase₁.M, Q.surface.M)) = c :=
    ContinuousMap.ext fun m => (he m).symm
  exact (congrArg (fun d => Submodule.map (singularCohomologyB.map ℝ ℝ 1 d) Q'.lagrangian) hc).trans
    heq

/-- **Every two extended fillings have a union** whose weight is the sum of theirs. -/
theorem exists_union_extendedFilling (P P' : ExtendedFilling S φ) :
    ∃ (Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) ∧
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) ∧
      IsCompl (range F.index) (range F'.index) ∧
      Q.weight = P.weight + P'.weight := by
  obtain ⟨Q, D₀, D, F, F', hi, hj, hcompl⟩ := exists_filling_sum P.toFilling P'.toFilling
  obtain ⟨Φ, hΦ, hpres⟩ := Manifold.Orientation.exists_diffeomorph_sum
    D.isLocalDiffeomorph_i.contMDiff D.isLocalDiffeomorph_j.contMDiff D.injective_i D.injective_j
    (o := P.toFilling.surface.orientation.toOrientation)
    (o' := P'.toFilling.surface.orientation.toOrientation)
    (oN := Q.surface.orientation.toOrientation)
    ((ManifoldOrientation.isPreserving_iff_preservesAt ..).1 D.isPreserving_i)
    ((ManifoldOrientation.isPreserving_iff_preservesAt ..).1 D.isPreserving_j)
    D.isCompl_range
  let L := BordismB.sumLagrangian (M := toClosedSurface P.toFilling.surface)
    (M' := toClosedSurface P'.toFilling.surface) P.lagrangian P'.lagrangian
  let c : C(P.toFilling.surface.M ⊕ P'.toFilling.surface.M, Q.surface.M) := ⟨Φ, Φ.continuous⟩
  have hL : (toClosedSurface Q.surface).IsLagrangianB (L.comap (singularCohomologyB.map ℝ ℝ 1 c)) :=
    FieldTheoryResults.RTDefect.isLagrangianB_comap
      (S := (toClosedSurface P.toFilling.surface).sum (toClosedSurface P'.toFilling.surface))
      (S' := toClosedSurface Q.surface) Φ hpres (P.isLagrangian.sum P'.isLagrangian)
  refine ⟨⟨Q, _, hL, P.weight + P'.weight⟩, D₀, ⟨D, ?_⟩, F, F', hi, hj, hcompl, rfl⟩
  have hl : c.comp ⟨Sum.inl, continuous_inl⟩ =
      ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun m => congrFun hΦ (Sum.inl m)
  have hr : c.comp ⟨Sum.inr, continuous_inr⟩ =
      ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun m => congrFun hΦ (Sum.inr m)
  change L.comap (singularCohomologyB.map ℝ ℝ 1 c) =
    P.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩ :
          C(P.toFilling.surface.M, Q.surface.M))) ⊓
      P'.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩ :
          C(P'.toFilling.surface.M, Q.surface.M)))
  rw [← hl, ← hr, singularCohomologyB.map_comp, singularCohomologyB.map_comp,
    Submodule.comap_comp, Submodule.comap_comp]
  rfl

end ShortProofs.SurgeryHQFT

end
