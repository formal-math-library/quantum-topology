/-
The surgery invariant of links in the convention of its source.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.ReversedLink
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Value

/-!
# The surgery invariant of links and the directions of the bands

On a link, a ribbon graph without coupons, the surgery invariant has the same values whether a band
stands for its colour where it is directed upwards or where it is directed downwards.

## Main results

* `RefinedNotions.isDownwardSurgeryValue_iff_of_link`: the comparison.
-/

open CategoryTheory Set RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology CGP
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {r : ℕ} [NeZero r]

/-- **The surgery invariant of links is that of the source**, with the same bands, directions and
colours, for all classes. -/
theorem isDownwardSurgeryValue_iff_of_link {S : DownwardGraph (WeightModuleB r) o}
    {T : InManifold (WeightModuleB r) o} (hS : S.coupons = ∅) (hT : T.coupons = ∅)
    (h : T.strands = S.strands) {ι : C(↥(T.support)ᶜ, ↥(S.shape.support)ᶜ)}
    (hι : ∀ y, (ι y : M) = y)
    (w : singularCohomologyB ℤ ↥(S.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    CGP.IsSurgeryValue r T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x ↔
      IsDownwardSurgeryValue r S w x := by
  have hl : ColourDegeneration.IsReversedLink S.reversed T := ⟨hS, hT, by
    simp only [h, DownwardGraph.reversed_strands, image_image, neg_neg, Prod.mk.eta, Sigma.eta,
      image_id']⟩
  have hs : T.support = S.reversed.support :=
    (isEmpty_or_nonempty M).elim (fun _ => Subsingleton.elim _ _) fun _ => hl.support_eq
  let i : C(↥(S.reversed.support)ᶜ, ↥(S.shape.support)ᶜ) :=
    ⟨fun y => ⟨y, fun hy => y.2 (S.support_reversed.ge hy)⟩, by fun_prop⟩
  let j : C(↥(T.support)ᶜ, ↥(S.reversed.support)ᶜ) :=
    ⟨fun y => ⟨y, fun hy => y.2 (hs.ge hy)⟩, by fun_prop⟩
  have hj : ι = i.comp j := ContinuousMap.ext fun y => Subtype.ext (hι y)
  rw [isDownwardSurgeryValue_iff_reversed S (ι := i) fun _ => rfl,
    ← ColourDegeneration.isSurgeryValue_iff_of_isReversedLink hl (j := j) fun _ => rfl, map_neg,
    neg_neg, hj, singularCohomologyB.map_comp]
  rfl

end RefinedNotions
