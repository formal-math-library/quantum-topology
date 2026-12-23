/-
Metrics and orientations over restricted charts of a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointMetric
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Refinement

/-!
# Restricted charts of a bifold

The charts of a bifold atlas restrict to smaller domains.  A metric restricts to the smaller charts,
and so does an orientation.  If two atlases are atlases of one oriented bifold with one metric, so
are any restrictions of them.

## Main definitions

* `Supplements.restrictedMetric`: the metric over restricted charts.

## Main results

* `Supplements.isJoined_of_isRestriction`, `Supplements.isOriented_of_isRestriction`,
  `Supplements.agrees_of_isRestriction`: restrictions of two atlases of one bifold.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb

noncomputable section

namespace Supplements

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A A' B B' : BifoldAtlas n I M S} {f : A'.Index → A.Index}
  {f' : B'.Index → B.Index} (hf : A'.IsRestriction A f) (hf' : B'.IsRestriction B f')

/-- The metric over restricted charts. -/
def restrictedMetric (g : BifoldMetric A) : BifoldMetric A' where
  gram i := g.gram (f i)
  contDiffOn_gram i μ ν := (g.contDiffOn_gram (f i) μ ν).mono (hf i).1
  posDef_gram i x hx := g.posDef_gram (f i) x ((hf i).1 hx)
  gram_lift i j V ψ hψ := g.gram_lift (f i) (f j) V ψ (hf.isLift hψ)

include hf in
/-- Restrictions of the charts of an oriented atlas are oriented. -/
theorem isOriented_of_isRestriction (ho : A.IsOriented) : A'.IsOriented :=
  fun i j V ψ hψ => ho (f i) (f j) V ψ (hf.isLift hψ)

include hf hf' in
/-- Restrictions of two atlases of one bifold are atlases of this bifold. -/
theorem isJoined_of_isRestriction (h : A.IsJoined B) : A'.IsJoined B' := fun i j x hx y hy e => by
  obtain ⟨V, ψ, hV, hxV, hVd, hψx, hm, hψ, hl⟩ := h (f i) (f' j) x ((hf i).1 hx) y ((hf' j).1 hy)
    (((hf i).2 hx).symm.trans (e.trans ((hf' j).2 hy)))
  refine ⟨(V ∩ ψ ⁻¹' B'.domain j) ∩ A'.domain i, ψ,
    (hψ.continuousOn.isOpen_inter_preimage hV (B'.isOpen_domain j)).inter (A'.isOpen_domain i),
    ⟨⟨hxV, ?_⟩, hx⟩, inter_subset_right, hψx, fun r hr => hr.1.2,
    hψ.mono (inter_subset_left.trans inter_subset_left), fun r hr => ?_⟩
  · rwa [mem_preimage, hψx]
  · exact ((hf' j).2 hr.1.2).trans ((hl r hr.1.1).trans ((hf i).2 hr.2).symm)

variable {h : A.IsJoined B} {h' : B.IsJoined A}

/-- The charts of two restrictions together are restrictions of the charts of two atlases. -/
theorem joint_isRestriction : (A'.joint B' (isJoined_of_isRestriction hf hf' h)
    (isJoined_of_isRestriction hf' hf h')).IsRestriction (A.joint B h h') (Sum.map f f') :=
  Sum.rec hf hf'

/-- Restrictions of one metric on two atlases of one bifold are one metric. -/
theorem agrees_of_isRestriction {g : BifoldMetric A} {g' : BifoldMetric B} (hg : g.Agrees h h' g')
    {r : BifoldMetric A'} {r' : BifoldMetric B'} (hr : ∀ i, EqOn (r.gram i) (g.gram (f i))
      (A'.domain i)) (hr' : ∀ j, EqOn (r'.gram j) (g'.gram (f' j)) (B'.domain j)) :
    r.Agrees (isJoined_of_isRestriction hf hf' h) (isJoined_of_isRestriction hf' hf h') r' :=
  fun i j V ψ hψ x hx => by
    rw [hr i (hψ.2.1 hx), hr' j (hψ.2.2.1 hx)]
    exact hg (f i) (f' j) V ψ ((joint_isRestriction hf hf').isLift hψ) x hx

end Supplements
