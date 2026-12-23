/-
The circle times the sphere with charts in two parts.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Generators
import Canon.Lemmas.GaugeAnalysis.WebSphereCircleData

/-!
# Charts in two parts

Each chart of the circle times the sphere is taken twice, once on all of space and once on the two
half-spaces off a plane.  On the second domain not every function that is locally constant is
constant.  Marked by the circle over a pole, the manifold has no flat connection with frames over
these charts either, so the perturbation with no terms is good.

## Main definitions and results

* `FarTopology.Excision.SphereCircle.splitAtlas`, `splitMetric`: the charts and the product metric.
* `FarTopology.Excision.SphereCircle.not_contractibleSpace_split`: some charts are in two parts.
* `FarTopology.Excision.SphereCircle.not_mem_criticalSet_split`: no marked connection is critical.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace FarTopology.Excision.SphereCircle

/-- All of space, or the points off the plane where the first coordinate vanishes. -/
def part (b : Bool) : Set (Coord 3) := if b then {x | x 0 ≠ 0} else univ

theorem isOpen_part (b : Bool) : IsOpen (part b) := by
  cases b
  · exact isOpen_univ
  · exact isOpen_ne_fun (by fun_prop) continuous_const

/-- The charts on all of space and on the two half-spaces. -/
abbrev splitAtlas : BifoldAtlas 3 (𝓡 3) Y (∅ : Set Y) where
  Index := Y × Bool
  axes _ := ∅
  card_axes _ := by simp
  domain i := part i.2
  isOpen_domain i := isOpen_part i.2
  stable_domain _ s hs x hx := by rwa [mem_signGroup_empty.1 hs, signAct_one]
  chart i := chart i.1
  continuousOn_chart i := (sphereAtlas.continuousOn_chart i.1).mono (subset_univ _)
  isOpen_image i U hU _ := sphereAtlas.isOpen_image i.1 U hU (subset_univ _)
  chart_eq_iff i x _ y _ := sphereAtlas.chart_eq_iff i.1 x trivial y trivial
  chart_mem_iff i x _ := sphereAtlas.chart_mem_iff i.1 x trivial
  exists_chart p := let ⟨c, x, _, h⟩ := sphereAtlas.exists_chart p; ⟨(c, false), x, trivial, h⟩
  contMDiffAt_chart i x _ := sphereAtlas.contMDiffAt_chart i.1 x trivial
  bijective_mfderiv i x _ := sphereAtlas.bijective_mfderiv i.1 x trivial
  exists_lift i j x hx y hy h := by
    obtain ⟨U, ψ, hU, hxU, -, rfl, -, hψ, hl⟩ :=
      sphereAtlas.exists_lift i.1 j.1 x trivial y trivial h
    exact ⟨(U ∩ ψ ⁻¹' part j.2) ∩ part i.2, ψ,
      (hψ.continuousOn.isOpen_inter_preimage hU (isOpen_part _)).inter (isOpen_part _),
      ⟨⟨hxU, hy⟩, hx⟩, inter_subset_right, rfl, fun r hr => hr.1.2, hψ.mono fun r hr => hr.1.1,
      fun r hr => hl r hr.1.1⟩

theorem isRestriction_splitAtlas : splitAtlas.IsRestriction sphereAtlas Prod.fst :=
  fun _ => ⟨subset_univ _, fun _ _ => rfl⟩

/-- The half-spaces are two parts. -/
theorem not_contractibleSpace_split (c : Y) : ¬ ContractibleSpace (splitAtlas.domain (c, true)) :=
  fun _ => by
    have h : IsPreconnected {x : Coord 3 | x 0 ≠ 0} :=
      isPreconnected_iff_preconnectedSpace.2 (inferInstanceAs
        (PreconnectedSpace (splitAtlas.domain (c, true))))
    obtain ⟨x, hx, h0⟩ := (h.image (fun x => x 0) (by fun_prop)).Icc_subset
      ⟨pt (-1) 0 0, by simp, rfl⟩ ⟨pt 1 0 0, by simp, rfl⟩ (show (0 : ℝ) ∈ _ by simp)
    exact hx h0

/-- The product metric. -/
def splitMetric : BifoldMetric splitAtlas :=
  Supplements.restrictedMetric isRestriction_splitAtlas sphereMetric

/-- The perturbation with no terms is good. -/
theorem isGoodUpTo_split (k : ℤ) :
    IsGoodUpTo splitMetric ([] : Perturbation splitAtlas (univ : Set Y) curve) k :=
  fun B f r hf hr => GaugeAnalysis.WebSphereCircle.isGoodUpTo_nil k B (fun j => (f j).1) r
    (fun j => ⟨subset_univ _, (hf j).2⟩) hr

/-- **No marked connection is critical**, as each is one over the charts on all of space. -/
theorem not_mem_criticalSet_split (c : MarkedConnection splitAtlas (univ : Set Y) curve) :
    c.form ∉ criticalForms splitMetric ([] : Perturbation splitAtlas univ curve) c.spin := by
  intro hc
  have hA : sphereAtlas.IsRestriction sphereAtlas id := fun _ => ⟨subset_rfl, fun _ _ => rfl⟩
  have ho := isOriented_sphereAtlas
  have hg := Supplements.agrees_of_isRestriction hA isRestriction_splitAtlas
    (h := sphereAtlas.exists_lift) (h' := sphereAtlas.exists_lift) sphereMetric.gram_lift
    (r := sphereMetric) (r' := splitMetric) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨d, hd⟩ := MarkedConnection.exists_right_isIso (A := sphereAtlas)
    (h := isRestriction_splitAtlas.isJoined.1) (h' := isRestriction_splitAtlas.isJoined.2)
    (fun _ => convex_univ) c
  exact not_mem_criticalSet d.left ((MarkedConnection.Corresponds.mem_criticalSet_iff hg
    (Supplements.isOriented_of_isRestriction (Supplements.joint_isRestriction hA
      isRestriction_splitAtlas) (BifoldAtlas.isOriented_joint (h := sphereAtlas.exists_lift)
        (h' := sphereAtlas.exists_lift) ho ho ho)) []
      ⟨d, ⟨_, GaugeAnalysis.BifoldConnection.isIso_refl _⟩, _, hd⟩).1 hc)

end FarTopology.Excision.SphereCircle

end
