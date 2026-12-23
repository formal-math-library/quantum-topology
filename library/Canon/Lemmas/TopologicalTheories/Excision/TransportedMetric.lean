/-
The field of the almost complex structure after an excision, for every metric.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.UnitField

/-!
# The metrics before and after an excision are independent

An excision cuts and glues the almost complex structure of a cylinder.  This fixes the direction of
the field after the excision, and its length is one in the metric there.  So every metric after the
excision has exactly one field that is cut and glued from the given one before it.

## Main definitions

* `FarTopology.Excision.OrbifoldField.forMetric`: the unit field of another metric in the same
  direction.

## Main results

* `FarTopology.Excision.TorusExcision.IsTransported.IsCarriedField.toFun_eq`
* `FarTopology.Excision.TorusExcision.IsTransported.exists_field`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.TwistedLinkAtlas

noncomputable section

namespace FarTopology.Excision

section Field

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M K} {g : BifoldMetric A}

/-- A unit field vanishes nowhere. -/
theorem OrbifoldField.ne_zero (ξ : OrbifoldField g) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) : ξ.toFun i x ≠ 0 := fun h => by
  simpa [h] using ξ.unit i x hx

/-- The unit field of another metric in the same direction. -/
def OrbifoldField.forMetric (ξ : OrbifoldField g) (g' : BifoldMetric A) : OrbifoldField g' :=
  normalisedField g' ξ.toFun ξ.contDiffOn_toFun (fun _ _ => ξ.ne_zero) ξ.fderiv_lift

theorem OrbifoldField.exists_forMetric_eq_smul (ξ : OrbifoldField g) (g' : BifoldMetric A)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    ∃ c > (0 : ℝ), (ξ.forMetric g').toFun i x = c • ξ.toFun i x :=
  ⟨_, inv_pos.2 (Real.sqrt_pos.2 (sum_gram_pos _ hx (ξ.ne_zero hx))), rfl⟩

/-- Vectors of length one with a common positive multiple are equal. -/
private theorem eq_of_smul_eq {G : Matrix (Fin 3) (Fin 3) ℝ} {v w : Coord 3} {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hv : ∑ μ, ∑ ν, G μ ν * v μ * v ν = 1)
    (hw : ∑ μ, ∑ ν, G μ ν * w μ * w ν = 1) (h : c • v = c' • w) : v = w := by
  obtain rfl : v = (c⁻¹ * c') • w := by rw [mul_smul, ← h, inv_smul_smul₀ hc.ne']
  have h1 : (c⁻¹ * c') ^ 2 = 1 := by
    rw [← hv, ← mul_one ((c⁻¹ * c') ^ 2), ← hw]
    simp only [Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [(pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h1, one_smul]

end Field

namespace TorusExcision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- The points off the tori are dense. -/
theorem dense_compl_tori (D : TorusExcision X X') : Dense (D.toriᶜ : Set X.Y) := fun y => by
  by_cases hy : y ∈ D.tori
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
    have h : (p, 0) ∈ closure (univ ×ˢ {0}ᶜ : Set TorusLine) :=
      (dense_univ.prod (dense_compl_singleton (0 : ℝ))) (p, 0)
    exact (D.isCollarPair.1 i).1.continuous.continuousWithinAt.mem_closure h
      fun q hq => D.isCollarPair.notMem_coreTori i q.1 hq.2
  · exact subset_closure hy

/-- Functions that are continuous on a chart and agree at its free points off the tori are equal on
it. -/
theorem eqOn_domain {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} (D : TorusExcision X X') {i : A.Index}
    {f g : Coord 3 → Coord 3} (hf : ContinuousOn f (A.domain i)) (hg : ContinuousOn g (A.domain i))
    (h : ∀ x, A.IsRegularPoint i x → A.chart i x ∉ D.tori → f x = g x) :
    EqOn f g (A.domain i) := by
  refine GaugeAnalysis.BifoldConnection.eqOn_domain hf hg fun x hx => ?_
  have hi := (A.isOpen_domain i).mem_nhds hx.1
  refine tendsto_nhds_unique_of_frequently_eq (hf.continuousAt hi) (hg.continuousAt hi)
    (frequently_iff.2 fun {U} hU => ?_)
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 (inter_mem hU (inter_mem hi
    ((GaugeAnalysis.isOpen_setOf_isFree (A.axes i)).mem_nhds hx.2)))
  obtain ⟨-, h1, y, hy, rfl⟩ := D.dense_compl_tori.exists_mem_open
    (A.isOpen_image i V hV fun y hy => (hVU hy).2.1) ⟨_, mem_image_of_mem _ hxV⟩
  exact ⟨y, (hVU hy).1, h y (hVU hy).2 h1⟩

namespace IsTransported

variable {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} {A' : BifoldAtlas 3 (𝓡 3) X'.Y X'.link}
  {g : BifoldMetric A} {g' : BifoldMetric A'} {ξ : OrbifoldField g} {η ζ : OrbifoldField g'}

/-- An excision carries a field also to the field of another metric in the same direction. -/
theorem IsCarriedField.forMetric (h : IsCarriedField D.cut D.tori ξ η) (g₂ : BifoldMetric A') :
    IsCarriedField D.cut D.tori ξ (η.forMetric g₂) := by
  intro i x hx j x' hx' hT hK e
  obtain ⟨c, hc, h1⟩ := h i x hx j x' hx' hT hK e
  obtain ⟨r, hr, h2⟩ := η.exists_forMetric_eq_smul g₂ hx'
  refine ⟨c * r⁻¹, mul_pos hc (inv_pos.2 hr), h1.trans ?_⟩
  rw [mul_smul]
  refine congrArg (c • ·) ((eq_inv_smul_iff₀ hr.ne').2 ((map_smul _ r _).symm.trans ?_))
  exact congrArg (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A'.chart j) x') h2.symm

/-- An excision carries a field to at most one field of a metric. -/
theorem IsCarriedField.toFun_eq (h : IsCarriedField D.cut D.tori ξ η)
    (h' : IsCarriedField D.cut D.tori ξ ζ) {i : A'.Index} {x : Coord 3} (hx : x ∈ A'.domain i) :
    η.toFun i x = ζ.toFun i x := by
  refine D.symm.eqOn_domain (η.contDiffOn_toFun i).continuousOn (ζ.contDiffOn_toFun i).continuousOn
    (fun x hx hT => ?_) hx
  obtain ⟨j, y, hy, e⟩ := A.exists_chart (D.uncut (A'.chart i x))
  have hy' : A.chart j y ∉ D.tori := e ▸ D.mapsTo_uncut hT
  have he : A'.chart i x = D.cut (A.chart j y) := e ▸ (D.cut_uncut _ hT).symm
  have hK : A.chart j y ∉ X.link := fun h1 => (A'.chart_mem_iff i x hx.1).1
    (he ▸ D.image_link.le (mem_image_of_mem D.cut h1)) hx.2
  obtain ⟨c, hc, h1⟩ := h j y hy i x hx.1 hy' hK he
  obtain ⟨c', hc', h2⟩ := h' j y hy i x hx.1 hy' hK he
  exact eq_of_smul_eq hc hc' (η.unit i x hx.1) (ζ.unit i x hx.1)
    ((A'.bijective_mfderiv i x hx.1 hx.2).1 ((map_smul _ c _).trans
      ((h1.symm.trans h2).trans (map_smul _ c' _).symm)))

/-- **The metric after an excision is free**: over charts in which one field is cut and glued from
the field of `a`, every metric has exactly one such field. -/
theorem exists_field {a : TwistedFloerData X (dualClasses D.tori)}
    {a' : TwistedFloerData X' (dualClasses D.symm.tori)} (h : D.IsTransported a a')
    (g : BifoldMetric a'.atlas) :
    ∃ ξ : OrbifoldField g, IsCarriedField D.cut D.tori a.field ξ ∧
      ∀ η : OrbifoldField g, IsCarriedField D.cut D.tori a.field η →
        ∀ i, ∀ x ∈ a'.atlas.domain i, η.toFun i x = ξ.toFun i x :=
  ⟨a'.field.forMetric g, IsCarriedField.forMetric h g,
    fun _ hη _ _ hx => hη.toFun_eq (IsCarriedField.forMetric h g) hx⟩

end IsTransported

end TorusExcision

end FarTopology.Excision
