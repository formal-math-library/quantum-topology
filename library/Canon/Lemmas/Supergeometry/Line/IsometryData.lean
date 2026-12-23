/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supergeometry.Line.LocalModel
import Canon.Lemmas.Supergeometry.Line.Transition

/-!
# Families of super Euclidean lines and their isometries in charts

Stolz and Teichner define a family of super Euclidean lines with transition functions, which are
isometries of the line depending on the parameters.  A morphism of families is a map of the total
spaces together with such an isometry for every pair of charts one of which is sent into the other,
and these satisfy an equation with the transition functions.  On charts with connected fibres all
these isometries exist for the families `LineFamily` and their isometries `LineFamily.Isometry`, the
charts determine them, and the equations hold by themselves.

## Main results

* `Supermanifold.LineFamily.exists_transition`, `Supermanifold.LineFamily.transition_mul`: the
  transition functions of a family and their cocycle condition.
* `Supermanifold.LineFamily.exists_isometry_iff`: a morphism of the total spaces is an isometry if
  and only if exactly one isometry of the line describes it in every such pair of charts.
* `Supermanifold.LineFamily.Isometry.transition_mul_eq`: the equation with the transition functions.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

/-- The coordinates that an isometry sends to each other stay so after pullback along a morphism. -/
theorem LineChart.SendsAt.map {M N S S' : Supermanifold.{0}} {p : Hom M S} {p' : Hom N S'}
    {f : Hom S' S} {k : Hom N M} (hk : p.comp k = f.comp p') {c c' : LineChart M}
    {V : Opens S.space} {g : LineIsometry (S.functions V)} {U : Opens S'.space}
    (hU : U ≤ Opens.comap f.toContinuousMap V) {y : N.space} (hy : p' y ∈ U)
    (h : c.SendsAt p c' g (k y)) :
    (c.pullback k).SendsAt p' (c'.pullback k) (g.map (f.pullTo hU)) y := by
  obtain ⟨W, hc, hc', hV, hyW, e⟩ := h
  let X : Opens N.space := Opens.comap k.toContinuousMap W ⊓ Opens.comap p'.toContinuousMap U
  have hX : X ≤ Opens.comap k.toContinuousMap W := inf_le_left
  have hr (c : LineChart M) (hc : W ≤ c.domain) : (c.coords.map (M.restrict hc)).map (k.pullTo hX) =
      (c.pullback k).coords.map (N.restrict fun x hx => hc (hX hx)) :=
    LinePoint.ext (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.time)
      (k.pullTo_comp_restrict hX hc)) (congrArg (fun r : SuperCommAlgebra.Hom _ _ =>
        r c.coords.odd) (k.pullTo_comp_restrict hX hc))
  refine ⟨X, fun x hx => hc (hX hx), fun x hx => hc' (hX hx), inf_le_right, ⟨hyW, hy⟩, ?_⟩
  rw [← hr, ← hr c hc, e, LineIsometry.map_apply, LineIsometry.map_map, LineIsometry.map_map]
  refine congrArg (fun r => LineIsometry.apply (LineIsometry.map r g) _) ?_
  exact (p.pullTo_comp_pullTo k hV hX).trans ((Hom.pullTo_congr hk _ _).trans
    (f.pullTo_comp_pullTo p' hU inf_le_right).symm)

/-- The **maximal atlas** of a family: all charts that differ from those of the atlas, near each
point, by an isometry of the line that depends on the parameters. -/
def LineFamily.maximalAtlas {S : Supermanifold.{u}} (Y : LineFamily S) : Set (LineChart Y.total) :=
  {c | c.IsOpenEmbedding Y.proj ∧
    ∀ d ∈ Y.atlas, ∀ y ∈ c.domain, y ∈ d.domain → c.IsometricAt Y.proj d y}

namespace LineFamily

theorem atlas_subset_maximalAtlas {S : Supermanifold.{u}} (Y : LineFamily S) :
    Y.atlas ⊆ Y.maximalAtlas := fun c hc => ⟨Y.isOpenEmbedding c hc, Y.isometricAt c hc⟩

variable {S S' : Supermanifold.{0}} {f : Hom S' S} {Y' : LineFamily S'} {Y : LineFamily S}

theorem Isometry.isometricAt_of_mem_maximalAtlas (φ : Isometry f Y' Y) {c' : LineChart Y'.total}
    (hc' : c' ∈ Y'.maximalAtlas) {c : LineChart Y.total} (hc : c ∈ Y.maximalAtlas)
    {y : Y'.total.space} (hy : y ∈ c'.domain) (hy' : φ.map y ∈ c.domain) :
    c'.IsometricAt Y'.proj (c.pullback φ.map) y := by
  obtain ⟨d', hd', hyd'⟩ := Y'.exists_chart y
  obtain ⟨d, hd, hyd⟩ := Y.exists_chart (φ.map y)
  exact (hc'.2 d' hd' y hy hyd').trans ((φ.isometricAt d' hd' d hd y hyd' hyd).trans
    ((hc.2 d hd _ hy' hyd).symm.map φ.proj_comp))

/-- **Transition functions**: every family is covered by charts of its maximal atlas that differ, on
the whole of each overlap, by exactly one isometry of the line, which depends on the parameters of
the overlap. -/
theorem exists_transition (Y : LineFamily S) : ∃ A ⊆ Y.maximalAtlas,
    (∀ y, ∃ c ∈ A, y ∈ c.domain) ∧ ∀ c ∈ A, ∀ c' ∈ A, ∀ (U : Opens S.space)
      (hU : (U : Set S.space) = Y.proj '' (c.domain ⊓ c'.domain : Opens Y.total.space)),
      ∃! g : LineIsometry (S.functions U), c'.coords.map (Y.total.restrict inf_le_right) =
        (g.map (Y.proj.pullTo fun y hy => hU.ge ⟨y, hy, rfl⟩)).apply
          (c.coords.map (Y.total.restrict inf_le_left)) := by
  obtain ⟨A, hA, hY, h, hP⟩ := Y.exists_atlas
  exact ⟨A, fun c hc => ⟨hA c hc, hY c hc⟩, h, fun c hc c' hc' U hU =>
    LineChart.existsUnique_isometry (hA c hc) inf_le_left inf_le_right
      (fun y hy => (Y.withAtlas hA hY h).isometricAt c hc c' hc' y hy.1 hy.2) (hP c hc c' hc')
        (fun y hy => hU.ge ⟨y, hy, rfl⟩) fun s hs => hU.le hs⟩

/-- **The cocycle condition**: isometries that send `c` to `c'`, `c'` to `c''` and `c` to `c''` on
an open set, and depend on its parameters, compose. -/
theorem transition_mul {c c' c'' : LineChart Y.total} (hc : c ∈ Y.maximalAtlas) {U : Opens S.space}
    {D : Opens Y.total.space} (hU : (U : Set S.space) = Y.proj '' D)
    {g g' g'' : LineIsometry (S.functions U)} (hg : ∀ y ∈ D, c.SendsAt Y.proj c' g y)
    (hg' : ∀ y ∈ D, c'.SendsAt Y.proj c'' g' y) (hg'' : ∀ y ∈ D, c.SendsAt Y.proj c'' g'' y) :
    g' * g = g'' := by
  refine lineIsometry_eq_of_locally_eq fun s hs => ?_
  obtain ⟨y, hy, rfl⟩ := hU.le hs
  obtain ⟨W, k, k', hW, e⟩ := ((hg y hy).mul (hg' y hy)).unique hc.1 (hg'' y hy)
  refine ⟨W, k', hW, ?_⟩
  simpa only [LineIsometry.map_mul, lineIsometry_restrict_restrict] using e

/-- **The isometries in charts**: a morphism of the total spaces over `f` is an isometry if and only
if, for every chart with connected fibres that it sends into another chart, exactly one isometry of
the line, which depends on the parameters of the chart, is this morphism in the coordinates. -/
theorem exists_isometry_iff {k : Hom Y'.total Y.total} (hk : Y.proj.comp k = f.comp Y'.proj) :
    (∃ φ : Isometry f Y' Y, φ.map = k) ↔ ∀ c' ∈ Y'.maximalAtlas, ∀ c ∈ Y.maximalAtlas,
      (∀ s, IsPreconnected {y | y ∈ c'.domain ∧ Y'.proj y = s}) →
      ∀ (h : c'.domain ≤ (c.pullback k).domain) (U : Opens S'.space)
        (hU : (U : Set S'.space) = Y'.proj '' c'.domain),
        ∃! g : LineIsometry (S'.functions U), (c.pullback k).coords.map (Y'.total.restrict h) =
          (g.map (Y'.proj.pullTo fun y hy => hU.ge ⟨y, hy, rfl⟩)).apply c'.coords := by
  have hr (c' : LineChart Y'.total) : c'.coords.map (Y'.total.restrict le_rfl) = c'.coords :=
    LinePoint.ext (Y'.total.restrict_refl _ _) (Y'.total.restrict_refl _ _)
  constructor
  · rintro ⟨φ, rfl⟩ c' hc' c hc hP h U hU
    have e := LineChart.existsUnique_isometry hc'.1 le_rfl h
      (fun y hy => φ.isometricAt_of_mem_maximalAtlas hc' hc hy (h hy)) hP
      (fun y hy => hU.ge ⟨y, hy, rfl⟩) fun s hs => hU.le hs
    rwa [hr c'] at e
  · refine fun H => ⟨⟨k, hk, fun c' hc' c hc y hy hky => ?_⟩, rfl⟩
    have hN : (Opens.comap k.toContinuousMap c.domain : Set Y'.total.space) ∈ 𝓝 y :=
      (Opens.comap k.toContinuousMap c.domain).2.mem_nhds hky
    obtain ⟨D, hyD, hD, hDN, hP⟩ := (Y'.isOpenEmbedding c' hc').exists_box hy hN
    have hcD := (Y'.isOpenEmbedding c' hc').restrict hD
    obtain ⟨g, e, -⟩ := H (c'.restrict hD) ⟨hcD, fun d hd z hz hz' =>
      (Y'.isometricAt c' hc' d hd z (hD hz) hz').restrict hD hz⟩ c (Y.atlas_subset_maximalAtlas hc)
        hP (fun z hz => hDN hz) ⟨_, hcD.isOpen_image D.2 subset_rfl⟩ rfl
    exact ⟨_, g, D, hD, fun z hz => hDN hz, fun z hz => ⟨z, hz, rfl⟩, hyD, e⟩

/-- **The equation with the transition functions**: let an isometry of families over `f` be `g` in
the charts `c'` and `c` and `h` in the charts `d'` and `d`.  If `t'` sends `c'` to `d'` and `t`
sends `c` to `d` then `h t' = (f^* t) g` over the parameters of the overlap of `c'` and `d'`. -/
theorem Isometry.transition_mul_eq (φ : Isometry f Y' Y) {c' d' : LineChart Y'.total}
    (hc' : c' ∈ Y'.maximalAtlas) {c d : LineChart Y.total} {U : Opens S'.space}
    (hU : (U : Set S'.space) = Y'.proj '' (c'.domain ⊓ d'.domain : Opens Y'.total.space))
    {V : Opens S.space} (hV : U ≤ Opens.comap f.toContinuousMap V)
    {g h t' : LineIsometry (S'.functions U)} {t : LineIsometry (S.functions V)}
    (hg : ∀ y ∈ c'.domain ⊓ d'.domain, c'.SendsAt Y'.proj (c.pullback φ.map) g y)
    (hh : ∀ y ∈ c'.domain ⊓ d'.domain, d'.SendsAt Y'.proj (d.pullback φ.map) h y)
    (ht' : ∀ y ∈ c'.domain ⊓ d'.domain, c'.SendsAt Y'.proj d' t' y)
    (ht : ∀ y ∈ c'.domain ⊓ d'.domain, c.SendsAt Y.proj d t (φ.map y)) :
    h * t' = t.map (f.pullTo hV) * g := by
  refine lineIsometry_eq_of_locally_eq fun s hs => ?_
  obtain ⟨y, hy, rfl⟩ := hU.le hs
  obtain ⟨W, k, k', hW, e⟩ := ((ht' y hy).mul (hh y hy)).unique hc'.1
    ((hg y hy).mul ((ht y hy).map φ.proj_comp hV hs))
  refine ⟨W, k.trans inf_le_left, hW, ?_⟩
  simpa only [LineIsometry.map_mul, lineIsometry_restrict_restrict] using e

end LineFamily

end Supermanifold

end
