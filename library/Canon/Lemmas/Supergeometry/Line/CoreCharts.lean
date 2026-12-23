import Canon.Lemmas.Supergeometry.Line.Arcs
import Canon.Lemmas.Supergeometry.Line.CoreBoundary
import Canon.Lemmas.Supergeometry.OddLocal
import Canon.Lemmas.Supergeometry.SameDimension

/-!
# Charts of the cores of objects

The core of an object of dimension `1|1` is, in every chart, the odd line `t = 0` over the
parameters.

## Main results

* `Supermanifold.LineObject.isOpenEmbedding_coreChart`: the odd coordinate of a chart is a chart of
  the core.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LinePoint)

variable {M N S : Supermanifold.{0}}

/-- A topological embedding of supermanifolds that is, near each point, an embedding. -/
theorem Hom.IsEmbedding.of_local {g : Hom N M} (hg : Topology.IsEmbedding g)
    (h : ∀ x, ∃ U : Opens N.space, x ∈ U ∧ (g.comp (N.incl U)).IsEmbedding) : g.IsEmbedding := by
  refine ⟨hg, fun V b x hx => ?_⟩
  obtain ⟨U, hxU, hU⟩ := h x
  obtain ⟨O, hO, e⟩ := hg.isInducing.isOpen_iff.1 (U ⊓ V).2
  obtain ⟨W, hW, a, hxW, ha⟩ := hU.2 (Opens.comap (N.incl U).toContinuousMap V)
    ((N.incl U).pullback V b) ⟨x, hxU⟩ hx
  let W' : Opens M.space := W ⊓ ⟨O, hO⟩
  have hO' (z : N.space) (hz : g z ∈ O) : z ∈ U ∧ z ∈ V := e.subset hz
  have hZ : Opens.comap g.toContinuousMap W' ≤
      subImage (Opens.comap (g.comp (N.incl U)).toContinuousMap W) :=
    fun z hz => ⟨⟨z, (hO' z hz.2).1⟩, hz.1, rfl⟩
  refine ⟨W', fun z hz => (hO' z hz.2).2, M.restrict inf_le_left a,
    ⟨hxW, e.superset ⟨hxU, hx⟩⟩, (g.pullback_restrict _ a).trans ?_⟩
  exact (N.restrict_restrict hZ _ (g.pullback W a)).symm.trans ((congrArg (N.restrict hZ) ha).trans
    ((congrArg (N.restrict hZ) (N.restrict_restrict _ _ b)).trans (N.restrict_restrict _ _ b)))

namespace LineObject

variable (Y : LineObject S)

/-- The odd coordinate of a chart on the core of an object. -/
def coreChart (c : LineChart Y.total) : OddChart Y.core :=
  OddChart.pullback ⟨c.domain, c.coords.odd, c.coords.parity_odd⟩ Y.incl

/-- The odd coordinate of a chart is a chart of the core. -/
theorem isOpenEmbedding_coreChart {c : LineChart Y.total} (hc : c ∈ Y.atlas) :
    (Y.coreChart c).IsOpenEmbedding (Y.proj.comp Y.incl) := by
  have hc' := Y.isOpenEmbedding c hc
  let p := Y.proj.comp Y.incl
  let d : OddChart Y.core := Y.coreChart c
  let i := Y.core.incl d.domain
  let O : Opens S.space := ⟨{s | (s, (0 : ℝ)) ∈ range (c.position Y.proj)},
    hc'.1.isOpen_range.preimage (by fun_prop)⟩
  have hO {y : Y.core.space} (hy : y ∈ d.domain) : p y ∈ O :=
    ⟨⟨Y.incl y, hy⟩, Prod.ext rfl (Y.evalAt_time hc hy)⟩
  -- the odd line over `O` as a part of the chart, and the morphism of the core to it
  obtain ⟨σ, ⟨hσc, hσp, hσ⟩, -⟩ := hc'.2 (oddLine (S.sub O)) ((S.incl O).comp (oddLineProj _))
    ⟨0, oddTheta ⊤, map_zero _, oddTheta_mem ⊤⟩ fun t => (congrArg (fun r : ℝ =>
      ((t.1.1 : S.space), r) ∈ range (c.position Y.proj)) (map_zero _)).mpr t.1.2
  let θ : ((Y.core.sub d.domain).functions ⊤).oddPart :=
    ⟨OddChart.value d i fun y => y.2, OddChart.value_mem d _ _⟩
  let l : Hom (Y.core.sub d.domain) (oddLine (S.sub O)) :=
    toOddLine ((p.comp i).lift fun y => hO y.2) θ
  have hl : σ.comp l = Y.incl.comp i := by
    have hσ := (LineChart.coords_pullback_eq_iff hσc).1 hσ
    have h₁ := σ.pullTo_comp_pullTo l (V := c.domain) (W := ⊤) (W' := ⊤) (fun t _ => hσc t) le_top
    have h₂ := Y.incl.pullTo_comp_pullTo i (V := c.domain) (W' := ⊤) le_rfl fun y _ => y.2
    refine hc'.hom_ext (fun y => hσc (l y)) (fun y => y.2) ?_ (LinePoint.ext ?_ ?_)
    · exact (congrArg (Hom.comp · l) hσp).trans ((congrArg (S.incl O).comp
        (oddLineProj_comp_toOddLine _ θ)).trans (incl_comp_lift _ _))
    · have e₁ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.time) h₁
      have e₂ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.time) h₂
      have e₃ : Y.incl.pullTo (W := d.domain) le_rfl c.coords.time = 0 :=
        (congrArg (Y.core.restrict _) (Y.time_eq_zero c hc)).trans (map_zero _)
      exact e₁.symm.trans ((congrArg (l.pullTo _) (congrArg LinePoint.time hσ)).trans
        ((map_zero _).trans ((congrArg (i.pullTo _) e₃).trans (map_zero _)).symm)) |>.trans e₂
    · have e₁ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.odd) h₁
      have e₂ := congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.odd) h₂
      refine e₁.symm.trans ((congrArg (l.pullTo _) (congrArg LinePoint.odd hσ)).trans
        ((toOddLine_onGlobal _ θ).trans (Eq.trans ?_ e₂)))
      exact congrArg (i.pullTo _) (Y.core.restrict_refl _ _).symm
  have hl' : l.IsOpenEmbeddingOn ⊤ := (Hom.IsEmbedding.of_comp (g := σ)
    (hl ▸ Y.isEmbedding_incl.comp (Supermanifold.isEmbedding_incl _ _))).isOpenEmbeddingOn
      Y.evenDim_core.symm Y.oddDim_core.symm
  refine ⟨Y.isOpenEmbedding_core hc, fun T k η hk => ?_⟩
  have hkO (t) : k t ∈ O := by
    obtain ⟨y, hy, e⟩ := hk t
    exact e ▸ hO hy
  let m : Hom T (oddLine (S.sub O)) := toOddLine (k.lift hkO) η
  have hp : (S.incl O).comp ((oddLineProj _).comp l) = p.comp i :=
    (congrArg (S.incl O).comp (oddLineProj_comp_toOddLine _ θ)).trans (incl_comp_lift _ _)
  have hm : (S.incl O).comp ((oddLineProj _).comp m) = k :=
    (congrArg (S.incl O).comp (oddLineProj_comp_toOddLine _ η)).trans (incl_comp_lift _ _)
  have hθ (g : Hom T (Y.core.sub d.domain)) :
      OddChart.value d (i.comp g) (fun t => (g t).2) = (l.comp g).onGlobal (oddTheta ⊤) := by
    have h := i.pullTo_comp_pullTo g (V := d.domain) (W := ⊤) (W' := ⊤) (fun y _ => y.2) le_top
    exact (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r d.coord) h).symm.trans
      ((congrArg g.onGlobal (toOddLine_onGlobal _ θ)).symm.trans (onGlobal_comp l g _).symm)
  obtain ⟨g, ⟨-, hg⟩, hu⟩ := hl'.2 T m fun t => by
    obtain ⟨y, hy, e⟩ := hk t
    exact ⟨⟨y, hy⟩, trivial, Subtype.ext e⟩
  refine ⟨i.comp g, ⟨fun t => (g t).2, ?_, ?_⟩, fun g' ⟨hg', hp', hη⟩ => ?_⟩
  · exact (congrArg (Hom.comp · g) hp).symm.trans ((congrArg (fun m => (S.incl O).comp
      ((oddLineProj _).comp m)) hg).trans hm)
  · exact (OddChart.coord_pullback_eq_iff _).2 ((hθ g).trans ((congrArg (fun m : Hom T _ =>
      m.onGlobal (oddTheta ⊤)) hg).trans (toOddLine_onGlobal _ η)))
  · refine (incl_comp_lift g' hg').symm.trans (congrArg i.comp (hu _ ⟨fun _ => trivial, ?_⟩))
    refine oddLine_hom_ext (incl_comp_injective ?_) ?_
    · exact (congrArg (Hom.comp · (g'.lift hg')) hp).trans
        ((congrArg p.comp (incl_comp_lift g' hg')).trans (hp'.trans hm.symm))
    · refine (hθ _).symm.trans (Eq.trans ?_ (toOddLine_onGlobal _ η).symm)
      exact (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r d.coord) (Hom.pullTo_congr
        (incl_comp_lift g' hg') _ _)).trans ((OddChart.coord_pullback_eq_iff hg').1 hη)

/-- Near each of its points the core of an object is a retract over the parameters. -/
theorem exists_retraction (y : Y.core.space) : ∃ (W : Opens Y.total.space)
    (r : Hom (Y.total.sub W) Y.core), Y.incl y ∈ W ∧
      (Y.proj.comp Y.incl).comp r = Y.proj.comp (Y.total.incl W) ∧
        ∀ (T : Supermanifold.{0}) (g : Hom T Y.core) (hg : ∀ t, Y.incl.comp g t ∈ W),
          r.comp ((Y.incl.comp g).lift hg) = g := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
  have hd := Y.isOpenEmbedding_coreChart hc
  let p := Y.proj.comp Y.incl
  let d : OddChart Y.core := Y.coreChart c
  let e : OddChart Y.total := ⟨c.domain, c.coords.odd, c.coords.parity_odd⟩
  let W : Opens Y.total.space := c.domain ⊓ Opens.comap Y.proj.toContinuousMap
    ⟨p '' d.domain, image_eq_range p (d.domain : Set Y.core.space) ▸ hd.1.isOpen_range⟩
  let i := Y.total.incl W
  obtain ⟨r, ⟨hr, hp, hη⟩, -⟩ := hd.2 _ (Y.proj.comp i)
    ⟨e.value i fun x => x.2.1, e.value_mem _ _⟩ fun x => x.2.2
  refine ⟨W, r, ⟨hy, y, hy, rfl⟩, hp, fun T g hg => ?_⟩
  have hgd (t : T.space) : g t ∈ d.domain := (hg t).1
  let l := (Y.incl.comp g).lift hg
  have hl : i.comp l = Y.incl.comp g := incl_comp_lift _ hg
  have hrl (t : T.space) : r.comp l t ∈ d.domain := hr (l t)
  refine (hd.2 T (p.comp g) ⟨d.value g hgd, d.value_mem g hgd⟩ fun t => ⟨g t, hgd t, rfl⟩).unique
    ⟨hrl, (congrArg (Hom.comp · l) hp).trans (congrArg Y.proj.comp hl),
      (OddChart.coord_pullback_eq_iff hrl).2 ?_⟩
    ⟨hgd, rfl, (OddChart.coord_pullback_eq_iff hgd).2 rfl⟩
  have h₁ := r.pullTo_comp_pullTo l (V := d.domain) (W := ⊤) (W' := ⊤) (fun x _ => hr x) le_top
  have h₂ := i.pullTo_comp_pullTo l (V := c.domain) (W := ⊤) (W' := ⊤) (fun x _ => x.2.1) le_top
  have h₃ := Y.incl.pullTo_comp_pullTo g (V := c.domain) (W' := ⊤) le_rfl fun t _ => hgd t
  refine (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r d.coord) h₁).symm.trans
    ((congrArg (l.pullTo _) ((OddChart.coord_pullback_eq_iff hr).1 hη)).trans
      ((congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.odd) (h₂.trans
        (Hom.pullTo_congr hl _ fun t _ => hgd t))).trans ?_))
  refine (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.odd) h₃).symm.trans ?_
  exact congrArg (g.pullTo (V := d.domain) fun t _ => hgd t) (Y.core.restrict_refl _ d.coord)

end LineObject

end Supermanifold

end
