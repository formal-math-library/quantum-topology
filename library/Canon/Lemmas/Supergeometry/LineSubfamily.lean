import Canon.Lemmas.Supergeometry.OpenSub
import Canon.Supergeometry.EuclideanLine.Bordism.Family

/-!
# Open subsets of families of super Euclidean lines

## Main definitions

* `Supermanifold.LineFamily.sub Y U`: the open subset `U` of the family `Y`, a family.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {L M N S S' T : Supermanifold.{u}}

namespace LineChart

theorem position_pullback (p : Hom M S) (c : LineChart M) (f : Hom N M)
    (y : (c.pullback f).domain) : (c.pullback f).position (p.comp f) y =
      c.position p ⟨f.toContinuousMap y.1, y.2⟩ :=
  Prod.ext rfl (evalAt_pullback f c.coords.time y)

/-- The position of the image of a point under a morphism with given coordinates. -/
theorem position_of_coords_eq {p : Hom M S} {c : LineChart M} {f : Hom T S}
    {m : LinePoint (T.functions ⊤)} {g : Hom T M} (hg : ∀ t, g.toContinuousMap t ∈ c.domain)
    (hp : p.comp g = f) (hm : (c.pullback g).coords = m.map (T.restrict le_top)) (t : T.space) :
    c.position p ⟨g.toContinuousMap t, hg t⟩ =
      (f.toContinuousMap t, T.evalAt (⟨t, trivial⟩ : (⊤ : Opens T.space)) m.time) := by
  subst hp
  rw [← position_pullback p c g ⟨t, hg t⟩]
  refine Prod.ext rfl ?_
  change T.evalAt _ (c.pullback g).coords.time = _
  rw [hm]
  exact evalAt_restrict _ _ _

/-- The coordinates of a chart that identifies its domain with an open part of `S × ℝ^{1|1}` do the
same for the part of the domain in an open subset. -/
theorem IsOpenEmbedding.sub {p : Hom M S} {c : LineChart M} (hc : c.IsOpenEmbedding p)
    (U : Opens M.space) : (c.pullback (M.incl U)).IsOpenEmbedding (p.comp (M.incl U)) := by
  have hi : Topology.IsOpenEmbedding fun y : (c.pullback (M.incl U)).domain =>
      (⟨y.1.1, y.2⟩ : c.domain) := by
    refine .of_continuous_injective_isOpenMap
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      (fun y z h => Subtype.ext (Subtype.ext (congrArg (fun w : c.domain => w.1) h))) fun W hW => ?_
    obtain ⟨W', hW', rfl⟩ := hW
    obtain ⟨W'', hW'', rfl⟩ := hW'
    convert (hW''.inter U.2).preimage continuous_subtype_val using 1
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨hz, z.1.2⟩, fun hy => ⟨⟨⟨y.1, hy.2⟩, y.2⟩, hy.1, rfl⟩⟩
  have he : (c.pullback (M.incl U)).position (p.comp (M.incl U)) =
      c.position p ∘ fun y => ⟨y.1.1, y.2⟩ :=
    funext fun y => position_pullback p c (M.incl U) y
  refine ⟨he ▸ hc.1.comp hi, fun T f m h => ?_⟩
  obtain ⟨g, ⟨hg, hgp, hgm⟩, hu⟩ := hc.2 T f m fun t => by
    rw [he] at h
    exact range_comp_subset_range _ _ (h t)
  have hU : ∀ t, g.toContinuousMap t ∈ U := fun t => by
    obtain ⟨y, hy⟩ := h ⟨t, trivial⟩
    rw [he] at hy
    have e : y.1.1 = g.toContinuousMap t := congrArg (fun w : c.domain => w.1)
      (hc.1.injective (hy.trans (position_of_coords_eq hg hgp hgm t).symm))
    exact e ▸ y.1.2
  have key : ∀ k : Hom T M, k = g → (∀ t, k.toContinuousMap t ∈ c.domain) ∧ p.comp k = f ∧
      (c.pullback k).coords = m.map (T.restrict le_top) := by
    rintro _ rfl
    exact ⟨hg, hgp, hgm⟩
  refine ⟨g.lift hU, key _ (incl_comp_lift g hU), fun g' hg' => incl_comp_injective ?_⟩
  rw [incl_comp_lift]
  exact hu ((M.incl U).comp g') hg'

theorem IsometricAt.pullback {p : Hom M S} {c c' : LineChart M} {f : Hom N M} {y : N.space}
    (h : c.IsometricAt p c' (f.toContinuousMap y)) :
    (c.pullback f).IsometricAt (p.comp f) (c'.pullback f) y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  have hm {W W' : Opens M.space} (h : W ≤ W') : Opens.comap f.toContinuousMap W ≤
      Opens.comap f.toContinuousMap W' :=
    OrderHomClass.mono (Opens.comap f.toContinuousMap) h
  have key {W W' : Opens M.space} (h : W ≤ W') (m : LinePoint (M.functions W')) :
      (m.map (f.pullback W')).map (N.restrict (hm h)) = (m.map (M.restrict h)).map (f.pullback W) :=
    LinePoint.ext (f.pullback_restrict h _).symm (f.pullback_restrict h _).symm
  refine ⟨V, g, Opens.comap f.toContinuousMap W, hm hc, hm hc', hm hV, hy, ?_⟩
  refine (key hc' c'.coords).trans ((congrArg _ e).trans ?_)
  rw [LineIsometry.map_apply, ← key hc c.coords]
  refine congrArg (fun k => LineIsometry.apply k _) ?_
  have hf (a : S.functions V) : f.pullback W (M.restrict hV (p.pullback V a)) =
      N.restrict (hm hV) (f.pullback _ (p.pullback V a)) := f.pullback_restrict hV _
  exact LineIsometry.ext (hf _) (SuperCommAlgebra.OddIsometry.ext (hf _) (hf _))

end LineChart

namespace LineFamily

/-- An open subset of a family. -/
def sub (Y : LineFamily S) (U : Opens Y.total.space) : LineFamily S where
  total := Y.total.sub U
  proj := Y.proj.comp (Y.total.incl U)
  atlas := (fun c => c.pullback (Y.total.incl U)) '' Y.atlas
  isOpenEmbedding := by
    rintro _ ⟨c, hc, rfl⟩
    exact (Y.isOpenEmbedding c hc).sub U
  exists_chart y := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart y.1
    exact ⟨_, ⟨c, hc, rfl⟩, hy⟩
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hy hy'
    exact (Y.isometricAt c hc c' hc' y.1 hy hy').pullback

/-- The inclusion of an open subset of a family. -/
def subIncl (Y : LineFamily S) (U : Opens Y.total.space) : Isometry (.id S) (Y.sub U) Y where
  map := Y.total.incl U
  proj_comp := rfl
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ c' hc' y hy hy'
    exact (Y.isometricAt c hc c' hc' y.1 hy hy').pullback

end LineFamily

end Supermanifold

end
