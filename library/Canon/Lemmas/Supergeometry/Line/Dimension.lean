import Canon.Lemmas.Supergeometry.FromDomain
import Canon.Lemmas.Supergeometry.Line.Domain
import Canon.Lemmas.Supergeometry.Line.LocalInverse

/-!
# The dimension of a family of super Euclidean lines

## Main results

* `Supermanifold.LineFamily.exists_isOpenEmbeddingOn`: near each point the total space of a family
  is isomorphic to one that has one even and one odd dimension more than the parameters.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

/-- A chart over an open subset of the parameters is one over the parameters. -/
theorem LineChart.IsOpenEmbedding.comp {M S S' : Supermanifold.{u}} {p : Hom M S'} {c : LineChart M}
    (hc : c.IsOpenEmbedding p) {t : Hom S' S} (ht : t.IsOpenEmbeddingOn ⊤) :
    c.IsOpenEmbedding (t.comp p) := by
  refine ⟨(ht.isOpenEmbedding.prodMap .id).comp hc.1, fun T f m hm => ?_⟩
  obtain ⟨f', rfl, -⟩ := ht.existsUnique f fun x => by
    obtain ⟨y, hy⟩ := hm ⟨x, trivial⟩
    exact ⟨_, congrArg Prod.fst hy⟩
  obtain ⟨g, ⟨hg, hg', hgm⟩, hu⟩ := hc.2 T f' m fun x => by
    obtain ⟨y, hy⟩ := hm x
    exact ⟨y, Prod.ext (ht.isOpenEmbedding.injective (congrArg (·.1) hy)) (congrArg (·.2) hy)⟩
  exact ⟨g, ⟨hg, congrArg t.comp hg', hgm⟩, fun g' ⟨h, h', h''⟩ => hu g' ⟨h, ht.cancel h', h''⟩⟩

variable {S : Supermanifold.{0}}

/-- The part of `S × ℝ^{1|1}` over the domain of the trivialisation at `s`. -/
def LineFamily.cylinder (S : Supermanifold.{0}) (s : S.space) : LineFamily S :=
  have h := isOpenEmbedding_domainChart (q := S.oddDim) (W := S.chartImage s)
    (V := ⟨initial ⁻¹' S.chartImage s, (S.chartImage s).2.preimage
      (continuous_fst.comp (initialLast S.evenDim).continuous)⟩) fun _ hx => hx
  { total := _
    proj := (S.fromDomain s).comp _
    atlas := {domainChart _ _}
    isOpenEmbedding := by
      rintro _ rfl
      exact h.comp (S.isOpenEmbeddingOn_fromDomain s)
    exists_chart := fun _ => ⟨_, rfl, trivial⟩
    isometricAt := by
      rintro _ rfl _ rfl y hy _
      exact (domainChart _ _).isometricAt_self _ hy }

/-- Near each point the total space of a family is isomorphic to one that has one even and one odd
dimension more than the parameters. -/
theorem LineFamily.exists_isOpenEmbeddingOn (Y : LineFamily S) (y : Y.total.space) :
    ∃ (P : Supermanifold.{0}) (g : Hom P Y.total), P.evenDim = S.evenDim + 1 ∧
      P.oddDim = S.oddDim + 1 ∧ g.IsOpenEmbeddingOn ⊤ ∧ y ∈ range g := by
  let F := cylinder S (Y.proj y)
  let d : LineChart F.total := domainChart _ _
  have hd := F.isOpenEmbedding d rfl
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  have hc' := Y.isOpenEmbedding c hc
  let D : Opens F.total.space := ⟨Subtype.val '' (d.position F.proj ⁻¹' range (c.position Y.proj)),
    d.domain.2.isOpenMap_subtype_val _ (hc'.1.isOpen_range.preimage hd.1.continuous)⟩
  have hD (x : D) : d.position F.proj ⟨x.1, trivial⟩ ∈ range (c.position Y.proj) := by
    obtain ⟨_, z, hz, rfl⟩ := x
    exact hz
  let m : LinePoint ((F.total.sub D).functions ⊤) :=
    d.coords.map ((F.total.incl D).pullTo (V := d.domain) (W := ⊤) fun _ _ => trivial)
  have hm (x : D) : (F.total.sub D).evalAt (⟨x, trivial⟩ : (⊤ : Opens D)) m.time =
      (d.position F.proj ⟨x.1, trivial⟩).2 :=
    (F.total.incl D).evalAt_pullTo (V := d.domain) (W := ⊤) (fun _ _ => trivial) _ ⟨x, trivial⟩
  obtain ⟨g, ⟨hg, hgp, hgm⟩, -⟩ := hc'.2 (F.total.sub D) (F.proj.comp (F.total.incl D)) m fun x =>
    (hD x.1).imp fun _ hz => hz.trans (Prod.ext rfl (hm x.1).symm)
  have hpos (x : D) : c.position Y.proj ⟨g x, hg x⟩ = d.position F.proj ⟨x.1, trivial⟩ :=
    (LineChart.position_of_coords_eq hg hgp hgm x).trans (Prod.ext rfl (hm x))
  let φ : Isometry (.id S) (F.sub D) Y := ⟨g, hgp, by
    rintro _ ⟨_, rfl, rfl⟩ c' h' x hx hx'
    exact (LineChart.isometricAt_of_eq (c := d.pullback (F.total.incl D)) (c' := c.pullback g)
      (W := ⊤) (fun _ _ => trivial) (fun z _ => hg z) trivial
      ((LineChart.coords_pullback_eq_iff hg).1 hgm)).trans
        ((Y.isometricAt c hc c' h' (g x) (hg x) hx').map (p' := (F.sub D).proj) (f := .id S) hgp)⟩
  refine ⟨F.total.sub D, g, rfl, rfl, φ.isOpenEmbeddingOn fun x x' h => ?_, ?_⟩
  · have h' : (⟨g x, hg x⟩ : c.domain) = ⟨g x', hg x'⟩ := Subtype.ext h
    exact Subtype.ext (congrArg (fun z : d.domain => z.1) (hd.1.injective
      ((hpos x).symm.trans ((congrArg (c.position Y.proj) h').trans (hpos x')))))
  · obtain ⟨z, hz⟩ : Y.proj y ∈ range (S.fromDomain (Y.proj y)) :=
      (S.range_fromDomain _).superset (S.mem_chartDomain _)
    let v := (initialLast S.evenDim).symm (z.1, (c.position Y.proj ⟨y, hy⟩).2)
    have hv : (initial v, v (Fin.last _)) = _ := (initialLast S.evenDim).apply_symm_apply _
    let w : F.total.space := ⟨v, (congrArg (· ∈ S.chartImage _) (congrArg Prod.fst hv)).mpr z.2⟩
    have hw : d.position F.proj ⟨w, trivial⟩ = c.position Y.proj ⟨y, hy⟩ :=
      Prod.ext ((congrArg (S.fromDomain (Y.proj y)) (Subtype.ext
        ((domainProj_apply _ w).trans (congrArg Prod.fst hv)))).trans hz)
        ((evalAt_evenCoordinate (q := S.oddDim + 1) (V := ⊤) ⟨w, trivial⟩ _).trans
          (congrArg Prod.snd hv))
    let x : D := ⟨w, ⟨w, trivial⟩, ⟨_, hw.symm⟩, rfl⟩
    exact ⟨x, congrArg (fun z : c.domain => z.1) (hc'.1.injective ((hpos x).trans hw))⟩

end Supermanifold

end
