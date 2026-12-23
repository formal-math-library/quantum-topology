import Canon.Lemmas.Supergeometry.Line.UnionOver
import Canon.Lemmas.Supergeometry.SameDimension

/-!
# Germs of isometries that are maps of objects

A map of objects over one parameter space is, near each point, an isomorphism of the cores.  So a
germ of isometries along the core of an object is a map of objects if its composites with maps whose
images cover the core are.

## Main results

* `Supermanifold.LineObject.IsMap.exists_isOpenEmbeddingOn`: the isomorphism of the cores.
* `Supermanifold.LineObject.Map.exists_of_cover`: the germs that are maps of objects.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

/-- A morphism factors through an embedding if its composites with local isomorphisms that cover its
source do. -/
theorem Hom.IsEmbedding.exists_comp_eq {M N T : Supermanifold.{0}} {g : Hom N M}
    (hg : g.IsEmbedding) {ι : Type} {K : ι → Supermanifold.{0}} {k : ∀ i, Hom (K i) T}
    (hk : ∀ t, ∃ (i : ι) (U : Opens (K i).space), t ∈ k i '' U ∧ (k i).IsOpenEmbeddingOn U)
    {f : Hom T M} (hf : ∀ i, ∃ l : Hom (K i) N, f.comp (k i) = g.comp l) :
    ∃ l : Hom T N, f = g.comp l := by
  choose i U ht hU using hk
  choose l hl using hf
  let O (t : T.space) : Opens T.space := ⟨k (i t) '' U t, (hU t).isOpen_image⟩
  choose σ hσ hσ' using fun t => (hU t).exists_section
  have key (t) : g.comp ((l (i t)).comp (σ t)) = f.comp (T.incl (O t)) :=
    (congrArg (Hom.comp · (σ t)) (hl (i t))).symm.trans (congrArg f.comp (hσ' t))
  obtain ⟨m, hm, -⟩ := existsUnique_hom_of_cover (O := O) (fun t => ⟨t, ht t⟩)
    (fun t => (l (i t)).comp (σ t)) fun t t' => hg.cancel <|
      (congrArg (Hom.comp · (T.inclusion inf_le_left)) (key t)).trans <|
        (congrArg f.comp ((incl_comp_inclusion inf_le_left).trans
          (incl_comp_inclusion (inf_le_right : O t ⊓ O t' ≤ O t')).symm)).trans
            (congrArg (Hom.comp · (T.inclusion inf_le_right)) (key t')).symm
  exact ⟨m, Hom.ext_of_agreeAt fun t =>
    ⟨O t, ht t, (key t).symm.trans (congrArg g.comp (hm t)).symm⟩⟩

namespace LineObject

variable {S S' : Supermanifold.{0}} {f : Hom S S'} {Y D : LineObject S} {Z : LineObject S'}

/-- A map of objects over one parameter space is, near each point, an isomorphism of the cores. -/
theorem IsMap.exists_isOpenEmbeddingOn {κ : LocalHom Y.total D.total} (hκ : IsMap (.id S) Y D κ)
    {h : ∀ y, Y.incl y ∈ κ.domain} {k : Hom Y.core D.core}
    (e : κ.map.comp (Y.incl.lift h) = D.incl.comp k) (x : Y.core.space) :
    ∃ U : Opens Y.core.space, x ∈ U ∧ k.IsOpenEmbeddingOn U := by
  obtain ⟨V, hxV, hV⟩ := hκ.1.toIsometry.exists_isOpenEmbeddingOn ⟨Y.incl x, h x⟩
  let U : Opens Y.core.space := Opens.comap (Y.incl.lift h).toContinuousMap V
  have h₁ := hV.isEmbedding_comp ((Y.isEmbedding_incl.lift h).comp
    (Supermanifold.isEmbedding_incl Y.core U)) fun t => t.2
  have h₂ : (k.comp (Y.core.incl U)).IsEmbedding :=
    .of_comp (g := D.incl) ((congrArg (fun i : Hom Y.core D.total =>
      (i.comp (Y.core.incl U)).IsEmbedding) e).mp h₁)
  have h₃ := Hom.IsOpenEmbeddingOn.of_comp (isOpenEmbeddingOn_incl U) (h₂.isOpenEmbeddingOn
    (D.evenDim_core.trans Y.evenDim_core.symm) (D.oddDim_core.trans Y.oddDim_core.symm))
  exact ⟨_, (⟨⟨x, hxV⟩, rfl⟩ : x ∈ range (Y.core.incl U)), h₃⟩

/-- A map of objects sends only points of each side to the side of the same name. -/
theorem IsMap.mem_side {κ : LocalHom Y.total Z.total} (hκ : IsMap f Y Z κ) (y : κ.domain) :
    (κ.map y ∈ Z.plus → y.1 ∈ Y.plus) ∧ (κ.map y ∈ Z.minus → y.1 ∈ Y.minus) := by
  have hc (h : κ.map y ∈ (Z.plus : Set Z.total.space) ∪ Z.minus) :
      y.1 ∈ (Y.plus : Set Y.total.space) ∪ Y.minus :=
    Y.compl_core.subset fun hy => Z.compl_core.superset h (hκ.mapsTo.2 ⟨y, hy, rfl⟩)
  exact ⟨fun h => (hc (.inl h)).resolve_right fun hy =>
      disjoint_left.1 Z.disjoint_sides h (hκ.2.2.2 ⟨y, hy, rfl⟩),
    fun h => (hc (.inr h)).resolve_left fun hy =>
      disjoint_left.1 Z.disjoint_sides (hκ.2.2.1 ⟨y, hy, rfl⟩) h⟩

/-- A germ of isometries along the core of an object is a map of objects if its composites with maps
whose images cover the core are. -/
theorem Map.exists_of_cover {ι : Type} {Y : ι → LineObject S} (a : ∀ i, Map (.id S) (Y i) D)
    (ha : ∀ y, ∃ i, y ∈ range (a i).germ.toFun) {χ : Germ (range D.incl) (range Z.incl)}
    (hχ : LineFamily.IsIsometricGerm f D.toLineFamily Z.toLineFamily χ) {b : ∀ i, Map f (Y i) Z}
    (hb : ∀ i, χ.comp (a i).germ = (b i).germ) : ∃ φ : Map f D Z, φ.germ = χ := by
  obtain ⟨κ, rfl, hκ⟩ := hχ
  choose α eα hα using fun i => (a i).exists_isMap
  choose β eβ hβ using fun i => (b i).exists_isMap
  have hag (i) : (κ.1.comp (α i).1).AgreeNear (range (Y i).incl) (β i).1 := by
    have := hb i
    rw [eα, eβ] at this
    exact Germ.mk_eq_mk_iff.1 this
  choose W hW hW' hYW e using hag
  let O : Opens D.total.space := ⨆ i, ⟨(α i).1.image (W i),
    (hα i).1.isOpenMap _ ((W i).2.preimage continuous_subtype_val)⟩
  have hO' {z} (hz : z ∈ O) : ∃ i, ∃ w : (α i).1.domain, w.1 ∈ W i ∧ (α i).1.map w = z := by
    obtain ⟨i, w, hw, rfl⟩ := Opens.mem_iSup.1 hz
    exact ⟨i, w, hw, rfl⟩
  have hO : O ≤ κ.1.domain := fun z hz => by
    obtain ⟨i, w, hw, rfl⟩ := hO' hz
    exact (LocalHom.mem_domain_comp.1 (hW i hw)).2
  have hx {i} (x : range (Y i).incl) : ((a i).germ.toFun x).1 = (α i).1.map ⟨x.1, (α i).2.1 x.2⟩ :=
    congrArg (fun g : Germ _ _ => (g.toFun x).1) (eα i)
  have hD (y) : D.incl y ∈ O := by
    obtain ⟨i, x, e⟩ := ha ⟨D.incl y, y, rfl⟩
    exact Opens.mem_iSup.2 ⟨i, ⟨x.1, (α i).2.1 x.2⟩, hYW i x.2,
      (hx x).symm.trans (congrArg Subtype.val e)⟩
  let κ' : LocalHom D.total Z.total := ⟨O, κ.1.map.comp (D.total.inclusion hO)⟩
  have hv (i) (w : (α i).1.domain) (hw : w.1 ∈ W i) (h : (α i).1.map w ∈ O) :
      κ'.map ⟨(α i).1.map w, h⟩ = (β i).1.map ⟨w.1, hW' i hw⟩ :=
    congrArg (fun k : Hom ((Y i).total.sub (W i)) Z.total => k ⟨w.1, hw⟩) (e i)
  choose hαc k hk using fun i => (hα i).2.1
  choose hβc l hl using fun i => (hβ i).2.1
  obtain ⟨g, hg⟩ := Z.isEmbedding_incl.exists_comp_eq (k := k) (f := κ'.map.comp (D.incl.lift hD))
    (fun t => by
      obtain ⟨i, ⟨_, x, rfl⟩, e⟩ := ha ⟨D.incl t, t, rfl⟩
      obtain ⟨U, hxU, hU⟩ := (hα i).exists_isOpenEmbeddingOn (hk i) x
      exact ⟨i, U, ⟨x, hxU, D.isEmbedding_incl.1.injective
        ((congrArg (fun k : Hom (Y i).core D.total => k x) (hk i)).symm.trans
          ((hx _).symm.trans (congrArg Subtype.val e)))⟩, hU⟩) fun i => ⟨l i, by
        have hi (y) : (Y i).incl y ∈ W i := hYW i ⟨y, rfl⟩
        have hκ' (y) : (α i).1.map.comp ((Y i).incl.lift (hαc i)) y ∈ κ.1.domain :=
          (LocalHom.mem_domain_comp.1 (hW i (hi y))).2
        have h₀ : (D.total.inclusion hO).comp ((D.incl.lift hD).comp (k i)) =
            ((α i).1.map.comp ((Y i).incl.lift (hαc i))).lift hκ' :=
          (congrArg (D.total.inclusion hO).comp (Hom.lift_comp _ _ _)).trans
            ((inclusion_comp_lift _ _ _).trans (Hom.lift_congr (hk i).symm _ _))
        refine (congrArg κ.1.map.comp h₀).trans ((LocalHom.comp_map_comp_lift κ.1 (α i).1 (Y i).incl
          (fun y => hW i (hi y)) (hαc i) hκ').symm.trans ?_)
        refine (congrArg _ (inclusion_comp_lift _ (hW i) hi)).symm.trans ?_
        refine (congrArg (Hom.comp · ((Y i).incl.lift hi)) (e i)).trans (Eq.trans ?_ (hl i))
        exact congrArg (β i).1.map.comp (inclusion_comp_lift _ (hW' i) hi)⟩
  have hm : IsMap f D Z κ' := by
    refine ⟨(hκ.restrict hO).isIsometry_sub, ⟨hD, g, hg⟩, ?_, ?_⟩
    · rintro _ ⟨⟨z, hz⟩, hzp, rfl⟩
      obtain ⟨i, w, hw, rfl⟩ := hO' hz
      exact (congrArg (· ∈ Z.plus) (hv i w hw hz)).mpr
        ((hβ i).2.2.1 ⟨⟨w.1, hW' i hw⟩, ((hα i).mem_side w).1 hzp, rfl⟩)
    · rintro _ ⟨⟨z, hz⟩, hzp, rfl⟩
      obtain ⟨i, w, hw, rfl⟩ := hO' hz
      exact (congrArg (· ∈ Z.minus) (hv i w hw hz)).mpr
        ((hβ i).2.2.2 ⟨⟨w.1, hW' i hw⟩, ((hα i).mem_side w).2 hzp, rfl⟩)
  exact ⟨⟨Quot.mk _ ⟨κ', hm.mapsTo⟩, _, rfl, hm⟩, Quot.sound ⟨O, le_rfl, hO, hm.mapsTo.1,
    congrArg κ.1.map.comp (inclusion_comp_inclusion le_rfl hO)⟩⟩

end LineObject

end Supermanifold

end
