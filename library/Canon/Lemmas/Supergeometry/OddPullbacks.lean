import Canon.Lemmas.Supergeometry.FibreProduct
import Canon.Lemmas.Supergeometry.OddBordisms
import Canon.Lemmas.Supergeometry.OddLocalFrames

/-!
# Pullbacks of bordisms of dimension `0|1`

## Main results

* `Supermanifold.EuclideanBordism.exists_pullback`: bordisms have pullbacks along all morphisms of
  parameters.
* `Supermanifold.EuclideanBordism.Hom.existsUnique_lift`: the source of a morphism of bordisms is
  the fibre product of its target with the parameters.
* `Supermanifold.EuclideanBordism.Hom.existsUnique_comp_eq`: morphisms of bordisms are cartesian.
-/

open TopologicalSpace Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] {M N R S T : Supermanifold.{u}}

namespace OddChart.IsOpenEmbedding

variable {p : Hom M S} {c : OddChart M} (hc : c.IsOpenEmbedding p)

include hc

/-- The fibre product over the domain of a chart. -/
theorem exists_isProductOn (f : Hom T S) :
    ∃ (O : Opens T.space) (b : Hom (oddLine (T.sub O)) M) (U : Opens (FibrePoints f p)),
      (∀ x, x ∈ U ↔ x.1.2 ∈ c.domain) ∧
        IsProductOn f p U ((T.incl O).comp (oddLineProj _)) b := by
  let O : Opens T.space := ⟨f ⁻¹' (p '' c.domain),
    (image_eq_range p (c.domain : Set M.space) ▸ hc.1.isOpen_range).preimage
      f.toContinuousMap.continuous⟩
  let a : Hom (oddLine (T.sub O)) T := (T.incl O).comp (oddLineProj _)
  obtain ⟨b, ⟨hb, hbp, hbθ⟩, -⟩ := hc.2 (oddLine (T.sub O)) (f.comp a) ⟨oddTheta ⊤, oddTheta_mem ⊤⟩
    fun t => t.2
  let U : Opens (FibrePoints f p) := Opens.comap ⟨fun x => x.1.2,
    continuous_snd.comp continuous_subtype_val⟩ c.domain
  have hr : range (toPoints hbp.symm) = U := Subset.antisymm (range_subset_iff.2 hb) fun x hx => by
    let t : O := ⟨x.1.1, x.1.2, hx, x.2.symm⟩
    have e : p (b t) = p x.1.2 :=
      (congrArg (fun k : Hom (oddLine (T.sub O)) S => k t) hbp).trans x.2
    exact ⟨t, Subtype.ext (Prod.ext rfl (congrArg Subtype.val
      (hc.1.injective (a₁ := ⟨b t, hb t⟩) (a₂ := ⟨x.1.2, hx⟩) e)))⟩
  refine ⟨O, b, U, fun _ => .rfl, hbp.symm, ⟨?_, hr ▸ U.2⟩, hr, fun R a' b' h hU => ?_⟩
  · exact .of_comp (toPoints hbp.symm).continuous (continuous_fst.comp continuous_subtype_val)
      O.isOpenEmbedding'.isEmbedding
  have hθ (g : Hom R (oddLine (T.sub O))) :
      c.value (b.comp g) (fun t => hb (g t)) = g.onGlobal (oddTheta ⊤) :=
    (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coord)
      (b.pullTo_comp_pullTo g (W := ⊤) (fun t _ => hb t) le_top)).symm.trans
        (congrArg g.onGlobal ((coord_pullback_eq_iff hb).1 hbθ))
  let l := a'.lift (U := O) fun t => ⟨b' t, hU t, congrArg (fun k : Hom R S => k t) h.symm⟩
  let η : (R.functions ⊤).oddPart := ⟨c.value b' hU, c.value_mem b' hU⟩
  let g := toOddLine l η
  have hg : a.comp g = a' :=
    (congrArg (T.incl O).comp (oddLineProj_comp_toOddLine l η)).trans (incl_comp_lift a' _)
  have hg' : b.comp g = b' := (hc.2 R (p.comp b') η fun t => ⟨b' t, hU t, rfl⟩).unique
    ⟨fun t => hb (g t), (congrArg (Hom.comp · g) hbp).trans ((congrArg f.comp hg).trans h),
      (coord_pullback_eq_iff _).2 ((hθ g).trans (toOddLine_onGlobal l η))⟩
    ⟨hU, rfl, (coord_pullback_eq_iff hU).2 rfl⟩
  refine ⟨g, ⟨hg, hg'⟩, fun g' ⟨h₁, h₂⟩ => oddLine_hom_ext (incl_comp_injective (h₁.trans hg.symm))
    ((hθ g').symm.trans (Eq.trans ?_ (hθ g)))⟩
  exact congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coord)
    (Hom.pullTo_congr (h₂.trans hg'.symm) _ _)

/-- The pullback of a chart is a chart of the pullback. -/
theorem of_isProductOn {f : Hom T S} {a : Hom N T} {b : Hom N M} (h : IsProductOn f p ⊤ a b) :
    (c.pullback b).IsOpenEmbedding a := by
  refine ⟨h.isOpenEmbedding_left hc.1, fun R k η hk => ?_⟩
  obtain ⟨g, ⟨hgc, hgp, hgη⟩, hg⟩ := hc.2 R (f.comp k) η fun t => by
    obtain ⟨x, hx, e⟩ := hk t
    exact ⟨b x, hx, (congrArg (fun k : Hom N S => k x) h.comm).symm.trans (congrArg f e)⟩
  obtain ⟨l, ⟨rfl, rfl⟩, -⟩ := h.existsUnique R k g hgp.symm fun _ => trivial
  exact ⟨l, ⟨hgc, rfl, hgη⟩, fun l' hl' => h.ext hl'.2.1 (hg (b.comp l') ⟨hl'.1,
    (congrArg (Hom.comp · l') h.comm).symm.trans (congrArg f.comp hl'.2.1), hl'.2.2⟩)⟩

end OddChart.IsOpenEmbedding

/-- Families of odd lines have pullbacks along all morphisms of parameters. -/
theorem OddFamily.exists_pullback (f : Hom T S) (Y : OddFamily S) : ∃ (Y' : OddFamily T)
    (φ : Isometry f Y' Y), IsProductOn f Y.proj ⊤ Y'.proj φ.map := by
  choose c hc hy using fun x : FibrePoints f Y.proj => Y.exists_chart x.1.2
  choose O b U hU h using fun x => (Y.isOpenEmbedding (c x) (hc x)).exists_isProductOn f
  let P : ProductAtlas f Y.proj T.evenDim (T.oddDim + 1) := ⟨fun x => oddLine (T.sub (O x)), _, b,
    U, h, fun x => (hU x x).2 (hy x), fun _ => rfl, fun _ => rfl⟩
  have hP := P.isProductOn_glued
  have key {c c' : OddChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas) (x)
      (hx : P.right x ∈ c.domain) (hx' : P.right x ∈ c'.domain) :
      (c.pullback P.right).IsometricAt P.left (c'.pullback P.right) x :=
    (Y.isometricAt c hc c' hc' _ hx hx').map hP.comm.symm
  let Y' : OddFamily T :=
    { total := P.glued
      proj := P.left
      atlas := (OddChart.pullback · P.right) '' Y.atlas
      isOpenEmbedding := by
        rintro _ ⟨c, hc, rfl⟩
        exact (Y.isOpenEmbedding c hc).of_isProductOn hP
      exists_chart := fun x => by
        obtain ⟨c, hc, hx⟩ := Y.exists_chart (P.right x)
        exact ⟨_, ⟨c, hc, rfl⟩, hx⟩
      isometricAt := by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ x hx hx'
        exact key hc hc' x hx hx' }
  refine ⟨Y', ⟨P.right, hP.comm.symm, ?_⟩, hP⟩
  rintro _ ⟨c, hc, rfl⟩ c' hc' x hx hx'
  exact key hc hc' x hx hx'

/-- Bordisms have pullbacks along all morphisms of parameters. -/
theorem EuclideanBordism.exists_pullback (f : Supermanifold.Hom T S) (B : EuclideanBordism I X S) :
    ∃ B' : EuclideanBordism I X T, Nonempty (Hom f B' B) := by
  obtain ⟨Y', φ, h⟩ := B.toOddFamily.exists_pullback f
  exact ⟨⟨Y', h.isProperMap B.isProperMap, B.toTarget.comp φ.map⟩,
    ⟨⟨φ, fun t y e => h.existsUnique_point t y e, rfl⟩⟩⟩

namespace EuclideanBordism.Hom

variable {f : Supermanifold.Hom T S} {B' : EuclideanBordism I X T} {B : EuclideanBordism I X S}
  (h : Hom f B' B)

include h

theorem proj_map (x : B'.total.space) : B.proj (h.map x) = f (B'.proj x) :=
  congrArg (fun k : Supermanifold.Hom B'.total S => k x) h.proj_comp

theorem ext_lift {m m' : Supermanifold.Hom R B'.total} (e : B'.proj.comp m = B'.proj.comp m')
    (e' : h.map.comp m = h.map.comp m') : m = m' := by
  have hp (r : R.space) : B'.proj (m r) = B'.proj (m' r) :=
    congrArg (fun k : Supermanifold.Hom R T => k r) e
  have hm (r : R.space) : m r = m' r := (h.existsUnique _ _ (h.proj_map (m' r))).unique
    ⟨hp r, congrArg (fun k : Supermanifold.Hom R B.total => k r) e'⟩ ⟨rfl, rfl⟩
  choose W hW hW' hW'' hu using fun r => h.toIsometry.exists_pullbackOn (m r)
  refine Hom.ext_of_cover (O := fun r => Opens.comap m.toContinuousMap (W r)) (fun r => ⟨r, hW r⟩)
    fun r => ?_
  let i := R.incl (Opens.comap m.toContinuousMap (W r))
  refine (hu r _ (B'.proj.comp (m'.comp i)) (h.map.comp (m'.comp i)) ?_ fun s => ?_).unique
    ⟨fun s => s.2, congrArg (Supermanifold.Hom.comp · i) e,
      congrArg (Supermanifold.Hom.comp · i) e'⟩
    ⟨fun s => (hm s.1 ▸ s.2 : m' s.1 ∈ W r), rfl, rfl⟩
  · exact (congrArg (Supermanifold.Hom.comp · (m'.comp i)) h.proj_comp).symm
  · exact ⟨m' s.1, (hm s.1 ▸ s.2 : m' s.1 ∈ W r), rfl, rfl⟩

/-- The source of a morphism of bordisms is the fibre product of its target with the parameters. -/
theorem existsUnique_lift {l : Supermanifold.Hom R T} {k : Supermanifold.Hom R B.total}
    (e : f.comp l = B.proj.comp k) :
    ∃! m : Supermanifold.Hom R B'.total, B'.proj.comp m = l ∧ h.map.comp m = k := by
  have hlk (r : R.space) : B.proj (k r) = f (l r) :=
    congrArg (fun k : Supermanifold.Hom R S => k r) e.symm
  choose x hx hx' using fun r => (h.existsUnique (l r) (k r) (hlk r)).exists
  choose W hW hc' hc hu using fun r => h.toIsometry.exists_pullbackOn (x r)
  choose c hc hW' using hc
  have hO (r : R.space) : IsOpen {s | l s ∈ B'.proj '' W r ∧ k s ∈ (c r).domain} :=
    ((B'.isLocalHomeomorph_proj.isOpenMap _ (W r).2).preimage l.toContinuousMap.continuous).inter
      ((c r).domain.2.preimage k.toContinuousMap.continuous)
  let O (r : R.space) : Opens R.space := ⟨_, hO r⟩
  have hrO (r : R.space) : r ∈ O r := ⟨⟨x r, hW r, hx r⟩, hx' r ▸ hW' r _ (hW r)⟩
  choose m hm hml hmk using fun r => (hu r (R.sub (O r)) (l.comp (R.incl (O r)))
    (k.comp (R.incl (O r))) (congrArg (Supermanifold.Hom.comp · (R.incl (O r))) e) fun s => by
      obtain ⟨y, hy, e⟩ := s.2.1
      have hp : B.proj (h.map y) = B.proj (k s.1) :=
        (h.proj_map y).trans ((congrArg f e).trans (hlk s.1).symm)
      exact ⟨y, hy, e, congrArg Subtype.val ((B.isOpenEmbedding _ (hc r)).1.injective
        (a₁ := ⟨_, hW' r y hy⟩) (a₂ := ⟨_, s.2.2⟩) hp)⟩).exists
  have hi r s : (R.incl (O r)).comp (R.inclusion (inf_le_left : O r ⊓ O s ≤ O r)) =
      (R.incl (O s)).comp (R.inclusion inf_le_right) :=
    (incl_comp_inclusion _).trans (incl_comp_inclusion _).symm
  obtain ⟨g, hg, -⟩ := existsUnique_hom_of_cover (fun r => ⟨r, hrO r⟩) m fun r s => h.ext_lift
    ((congrArg (Supermanifold.Hom.comp · _) (hml r)).trans ((congrArg l.comp (hi r s)).trans
      (congrArg (Supermanifold.Hom.comp · _) (hml s)).symm))
    ((congrArg (Supermanifold.Hom.comp · _) (hmk r)).trans ((congrArg k.comp (hi r s)).trans
      (congrArg (Supermanifold.Hom.comp · _) (hmk s)).symm))
  have h₁ : B'.proj.comp g = l := Supermanifold.Hom.ext_of_cover (fun r => ⟨r, hrO r⟩) fun r =>
    (congrArg B'.proj.comp (hg r)).trans (hml r)
  have h₂ : h.map.comp g = k := Supermanifold.Hom.ext_of_cover (fun r => ⟨r, hrO r⟩) fun r =>
    (congrArg h.map.comp (hg r)).trans (hmk r)
  exact ⟨g, ⟨h₁, h₂⟩, fun g' hg' => h.ext_lift (hg'.1.trans h₁.symm) (hg'.2.trans h₂.symm)⟩

/-- Morphisms of bordisms are cartesian: a morphism over `f ∘ g` with the same target comes from
exactly one morphism over `g`. -/
theorem existsUnique_comp_eq {g : Supermanifold.Hom R T} {B'' : EuclideanBordism I X R}
    (k : Hom (f.comp g) B'' B) : ∃! m : Hom g B'' B', h.comp m = k := by
  obtain ⟨w, ⟨hw, hwk⟩, hu⟩ := h.existsUnique_lift (l := g.comp B''.proj) k.proj_comp.symm
  have hk (x : B''.total.space) : h.map (w x) = k.map x :=
    congrArg (fun k : Supermanifold.Hom B''.total B.total => k x) hwk
  have hp (x : B''.total.space) : B'.proj (w x) = g (B''.proj x) :=
    congrArg (fun k : Supermanifold.Hom B''.total T => k x) hw
  let m : Hom g B'' B' :=
    { map := w
      proj_comp := hw
      isometricAt := fun c'' hc'' c' hc' y hy hy' => by
        obtain ⟨c, hc, hyc⟩ := B.exists_chart (k.map y)
        have h₁ := (h.isometricAt c' hc' c hc (w y) hy' ((hk y).symm ▸ hyc)).map (f := g) hw
        have h₂ := k.isometricAt c'' hc'' c hc y hy hyc
        refine h₂.trans (OddChart.IsometricAt.symm ?_)
        exact (congrArg (fun k => (c'.pullback w).IsometricAt B''.proj (c.pullback k) y) hwk).mp h₁
      existsUnique := fun r x hx => by
        obtain ⟨y, ⟨hy, hyx⟩, hyu⟩ := k.existsUnique r (h.map x)
          ((h.proj_map x).trans (congrArg f hx))
        refine ⟨y, ⟨hy, (h.existsUnique _ _ (h.proj_map x)).unique
          ⟨(hp y).trans ((congrArg g hy).trans hx.symm), (hk y).trans hyx⟩ ⟨rfl, rfl⟩⟩,
            fun z hz => ?_⟩
        exact hyu z ⟨hz.1, (hk z).symm.trans (congrArg h.map hz.2)⟩
      toTarget_comp := (congrArg (SheafMap.comp · w) h.toTarget_comp).symm.trans
        ((congrArg B.toTarget.comp hwk).trans k.toTarget_comp) }
  exact ⟨m, Hom.ext hwk, fun m' hm' => Hom.ext (hu m'.map
    ⟨m'.proj_comp, congrArg (fun k : Hom (f.comp g) B'' B => k.map) hm'⟩)⟩

end EuclideanBordism.Hom

end Supermanifold

end
