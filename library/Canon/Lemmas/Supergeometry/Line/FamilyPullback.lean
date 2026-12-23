import Canon.Lemmas.Supergeometry.FibreProduct
import Canon.Lemmas.Supergeometry.FromDomain
import Canon.Lemmas.Supergeometry.Line.Domain
import Canon.Lemmas.Supergeometry.LineLocalIsometry

/-!
# Pullbacks of families of super Euclidean lines

## Main results

* `Supermanifold.LineFamily.exists_pullback`: a family of dimension `1|1` over `S` has a pullback
  along every morphism to `S`, the fibre product with the pullbacks of the charts.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LinePoint)

variable {M N S' S : Supermanifold.{0}}

namespace LineChart.IsOpenEmbedding

variable {p : Hom M S} {c : LineChart M} (hc : c.IsOpenEmbedding p)

include hc

/-- Over the domain of a chart of the parameters the domain of a chart has a pullback. -/
theorem exists_isProductOn (f : Hom S' S) (s : S'.space) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin (S'.evenDim + 1))))
      (a : Hom (superDomain (S'.evenDim + 1) (S'.oddDim + 1) V) S')
      (b : Hom (superDomain (S'.evenDim + 1) (S'.oddDim + 1) V) M) (U : Opens (FibrePoints f p)),
        (∀ x, x ∈ U ↔ x.1.1 ∈ S'.chartDomain s ∧ x.1.2 ∈ c.domain) ∧ IsProductOn f p U a b := by
  let t := S'.fromDomain s
  have ht := S'.isOpenEmbeddingOn_fromDomain s
  let W := S'.chartImage s
  let O : Opens (W × ℝ) := ⟨{x | (f (t x.1), x.2) ∈ range (c.position p)},
    hc.1.isOpen_range.preimage ((f.toContinuousMap.continuous.comp
      (t.toContinuousMap.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  let V : Opens (EuclideanSpace ℝ (Fin (S'.evenDim + 1))) :=
    ⟨{x | ∃ y ∈ O, (y.1.1, y.2) = initialLast S'.evenDim x},
      ((W.2.isOpenEmbedding_subtypeVal.prodMap .id).isOpenMap _ O.2).preimage
        (initialLast S'.evenDim).continuous⟩
  have hV : ∀ x ∈ V, initial x ∈ W := by
    rintro x ⟨y, -, e⟩
    have h : y.1.1 = initial x := congrArg Prod.fst e
    exact h ▸ y.1.2
  have hO (x : V) : (f (t (domainProj S'.oddDim hV x)), x.1 (Fin.last _)) ∈
      range (c.position p) := by
    obtain ⟨y, hy, e⟩ := x.2
    have h : y = (domainProj S'.oddDim hV x, x.1 (Fin.last _)) := Prod.ext (Subtype.ext
      ((congrArg Prod.fst e : y.1.1 = initial x.1).trans (domainProj_apply hV x).symm))
        (congrArg Prod.snd e : y.2 = x.1 (Fin.last _))
    exact (congrArg (· ∈ O) h).mp hy
  let a := t.comp (domainProj S'.oddDim hV)
  obtain ⟨b, ⟨hbc, hbp, hbz⟩, -⟩ := hc.2 _ (f.comp a) (domainChart S'.oddDim V).coords fun x =>
    (congrArg (fun r => (f (a x.1), r) ∈ range (c.position p))
      (evalAt_evenCoordinate x (Fin.last _))).mpr (hO x.1)
  let U : Opens (FibrePoints f p) := ⟨{x | x.1.1 ∈ S'.chartDomain s ∧ x.1.2 ∈ c.domain},
    ((S'.chartDomain s).2.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (c.domain.2.preimage (continuous_snd.comp continuous_subtype_val))⟩
  have hz := (coords_pullback_eq_iff hbc).1 hbz
  have hbt (x : V) : M.evalAt ⟨b x, hbc x⟩ c.coords.time = x.1 (Fin.last _) := by
    let x' : (⊤ : Opens V) := ⟨x, trivial⟩
    refine (b.evalAt_pullTo (W := ⊤) (fun _ _ => hbc _) c.coords.time x').symm.trans ?_
    exact (congrArg (fun m => (superDomain _ _ V).evalAt x' (LinePoint.time m)) hz).trans
      (evalAt_evenCoordinate x' (Fin.last _))
  let e (x : V) : U := ⟨toPoints hbp.symm x, (S'.range_fromDomain s).subset ⟨_, rfl⟩, hbc x⟩
  let h (y : U) : S'.space × ℝ := (y.1.1.1, M.evalAt ⟨y.1.1.2, y.2.2⟩ c.coords.time)
  have hh : Continuous h := by
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk ?_
    exact (continuous_evalAt c.coords.time).comp ((continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun y : U => y.2.2)
  have he : IsEmbedding e := by
    refine .of_comp ((toPoints hbp.symm).continuous.subtype_mk _) hh ?_
    have := (ht.isOpenEmbedding.prodMap (.id (X := ℝ))).comp
      (isOpenEmbedding_domainProj (q := S'.oddDim) hV)
    refine (congrArg IsEmbedding (funext fun x => ?_)).mp this.isEmbedding
    exact Prod.ext rfl (hbt x).symm
  have hx (w : W) (m : c.domain) (hf : f (t w) = p m) : ∃ x : V,
      domainProj S'.oddDim hV x = w ∧ x.1 (Fin.last _) = M.evalAt m c.coords.time := by
    let r := M.evalAt m c.coords.time
    have h : initialLast _ ((initialLast _).symm (w.1, r)) = (w.1, r) :=
      (initialLast _).apply_symm_apply _
    refine ⟨⟨(initialLast _).symm (w.1, r), (w, r), ⟨m, Prod.ext hf.symm rfl⟩, h.symm⟩, ?_, ?_⟩
    exacts [Subtype.ext ((domainProj_apply hV _).trans (congrArg Prod.fst h)), congrArg Prod.snd h]
  have hs : Function.Surjective e := by
    rintro ⟨⟨⟨s', m⟩, hf⟩, hs', hm⟩
    obtain ⟨w, rfl⟩ := (S'.range_fromDomain s).superset hs'
    obtain ⟨x, rfl, h⟩ := hx w ⟨m, hm⟩ hf
    refine ⟨x, Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val
      (hc.1.injective (a₁ := ⟨b x, hbc x⟩) (a₂ := ⟨m, hm⟩) (Prod.ext ?_ ((hbt x).trans h))))))⟩
    exact (congrArg (fun k : Hom _ S => k x) hbp).trans hf
  refine ⟨V, a, b, U, fun _ => .rfl, hbp.symm, ?_, ?_, ?_⟩
  · exact U.isOpenEmbedding'.comp ⟨he, by rw [hs.range_eq]; exact isOpen_univ⟩
  · exact (range_comp Subtype.val e).trans (by rw [hs.range_eq, image_univ, Subtype.range_coe])
  intro T a' b' hab hU
  have hb' (r) : b' r ∈ c.domain := (hU r).2
  obtain ⟨α, ⟨-, rfl⟩, -⟩ := ht.2 T a' fun r => by
    obtain ⟨w, hw⟩ := (S'.range_fromDomain s).superset (hU r).1
    exact ⟨w, trivial, hw⟩
  let m : LinePoint (T.functions ⊤) := c.coords.map (b'.pullTo fun r _ => hb' r)
  have hg (g : Hom T (superDomain _ _ V)) :
      c.coords.map ((b.comp g).pullTo (W := ⊤) fun r _ => hbc (g r)) =
        (domainChart S'.oddDim V).coords.map g.onGlobal := by
    have h := b.pullTo_comp_pullTo g (V := c.domain) (W := ⊤) (W' := ⊤) (fun r _ => hbc r) le_top
    exact (congrArg (LinePoint.map · c.coords) h).symm.trans
      (congrArg (LinePoint.map g.onGlobal) hz)
  refine (existsUnique_congr fun g => ⟨?_, ?_⟩).1 (existsUnique_hom_domainProj hV α m ?_)
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨congrArg t.comp h₁, hc.hom_ext (fun r => hbc (g r)) hb' ?_ ?_⟩
    · exact (congrArg (Hom.comp · g) hbp).trans
        ((congrArg (fun k => f.comp (t.comp k)) h₁).trans hab)
    · exact (hg g).trans (LinePoint.ext h₂ h₃)
  · rintro ⟨h₁, rfl⟩
    exact ⟨ht.hom_ext (fun _ => trivial) (fun _ => trivial) h₁, congrArg LinePoint.time (hg g).symm,
      congrArg LinePoint.odd (hg g).symm⟩
  · intro r
    obtain ⟨x, h, h'⟩ := hx (α r.1) ⟨b' r.1, hb' r.1⟩ (congrArg (fun k : Hom T S => k r.1) hab)
    exact ⟨x, h, h'.trans (b'.evalAt_pullTo _ _ r).symm⟩

/-- The pullback of a chart is a chart of the pullback. -/
theorem of_isProductOn {f : Hom S' S} {a : Hom N S'} {b : Hom N M} (h : IsProductOn f p ⊤ a b) :
    (c.pullback b).IsOpenEmbedding a := by
  have hp (x : N.space) : f (a x) = p (b x) := congrArg (fun k : Hom N S => k x) h.comm
  have ht (y : (c.pullback b).domain) : N.evalAt y (c.pullback b).coords.time =
      M.evalAt ⟨b y.1, y.2⟩ c.coords.time := evalAt_pullback b c.coords.time y
  refine ⟨⟨?_, ?_⟩, fun T k m hk => ?_⟩
  · let j (y : (c.pullback b).domain) : S'.space × c.domain := (a y.1, ⟨b y.1, y.2⟩)
    have ha : Continuous fun y : (c.pullback b).domain => a y.1 :=
      a.toContinuousMap.continuous.comp continuous_subtype_val
    have hj : IsEmbedding j := by
      refine .of_comp
        (ha.prodMk ((b.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _))
        (continuous_id.prodMap continuous_subtype_val) ?_
      exact (IsEmbedding.subtypeVal.comp h.isOpenEmbedding.isEmbedding).comp .subtypeVal
    refine .of_comp (ha.prodMk (continuous_evalAt _))
      (g := fun x : S'.space × ℝ => (x.1, (f x.1, x.2))) (continuous_fst.prodMk
        ((f.toContinuousMap.continuous.comp continuous_fst).prodMk continuous_snd)) ?_
    refine (congrArg IsEmbedding (funext fun y => ?_)).mp
      ((IsEmbedding.id.prodMap hc.1.isEmbedding).comp hj)
    exact Prod.ext rfl (Prod.ext (hp y.1).symm (ht y).symm)
  · refine (congrArg IsOpen (Subset.antisymm ?_ ?_)).mp (hc.1.isOpen_range.preimage
      (f := fun x : S'.space × ℝ => (f x.1, x.2))
        ((f.toContinuousMap.continuous.comp continuous_fst).prodMk continuous_snd))
    · rintro ⟨s, r⟩ ⟨m, hm⟩
      obtain ⟨y, ⟨rfl, hy⟩, -⟩ := h.existsUnique_point s m.1 (congrArg Prod.fst hm)
      refine ⟨⟨y, (congrArg (· ∈ c.domain) hy).mpr m.2⟩, Prod.ext rfl ((ht _).trans ?_)⟩
      exact (congrArg (fun m : c.domain => M.evalAt m c.coords.time) (Subtype.ext hy)).trans
        (congrArg Prod.snd hm)
    · rintro _ ⟨y, rfl⟩
      exact ⟨⟨b y.1, y.2⟩, Prod.ext (hp y.1).symm (ht y).symm⟩
  · obtain ⟨g, ⟨hgc, hgp, hgz⟩, hg⟩ := hc.2 T (f.comp k) m fun t => by
      obtain ⟨y, hy⟩ := hk t
      exact ⟨⟨b y.1, y.2⟩, Prod.ext ((hp y.1).symm.trans (congrArg (fun x => f x.1) hy))
        ((ht y).symm.trans (congrArg Prod.snd hy))⟩
    obtain ⟨l, ⟨rfl, rfl⟩, -⟩ := h.existsUnique T k g hgp.symm fun _ => trivial
    exact ⟨l, ⟨hgc, rfl, hgz⟩, fun l' hl' => h.ext hl'.2.1 (hg (b.comp l') ⟨hl'.1,
      (congrArg (Hom.comp · l') h.comm).symm.trans (congrArg f.comp hl'.2.1), hl'.2.2⟩)⟩

end LineChart.IsOpenEmbedding

/-- **Families of super Euclidean lines have pullbacks** along all morphisms of parameters. -/
theorem LineFamily.exists_pullback (f : Hom S' S) (Y : LineFamily S) : ∃ (Y' : LineFamily S')
    (φ : Isometry f Y' Y), IsProductOn f Y.proj ⊤ Y'.proj φ.map ∧
      Y'.atlas = (LineChart.pullback · φ.map) '' Y.atlas := by
  choose c hc hy using Y.exists_chart
  choose V a b U hU h using fun x : FibrePoints f Y.proj =>
    (Y.isOpenEmbedding (c x.1.2) (hc x.1.2)).exists_isProductOn f x.1.1
  let P : ProductAtlas f Y.proj (S'.evenDim + 1) (S'.oddDim + 1) :=
    ⟨fun x => superDomain _ _ (V x), a, b, U, h, fun x => (hU x x).2 ⟨S'.mem_chartDomain _, hy _⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hP := P.isProductOn_glued
  have key {c c' : LineChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas) (x)
      (hx : P.right x ∈ c.domain) (hx' : P.right x ∈ c'.domain) :
      (c.pullback P.right).IsometricAt P.left (c'.pullback P.right) x :=
    (Y.isometricAt c hc c' hc' _ hx hx').map hP.comm.symm
  let Y' : LineFamily S' :=
    { total := P.glued
      proj := P.left
      atlas := (LineChart.pullback · P.right) '' Y.atlas
      isOpenEmbedding := by
        rintro _ ⟨c, hc, rfl⟩
        exact (Y.isOpenEmbedding c hc).of_isProductOn hP
      exists_chart := fun x => by
        obtain ⟨c, hc, hx⟩ := Y.exists_chart (P.right x)
        exact ⟨_, ⟨c, hc, rfl⟩, hx⟩
      isometricAt := by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ x hx hx'
        exact key hc hc' x hx hx' }
  refine ⟨Y', ⟨P.right, hP.comm.symm, ?_⟩, hP, rfl⟩
  rintro _ ⟨c, hc, rfl⟩ c' hc' x hx hx'
  exact key hc hc' x hx hx'

end Supermanifold

end
