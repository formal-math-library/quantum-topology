import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallSphere
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BandCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BodyCut
import Canon.Other.Proofs.Lemmas.Topology.SmallLoopsInherit

/-!
# Cutting along the middles of the slabs

A piece of the outer colour cut along the middle rims maps to the piece of the body cut along the
middle discs. When the colour reaches each face along one arc of the rim, this map of trees has
no folds, so a path of the outer colour between points of the balls that is homotopic in the body
to one in the balls moves into the outer colour of the balls.

## Main results

* `Canon.Carving.IsFaceUniqueIn.exists_path_outer_balls`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The disc. -/
private abbrev Disc : Type := closedBall (0 : E2) 1

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] (K : Carving W)

variable {K}

/-- When the outer colour reaches each face along one arc of the rim, a path in it between points
of the balls homotopic in the body to one in the balls moves into the outer colour of the balls. -/
theorem IsFaceUniqueIn.exists_path_outer_balls [CompactSpace W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) (hface : K.IsFaceUniqueIn K.outer)
    (ht : K.IsTransverse) {x y : W} (hx : x ∈ K.outer) (hy : y ∈ K.outer) (hxb : x ∈ K.balls)
    (hyb : y ∈ K.balls) (α β : Path (⟨x, hx.2⟩ : K.body) ⟨y, hy.2⟩)
    (hα : ∀ t, (α t : W) ∈ K.outer) (hβ : ∀ t, (β t : W) ∈ K.balls) 
    (h : α.Homotopic β) :
    ∃ γ : Path x y, ∀ t, γ t ∈ K.outer ∩ K.balls := by
  have := K.slabsInBody.isCompact
  have : CompactSpace K.body := isCompact_iff_compactSpace.1 K.slabsInBody.isCompact
  have hlpcB : LocallyPathConnectedSpace K.body :=
    K.slabsInBody.isManifold.locallyPathConnectedSpace
  have hlocB : ∀ z : K.body, ∃ N ∈ 𝓝 z, ∀ (a : K.body) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun z =>
    letI : ChartedSpace (EuclideanHalfSpace 3) K.body := K.slabsInBody.isManifold.atlas
    exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) z
  -- the outer colour, a retract of the boundary off the middle of the band
  obtain ⟨ro, hro, hrb, -⟩ := K.exists_pushOut_body
  let U : Set (manifoldBoundary 3 W) := Subtype.val ⁻¹' K.coreCut.surfaceᶜ
  have hU : IsOpen U :=
    K.coreCut.isCompact.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hUc : HasPlaneCharts U := fun z => by
    obtain ⟨ψ, hψ⟩ := DehnLemma.hasPlaneCharts_manifoldBoundary hW z.1
    have : Nonempty U := ⟨z⟩
    exact ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.trans ψ, by simpa using hψ⟩
  have := hUc.locallyPathConnectedSpace
  let jU : C(K.outer, U) := ⟨fun z => ⟨⟨z.1, z.2.1⟩, K.body_subset_compl z.2.2⟩,
    by fun_prop⟩
  let rU : C(U, K.outer) := ⟨fun z => ⟨(ro ⟨z.1.1, z.2⟩ : W), hrb ⟨z.1.1, z.2⟩ z.1.2⟩,
    by fun_prop⟩
  have hrj : ∀ z, rU (jU z) = z := fun z => Subtype.ext (hro _ z.2.2)
  have := locallyPathConnectedSpace_of_retraction jU rU hrj
  have hlocO := exists_nhds_loops_nullhomotopic_of_retraction hUc.exists_nhds_loops_nullhomotopic
    jU rU hrj
  have : CompactSpace K.outer := isCompact_iff_compactSpace.1 K.isClosed_outer.isCompact
  let xb : K.body := ⟨x, hx.2⟩
  let xo : K.outer := ⟨x, hx⟩
  let M := connectedComponent xb
  let Y := connectedComponent xo
  have : LocallyPathConnectedSpace M := isOpen_connectedComponent.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Y := isOpen_connectedComponent.locallyPathConnectedSpace
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let incl : C(K.outer, K.body) := ⟨fun z => ⟨z.1, z.2.2⟩, by fun_prop⟩
  let f : C(Y, M) := ⟨fun z => ⟨incl z.1, incl.continuous.mapsTo_connectedComponent xo z.2⟩,
    by fun_prop⟩
  let AM := K.pieceDiscs xb
  let kM := K.pieceBand xb
  have hkM : IsEmbedding kM := K.isEmbedding_pieceBand xb
  let C := K.bodyCut xb
  -- the middle rims of the component of the colour
  let AY : Set (Fin K.numSlabs × Disc) := {iw | ‖(iw.2 : E2)‖ = 1} ∩
    (fun iw => (K.slabBand (iw, bandMiddle) : W)) ⁻¹' (Subtype.val '' Y)
  have hAYc : CompactSpace AY := isCompact_iff_compactSpace.1
    ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed.preimage
        (continuous_subtype_val.comp (K.continuous_slabBand.comp (by fun_prop))))).isCompact
  have hslabO : ∀ iw : Fin K.numSlabs × Disc, ‖(iw.2 : E2)‖ = 1 →
      ∀ t t', K.slab iw.1 (iw.2, t) ∈ K.outer → K.slab iw.1 (iw.2, t') ∈ K.outer :=
    fun iw h1 t t' ho =>
    (ht.slab_mem_colour_iff (.inl rfl) iw.1 iw.2 t t').1 ho
  have hfibre : ∀ (iw : Fin K.numSlabs × Disc) (t t' : Icc (-1 : ℝ) 1), ‖(iw.2 : E2)‖ = 1 →
      ∀ ho : K.slab iw.1 (iw.2, t) ∈ K.outer, (⟨_, ho⟩ : K.outer) ∈ Y →
        ∃ ho' : K.slab iw.1 (iw.2, t') ∈ K.outer, (⟨_, ho'⟩ : K.outer) ∈ Y :=
    fun iw t t' h1 ho hY => by
    refine ⟨hslabO iw h1 t t' ho, ?_⟩
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    let g : Icc (-1 : ℝ) 1 → K.outer := fun r => ⟨_, hslabO iw h1 t r ho⟩
    have hg : Continuous g := ((K.slabsInBody.isEmbedding iw.1).continuous.comp
      (by fun_prop)).subtype_mk _
    have h2 := (isPreconnected_range hg).subset_connectedComponent (mem_range_self t)
      (mem_range_self t')
    rwa [← connectedComponent_eq hY] at h2
  have hmemAY : ∀ {i : Fin K.numSlabs} {w : Disc}, ‖(w : E2)‖ = 1 →
      ∀ ho : K.slab i (w, bandMiddle) ∈ K.outer, (⟨_, ho⟩ : K.outer) ∈ Y → (i, w) ∈ AY :=
    fun h1 _ hY => ⟨h1, _, hY, rfl⟩
  have hAYmem : ∀ (iw : AY) (t : Icc (-1 : ℝ) 1),
      ∃ ho : K.slab iw.1.1 (iw.1.2, t) ∈ K.outer, (⟨_, ho⟩ : K.outer) ∈ Y := fun iw t => by
    obtain ⟨z, hz, he⟩ := iw.2.2
    obtain ⟨zv, hzv⟩ := z
    change zv = _ at he
    subst he
    exact hfibre iw.1 bandMiddle t iw.2.1 hzv hz
  let kY : AY × Icc (-1 : ℝ) 1 → Y := fun q =>
    ⟨⟨_, (hAYmem q.1 q.2).1⟩, (hAYmem q.1 q.2).2⟩
  have hkY : IsEmbedding kY := by
    have he : IsEmbedding fun q : AY × Icc (-1 : ℝ) 1 =>
        (K.slabBand (q.1, q.2) : W) :=
      IsEmbedding.subtypeVal.comp
        (K.isEmbedding_slabBand.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
    exact IsEmbedding.of_comp ((he.continuous.subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) he
  have hkYo : IsOpen (kY '' {q | |(q.2 : ℝ)| < 1}) := by
    convert K.isOpen_slabBand_inside.preimage
      (incl.continuous.comp (continuous_subtype_val (p := (· ∈ Y)))) using 1
    ext z
    refine ⟨?_, fun ⟨⟨⟨i, w⟩, t⟩, htt, he⟩ => ?_⟩
    · rintro ⟨⟨iw, t⟩, htt, rfl⟩
      exact ⟨(iw.1, t), htt, rfl⟩
    · have hzv : K.slab i (w, t) = (z.1 : W) := congrArg Subtype.val he
      have ho : K.slab i (w, t) ∈ K.outer := (congrArg (· ∈ K.outer) hzv).mpr z.1.2
      have h1 : ‖(w : E2)‖ = 1 := (K.slabsInBody.mem_iff i (w, t)).1 (.inl ho)
      obtain ⟨ho', hY'⟩ := hfibre (i, w) t bandMiddle h1 ho
        ((congrArg (· ∈ Y) (Subtype.ext hzv : (⟨_, ho⟩ : K.outer) = z.1)).mpr z.2)
      exact ⟨(⟨(i, w), hmemAY h1 ho' hY'⟩, t), htt, Subtype.ext (Subtype.ext hzv)⟩
  let D := TwoSidedCut.ofBand hkY hkYo
  have hS : MapsTo f D.surface C.surface := by
    rintro _ ⟨iw, rfl⟩
    exact ⟨⟨iw.1, (f (kY (iw, bandMiddle))).2⟩, Subtype.ext rfl⟩
  have hc : MapsTo f D.surfaceᶜ C.surfaceᶜ := by
    rintro z hz ⟨⟨⟨i, w⟩, hiw⟩, he⟩
    have hzv : K.slab i (w, bandMiddle) = (z.1 : W) :=
      congrArg (fun v : M => (v.1 : W)) he
    have ho : K.slab i (w, bandMiddle) ∈ K.outer := (congrArg (· ∈ K.outer) hzv).mpr z.1.2
    refine hz ⟨⟨(i, w), hmemAY ((K.slabsInBody.mem_iff i (w, bandMiddle)).1 (.inl ho)) ho
      ((congrArg (· ∈ Y) (Subtype.ext hzv : (⟨_, ho⟩ : K.outer) = z.1)).mpr z.2)⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hzv)
  have hcol : ∀ (z : D.surface) t, f (D.collar (z, t)) = C.collar (⟨f z, hS z.2⟩, t) := by
    rintro ⟨_, iw, rfl⟩ t
    exact (congrArg f (TwoSidedCut.collar_ofBand hkY hkYo (a := iw) ⟨iw, rfl⟩ t)).trans
      (K.bodyCut_collar xb ⟨iw.1, (f (kY (iw, bandMiddle))).2⟩ t).symm
  let ιY : C(Y, W) := ⟨fun z => (z.1 : W), by fun_prop⟩
  let ιM : C(M, W) := ⟨fun z => (z.1 : W), by fun_prop⟩
  let jM : C(M, K.body) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιM : ∀ (a b : M), Injective fun γ : Quotient a b => γ.map ιM := fun a b => by
    intro γ γ' he
    refine (bijective_quotient_map_of_isClopen_range (j := jM) IsEmbedding.subtypeVal
      ((Subtype.range_coe (s := M)).symm ▸
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩) a b).1 ?_
    induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
    induction γ' using Path.Homotopic.Quotient.ind with | mk c' => ?_
    exact Path.Homotopic.Quotient.eq.2 (K.homotopic_body hW (c.map jM.continuous)
      (c'.map jM.continuous) (Path.Homotopic.Quotient.exact he))
  let A : Set W := ιY '' D.surfaceᶜ
  have hA : MapsTo ιY D.surfaceᶜ A := fun z hz => ⟨z, hz, rfl⟩
  let x₀ : Y := ⟨xo, mem_connectedComponent⟩
  let q : Piece x₀ D.surfaceᶜ → Piece (ιY x₀) A := Piece.map ιY hA
  have hlift : ∀ {a b : Y} (η : Path (ιY a) (ιY b)), (∀ t, η t ∈ A) →
      ∃ η' : Path (f a) (f b), (∀ t, η' t ∈ C.surfaceᶜ) ∧ η'.map ιM.continuous = η :=
    fun {a b} η hη => by
    have hb' : ∀ t, η t ∈ K.body := fun t => by
      obtain ⟨z, -, hz⟩ := hη t
      exact (congrArg (· ∈ K.body) hz).mp z.1.2.2
    have hM' : ∀ t, (⟨η t, hb' t⟩ : K.body) ∈ M := fun t => by
      obtain ⟨z, -, hz⟩ := hη t
      exact (congrArg (· ∈ M) (Subtype.ext hz : (f z).1 = ⟨η t, hb' t⟩)).mp (f z).2
    refine ⟨⟨⟨fun t => ⟨⟨η t, hb' t⟩, hM' t⟩, 
        (η.continuous.subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext η.source), Subtype.ext (Subtype.ext η.target)⟩,
      fun t => ?_, Path.ext rfl⟩
    obtain ⟨z, hz, he⟩ := hη t
    exact (congrArg (· ∈ C.surfaceᶜ) (Subtype.ext (Subtype.ext he) : f z = _)).mp (hc hz)
  have hq : ∀ u v, q u = q v → Piece.map f hc u = Piece.map f hc v := fun u v huv => by
    obtain ⟨a, ha, p, rfl⟩ := u.exists_of
    obtain ⟨b, hb, p', rfl⟩ := v.exists_of
    simp only [q, Piece.map_of, Piece.of_eq_of_iff] at huv
    obtain ⟨η, hη, he⟩ := huv
    obtain ⟨η', hη', hηe⟩ := hlift η hη
    rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff]
    refine ⟨η', hη', hιM _ _ ?_⟩
    show (p'.map f).map ιM = ((p.map f).trans (qmk η')).map ιM
    rw [quotient_map_trans, ← Path.Homotopic.Quotient.map_comp,
      ← Path.Homotopic.Quotient.map_comp,
      ← Path.Homotopic.Quotient.mk_map, hηe]
    exact he
  have hmemD : ∀ iw, kY (iw, bandMiddle) ∈ D.surface := fun iw => ⟨iw, rfl⟩
  -- every piece of the rims has a point which is no crossing
  have hrep : ∀ e : Piece x₀ D.surface, ∃ iw : AY, iw.1.2 ∉ K.crossings iw.1.1 ∧
      ∃ p : Quotient x₀ (kY (iw, bandMiddle)), Piece.of (hmemD iw) p = e := fun e => by
    obtain ⟨_, ⟨⟨⟨i, u⟩, hiu⟩, rfl⟩, p, rfl⟩ := e.exists_of
    obtain ⟨v, a, hv, ha1, hao⟩ := ht.exists_noncrossing_mem_colour (.inl rfl) i hiu.1
      (hAYmem ⟨_, hiu⟩ bandMiddle).1
    have haY : ∀ s, (⟨_, hao s⟩ : K.outer) ∈ Y := fun s => by
      let g : I → K.outer := fun r => ⟨_, hao r⟩
      have hg : Continuous g := ((K.slabsInBody.isEmbedding i).continuous.comp
        (by fun_prop)).subtype_mk _
      have h2 := (isPreconnected_range hg).subset_connectedComponent (mem_range_self (0 : I))
        (mem_range_self s)
      rwa [show g 0 = ⟨_, (hAYmem ⟨_, hiu⟩ bandMiddle).1⟩ from Subtype.ext (by simp [g]),
        ← connectedComponent_eq (hAYmem ⟨_, hiu⟩ bandMiddle).2] at h2
    have hav : (i, v) ∈ AY := a.target ▸ hmemAY (ha1 1) (hao 1) (haY 1)
    let b : Path (kY (⟨(i, u), hiu⟩, bandMiddle)) (kY (⟨(i, v), hav⟩, bandMiddle)) :=
      { toFun := fun s => kY (⟨(i, a s), hmemAY (ha1 s) (hao s) (haY s)⟩, bandMiddle)
        continuous_toFun := hkY.continuous.comp (((continuous_const.prodMk a.continuous).subtype_mk
          _).prodMk continuous_const)
        source' := by simp
        target' := by simp }
    exact ⟨⟨(i, v), hav⟩, hv, p.trans (qmk b),
      Piece.of_trans _ _ p b fun s => hmemD _⟩
  have hfold : ∀ e e' : Piece x₀ D.surface, Piece.map f hS e = Piece.map f hS e' →
      q (D.minus e) = q (D.minus e') ∨ q (D.plus e) = q (D.plus e') →
        q (D.minus e) = q (D.minus e') ∧ q (D.plus e) = q (D.plus e') := by
    intro e e' he hor
    obtain ⟨⟨⟨i, u⟩, hu⟩, hux, p, rfl⟩ := hrep e
    obtain ⟨⟨⟨j, v⟩, hv⟩, hvx, p', rfl⟩ := hrep e'
    rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at he
    obtain ⟨ω, hω, hpω⟩ := he
    -- the path in the middle discs stays in one of them
    let coord : C(C.surface, Fin K.numSlabs × Disc) :=
      ⟨fun z => ((hkM.comp (isEmbedding_prodMkLeft bandMiddle)).toHomeomorph.symm z).1,
        continuous_subtype_val.comp (Homeomorph.continuous _)⟩
    have hcoord : ∀ (iw : AM) (h : kM (iw, bandMiddle) ∈ C.surface),
        coord ⟨_, h⟩ = iw.1 := fun iw h => congrArg Subtype.val
      ((hkM.comp (isEmbedding_prodMkLeft bandMiddle)).toHomeomorph.symm_apply_apply iw)
    let ω' : I → C.surface := fun t => ⟨ω t, hω t⟩
    have hω'c : Continuous ω' := ω.continuous.subtype_mk _
    have h0 : coord (ω' 0) = (i, u) := by
      rw [show ω' 0 = ⟨kM (⟨(i, u), (f (kY (⟨(i, u), hu⟩, bandMiddle))).2⟩, bandMiddle),
        ⟨_, rfl⟩⟩ from Subtype.ext ω.source]
      exact hcoord _ _
    have h1 : coord (ω' 1) = (j, v) := by
      rw [show ω' 1 = ⟨kM (⟨(j, v), (f (kY (⟨(j, v), hv⟩, bandMiddle))).2⟩, bandMiddle),
        ⟨_, rfl⟩⟩ from Subtype.ext ω.target]
      exact hcoord _ _
    have hfst : ∀ t, (coord (ω' t)).1 = i := fun t =>
      (PreconnectedSpace.constant inferInstance
        (continuous_fst.comp (coord.continuous.comp hω'c)) (x := t) (y := 0)).trans
          (congrArg Prod.fst h0)
    obtain rfl : j = i := (congrArg Prod.fst h1).symm.trans (hfst 1)
    have hdiscM : ∀ w : Disc, (j, w) ∈ AM := fun w => by
      have : PreconnectedSpace Disc :=
        Subtype.preconnectedSpace (convex_closedBall (0 : E2) 1).isPreconnected
      have hpre : IsPreconnected (range fun w => K.slabBand ((j, w), bandMiddle)) :=
        isPreconnected_range (K.continuous_slabBand.comp (by fun_prop))
      have h2 := hpre.subset_connectedComponent (mem_range_self u) (mem_range_self w)
      have hu' : K.slabBand ((j, u), bandMiddle) ∈ connectedComponent xb :=
        (f (kY (⟨(j, u), hu⟩, bandMiddle))).2
      rwa [← connectedComponent_eq hu'] at h2
    let disc : C(Disc, M) := ⟨fun w => kM (⟨(j, w), hdiscM w⟩, bandMiddle),
      hkM.continuous.comp (((continuous_const.prodMk continuous_id).subtype_mk _).prodMk
        continuous_const)⟩
    have hωd : ∀ t, disc ((coord (ω' t)).2) = ω t := fun t => by
      have h2 := congrArg Subtype.val
        ((hkM.comp (isEmbedding_prodMkLeft bandMiddle)).toHomeomorph.apply_symm_apply (ω' t))
      refine Eq.trans ?_ h2
      exact congrArg (fun r : AM => kM (r, bandMiddle)) (Subtype.ext (Prod.ext (hfst t).symm rfl))
    let ωd : Path u v :=
      { toFun := fun t => (coord (ω' t)).2
        continuous_toFun := continuous_snd.comp (coord.continuous.comp hω'c)
        source' := congrArg Prod.snd h0
        target' := congrArg Prod.snd h1 }
    suffices ∃ a : Path u v, ∀ s, (j, a s) ∈ AY by
      obtain ⟨a, ha⟩ := this
      let ωb : Path (kY (⟨(j, u), hu⟩, bandMiddle)) (kY (⟨(j, v), hv⟩, bandMiddle)) :=
        { toFun := fun s => kY (⟨(j, a s), ha s⟩, bandMiddle)
          continuous_toFun := hkY.continuous.comp
            (((continuous_const.prodMk a.continuous).subtype_mk _).prodMk continuous_const)
          source' := by simp
          target' := by simp }
      have hpe : Piece.of (hmemD ⟨(j, u), hu⟩) p =
          Piece.of (hmemD ⟨(j, v), hv⟩) (p.trans (qmk ωb)) :=
        (Piece.of_trans _ _ p ωb fun s => hmemD _).symm
      have hf : (p.trans (qmk ωb)).map f = p'.map f := by
        rw [hpω, quotient_map_trans]
        congr 1
        rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq]
        have : ContractibleSpace Disc := (convex_closedBall (0 : E2) 1).contractibleSpace
          ⟨0, mem_closedBall_self zero_le_one⟩
        obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic a ωd).map disc
        exact ⟨F.cast (Path.ext rfl) (Path.ext (funext fun t => hωd t))⟩
      have hι : (p.trans (qmk ωb)).map ιY = p'.map ιY := by
        have := congrArg (fun r => Path.Homotopic.Quotient.map r ιM) hf
        rwa [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp] at this
      have key : ∀ {a : ℝ} (ha : a ≠ 0),
          q (D.side ha (Piece.of (hmemD ⟨(j, u), hu⟩) p)) =
            q (D.side ha (Piece.of (hmemD ⟨(j, v), hv⟩) p')) := fun {a} ha => by
        rw [hpe]
        simp only [q, TwoSidedCut.side_of, Piece.map_of, quotient_map_trans]
        rw [← quotient_map_trans, hι]
      exact ⟨key _, key _⟩
    have main : ∀ {a : ℝ} (ha : a ≠ 0), q (D.side ha (Piece.of (hmemD ⟨(j, u), hu⟩) p)) =
        q (D.side ha (Piece.of (hmemD ⟨(j, v), hv⟩) p')) →
        v ∈ connectedComponentIn
          ({w : Disc | ‖(w : E2)‖ = 1} \ K.crossings j) u := by
      intro a ha hq'
      simp only [q, TwoSidedCut.side_of, Piece.map_of, Piece.of_eq_of_iff] at hq'
      obtain ⟨η, hη, -⟩ := hq'
      refine hface j (openLevel a) (openLevel_ne_middle ha) u v hu.1 hv.1 hux hvx ?_
      have hout : ∀ (w : Disc) (hw : (j, w) ∈ AY),
          ιY (D.collar (⟨kY (⟨(j, w), hw⟩, bandMiddle), hmemD _⟩, a)) =
            K.slab j (w, openLevel a) := fun w hw =>
        congrArg ιY (TwoSidedCut.collar_ofBand hkY hkYo _ a)
      refine (isPreconnected_range η.continuous).subset_connectedComponentIn
        ⟨0, η.source.trans (hout u hu)⟩ ?_ ⟨1, η.target.trans (hout v hv)⟩
      rintro _ ⟨t, rfl⟩
      obtain ⟨z, hz, hze⟩ := hη t
      refine ⟨(congrArg (· ∈ K.outer) hze).mp z.1.2, fun hr => ?_⟩
      obtain ⟨l, ⟨w, tw⟩, ⟨hw, htw⟩, hl⟩ := mem_iUnion.1 hr
      obtain rfl : tw = bandMiddle := htw
      have hzv : K.slab l (w, bandMiddle) = (z.1 : W) := hl.trans hze.symm
      have ho : K.slab l (w, bandMiddle) ∈ K.outer := (congrArg (· ∈ K.outer) hzv).mpr z.1.2
      exact hz ⟨⟨(l, w), hmemAY hw ho
        ((congrArg (· ∈ Y) (Subtype.ext hzv : (⟨_, ho⟩ : K.outer) = z.1)).mpr z.2)⟩,
        Subtype.ext (Subtype.ext hzv)⟩
    have hcomp : v ∈ connectedComponentIn
        ({w : Disc | ‖(w : E2)‖ = 1} \ K.crossings j) u := hor.elim (main _) (main _)
    obtain ⟨a, ha1, hac⟩ := exists_path_rim (ht.finite_crossings j) hcomp
    have hao : ∀ s, K.slab j (a s, bandMiddle) ∈ K.outer :=
      ht.mem_colour_of_preconnected (.inl rfl) (g := fun s => K.slab j (a s, bandMiddle))
        ((K.slabsInBody.isEmbedding j).continuous.comp (by fun_prop))
        (fun s => (K.slabsInBody.mem_iff j _).2 (ha1 s))
        (fun s hs => hac s ⟨ha1 s, hs⟩) (a := 0)
        (by simpa using (hAYmem ⟨_, hu⟩ bandMiddle).1)
    refine ⟨a, fun s => hmemAY (ha1 s) (hao s) ?_⟩
    let g : I → K.outer := fun r => ⟨_, hao r⟩
    have hg : Continuous g := ((K.slabsInBody.isEmbedding j).continuous.comp
      (by fun_prop)).subtype_mk _
    have h2 := (isPreconnected_range hg).subset_connectedComponent (mem_range_self (0 : I))
      (mem_range_self s)
    rwa [show g 0 = ⟨_, (hAYmem ⟨_, hu⟩ bandMiddle).1⟩ from Subtype.ext (by simp [g]),
      ← connectedComponent_eq (hAYmem ⟨_, hu⟩ bandMiddle).2] at h2
  -- the two points
  have hYα : ∀ t, (⟨α t, hα t⟩ : K.outer) ∈ Y := fun t =>
    (isPreconnected_range (α := I) (f := fun t => (⟨α t, hα t⟩ : K.outer))
      ((continuous_subtype_val.comp α.continuous).subtype_mk _)).subset_connectedComponent
        ⟨0, Subtype.ext (congrArg Subtype.val α.source : ((α 0 : K.body) : W) = x)⟩
        (mem_range_self t)
  have hyY : (⟨y, hy⟩ : K.outer) ∈ Y :=
    (congrArg (· ∈ Y) (Subtype.ext (congrArg Subtype.val α.target : ((α 1 : K.body) : W) = y) :
      (⟨α 1, hα 1⟩ : K.outer) = ⟨y, hy⟩)).mp (hYα 1)
  let y₀ : Y := ⟨⟨y, hy⟩, hyY⟩
  let α₀ : Path x₀ y₀ :=
    ⟨⟨fun t => ⟨⟨α t, hα t⟩, hYα t⟩, 
      ((continuous_subtype_val.comp α.continuous).subtype_mk
      _).subtype_mk _⟩, Subtype.ext (Subtype.ext 
        (congrArg Subtype.val α.source : ((α 0 : K.body) : W) = x)),
      Subtype.ext (Subtype.ext (congrArg Subtype.val α.target : ((α 1 : K.body) : W) = y))⟩
  have hballs : ∀ z : M, (z.1 : W) ∈ K.balls → z ∈ C.surfaceᶜ := by
    rintro _ hz ⟨iw, rfl⟩
    exact hz.2 ((slab_mem_iUnion_slabInterior_iff K.slabsInBody.isEmbedding
      K.slabsInBody.disjoint).2 (by simp))
  have hoff : ∀ z : Y, (z.1 : W) ∈ K.balls → z ∈ D.surfaceᶜ := fun z hz hzD =>
    hballs (f z) hz (hS hzD)
  have hMβ : ∀ t, β t ∈ M := fun t =>
    (isPreconnected_range β.continuous).subset_connectedComponent ⟨0, β.source⟩
      (mem_range_self t)
  have hmap : Piece.map f hc (Piece.of (hoff x₀ hxb) (Quotient.refl x₀)) =
      Piece.map f hc (Piece.of (hoff y₀ hyb) (qmk α₀)) := by
    rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff]
    let β₀ : Path (f x₀) (f y₀) :=
      ⟨⟨fun t => ⟨β t, hMβ t⟩, β.continuous.subtype_mk _⟩, Subtype.ext β.source,
        Subtype.ext β.target⟩
    refine ⟨β₀, fun t => hballs _ (hβ t), hιM _ _ ?_⟩
    show ((qmk α₀).map f).map ιM = (((Quotient.refl x₀).map f).trans (qmk β₀)).map ιM
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.Homotopic.Quotient.eq]
    refine Path.Homotopic.trans ?_ ⟨((Path.Homotopy.reflTrans β₀).symm).map ιM⟩
    obtain ⟨F⟩ := h.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K.body, W))
    exact ⟨F.cast (Path.ext rfl) (Path.ext rfl)⟩
  have hq' := D.apply_eq_of_map_compl_eq C f
    (exists_nhds_loops_nullhomotopic_connectedComponent hlocO xo)
    (exists_nhds_loops_nullhomotopic_connectedComponent hlocB xb)
    hS hc hcol q hq hfold hmap
  simp only [q, Piece.map_of, Piece.of_eq_of_iff] at hq'
  obtain ⟨η, hη, -⟩ := hq'
  -- pushed to the faces
  obtain ⟨r, hr, hrs⟩ := exists_pushOut_band K.isEmbedding_slabBand K.isOpen_slabBand_inside
  have hηb : ∀ t, η t ∈ K.body := fun t => by
    obtain ⟨z, -, hz⟩ := hη t
    exact (congrArg (· ∈ K.body) hz).mp z.1.2.2
  have hηo : ∀ t, η t ∈ K.outer := fun t => by
    obtain ⟨z, -, hz⟩ := hη t
    exact (congrArg (· ∈ K.outer) hz).mp z.1.2
  have hηc : ∀ t, (⟨η t, hηb t⟩ : K.body) ∈
      (range fun iw => K.slabBand (iw, bandMiddle))ᶜ := by
    rintro t ⟨⟨i, w⟩, he⟩
    obtain ⟨z, hz, hze⟩ := hη t
    have hzv : K.slab i (w, bandMiddle) = (z.1 : W) :=
      (congrArg Subtype.val he).trans hze.symm
    have ho : K.slab i (w, bandMiddle) ∈ K.outer := (congrArg (· ∈ K.outer) hzv).mpr z.1.2
    exact hz ⟨⟨(i, w), hmemAY ((K.slabsInBody.mem_iff i (w, bandMiddle)).1 (.inl ho)) ho
      ((congrArg (· ∈ Y) (Subtype.ext hzv : (⟨_, ho⟩ : K.outer) = z.1)).mpr z.2)⟩,
      Subtype.ext (Subtype.ext hzv)⟩
  let g : I → W := fun t => ((r ⟨⟨η t, hηb t⟩, hηc t⟩).1 : K.body)
  have hg : Continuous g := continuous_subtype_val.comp (continuous_subtype_val.comp
    (r.continuous.comp ((η.continuous.subtype_mk _).subtype_mk _)))
  have hgb : ∀ t, g t ∈ K.balls := fun t => by
    refine ⟨(r ⟨⟨η t, hηb t⟩, hηc t⟩).1.2, fun hm => ?_⟩
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hm
    exact (r ⟨⟨η t, hηb t⟩, hηc t⟩).2 ⟨((i, w.1), w.2), hw, Subtype.ext he⟩
  have hgo : ∀ t, g t ∈ K.outer := fun t => by
    by_cases hin : (⟨η t, hηb t⟩ : K.body) ∈ range K.slabBand
    · obtain ⟨⟨⟨i, w⟩, s⟩, hs⟩ := hin
      obtain ⟨b, -, hb⟩ := hrs ⟨⟨η t, hηb t⟩, hηc t⟩ (i, w) s hs.symm
      have ho : K.slab i (w, s) ∈ K.outer :=
        (congrArg (· ∈ K.outer) (congrArg Subtype.val hs)).mpr (hηo t)
      have h1 : ‖(w : E2)‖ = 1 := (K.slabsInBody.mem_iff i (w, s)).1 (.inl ho)
      exact (congrArg (· ∈ K.outer) (congrArg Subtype.val hb)).mpr (hslabO (i, w) h1 s b ho)
    · exact (congrArg (· ∈ K.outer) (congrArg Subtype.val
        (hr ⟨⟨η t, hηb t⟩, hηc t⟩ fun h' =>
          hin (image_subset_range _ _ h')))).mpr (hηo t)
  have hfix : ∀ t, η t ∈ K.balls → g t = η t := fun t hb =>
    congrArg Subtype.val (hr ⟨⟨η t, hηb t⟩, hηc t⟩
      fun ⟨⟨⟨i, w⟩, s⟩, hs, he⟩ =>
      hb.2 (mem_iUnion.2 ⟨i, (w, s), hs, congrArg Subtype.val he⟩))
  exact ⟨⟨⟨g, hg⟩, (hfix 0 ((congrArg (· ∈ K.balls) η.source).mpr hxb)).trans η.source,
    (hfix 1 ((congrArg (· ∈ K.balls) η.target).mpr hyb)).trans η.target⟩,
    fun t => ⟨hgo t, hgb t⟩⟩

end Carving

end Canon

end
