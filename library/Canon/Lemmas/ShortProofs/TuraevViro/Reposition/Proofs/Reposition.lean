/-
The target triangulation of a triangulated cobordism moved by an isotopy.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Smoothing
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.SmoothingCard
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.BoundaryIsotopy
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.KeptOrdering

/-!
# Isotopies of the triangulation of the target

A triangulation of a cobordism whose target triangulation is moved by an isotopy of the surface
fixed on the circles gives one into the moved triangulation: the isotopy, continued by the identity
on the source, is played out in a collar of the boundary away from the centres of the tetrahedra
and the tetrahedra are made smooth again.  The complex and the orientations of its tetrahedra
stay.

## Main results

* `ShortProofs.TuraevViroExtended.exists_repositioned`
-/

open Set Function Filter Topology BordismB TuraevViro TriangulationB AbstractSimplicialComplex
open scoped Manifold unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T₀ : SurfaceTriangulation reversed S p} {T T' : SurfaceTriangulation reversed S' p}

open Classical in
/-- **An isotopy of the target is absorbed by the cobordism.**  Let an isotopy of the target
surface, fixed on the circles, start at the identity and end at a map that carries the
triangulation `T` to `T'` in barycentric coordinates.  Then a triangulation of `W` into `T` gives
one into `T'` with the same complex and the same positive orderings. -/
theorem exists_repositioned (K : CobordismTriangulation W T₀ T)
    {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices}
    (hφ : StrictMono φ)
    (hfaces : ∀ s, s ∈ T'.triangulation.faces ↔ s.image φ ∈ T.triangulation.faces)
    (G : I → S'.carrier → S'.carrier) (hG : Continuous fun q : I × S'.carrier => G q.1 q.2)
    (hbij : ∀ t, Bijective (G t)) (h0 : ∀ q, G 0 q = q)
    (hcirc : ∀ t y, G t (S'.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, y))
    (h1 : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      G 1 (T.triangulation.toHomeomorph ⟨_, hy⟩) = T'.triangulation.toHomeomorph ⟨_, hx⟩) :
    ∃ (K' : CobordismTriangulation W T₀ T')
      (f : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
      StrictMono f ∧ Surjective f ∧
      (∀ s, s ∈ K'.triangulation.faces ↔ ∃ t ∈ K.triangulation.faces, t.image f = s) ∧
      (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
        Finset.univ.image u ∈ K.triangulation.faces →
          (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              (f ∘ u) ↔
            K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              u)) ∧
      (∀ x, K'.relative.source x = f (K.relative.source x)) ∧
      ∀ x, K'.relative.target x = f (K.relative.target (φ x)) := by
  have hX := isTopologicalManifold_collapsed W
  have : T2Space W.Collapsed := hX.t2Space
  set U := K.triangulation with hU
  set src := K.relative.source with hsrcdef
  set tgt := K.relative.target with htgtdef
  have hsrc : StrictMono src := K.relative.source_strictMono
  have htgt : StrictMono tgt := K.relative.target_strictMono
  have hzero : (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 := zero_eq_halfLineMk
  let js : S.carrier → W.Collapsed := fun q =>
    Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, q))
  let jt : S'.carrier → W.Collapsed := fun q =>
    Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q))
  have hjt : Injective jt := by
    simp only [jt, hzero]
    exact injective_mk_targetCollar W
  have hjtc : Continuous jt := continuous_quot_mk.comp
    (W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hjte : IsClosedEmbedding jt := hjtc.isClosedEmbedding hjt
  have hjsc : Continuous js := continuous_quot_mk.comp
    (W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hbd : TopManifold.boundary 3 W.Collapsed = range js ∪ range jt := by
    simp only [js, jt, hzero]
    exact boundary_collapsed_of_isEmpty W
  have hshared : ∀ q q', js q = jt q' → ∀ t, G t q' = q' := fun q q' h t => by
    simp only [js, jt, hzero] at h
    obtain ⟨y, -, rfl⟩ := (mk_sourceCollar_eq_mk_targetCollar_iff W q q').1 h
    simpa only [hzero] using hcirc t y
  -- the isotopy of the boundary
  have hmemt : ∀ q, jt q ∈ TopManifold.boundary 3 W.Collapsed := fun q =>
    hbd.symm.subset (Or.inr (mem_range_self q))
  let e := hjte.isEmbedding.toHomeomorph
  let Φ : I → TopManifold.boundary 3 W.Collapsed → TopManifold.boundary 3 W.Collapsed := fun t y =>
    if h : (y : W.Collapsed) ∈ range jt then
      ⟨jt (G (unitInterval.symm t) (e.symm ⟨y, h⟩)), hmemt _⟩
    else y
  have hΦt : ∀ t q, Φ t ⟨jt q, hmemt q⟩ = ⟨jt (G (unitInterval.symm t) q), hmemt _⟩ :=
    fun t q => by
      simp only [Φ, dif_pos (mem_range_self q)]
      exact Subtype.ext (congrArg (fun q' => jt (G (unitInterval.symm t) q'))
        (e.symm_apply_apply q))
  have hΦs : ∀ t (y : TopManifold.boundary 3 W.Collapsed), (y : W.Collapsed) ∈ range js →
      Φ t y = y := fun t y ⟨q, hq⟩ => by
    by_cases h : (y : W.Collapsed) ∈ range jt
    · obtain ⟨q', hq'⟩ := h
      obtain rfl : y = ⟨jt q', hmemt q'⟩ := Subtype.ext hq'.symm
      rw [hΦt]
      exact Subtype.ext (congrArg jt (hshared q q' hq _))
    · exact dif_neg h
  have hcases : ∀ y : TopManifold.boundary 3 W.Collapsed, (y : W.Collapsed) ∈ range js ∨
      ∃ q, y = ⟨jt q, hmemt q⟩ := fun y =>
    (hbd.subset y.2).imp id fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq.symm⟩
  have hΦ : Continuous fun q : I × TopManifold.boundary 3 W.Collapsed => Φ q.1 q.2 := by
    let A : Set (I × TopManifold.boundary 3 W.Collapsed) := {q | (q.2 : W.Collapsed) ∈ range js}
    let B : Set (I × TopManifold.boundary 3 W.Collapsed) := {q | (q.2 : W.Collapsed) ∈ range jt}
    have hAB : A ∪ B = univ := eq_univ_of_forall fun q => hbd.subset q.2.2
    have hval : Continuous fun q : I × TopManifold.boundary 3 W.Collapsed =>
        (q.2 : W.Collapsed) := continuous_subtype_val.comp continuous_snd
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isCompact_range hjsc).isClosed.preimage hval) (hjte.isClosed_range.preimage hval)
    · exact continuous_snd.continuousOn.congr fun q hq => hΦs q.1 q.2 hq
    · refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
        (f := fun q : B => (⟨jt (G (unitInterval.symm q.1.1) (e.symm ⟨q.1.2, q.2⟩)), hmemt _⟩ :
          TopManifold.boundary 3 W.Collapsed)) ?_ fun q => ?_)
      · exact (hjtc.comp (hG.comp ((unitInterval.continuous_symm.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk (e.symm.continuous.comp
            ((hval.comp continuous_subtype_val).subtype_mk _))))).subtype_mk _
      · show _ = Φ q.1.1 q.1.2
        simp only [Φ]
        rw [dif_pos (show (q.1.2 : W.Collapsed) ∈ range jt from q.2)]
  have hΦb : ∀ t, Bijective (Φ t) := fun t => by
    refine ⟨fun y y' h => ?_, fun y => ?_⟩
    · rcases hcases y with hy | ⟨q, rfl⟩ <;> rcases hcases y' with hy' | ⟨q', rfl⟩
      · rwa [hΦs t y hy, hΦs t y' hy'] at h
      · rw [hΦs t y hy, hΦt] at h
        subst h
        obtain ⟨r, hr⟩ := hy
        rw [Subtype.mk.injEq, hjt.eq_iff]
        exact (hbij (unitInterval.symm t)).1 (hshared r _ hr _)
      · rw [hΦs t y' hy', hΦt] at h
        subst h
        obtain ⟨r, hr⟩ := hy'
        rw [Subtype.mk.injEq, hjt.eq_iff]
        exact ((hbij (unitInterval.symm t)).1 (hshared r _ hr _)).symm
      · rw [hΦt, hΦt, Subtype.mk.injEq, hjt.eq_iff] at h
        rw [(hbij _).1 h]
    · rcases hcases y with hy | ⟨q, rfl⟩
      · exact ⟨y, hΦs t y hy⟩
      · obtain ⟨r, rfl⟩ := (hbij (unitInterval.symm t)).2 q
        exact ⟨_, hΦt t r⟩
  have hΦ1 : ∀ y, Φ 1 y = y := fun y => by
    rcases hcases y with hy | ⟨q, rfl⟩
    · exact hΦs 1 y hy
    · rw [hΦt]
      simp only [unitInterval.symm_one, h0]
  -- the centres of the tetrahedra are kept
  let c : openSimplex 3 := ⟨WithLp.toLp 2 fun _ => 1 / 4, fun _ => by norm_num, by simp; norm_num⟩
  let F : Set W.Collapsed :=
    range fun u : {u : Fin 4 → Fin U.numVertices // Injective u ∧ Finset.univ.image u ∈ U.faces} =>
      U.toHomeomorph (simplexPoint U.complex u.2.2 c)
  have hinner : ∀ u : Fin 4 → Fin U.numVertices, Injective u → ∀ z ∈ openCell U.complex u,
      U.toHomeomorph z ∉ TopManifold.boundary 3 W.Collapsed := fun u hu z hz hb => by
    have hsub : Finset.univ.image u ⊆
        Finset.univ.filter fun i => 0 < (z : Fin U.numVertices → ℝ) i := fun k hk => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz j⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin] at hle
    rcases (toHomeomorph_mem_boundary_iff_of_points W hsrc htgt
      (fun a ha => K.relative.image_source_mem a ha) (fun a ha => K.relative.image_target_mem a ha)
      K.source_point K.target_point (Finset.univ.filter fun i => 0 < (z : Fin U.numVertices → ℝ) i) z
      fun i => by simp).1 hb with ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
    all_goals rw [← hae] at hle
    · have := hle.trans (Finset.card_image_le.trans (T₀.closure.card_le_three a ha))
      omega
    · have := hle.trans (Finset.card_image_le.trans (T.closure.card_le_three a ha))
      omega
  have hFb : Disjoint F (TopManifold.boundary 3 W.Collapsed) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩
    exact hinner u.1 u.2.1 _ (simplexPoint_mem_openCell U.complex u.2.1 u.2.2 c)
  obtain ⟨H, hH, hHF⟩ :=
    exists_homeomorph_of_boundaryIsotopy hX Φ hΦ hΦb hΦ1 (finite_range _) hFb
  have hHs : ∀ q, H (js q) = js q := fun q =>
    (hH ⟨js q, hbd.symm.subset (Or.inl (mem_range_self q))⟩).trans
      (congrArg Subtype.val (hΦs 0 _ (mem_range_self q)))
  have hHt : ∀ q, H (jt q) = jt (G 1 q) := fun q => by
    refine (hH ⟨jt q, hmemt q⟩).trans ?_
    rw [hΦt, unitInterval.symm_zero]
  -- smooth again
  set U₁ := TriangulationB.ofHomeomorph U.complex (U.toHomeomorph.trans H)
  have hcard : ∀ s ∈ U.faces, s.card ≤ 4 := fun s hs =>
    card_le_four_of_isTopologicalManifold hX U hs
  obtain ⟨h₂, hfix, hsmooth⟩ :=
    exists_smoothing_tetrahedra W U₁ hcard (orientBy reversed W.orientation)
  set U₂ := TriangulationB.ofHomeomorph U.complex h₂ with hU₂
  have himg' : ∀ a ∈ T'.triangulation.faces, a.image (tgt ∘ φ) ∈ U₂.faces := fun a ha => by
    rw [← Finset.image_image]
    exact K.relative.image_target_mem _ ((hfaces a).1 ha)
  have hsp : ∀ (x : stdSimplex ℝ (Fin T₀.triangulation.numVertices))
      (hx : (x : Fin T₀.triangulation.numVertices → ℝ) ∈ T₀.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map src x : Fin U.numVertices → ℝ) ∈ U₂.complex.stdRealization),
      U₂.toHomeomorph ⟨_, hy⟩ = js (T₀.triangulation.toHomeomorph ⟨_, hx⟩) := fun x hx hy => by
    have hcar := (mem_stdRealization_iff T₀.triangulation.complex x).1 hx
    refine (hfix ⟨_, hy⟩ (carrier (stdSimplex.map src x)) ?_
      ⟨(stdSimplex.map _ x).2, fun i hi => by_contra fun h => hi (mem_carrier.2 h)⟩).trans
      ((congrArg H (K.source_point x hx hy)).trans (hHs _))
    rw [carrier_map hsrc.injective]
    exact Finset.card_image_le.trans (T₀.closure.card_le_three _ hcar)
  have htp : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map (tgt ∘ φ) x : Fin U.numVertices → ℝ) ∈ U₂.complex.stdRealization),
      U₂.toHomeomorph ⟨_, hy⟩ = jt (T'.triangulation.toHomeomorph ⟨_, hx⟩) := fun x hx hy => by
    have hcar := (mem_stdRealization_iff T'.triangulation.complex x).1 hx
    have hx' : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization := (mem_stdRealization_iff _ _).2 (by
      rw [carrier_map hφ.injective]
      exact (hfaces _).1 hcar)
    have hy' : (stdSimplex.map tgt (stdSimplex.map φ x) : Fin U.numVertices → ℝ) ∈
        U.complex.stdRealization := by rwa [stdSimplex.map_comp_apply]
    refine (hfix ⟨_, hy⟩ (carrier (stdSimplex.map (tgt ∘ φ) x)) ?_
      ⟨(stdSimplex.map _ x).2, fun i hi => by_contra fun h => hi (mem_carrier.2 h)⟩).trans
      ((congrArg H ((congrArg U.toHomeomorph (Subtype.ext (congrArg (fun z : stdSimplex ℝ _ =>
        (z : _ → ℝ)) (stdSimplex.map_comp_apply φ tgt x).symm))).trans
          (K.target_point _ hx' hy'))).trans
        ((hHt _).trans (congrArg jt (h1 x hx hx'))))
    rw [carrier_map (htgt.comp hφ).injective]
    exact Finset.card_image_le.trans (T'.closure.card_le_three _ hcar)
  obtain ⟨R, hRs, hRt⟩ := exists_relativeComplex_of_points W U₂ hsmooth src (tgt ∘ φ) hsrc (htgt.comp hφ)
    (fun a ha => K.relative.image_source_mem a ha) himg' hsp htp
  -- the orientations stay
  have hfib : ∀ p q : W.carrier, ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint p →
      Quot.mk W.SameSegment q = Quot.mk W.SameSegment p → q = p := fun p q hp he => by
    refine ((collapsed_mk_eq_iff W).1 he.symm).elim (fun e => (show p = q from e).symm) ?_
    rintro ⟨y, u, _, hu, _⟩
    exact absurd (outSide_subset_boundary W ⟨(u, y), hu.symm⟩)
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x := p)).1 hp)
  have hint : ∀ v : Fin 4 → Fin U.numVertices, Injective v → ∀ z ∈ openCell U.complex v,
      ∃ p, ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint p ∧ Quot.mk W.SameSegment p = h₂ z := by
    intro v hv z hz
    have h' : h₂ z ∈ (TopManifold.boundary 3 W.Collapsed)ᶜ := fun hb => by
      have hsub : Finset.univ.image v ⊆
          Finset.univ.filter fun i => 0 < (z : Fin U.numVertices → ℝ) i := fun k hk => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz j⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin] at hle
      rcases (toHomeomorph_mem_boundary_iff_of_points (U := U₂) W hsrc (htgt.comp hφ)
        (fun a ha => K.relative.image_source_mem a ha) himg' hsp htp
        (Finset.univ.filter fun i => 0 < (z : Fin U.numVertices → ℝ) i) z fun i => by simp).1 hb
        with ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
      all_goals rw [← hae] at hle
      · have := hle.trans (Finset.card_image_le.trans (T₀.closure.card_le_three a ha))
        omega
      · have := hle.trans (Finset.card_image_le.trans (T'.closure.card_le_three a ha))
        omega
    rw [← range_mk_interior W] at h'
    obtain ⟨p, hp⟩ := h'
    exact ⟨p, (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x := (p : W.carrier))).2
      p.2, hp⟩
  have hold1 : ∀ u : Fin 4 → Fin U.numVertices,
      U.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) u →
        U₂.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) u := fun u hu => by
    obtain ⟨hui, huU, -⟩ := id hu
    exact isPositiveOrderingOver_of_eventuallyEq hcard (by simp [Module.finrank_prod]) hfib
      U.toHomeomorph (U.toHomeomorph.trans H) h₂ hfix hint hsmooth hu
      (simplexPoint_mem_openCell U.complex hui huU c)
      (U.toHomeomorph.continuous.continuousAt.eventually (hHF _ ⟨⟨u, hui, huU⟩, rfl⟩))
  refine ⟨⟨U₂, R, fun x hx hy => ?_, fun x hx hy => ?_⟩, id, strictMono_id, surjective_id,
    fun s => ?_, fun u hu huU => ⟨fun hpos => ?_, hold1 u⟩, fun x => congrFun hRs x,
    fun x => congrFun hRt x⟩
  · have hy' : (stdSimplex.map src x : Fin U.numVertices → ℝ) ∈ U₂.complex.stdRealization :=
      hRs ▸ hy
    refine Eq.trans ?_ (hsp x hx hy')
    exact congrArg _ (Subtype.ext (congrArg (fun g => (stdSimplex.map g x : _ → ℝ)) hRs))
  · have hy' : (stdSimplex.map (tgt ∘ φ) x : Fin U.numVertices → ℝ) ∈ U₂.complex.stdRealization :=
      hRt ▸ hy
    refine Eq.trans ?_ (htp x hx hy')
    exact congrArg _ (Subtype.ext (congrArg (fun g => (stdSimplex.map g x : _ → ℝ)) hRt))
  · show s ∈ U.faces ↔ _
    exact ⟨fun hs => ⟨s, hs, Finset.image_id⟩, fun ⟨t, ht, hts⟩ => by
      rw [← hts, Finset.image_id]; exact ht⟩
  · by_contra hneg
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    exact (R.isOrientation.comp_swap_mem_iff hu huU h01).1
      (hold1 _ ((K.relative.isOrientation.comp_swap_mem_iff hu huU h01).2 hneg)) hpos

end ShortProofs.TuraevViroExtended
