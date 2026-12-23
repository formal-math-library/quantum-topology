/-
A collapsed cobordism with corners is a manifold with boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.CollapsedGluing
import Canon.Lemmas.TopManifold.Corner

/-!
# Collapsed cobordisms with corners are manifolds with boundary

Let `W` be a 3-dimensional cobordism with corners.  Off the side over the outgoing end `N` the
collapse changes nothing, and straightened corners give charts.  The collar of that side becomes,
after the collapse, the product of `N` with the half strip `[0, ∞) × [0, 1]` whose segment at `0`
is crushed to a point, which is a closed half-plane by `(t, u) ↦ (t (2u - 1), t (1 - |2u - 1|))`.

## Main results

* `isTopologicalManifold_collapsed`: the collapsed cobordism is a topological 3-manifold.
* `boundary_collapsed`: its boundary is the image of the boundary of `W`.
* `boundary_collapsed_of_isEmpty`: without incoming side it consists of the images of the source
  and of the target face.
* `mk_sourceCollar_eq_mk_targetCollar_iff`: these meet exactly in the circles over `N`.
* `isOpenEmbedding_mk_interior`, `range_mk_interior`: the interior is that of `W`.
-/

open scoped Manifold ContDiff
open Set Function Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N} (W : BordismB.TwoBordism S T)

/-- The point of the half-plane over the point `(t, u)` of the half strip. -/
def stripFold (q : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  ⟨!₂[max 0 (q.1.1 0 * (1 - |2 * (q.2 : ℝ) - 1|)), q.1.1 0 * (2 * (q.2 : ℝ) - 1)],
    le_max_left _ _⟩

/-- The distance from the corner in the half strip of a point of the half-plane. -/
def stripDepth (p : EuclideanHalfSpace 2) : ℝ := |p.1 1| + p.1 0

/-- The place across the half strip of a point of the half-plane. -/
def stripHeight (p : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one ((p.1 1 / stripDepth p + 1) / 2)

/-- The depth is not negative. -/
theorem stripDepth_nonneg (p : EuclideanHalfSpace 2) : 0 ≤ stripDepth p :=
  add_nonneg (abs_nonneg _) p.2

/-- The depth is continuous. -/
theorem continuous_stripDepth : Continuous stripDepth := by
  unfold stripDepth
  fun_prop

/-- The fold of the half strip is continuous. -/
theorem continuous_stripFold : Continuous stripFold := by
  unfold stripFold
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
  fun_prop

/-- The height is continuous off the corner. -/
theorem continuousAt_stripHeight {p : EuclideanHalfSpace 2} (hp : stripDepth p ≠ 0) :
    ContinuousAt stripHeight p :=
  continuous_projIcc.continuousAt.comp
    ((((by fun_prop : Continuous fun q : EuclideanHalfSpace 2 => q.1 1).continuousAt.div
      continuous_stripDepth.continuousAt hp).add_const 1).div_const 2)

/-- The segment at depth `0` is folded to the corner. -/
theorem stripFold_zero (u : Icc (0 : ℝ) 1) :
    stripFold (halfLineMk 0, u) = (⟨0, le_rfl⟩ : EuclideanHalfSpace 2) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [stripFold, halfLineMk]

/-- A point of the half-plane is the fold of its depth and height. -/
theorem stripFold_depth_height (p : EuclideanHalfSpace 2) :
    stripFold (halfLineMk (stripDepth p), stripHeight p) = p := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have hc : (halfLineMk (stripDepth p)).1 0 = stripDepth p :=
    halfLineCoord_mk_of_nonneg (stripDepth_nonneg p)
  have hab : |p.1 1| ≤ stripDepth p := le_add_of_nonneg_right p.2
  have key : stripDepth p * (2 * (stripHeight p : ℝ) - 1) = p.1 1 := by
    rcases (stripDepth_nonneg p).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact (abs_eq_zero.1 (le_antisymm (hab.trans h.ge) (abs_nonneg _))).symm
    · have h1 : p.1 1 / stripDepth p ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
        constructor <;> linarith [abs_le.1 hab]
      rw [stripHeight, projIcc_of_mem zero_le_one ⟨by linarith [h1.1], by linarith [h1.2]⟩]
      field_simp
      ring
  fin_cases i
  · show max 0 ((halfLineMk (stripDepth p)).1 0 * (1 - |2 * (stripHeight p : ℝ) - 1|)) = p.1 0
    rw [hc, mul_sub, mul_one]
    nth_rw 2 [← abs_of_nonneg (stripDepth_nonneg p)]
    rw [← abs_mul, key, stripDepth, add_sub_cancel_left, max_eq_right p.2]
  · show (halfLineMk (stripDepth p)).1 0 * (2 * (stripHeight p : ℝ) - 1) = p.1 1
    rw [hc, key]

/-- Folding keeps the depth. -/
theorem stripDepth_stripFold (q : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    stripDepth (stripFold q) = q.1.1 0 := by
  have h0 : |2 * (q.2 : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩
  show |q.1.1 0 * (2 * (q.2 : ℝ) - 1)| + max 0 (q.1.1 0 * (1 - |2 * (q.2 : ℝ) - 1|)) = q.1.1 0
  rw [max_eq_right (mul_nonneg q.1.2 (by linarith)), abs_mul, abs_of_nonneg q.1.2]
  ring

/-- Off the segment at depth `0` folding keeps the height. -/
theorem stripHeight_stripFold {q : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1} (hq : q.1.1 0 ≠ 0) :
    stripHeight (stripFold q) = q.2 := by
  rw [stripHeight, stripDepth_stripFold]
  show projIcc 0 1 zero_le_one ((q.1.1 0 * (2 * (q.2 : ℝ) - 1) / q.1.1 0 + 1) / 2) = q.2
  rw [mul_div_cancel_left₀ _ hq, show (2 * (q.2 : ℝ) - 1 + 1) / 2 = q.2 by ring]
  exact projIcc_val zero_le_one q.2

/-- The point `(t, (u, y))` of the collar of the side over the outgoing end. -/
def sideCollarPoint (a : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) (y : N.carrier) : W.carrier :=
  W.outCollar (a.1, (cylinderDiffeomorph N).symm (a.2, y))

/-- The collar of the side is continuous in its coordinates. -/
theorem continuous_sideCollarPoint :
    Continuous fun c : (EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) × N.carrier =>
      sideCollarPoint W c.1 c.2 :=
  W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((cylinderDiffeomorph N).symm.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- The parametrisation of the collapsed collar of the side by the half-plane times the end. -/
def foldedCollar (p : EuclideanHalfSpace 2 × N.carrier) : W.Collapsed :=
  Quot.mk _ (sideCollarPoint W (halfLineMk (stripDepth p.1), stripHeight p.1) p.2)

/-- The parametrisation undoes the fold. -/
theorem foldedCollar_stripFold (a : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) (y : N.carrier) :
    foldedCollar W (stripFold a, y) = Quot.mk _ (sideCollarPoint W a y) := by
  show Quot.mk _ (sideCollarPoint W (halfLineMk (stripDepth (stripFold a)),
    stripHeight (stripFold a)) y) = _
  have h : halfLineMk (stripDepth (stripFold a)) = a.1 :=
    (congrArg halfLineMk (stripDepth_stripFold a)).trans (halfLineMk_coord a.1)
  rw [h]
  by_cases ha : a.1.1 0 = 0
  · obtain ⟨s, u⟩ := a
    obtain rfl := (halfLine_coord_eq_zero_iff s).1 ha
    exact mk_sidePoint W _ u y
  · rw [stripHeight_stripFold ha]

/-- The parametrisation is injective. -/
theorem injective_foldedCollar : Injective (foldedCollar W) := by
  rintro ⟨p, y⟩ ⟨p', y'⟩ h
  have hz : ∀ {q : EuclideanHalfSpace 2} {w w' : N.carrier} {u},
      sideCollarPoint W (halfLineMk (stripDepth q), stripHeight q) w = sidePoint W u w' →
        q = ⟨0, le_rfl⟩ ∧ w = w' := by
    intro q w w' u hq
    obtain ⟨hd, hu⟩ := Prod.mk.inj (W.injective_outCollar hq)
    exact ⟨(stripFold_depth_height q).symm.trans ((congrArg (fun t => stripFold (t, stripHeight q))
      hd).trans (stripFold_zero _)), (Prod.mk.inj ((cylinderDiffeomorph N).symm.injective hu)).2⟩
  rcases (collapsed_mk_eq_iff W).1 h with h | ⟨w, u, u', hu, hu'⟩
  · obtain ⟨hd, hu⟩ := Prod.mk.inj (W.injective_outCollar h)
    obtain ⟨hu, hy⟩ := Prod.mk.inj ((cylinderDiffeomorph N).symm.injective hu)
    refine Prod.ext ?_ hy
    rw [← stripFold_depth_height p, ← stripFold_depth_height p']
    exact congrArg stripFold (Prod.ext hd hu)
  · obtain ⟨rfl, rfl⟩ := hz hu
    obtain ⟨rfl, rfl⟩ := hz hu'
    rfl

/-- The parametrisation is continuous, also at the crushed segments. -/
theorem continuous_foldedCollar : Continuous (foldedCollar W) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : stripDepth p.1 = 0
  · intro O hO
    obtain ⟨O', hO', hOo, hpO⟩ := mem_nhds_iff.1 hO
    -- the whole segment over `p.2` is in the preimage
    have hseg : ({halfLineMk 0} ×ˢ (univ : Set (Icc (0 : ℝ) 1))) ×ˢ ({p.2} : Set N.carrier) ⊆
        (fun c => Quot.mk W.SameSegment (sideCollarPoint W c.1 c.2)) ⁻¹' O' := by
      rintro ⟨⟨s, u⟩, y⟩ ⟨⟨hs, -⟩, hy⟩
      obtain rfl := mem_singleton_iff.1 hs
      obtain rfl := mem_singleton_iff.1 hy
      show Quot.mk _ (sideCollarPoint W (halfLineMk 0, u) p.2) ∈ O'
      have he : foldedCollar W p = Quot.mk _ (sideCollarPoint W (halfLineMk 0, u) p.2) := by
        show Quot.mk _ (sideCollarPoint W (halfLineMk (stripDepth p.1), stripHeight p.1) p.2) = _
        rw [hp]
        exact mk_sidePoint W _ u p.2
      exact he ▸ hpO
    obtain ⟨A, B, hA, hB, hsA, hsB, hAB⟩ := generalized_tube_lemma
      (isCompact_singleton.prod isCompact_univ) isCompact_singleton
      (hOo.preimage (continuous_quot_mk.comp (continuous_sideCollarPoint W))) hseg
    obtain ⟨A', B', hA', -, hsA', hsB', hAB'⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hA hsA
    refine Filter.mem_map.2 (Filter.mem_of_superset
      (((hA'.preimage ((continuous_halfLineMk.comp continuous_stripDepth).comp continuous_fst)
        ).inter (hB.preimage continuous_snd)).mem_nhds ⟨?_, hsB rfl⟩) ?_)
    · show halfLineMk (stripDepth p.1) ∈ A'
      exact hp ▸ hsA' rfl
    · rintro q ⟨hq, hqB⟩
      exact hO' (hAB (mk_mem_prod (hAB' (mk_mem_prod hq (hsB' (mem_univ _)))) hqB))
  · exact continuous_quot_mk.continuousAt.comp ((continuous_sideCollarPoint W).continuousAt.comp
      (x := p) ((((continuous_halfLineMk.comp continuous_stripDepth).continuousAt.comp
        continuousAt_fst).prodMk ((continuousAt_stripHeight hp).comp continuousAt_fst)).prodMk
        continuousAt_snd))

/-- The collapsed collar of the side is the product of the end with a half-plane. -/
theorem isOpenEmbedding_foldedCollar : IsOpenEmbedding (foldedCollar W) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_foldedCollar W)
    (injective_foldedCollar W) fun O hO => ?_
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  let φ : EuclideanHalfSpace 1 × (cylinder N).carrier → EuclideanHalfSpace 2 × N.carrier :=
    fun c => (stripFold (c.1, (cylinderDiffeomorph N c.2).1), (cylinderDiffeomorph N c.2).2)
  have hφ : Continuous φ :=
    (continuous_stripFold.comp (continuous_fst.prodMk
      (continuous_fst.comp ((cylinderDiffeomorph N).continuous.comp continuous_snd)))).prodMk
      (continuous_snd.comp ((cylinderDiffeomorph N).continuous.comp continuous_snd))
  have hmk : ∀ c, foldedCollar W (φ c) = Quot.mk _ (W.outCollar c) := by
    intro c
    refine (foldedCollar_stripFold W _ _).trans (congrArg (Quot.mk _) ?_)
    show W.outCollar (c.1, (cylinderDiffeomorph N).symm (cylinderDiffeomorph N c.2)) = _
    rw [(cylinderDiffeomorph N).symm_apply_apply]
  have heq : Quot.mk W.SameSegment ⁻¹' (foldedCollar W '' O) = W.outCollar '' (φ ⁻¹' O) := by
    ext q
    constructor
    · rintro ⟨o, ho, hq⟩
      obtain ⟨c, rfl⟩ : q ∈ range W.outCollar := by
        rcases (collapsed_mk_eq_iff W).1 hq with h | ⟨y, u, u', -, h⟩
        · exact ⟨_, h⟩
        · exact ⟨_, h.symm⟩
      refine mem_image_of_mem _ ?_
      show φ c ∈ O
      rwa [injective_foldedCollar W ((hmk c).trans hq.symm)]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨φ c, hc, hmk c⟩
  rw [heq]
  exact W.isLocalDiffeomorph_outCollar.isOpenMap _ (hO.preimage hφ)

/-- The side over the outgoing end. -/
def outSide : Set W.carrier :=
  range fun a : Icc (0 : ℝ) 1 × N.carrier => sidePoint W a.1 a.2

/-- The side is closed. -/
theorem isClosed_outSide : IsClosed (outSide W) := by
  refine (isCompact_range ?_).isClosed
  exact W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    (continuous_const.prodMk (cylinderDiffeomorph N).symm.continuous)

/-- Off the side over the outgoing end the collapse is an open embedding. -/
theorem isOpenEmbedding_mk_compl_outSide :
    IsOpenEmbedding fun p : ((outSide W)ᶜ : Set W.carrier) =>
      Quot.mk W.SameSegment (p : W.carrier) := by
  have hiff : ∀ p : ((outSide W)ᶜ : Set W.carrier), ∀ q,
      Quot.mk W.SameSegment (p : W.carrier) = Quot.mk _ q → (p : W.carrier) = q := fun p q h =>
    ((collapsed_mk_eq_iff W).1 h).resolve_right fun ⟨y, u, _, hu, _⟩ => p.2 ⟨(u, y), hu.symm⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp continuous_subtype_val) (fun p q h => Subtype.ext (hiff p q h))
    fun O hO => ?_
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  convert (isClosed_outSide W).isOpen_compl.isOpenMap_subtype_val O hO using 1
  ext q
  exact ⟨fun ⟨p, hp, hq⟩ => ⟨p, hp, hiff p q hq⟩,
    fun ⟨p, hp, hq⟩ => ⟨p, hp, congrArg (Quot.mk _) hq⟩⟩

/-- Near a point of a 3-manifold with corners there is a chart into the half-space, which sends
the point to the bounding plane exactly at boundary points. -/
theorem exists_halfSpaceChart (p : W.carrier) :
    ∃ Φ : OpenPartialHomeomorph W.carrier (EuclideanHalfSpace 3), p ∈ Φ.source ∧
      ((Φ p).1 0 = 0 ↔ p ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier) := by
  set c := chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 2)) p
  obtain ⟨Θ, hΘ, h0⟩ := TopManifold.exists_chart_prod_of_halfSpace_charts (k := 2)
    (y := (c p).2) (x := (c p).1) (OpenPartialHomeomorph.refl _) (mem_univ _)
    (OpenPartialHomeomorph.refl _) (mem_univ _)
  let sw : OpenPartialHomeomorph (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 2))
      (EuclideanHalfSpace 2 × EuclideanHalfSpace 1) :=
    (Homeomorph.prodComm (EuclideanHalfSpace 1) (EuclideanHalfSpace 2)).toOpenPartialHomeomorph
  refine ⟨c.trans (sw.trans Θ),
    ⟨mem_chart_source _ p, mem_univ _, hΘ⟩, h0.trans ?_⟩
  show (c p).2.1 0 = 0 ∨ (c p).1.1 0 = 0 ↔ ((𝓡∂ 1).prod (𝓡∂ 2)).IsBoundaryPoint p
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.range_prod, frontier_prod_eq,
    frontier_range_modelWithCornersEuclideanHalfSpace,
    frontier_range_modelWithCornersEuclideanHalfSpace,
    ((𝓡∂ 1).isClosed_range).closure_eq, ((𝓡∂ 2).isClosed_range).closure_eq]
  show _ ↔ ((c p).1.1, (c p).2.1) ∈ _
  simp only [mem_union, mem_prod, mem_ofPred_eq, range_modelWithCornersEuclideanHalfSpace,
    (c p).1.2, (c p).2.2, true_and, and_true, eq_comm]

/-- Every point of the collapsed cobordism has a chart into the half-space, which sends it to the
bounding plane exactly when it comes from the boundary of the cobordism. -/
theorem exists_halfSpaceChart_collapsed (p : W.carrier) :
    ∃ Φ : OpenPartialHomeomorph W.Collapsed (EuclideanHalfSpace 3),
      Quot.mk _ p ∈ Φ.source ∧ ((Φ (Quot.mk _ p)).1 0 = 0 ↔
        p ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier) := by
  by_cases hp : p ∈ outSide W
  · obtain ⟨⟨u, y⟩, rfl⟩ := hp
    set o : EuclideanHalfSpace 2 × N.carrier := (⟨0, le_rfl⟩, y)
    have ho : foldedCollar W o = Quot.mk _ (sidePoint W u y) :=
      (congrArg (fun z => foldedCollar W (z, y)) (stripFold_zero u).symm).trans
        (foldedCollar_stripFold W (halfLineMk 0, u) y)
    have : Nonempty (EuclideanHalfSpace 2 × N.carrier) := ⟨o⟩
    set e := (isOpenEmbedding_foldedCollar W).toOpenPartialHomeomorph (foldedCollar W)
    have he : e.symm (foldedCollar W o) = o := e.left_inv (mem_univ o)
    set χ := (OpenPartialHomeomorph.refl (EuclideanHalfSpace 2)).prod
      (chartAt (EuclideanSpace ℝ (Fin 1)) y)
    refine ⟨e.symm.trans (χ.trans (TopManifold.halfSpaceAppend 2 1).toOpenPartialHomeomorph),
      ?_, ?_⟩
    · rw [← ho]
      refine ⟨e.map_source (mem_univ o), ?_, mem_univ _⟩
      show e.symm (foldedCollar W o) ∈ χ.source
      rw [he]
      exact ⟨mem_univ _, mem_chart_source _ y⟩
    · rw [← ho]
      show (TopManifold.halfSpaceAppend 2 1 (χ (e.symm (foldedCollar W o)))).1 0 = 0 ↔ _
      rw [he, TopManifold.halfSpaceAppend_val, TopManifold.euclideanAppend_apply_zero]
      refine iff_of_true rfl ?_
      rw [W.boundary_eq]
      exact Or.inr (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
  · obtain ⟨Φ, hΦ, h0⟩ := exists_halfSpaceChart W p
    have : Nonempty ((outSide W)ᶜ : Set W.carrier) := ⟨⟨p, hp⟩⟩
    set e := (isOpenEmbedding_mk_compl_outSide W).toOpenPartialHomeomorph _
    set i := (isClosed_outSide W).isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : ((outSide W)ᶜ : Set W.carrier) → W.carrier)
    have he : e.symm (Quot.mk _ p) = ⟨p, hp⟩ := e.left_inv (x := ⟨p, hp⟩) (mem_univ _)
    refine ⟨e.symm.trans (i.trans Φ), ⟨e.map_source (x := ⟨p, hp⟩) (mem_univ _), ?_⟩, ?_⟩
    · show e.symm (Quot.mk _ p) ∈ (i.trans Φ).source
      rw [he]
      exact ⟨mem_univ _, hΦ⟩
    · show (Φ (i (e.symm (Quot.mk _ p)))).1 0 = 0 ↔ _
      rw [he]
      exact h0

/-- A collapsed cobordism is a topological 3-manifold with boundary. -/
theorem isTopologicalManifold_collapsed : TopManifold.IsTopologicalManifold 3 W.Collapsed := by
  have hch : ∀ x : W.Collapsed, ∃ Φ : OpenPartialHomeomorph W.Collapsed (EuclideanHalfSpace 3),
      x ∈ Φ.source := fun x => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    exact (exists_halfSpaceChart_collapsed W p).imp fun _ h => h.1
  choose Φ hΦ using hch
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  let : ChartedSpace (EuclideanHalfSpace 3) W.Collapsed :=
    { atlas := range Φ
      chartAt := Φ
      mem_chart_source := hΦ
      chart_mem_atlas := mem_range_self }
  refine ⟨ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.Collapsed,
    inferInstance, fun x => ?_⟩
  rcases (Φ x x).2.eq_or_lt with h | h
  · exact Or.inr ⟨inferInstance, Φ x, hΦ x, h.symm⟩
  · exact Or.inl ⟨(Φ x).trans (TopManifold.halfSpaceInteriorChart 3), hΦ x, h⟩

/-- The boundary of the collapsed cobordism is the image of the boundary of the cobordism. -/
theorem boundary_collapsed :
    TopManifold.boundary 3 W.Collapsed =
      Quot.mk _ '' ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨Φ, hΦ, h⟩ := exists_halfSpaceChart_collapsed W p
    exact ⟨p, h.1 ((TopManifold.mem_boundary_iff_of_mem_source Φ hΦ).1 hx), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨Φ, hΦ, h⟩ := exists_halfSpaceChart_collapsed W p
    exact (TopManifold.mem_boundary_iff_of_mem_source Φ hΦ).2 (h.2 hp)

/-- Without incoming side, the boundary of the collapsed cobordism consists of the images of the
source and target faces. -/
theorem boundary_collapsed_of_isEmpty [IsEmpty M.carrier] :
    TopManifold.boundary 3 W.Collapsed =
      (range fun q : S.carrier => Quot.mk W.SameSegment (W.sourceCollar (halfLineMk 0, q))) ∪
        range fun q : T.carrier => Quot.mk W.SameSegment (W.targetCollar (halfLineMk 0, q)) := by
  rw [boundary_collapsed]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [W.boundary_eq] at hp
    rcases hp with (⟨⟨s, q⟩, hs, rfl⟩ | ⟨⟨s, q⟩, hs, rfl⟩) | (⟨⟨s, c⟩, hs, rfl⟩ | ⟨⟨s, c⟩, hs, rfl⟩)
    · obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
      exact Or.inl ⟨q, rfl⟩
    · obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
      exact Or.inr ⟨q, rfl⟩
    · exact isEmptyElim (cylinderDiffeomorph M c).2
    · obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
      obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective c
      refine Or.inl ⟨S.outCollar (halfLineMk 0, y), ?_⟩
      show Quot.mk W.SameSegment (W.sourceCollar (halfLineMk 0, S.outCollar (halfLineMk 0, y))) = _
      rw [sourceCollar_corner W y]
      exact mk_sidePoint W 0 u y
  · have h0 : (halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
    rintro (⟨q, rfl⟩ | ⟨q, rfl⟩) <;> refine ⟨_, ?_, rfl⟩ <;> rw [W.boundary_eq]
    · exact Or.inl (Or.inl ⟨(halfLineMk 0, q), h0, rfl⟩)
    · exact Or.inl (Or.inr ⟨(halfLineMk 0, q), h0, rfl⟩)

/-- The side over the outgoing end lies in the boundary. -/
theorem outSide_subset_boundary :
    outSide W ⊆ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier := by
  rintro _ ⟨⟨u, y⟩, rfl⟩
  rw [W.boundary_eq]
  exact Or.inr (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)

/-- The interior of the cobordism is embedded openly in the collapsed cobordism. -/
theorem isOpenEmbedding_mk_interior :
    IsOpenEmbedding fun p : ((((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier)ᶜ : Set W.carrier) =>
      Quot.mk W.SameSegment (p : W.carrier) :=
  (isOpenEmbedding_mk_compl_outSide W).comp
    (IsOpenEmbedding.inclusion (compl_subset_compl.2 (outSide_subset_boundary W))
      ((((𝓡∂ 1).prod (𝓡∂ 2)).isClosed_boundary (M := W.carrier) (n := ∞)
        (by simp)).isOpen_compl.preimage continuous_subtype_val))

/-- The interior of the cobordism is the interior of the collapsed cobordism. -/
theorem range_mk_interior :
    (range fun p : ((((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier)ᶜ : Set W.carrier) =>
      Quot.mk W.SameSegment (p : W.carrier)) = (TopManifold.boundary 3 W.Collapsed)ᶜ := by
  ext x
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  rw [boundary_collapsed, mem_compl_iff]
  constructor
  · rintro ⟨⟨q, hq⟩, h⟩ ⟨p', hp', h'⟩
    rcases (collapsed_mk_eq_iff W).1 (h'.trans h.symm) with e | ⟨y, _, u, -, e⟩
    · exact hq ((show p' = q from e) ▸ hp')
    · exact hq (outSide_subset_boundary W ⟨(u, y), e.symm⟩)
  · exact fun h => ⟨⟨p, fun hp => h ⟨p, hp, rfl⟩⟩, rfl⟩

/-- In the collapsed cobordism the source and the target meet exactly in their circles over the
outgoing end, point by point. -/
theorem mk_sourceCollar_eq_mk_targetCollar_iff (q : S.carrier) (q' : T.carrier) :
    Quot.mk W.SameSegment (W.sourceCollar (halfLineMk 0, q)) =
        Quot.mk _ (W.targetCollar (halfLineMk 0, q')) ↔
      ∃ y : N.carrier, q = S.outCollar (halfLineMk 0, y) ∧ q' = T.outCollar (halfLineMk 0, y) := by
  constructor
  · intro h
    rcases (collapsed_mk_eq_iff W).1 h with h | ⟨y, u, u', hu, hu'⟩
    · exact absurd h
        (Set.disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar (mem_range_self _)
          ⟨_, ·.symm⟩)
    · exact ⟨y, (exists_of_sourceCollar_eq_sidePoint W hu).1,
        (exists_of_targetCollar_eq_sidePoint W hu').1⟩
  · rintro ⟨y, rfl, rfl⟩
    rw [sourceCollar_corner W y, targetCollar_corner W y]
    exact mk_sidePoint W 0 1 y

end ShortProofs.TuraevViroExtended
