/-
The pieces of a fill over the curves of its trace, and the fills of parts of a trace.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellInterior
import Canon.Lemmas.Manifold3.EquivariantSphere.EquivariantFill
import Canon.Lemmas.Manifold3.EquivariantSphere.TraceCurves

/-!
# The pieces of a fill

Over each curve of a trace on a rim a fill has a piece, the wall over the curve with the cap over
its region.  Pieces are compact and connected and two of them meet only in the trace.  An open and
closed part of a trace is a trace with some of the curves, so its fill is made of some of the
pieces, and the fill is the disjoint union of the two complementary ones.

## Main definitions

* `EquivariantSphere.piece`: the wall and cap over a curve.

## Main results

* `EquivariantSphere.IsTrace.eq_or_mem_of_mem_piece`: pieces meet only in the trace.
* `EquivariantSphere.IsTrace.isTrace_part`, `EquivariantSphere.IsTrace.isFillData_part`: parts.
* `EquivariantSphere.IsTrace.eq_of_isPreconnected_fill`: a connected fill has no proper part.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {τ σ : Set (V → ℝ)} {q : Finset V → V → ℝ}
  {r : Finset V → Set (V → ℝ) → ℝ} {s s' : Finset V} {x y p : V → ℝ}

/-- The wall over the curve through a point and the cap over its region. -/
def piece (τ : Set (V → ℝ)) (q : Finset V → V → ℝ) (r : Finset V → Set (V → ℝ) → ℝ)
    (s : Finset V) (x : V → ℝ) : Set (V → ℝ) :=
  image2 (radial s) (Icc (r s (curveAt τ s x)) 1) (curveAt τ s x) ∪
    radial s (r s (curveAt τ s x)) '' region s (curveAt τ s x) (q s)

/-- A point at share one is the point of the boundary. -/
theorem radial_one (s : Finset V) (p : V → ℝ) : radial s 1 p = p := by
  simp [radial]

/-- The radial coordinates are continuous. -/
theorem continuous_radial (s : Finset V) :
    Continuous fun z : ℝ × (V → ℝ) => radial s z.1 z.2 :=
  (continuous_fst.smul continuous_snd).add
    ((continuous_const.sub continuous_fst).smul continuous_const)

/-- A fill is the union of its pieces. -/
theorem fill_eq_iUnion_piece :
    fill T τ q r = ⋃ s ∈ T, ⋃ x ∈ τ ∩ rim s, piece τ q r s x :=
  rfl

/-- A point of a piece lies in the fill. -/
theorem mem_fill_of_mem_piece (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) (h : p ∈ piece τ q r s x) :
    p ∈ fill T τ q r :=
  mem_iUnion₂.2 ⟨s, hs, mem_iUnion₂.2 ⟨x, hx, h⟩⟩

/-- A point is on its piece. -/
theorem mem_piece (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) :
    x ∈ piece τ q r s x :=
  Or.inl ⟨1, ⟨(hd.depth_mem s hs x hx).2.le, le_rfl⟩, x, mem_curveAt hx, radial_one s x⟩

/-- A point of a piece in radial coordinates. -/
theorem exists_radial_of_mem_piece (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s)
    (h : p ∈ piece τ q r s x) :
    ∃ t ∈ Icc (r s (curveAt τ s x)) 1, ∃ z ∈ rim s, radial s t z = p ∧
      (z ∈ curveAt τ s x ∨ t = r s (curveAt τ s x) ∧ z ∈ region s (curveAt τ s x) (q s)) := by
  rcases h with ⟨t, ht, z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨t, ht, z, (curveAt_subset _ _ _ hz).2, rfl, Or.inl hz⟩
  · exact ⟨_, ⟨le_rfl, (hd.depth_mem s hs x hx).2.le⟩, z, hz.1, rfl, Or.inr ⟨rfl, hz⟩⟩

/-- The curve through a point of a curve is that curve. -/
theorem curveAt_eq_of_mem_curveAt (h : y ∈ curveAt τ s x) : curveAt τ s x = curveAt τ s y :=
  connectedComponentIn_eq h

/-- **Pieces meet only in the trace**: a point of the pieces of two curves is a point of the
trace on both, unless the curves are one. -/
theorem IsTrace.eq_or_mem_of_mem_piece (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) (hs : s ∈ T) (hs' : s' ∈ T) (hx : x ∈ τ ∩ rim s)
    (hy : y ∈ τ ∩ rim s') (hpx : p ∈ piece τ q r s x) (hpy : p ∈ piece τ q r s' y) :
    (s = s' ∧ curveAt τ s x = curveAt τ s' y) ∨
      p ∈ curveAt τ s x ∧ p ∈ curveAt τ s' y := by
  obtain ⟨t, ht, z, hz, hzp, hcx⟩ := exists_radial_of_mem_piece hd hs hx hpx
  obtain ⟨t', ht', z', hz', hzp', hcy⟩ := exists_radial_of_mem_piece hd hs' hy hpy
  obtain ⟨hr0, hr1⟩ := hd.depth_mem s hs x hx
  obtain ⟨hr0', hr1'⟩ := hd.depth_mem s' hs' y hy
  rcases radial_eq_radial (hT.card_eq s hs) (hT.card_eq s' hs') hz hz'
    ⟨hr0.trans_le ht.1, ht.2⟩ ⟨hr0'.trans_le ht'.1, ht'.2⟩ (hzp.trans hzp'.symm) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [radial_one] at hzp
    subst hzp
    exact Or.inr ⟨hcx.resolve_right fun h => hr1.ne h.1.symm,
      hcy.resolve_right fun h => hr1'.ne h.1.symm⟩
  left
  refine ⟨rfl, by_contra fun hne => ?_⟩
  have hq := hd.marker_mem s hs
  rcases hτ.region_cases hT hs hx hy hq with h | h | h | h
  · exact hne h
  · rcases hcy with hcy | ⟨rfl, -⟩
    · rcases hcx with hcx | ⟨-, hcx⟩
      · exact hne ((curveAt_eq_of_mem_curveAt hcx).trans (curveAt_eq_of_mem_curveAt hcy).symm)
      · exact (h hcx).2 hcy
    · refine not_le_of_gt
        (hd.depth_lt s hs x hx y hy ((h.trans sdiff_subset).ssubset_of_ne fun he => ?_)) ht.1
      exact (h (he ▸ curveAt_subset_region τ s y (q s) (mem_curveAt hy))).2 (mem_curveAt hy)
  · rcases hcx with hcx | ⟨rfl, -⟩
    · rcases hcy with hcy | ⟨-, hcy⟩
      · exact hne ((curveAt_eq_of_mem_curveAt hcx).trans (curveAt_eq_of_mem_curveAt hcy).symm)
      · exact (h hcy).2 hcx
    · refine not_le_of_gt
        (hd.depth_lt s hs y hy x hx ((h.trans sdiff_subset).ssubset_of_ne fun he => ?_)) ht'.1
      exact (h (he ▸ curveAt_subset_region τ s x (q s) (mem_curveAt hx))).2 (mem_curveAt hx)
  · exact disjoint_left.1 h (hcx.elim (fun e => curveAt_subset_region _ _ _ _ e) fun e => e.2)
      (hcy.elim (fun e => curveAt_subset_region _ _ _ _ e) fun e => e.2)

/-- A piece is compact. -/
theorem IsTrace.isCompact_piece (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) :
    IsCompact (piece τ q r s x) := by
  obtain ⟨d, hdi, hdr, -⟩ := hτ.exists_region_disc hT hs hx (hd.marker_mem s hs)
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine IsCompact.union ?_ ?_
  · rw [← image_prod]
    exact (isCompact_Icc.prod (isCompact_of_isJordanCurve
      (hτ.isJordanCurve_curveAt hT hs hx))).image (continuous_radial s)
  · rw [← hdr]
    exact (isCompact_range hdi.continuous).image
      ((continuous_radial s).comp (continuous_const.prodMk continuous_id))

/-- A piece is connected. -/
theorem IsTrace.isPreconnected_piece_fill (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) :
    IsPreconnected (piece τ q r s x) := by
  obtain ⟨d, hdi, hdr, -⟩ := hτ.exists_region_disc hT hs hx (hd.marker_mem s hs)
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  refine IsPreconnected.union (radial s (r s (curveAt τ s x)) x)
    ⟨_, ⟨le_rfl, (hd.depth_mem s hs x hx).2.le⟩, x, mem_curveAt hx, rfl⟩
    (mem_image_of_mem _ (curveAt_subset_region _ _ _ _ (mem_curveAt hx))) ?_ ?_
  · rw [← image_prod]
    exact (isPreconnected_Icc.prod isPreconnected_connectedComponentIn).image _
      (continuous_radial s).continuousOn
  · rw [← hdr]
    exact (isPreconnected_range hdi.continuous).image _
      ((continuous_radial s).comp (continuous_const.prodMk continuous_id)).continuousOn

/-- The tetrahedra and curves of a trace are finitely many. -/
theorem IsTrace.finite_pairs (hT : IsManifoldComplex T) (hτ : IsTrace T τ) :
    {a : Finset V × Set (V → ℝ) | a.1 ∈ T ∧ ∃ x ∈ τ ∩ rim a.1, curveAt τ a.1 x = a.2}.Finite := by
  have hpol : τ ⊆ polyhedron T := fun z hz => (hτ.subset_interior hz).1
  refine ((finite_cells_of_isCompact hT hτ.isCompact hpol).biUnion fun s hs =>
    (hτ.finite_curves hT hs.1).image (Prod.mk s)).subset ?_
  rintro ⟨s, c⟩ ⟨hs, x, hx, hc⟩
  exact mem_biUnion ⟨hs, x, hx.2.1, hx.1⟩ ⟨c, ⟨x, hx, hc⟩, rfl⟩

/-- A fill is compact. -/
theorem IsTrace.isCompact_fill (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) : IsCompact (fill T τ q r) := by
  let pairs := {a : Finset V × Set (V → ℝ) | a.1 ∈ T ∧ ∃ x ∈ τ ∩ rim a.1, curveAt τ a.1 x = a.2}
  have h : fill T τ q r = ⋃ a ∈ pairs,
      image2 (radial a.1) (Icc (r a.1 a.2) 1) a.2 ∪
        radial a.1 (r a.1 a.2) '' region a.1 a.2 (q a.1) := by
    ext p
    simp only [fill_eq_iUnion_piece, mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, x, hx, h⟩
      exact ⟨(s, curveAt τ s x), ⟨hs, x, hx, rfl⟩, h⟩
    · rintro ⟨⟨s, c⟩, ⟨hs, x, hx, hc⟩, h⟩
      obtain rfl : curveAt τ s x = c := hc
      exact ⟨s, hs, x, hx, h⟩
  rw [h]
  refine (hτ.finite_pairs hT).isCompact_biUnion ?_
  rintro ⟨s, c⟩ ⟨hs, x, hx, hc⟩
  obtain rfl : curveAt τ s x = c := hc
  exact hτ.isCompact_piece hT hd hs hx

/-- The trace lies on its fill. -/
theorem IsTrace.subset_fill (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) : τ ⊆ fill T τ q r := fun z hz => by
  obtain ⟨s, hs, hzs⟩ := exists_mem_rim_of_mem_skeleton hT (hτ.subset_skeleton hz)
  exact mem_fill_of_mem_piece hs ⟨hz, hzs⟩ (mem_piece hd hs ⟨hz, hzs⟩)

/-! ### Open and closed parts -/

/-- A connected subset of the trace meeting an open and closed part lies in it. -/
theorem subset_part {P : Set (V → ℝ)} (hP : IsPreconnected P) (hPτ : P ⊆ τ) (hσ : IsClosed σ)
    (hσ' : IsClosed (τ \ σ)) (hne : (P ∩ σ).Nonempty) : P ⊆ σ :=
  (isPreconnected_iff_subset_of_disjoint_closed.1 hP σ (τ \ σ) hσ hσ'
    (fun z hz => (em (z ∈ σ)).imp_right fun h => ⟨hPτ hz, h⟩)
    (by rw [inter_sdiff_self, inter_empty])).resolve_right fun h => by
      obtain ⟨z, hz, hzσ⟩ := hne
      exact (h hz).2 hzσ

/-- A curve of a trace meeting an open and closed part lies in it and is a curve of it. -/
theorem curveAt_part (hsub : σ ⊆ τ) (hσ : IsClosed σ) (hσ' : IsClosed (τ \ σ))
    (hx : x ∈ σ ∩ rim s) : curveAt τ s x ⊆ σ ∧ curveAt σ s x = curveAt τ s x := by
  have hxτ : x ∈ τ ∩ rim s := ⟨hsub hx.1, hx.2⟩
  have hin : curveAt τ s x ⊆ σ :=
    subset_part isPreconnected_connectedComponentIn (fun z hz => (curveAt_subset _ _ _ hz).1)
      hσ hσ' ⟨x, mem_curveAt hxτ, hx.1⟩
  exact ⟨hin, (connectedComponentIn_mono _ (inter_subset_inter_left _ hsub)).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_curveAt hxτ)
      fun z hz => ⟨hin hz, (curveAt_subset _ _ _ hz).2⟩)⟩

/-- An open and closed part of a trace is a trace. -/
theorem IsTrace.isTrace_part (hτ : IsTrace T τ) (hsub : σ ⊆ τ) (hσ : IsClosed σ)
    (hσ' : IsClosed (τ \ σ)) : IsTrace T σ where
  isCompact := hτ.isCompact.of_isClosed_subset hσ hsub
  subset_skeleton := hsub.trans hτ.subset_skeleton
  subset_interior := hsub.trans hτ.subset_interior
  avoids_vertices p hp := hτ.avoids_vertices p (hsub hp)
  finite_edge_points := hτ.finite_edge_points.subset (inter_subset_inter_left _ hsub)
  exists_pieces F hF hFT := by
    obtain ⟨S, hfin, hS, hdis, hun⟩ := hτ.exists_pieces F hF hFT
    refine ⟨{A ∈ S | A ⊆ σ}, hfin.subset fun _ h => h.1, fun A hA => hS A hA.1,
      hdis.subset fun _ h => h.1, ?_⟩
    ext z
    constructor
    · rintro ⟨A, ⟨hA, hAσ⟩, hz⟩
      exact ⟨hAσ hz, (hun.subset ⟨A, hA, hz⟩).2⟩
    · rintro ⟨hzσ, hzF⟩
      obtain ⟨A, hA, hz⟩ := hun.superset ⟨hsub hzσ, hzF⟩
      refine ⟨A, ⟨hA, ?_⟩, hz⟩
      exact subset_part (isPreconnected_piece (hS A hA))
        (fun w hw => (hun.subset ⟨A, hA, hw⟩).1) hσ hσ' ⟨z, hz, hzσ⟩

/-- Fill data restrict to an open and closed part. -/
theorem IsTrace.isFillData_part (hd : IsFillData T τ q r) (hsub : σ ⊆ τ) (hσ : IsClosed σ)
    (hσ' : IsClosed (τ \ σ)) : IsFillData T σ q r where
  marker_mem s hs := ⟨(hd.marker_mem s hs).1, fun h => (hd.marker_mem s hs).2 (hsub h)⟩
  depth_mem s hs x hx := by
    rw [(curveAt_part hsub hσ hσ' hx).2]
    exact hd.depth_mem s hs x ⟨hsub hx.1, hx.2⟩
  depth_lt s hs x hx y hy := by
    rw [(curveAt_part hsub hσ hσ' hx).2, (curveAt_part hsub hσ hσ' hy).2]
    exact hd.depth_lt s hs x ⟨hsub hx.1, hx.2⟩ y ⟨hsub hy.1, hy.2⟩

/-- A piece of a part is a piece of the trace. -/
theorem piece_part (hsub : σ ⊆ τ) (hσ : IsClosed σ) (hσ' : IsClosed (τ \ σ))
    (hx : x ∈ σ ∩ rim s) : piece σ q r s x = piece τ q r s x := by
  rw [piece, piece, (curveAt_part hsub hσ hσ' hx).2]

/-- **A connected fill has no proper part.** -/
theorem IsTrace.eq_of_isPreconnected_fill (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) (hc : IsPreconnected (fill T τ q r)) (hsub : σ ⊆ τ)
    (hσ : IsClosed σ) (hσ' : IsClosed (τ \ σ)) (hne : σ.Nonempty) : σ = τ := by
  have hσ'' : IsClosed (τ \ (τ \ σ)) := by rwa [sdiff_sdiff_cancel_left hsub]
  have hcov : fill T τ q r ⊆ fill T σ q r ∪ fill T (τ \ σ) q r := fun p hp => by
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    by_cases hxσ : x ∈ σ
    · exact Or.inl (mem_fill_of_mem_piece hs ⟨hxσ, hx.2⟩
        (by rwa [piece_part hsub hσ hσ' ⟨hxσ, hx.2⟩]))
    · exact Or.inr (mem_fill_of_mem_piece hs ⟨⟨hx.1, hxσ⟩, hx.2⟩
        (by rwa [piece_part sdiff_subset hσ' hσ'' ⟨⟨hx.1, hxσ⟩, hx.2⟩]))
  have hdisj : fill T σ q r ∩ fill T (τ \ σ) q r = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp, hp'⟩ => ?_
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨s', hs', hp'⟩ := mem_iUnion₂.1 hp'
    obtain ⟨y, hy, hp'⟩ := mem_iUnion₂.1 hp'
    change p ∈ piece σ q r s x at hp
    change p ∈ piece (τ \ σ) q r s' y at hp'
    rw [piece_part hsub hσ hσ' hx] at hp
    rw [piece_part sdiff_subset hσ' hσ'' hy] at hp'
    have hxσ := (curveAt_part hsub hσ hσ' hx).1
    have hyσ := (curveAt_part sdiff_subset hσ' hσ'' hy).1
    rcases hτ.eq_or_mem_of_mem_piece hT hd hs hs' ⟨hsub hx.1, hx.2⟩ ⟨hy.1.1, hy.2⟩ hp hp' with
      ⟨rfl, he⟩ | ⟨h₁, h₂⟩
    · exact (hyσ (he ▸ mem_curveAt ⟨hsub hx.1, hx.2⟩)).2 hx.1
    · exact (hyσ h₂).2 (hxσ h₁)
  by_contra hne'
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, hw, hwσ⟩ := not_subset.1 fun h => hne' (hsub.antisymm h)
  have hτσ := hτ.isTrace_part hsub hσ hσ'
  have hdσ := IsTrace.isFillData_part hd hsub hσ hσ'
  have hτσ' := hτ.isTrace_part sdiff_subset hσ' hσ''
  have hdσ' := IsTrace.isFillData_part hd sdiff_subset hσ' hσ''
  obtain ⟨p, -, hp⟩ := isPreconnected_closed_iff.1 hc _ _ (hτσ.isCompact_fill hT hdσ).isClosed
    (hτσ'.isCompact_fill hT hdσ').isClosed hcov
    ⟨z, hτ.subset_fill hT hd (hsub hz), hτσ.subset_fill hT hdσ hz⟩
    ⟨w, hτ.subset_fill hT hd hw, hτσ'.subset_fill hT hdσ' ⟨hw, hwσ⟩⟩
  rwa [hdisj] at hp

end EquivariantSphere
