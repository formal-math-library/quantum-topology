import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Checks.OpenClosed.CollarFaces

/-!
# Bordisms between one-dimensional bordisms are open-closed cobordisms

A bordism `W` between two one-dimensional bordisms `S` and `T` from `M` to `N`,
`BordismB.TwoBordism`, is a surface with corners whose faces are `S`, `T` and the segments over the
points of `M` and `N`. It is an open-closed cobordism, `OpenClosedBordism`, from the curve `S` to
the curve `T`, and its free boundary consists of the segments.

## Main definitions and results

* `SharedLemmasB.OpenClosedCells.curve`: a one-dimensional bordism as a compact oriented curve.
* `SharedLemmasB.OpenClosedCells.cobordism`: the open-closed cobordism.
* `SharedLemmasB.OpenClosedCells.freeBoundary_cobordism`: its free boundary.
* `SharedLemmasB.OpenClosedCells.cobordism_equiv`: equivalent bordisms give equivalent cobordisms.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SharedLemmasB.OpenClosedCells

/-- A corner of a surface with corners is a boundary point. -/
theorem mem_boundary_of_isCornerPoint {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) V] {v : V}
    (hv : IsCornerPoint v) : v ∈ quarterPlane.boundary V := by
  change extChartAt quarterPlane v v ∈ frontier (range quarterPlane)
  have h : range quarterPlane = range (𝓡∂ 1) ×ˢ range (𝓡∂ 1) := prod_range_range_eq.symm
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier (range (𝓡∂ 1)) := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    rfl
  rw [show extChartAt quarterPlane v v = 0 from hv, h, frontier_prod_eq]
  exact Or.inl ⟨frontier_subset_closure h0, h0⟩

variable {M N : BordismB.ClosedOrientedManifold 0}

/-- A one-dimensional bordism between oriented points is a compact oriented curve. -/
def curve (S : BordismB M N) : CompactOrientedCurve :=
  have : SecondCountableTopology (EuclideanHalfSpace (0 + 1)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (0 + 1)) S.carrier
  { carrier := S.carrier
    topologicalSpace := S.topologicalSpace
    chartedSpace := S.chartedSpace
    isManifold := S.isManifold
    orientation := S.orientation }

/-- The boundary of a bordism consists of the points of its two ends. -/
theorem boundary_eq_union_range (S : BordismB M N) : (𝓡∂ (0 + 1)).boundary S.carrier =
    range (fun x => S.inCollar (halfLineMk 0, x)) ∪
      range fun y => S.outCollar (halfLineMk 0, y) := by
  rw [S.boundary_eq, Unoriented.BordismB.TwoBordism.image_coord_zero,
    Unoriented.BordismB.TwoBordism.image_coord_zero]

variable {S T : BordismB M N} (W : BordismB.TwoBordism S T)

/-- The corners of a bordism between one-dimensional bordisms are end points of the source or of
the target. -/
theorem exists_of_isCornerPoint (w : W.carrier) (hw : IsCornerPoint w) :
    (∃ x ∈ (𝓡∂ 1).boundary S.carrier, W.sourceCollar (halfLineMk 0, x) = w) ∨
      ∃ y ∈ (𝓡∂ 1).boundary T.carrier, W.targetCollar (halfLineMk 0, y) = w := by
  let : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W.carrier :=
    W.chartedSpace
  have : IsManifold quarterPlane ∞ W.carrier := W.isManifold
  have key {C : Type} [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 1) C]
      [IsManifold (𝓡∂ 1) ∞ C] {κ : EuclideanHalfSpace 1 × C → W.carrier} {c : C}
      (hκ : IsLocalDiffeomorph quarterPlane quarterPlane ∞ κ) (hc : κ (halfLineMk 0, c) = w) :
      c ∈ (𝓡∂ 1).boundary C := by
    rw [← hc] at hw
    exact ((Checks.isCornerPoint_prod_iff _ _).1 ((hκ _).isCornerPoint_iff.1 hw)).2
  have hw' := mem_boundary_of_isCornerPoint hw
  have hb : w ∈ ((𝓡∂ 1).prod (𝓡∂ (0 + 1))).boundary W.forget.carrier := hw'
  rw [W.forget.boundary_eq_union_range] at hb
  rcases hb with (⟨x, hx⟩ | ⟨y, hy⟩) | ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨x, key W.isLocalDiffeomorph_sourceCollar hx, hx⟩
  · exact Or.inr ⟨y, key W.isLocalDiffeomorph_targetCollar hy, hy⟩
  · have h : c ∈ (𝓡∂ (0 + 1)).boundary (BordismB.cylinder M).carrier :=
      key (C := (BordismB.cylinder M).carrier) (c := c) W.isLocalDiffeomorph_inCollar hc
    rw [boundary_eq_union_range] at h
    rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨_, (boundary_eq_union_range S).ge (Or.inl ⟨x, rfl⟩),
        (W.forget.sourceCollar_inCollar_zero x).trans hc⟩
    · exact Or.inr ⟨_, (boundary_eq_union_range T).ge (Or.inl ⟨x, rfl⟩),
        (W.forget.targetCollar_inCollar_zero x).trans hc⟩
  · have h : c ∈ (𝓡∂ (0 + 1)).boundary (BordismB.cylinder N).carrier :=
      key (C := (BordismB.cylinder N).carrier) (c := c) W.isLocalDiffeomorph_outCollar hc
    rw [boundary_eq_union_range] at h
    rcases h with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨_, (boundary_eq_union_range S).ge (Or.inr ⟨y, rfl⟩),
        (W.forget.sourceCollar_outCollar_zero y).trans hc⟩
    · exact Or.inr ⟨_, (boundary_eq_union_range T).ge (Or.inr ⟨y, rfl⟩),
        (W.forget.targetCollar_outCollar_zero y).trans hc⟩

/-- A bordism between one-dimensional bordisms `S` and `T` is an open-closed cobordism from the
curve `S` to the curve `T`. -/
def cobordism : OpenClosedBordism (curve S) (curve T) where
  carrier := W.carrier
  topologicalSpace := W.topologicalSpace
  chartedSpace := W.chartedSpace
  isManifold := W.isManifold
  orientation := W.orientation
  inEnd x := W.sourceCollar (halfLineMk 0, x)
  outEnd y := W.targetCollar (halfLineMk 0, y)
  exists_collars := ⟨W.sourceCollar, W.targetCollar,
    ⟨W.isLocalDiffeomorph_sourceCollar, W.injective_sourceCollar, W.preserves_sourceCollar,
      fun _ => rfl⟩,
    ⟨W.isLocalDiffeomorph_targetCollar, W.injective_targetCollar, W.reverses_targetCollar,
      fun _ => rfl⟩, W.disjoint_range_sourceCollar_targetCollar⟩
  corner_mem := exists_of_isCornerPoint W

/-- The free boundary of the open-closed cobordism consists of the segments over the points of `M`
and `N`. -/
theorem freeBoundary_cobordism : (cobordism W).freeBoundary =
    range (fun c : (BordismB.cylinder M).carrier => W.inCollar (halfLineMk 0, c)) ∪
      range fun c : (BordismB.cylinder N).carrier => W.outCollar (halfLineMk 0, c) := by
  have hb : quarterPlane.boundary (cobordism W).carrier = _ := W.forget.boundary_eq_union_range
  have h0 {ε : ℝ} (hε : 0 < ε) : (halfLineMk 0).1 0 < ε :=
    Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε
  obtain ⟨ε₁, hε₁, h₁⟩ := W.forget.exists_of_sourceCollar_eq_inCollar_zero
  obtain ⟨ε₂, hε₂, h₂⟩ := W.forget.exists_of_sourceCollar_eq_outCollar_zero
  obtain ⟨ε₃, hε₃, h₃⟩ := W.forget.exists_of_targetCollar_eq_inCollar_zero
  obtain ⟨ε₄, hε₄, h₄⟩ := W.forget.exists_of_targetCollar_eq_outCollar_zero
  have hint {F : BordismB M N} {x : F.carrier} (hx : x ∈ (𝓡∂ (0 + 1)).interior F.carrier)
      (h : (∃ a, x = F.inCollar (halfLineMk 0, a)) ∨ ∃ b, x = F.outCollar (halfLineMk 0, b)) :
      False := by
    refine disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hx ?_
    rw [boundary_eq_union_range]
    exact h.imp (fun ⟨a, ha⟩ => ⟨a, ha.symm⟩) fun ⟨b, hb⟩ => ⟨b, hb.symm⟩
  rw [OpenClosedBordism.freeBoundary, hb]
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨(⟨x, rfl⟩ | ⟨y, rfl⟩) | hw, hn⟩
    · have hx : x ∈ (𝓡∂ (0 + 1)).boundary S.carrier := by
        rw [← ModelWithCorners.compl_interior]
        exact fun hx => hn (Or.inl ⟨x, hx, rfl⟩)
      rw [boundary_eq_union_range] at hx
      rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨_, (W.forget.sourceCollar_inCollar_zero a).symm⟩
      · exact Or.inr ⟨_, (W.forget.sourceCollar_outCollar_zero b).symm⟩
    · have hy : y ∈ (𝓡∂ (0 + 1)).boundary T.carrier := by
        rw [← ModelWithCorners.compl_interior]
        exact fun hy => hn (Or.inr ⟨y, hy, rfl⟩)
      rw [boundary_eq_union_range] at hy
      rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨_, (W.forget.targetCollar_inCollar_zero a).symm⟩
      · exact Or.inr ⟨_, (W.forget.targetCollar_outCollar_zero b).symm⟩
    · exact hw
  · rintro w hw
    refine ⟨Or.inr hw, ?_⟩
    rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · rcases hw with ⟨c, hc⟩ | ⟨c, hc⟩
      · obtain ⟨a, ha, -⟩ := h₁ _ x c (h0 hε₁) hc.symm
        exact hint (F := S) hx (Or.inl ⟨a, ha⟩)
      · obtain ⟨a, ha, -⟩ := h₂ _ x c (h0 hε₂) hc.symm
        exact hint (F := S) hx (Or.inr ⟨a, ha⟩)
    · rcases hw with ⟨c, hc⟩ | ⟨c, hc⟩
      · obtain ⟨a, ha, -⟩ := h₃ _ y c (h0 hε₃) hc.symm
        exact hint (F := T) hy (Or.inl ⟨a, ha⟩)
      · obtain ⟨a, ha, -⟩ := h₄ _ y c (h0 hε₄) hc.symm
        exact hint (F := T) hy (Or.inr ⟨a, ha⟩)

/-- Equivalent bordisms between one-dimensional bordisms give equivalent open-closed
cobordisms. -/
theorem cobordism_equiv {W W' : BordismB.TwoBordism S T} (h : W.Equiv W') :
    (cobordism W).Equiv (cobordism W') := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, -, -⟩ := h
  have h0 := Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε
  exact ⟨ψ, hψ, fun x => hs (halfLineMk 0, x) h0, fun y => ht (halfLineMk 0, y) h0⟩

end SharedLemmasB.OpenClosedCells
