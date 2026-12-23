import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The children of an admissible cut

Every component of an admissible cut is a child, and the children of one width are finitely many.
In a simply connected manifold, if the edge of the piece is connected and the sheet meets it in
each of its components, the edge of each child is connected: the child and the closure of the rest
are connected and meet in it.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_isChildOfWidth`
* `Canon.Sutured.Piece.IsSheet.exists_children`
* `Canon.Sutured.Piece.IsAdmissibleWidth.isConnected_nonpos`
* `Canon.Sutured.Piece.IsChildOfWidth.isConnected_edge`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

/-! ### The sets of a child -/

theorem IsChildOfWidth.height_eq (hc : P.IsChildOfWidth φ ε P') {x : N} (hx : x ∈ P'.side) :
    P'.height x = P.cutHeight φ ε x :=
  have ⟨_, _, ⟨_, _, hU, he⟩, _⟩ := hc
  he (hU hx)

theorem IsChildOfWidth.cutHeight_nonneg (hc : P.IsChildOfWidth φ ε P') :
    P'.side ⊆ {x | 0 ≤ P.cutHeight φ ε x} := fun x hx => by
  show (0 : ℝ) ≤ P.cutHeight φ ε x
  rw [← hc.height_eq hx]
  exact hx

theorem IsChildOfWidth.edge_eq (hc : P.IsChildOfWidth φ ε P') :
    P'.edge = P'.side ∩ {x | P.cutHeight φ ε x = 0} := by
  refine Set.ext fun x => ⟨fun (hx : P'.height x = 0) => ?_, fun hx => ?_⟩
  · have hs : x ∈ P'.side := hx.ge
    exact ⟨hs, show _ = _ by rw [← hc.height_eq hs, hx]⟩
  · show P'.height x = 0
    rw [hc.height_eq hx.1]
    exact hx.2

theorem IsChildOfWidth.sutures_eq (hc : P.IsChildOfWidth φ ε P') :
    P'.sutures = P'.edge ∩ {x | P.cutSign φ x = 0} :=
  Set.ext fun x => ⟨fun h => ⟨h.1, ((hc.2.2.2.1 x h.1).2).1 h.2⟩,
    fun h => ⟨h.1, ((hc.2.2.2.1 x h.1).2).2 h.2⟩⟩

theorem IsChildOfWidth.rPlus_eq (hc : P.IsChildOfWidth φ ε P') :
    P'.rPlus = P'.edge ∩ {x | 0 ≤ P.cutSign φ x} :=
  Set.ext fun x => and_congr_right fun h => by
    show (0 : ℝ) ≤ P'.sign x ↔ (0 : ℝ) ≤ P.cutSign φ x
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ 0 (P.cutSign φ x)]
    exact or_congr (hc.2.2.2.1 x h).1 (hc.2.2.2.1 x h).2

theorem IsChildOfWidth.rMinus_eq (hc : P.IsChildOfWidth φ ε P') :
    P'.rMinus = P'.edge ∩ {x | P.cutSign φ x ≤ 0} :=
  Set.ext fun x => and_congr_right fun h => by
    show P'.sign x ≤ (0 : ℝ) ↔ P.cutSign φ x ≤ (0 : ℝ)
    rw [← not_lt, ← not_lt, (hc.2.2.2.1 x h).1]

/-- A child lies inside the piece, off the sheet. -/
theorem IsChildOfWidth.side_subset (hc : P.IsChildOfWidth φ ε P') :
    P'.side ⊆ {x | 0 < P.height x} \ P.sheet φ := fun _ hx =>
  P.cutHeight_nonneg_subset hc.1.1 (hc.cutHeight_nonneg hx)

/-! ### Existence -/

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- Every component of an admissible cut is a child, with a multiple of the suture function of
the cut. -/
theorem IsSheet.exists_isChildOfWidth_scaled (hφ : P.IsSheet φ) (h : P.IsAdmissibleWidth φ ε)
    {x : N} (hx : 0 ≤ P.cutHeight φ ε x) :
    ∃ P' : Piece N, P.IsChildOfWidth φ ε P' ∧
      P'.side = connectedComponentIn {y | 0 ≤ P.cutHeight φ ε y} x ∧
      ∃ C > (0 : ℝ), P'.sign = fun y => C * P.cutSign φ y := by
  obtain ⟨hh, hreg⟩ := h.2 ε ⟨h.1, le_rfl⟩
  have := hh.locallyPathConnectedSpace
  obtain ⟨h', hh', ⟨U, hU, hCU, he⟩, hside, -, hedge⟩ := hh.exists_component_eqOn hx
  have hs := contMDiff_cutSign (P := P) hφ.contMDiff
  have hnear : ∀ y, h' y = 0 → h' =ᶠ[𝓝 y] P.cutHeight φ ε := fun y hy =>
    he.eventuallyEq_of_mem (hU.mem_nhds (hCU (hedge.le hy).1))
  -- a multiple of the suture function whose band is transversal
  obtain ⟨W, hW, hzW, hWt⟩ : ∃ W : Set N, IsOpen W ∧ {y | h' y = 0 ∧ P.cutSign φ y = 0} ⊆ W ∧
      ∀ y ∈ W, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun z => (P.cutHeight φ ε z, P.cutSign φ z)) y) :=
    ⟨_, isOpen_interior, fun y hy => mem_interior_iff_mem_nhds.2
      (eventually_surjective_mfderiv_prod hh.contMDiff hs
        (hreg y (hedge.le hy.1).2 hy.2)), interior_subset⟩
  obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ y, h' y = 0 → y ∉ W → m ≤ |P.cutSign φ y| := by
    rcases ({y | h' y = 0} \ W).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun y hy hy' => absurd (h0.le ⟨hy, hy'⟩) (notMem_empty y)⟩
    obtain ⟨z, hz, hmin⟩ := (hh'.isCompact_zeros.diff hW).exists_isMinOn hne
      hs.continuous.abs.continuousOn
    exact ⟨_, abs_pos.2 fun h0 => hz.2 (hzW ⟨hz.1, h0⟩), fun y hy hy' => hmin ⟨hy, hy'⟩⟩
  set c := 2 / m
  have hc : 0 < c := by positivity
  refine ⟨{
    height := h'
    sign := fun y => c * P.cutSign φ y
    filled := {y | (h' y = 0 ∧ c * P.cutSign φ y = 0) ∧
      ∃ z ∈ closure (connectedComponentIn (P.sutureFilm φ ε) y),
        z ∈ P.filled ∨ P.IsParallelToFilled φ z}
    isCompactSide := hh'
    contMDiff_sign := contMDiff_const.mul hs
    transverse := fun y hy hys => ?_
    isConnected := by rw [hside]; exact isConnected_connectedComponentIn_iff.2 hx
    filled_subset := fun y hy => hy.1
    filled_components := fun y hy z hz => ?_
  }, ⟨h, ⟨x, hx, hside⟩, ⟨U, hU, hside.le.trans hCU, he⟩,
    fun y _ => ⟨mul_pos_iff_of_pos_left hc, mul_eq_zero_iff_left hc.ne'⟩,
    fun y hy => ⟨fun hf => hf.2, fun hf => ⟨hy, hf⟩⟩⟩, hside, c, hc, rfl⟩
  · have hyW : y ∈ W := by
      by_contra hyW
      rw [abs_mul, abs_of_pos hc] at hys
      have h1 := mul_le_mul_of_nonneg_left (hmle y hy hyW) hc.le
      rw [div_mul_cancel₀ _ hm.ne'] at h1
      linarith
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hev : (fun z => (h' z, c * P.cutSign φ z)) =ᶠ[𝓝 y]
        L ∘ fun z => (P.cutHeight φ ε z, P.cutSign φ z) := by
      filter_upwards [hnear y hy] with z hz
      simp [L, hz]
    rw [hev.mfderiv_eq, mfderiv_comp y L.differentiableAt.mdifferentiableAt
      ((hh.contMDiff.prodMk_space hs y).mdifferentiableAt (by simp)), L.mfderiv_eq]
    have hL : Surjective L := fun p => ⟨(p.1, p.2 / c), by simp [L, mul_div_cancel₀ _ hc.ne']⟩
    exact hL.comp (hWt y hyW)
  · have hzs := connectedComponentIn_subset _ _ hz
    have hzf : z ∈ connectedComponentIn (P.sutureFilm φ ε) y := by
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (show y ∈ {w | h' w = 0 ∧ c * P.cutSign φ w = 0} from hy.1))
        (fun w hw => ?_) hz
      obtain ⟨hw0, hws⟩ := connectedComponentIn_subset _ _ hw
      have hwε : cutGauge φ w * P.height w = ε := sub_eq_zero.1 (hedge.le hw0).2
      exact ⟨hwε.symm ▸ ⟨h.1, le_rfl⟩, (mul_eq_zero_iff_left hc.ne').1 hws⟩
    exact ⟨hzs, connectedComponentIn_eq hzf ▸ hy.2⟩

/-- Every component of an admissible cut is a child. -/
theorem IsSheet.exists_isChildOfWidth (hφ : P.IsSheet φ) (h : P.IsAdmissibleWidth φ ε) {x : N}
    (hx : 0 ≤ P.cutHeight φ ε x) :
    ∃ P' : Piece N, P.IsChildOfWidth φ ε P' ∧
      P'.side = connectedComponentIn {y | 0 ≤ P.cutHeight φ ε y} x :=
  have ⟨P', hc, hside, _⟩ := hφ.exists_isChildOfWidth_scaled h hx
  ⟨P', hc, hside⟩

/-- The children of one width are finitely many and cover the cut. -/
theorem IsSheet.exists_children (hφ : P.IsSheet φ) (h : P.IsAdmissibleWidth φ ε) :
    ∃ (m : ℕ) (Q : Fin m → Piece N), (∀ i, P.IsChildOfWidth φ ε (Q i)) ∧
      Pairwise (Disjoint on fun i => (Q i).side) ∧
      ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x} := by
  obtain ⟨hh, -⟩ := h.2 ε ⟨h.1, le_rfl⟩
  set X := {x | 0 ≤ P.cutHeight φ ε x}
  have : LocallyPathConnectedSpace X := hh.locallyPathConnectedSpace
  have : CompactSpace X := isCompact_iff_compactSpace.1 hh.isCompact
  have : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  let r : ConnectedComponents X → X := surjInv ConnectedComponents.surjective_coe
  have hr : ∀ d, ((r d : X) : ConnectedComponents X) = d :=
    surjInv_eq ConnectedComponents.surjective_coe
  choose Q hQ hQs using fun d => hφ.exists_isChildOfWidth h (r d).2
  have heq : ∀ (z : X) d, ((z : N) ∈ (Q d).side ↔ ((z : ConnectedComponents X) = d)) :=
    fun z d => by
    rw [hQs, connectedComponentIn_eq_image (show ((r d : X) : N) ∈ X from (r d).2),
      Subtype.val_injective.mem_set_image, Subtype.coe_eta, ← ConnectedComponents.coe_eq_coe', hr]
  refine ⟨_, fun i => Q ((Fintype.equivFin (ConnectedComponents X)).symm i), fun i => hQ _,
    fun i j hij => disjoint_left.2 fun z hzi hzj => hij ?_, subset_antisymm
      (iUnion_subset fun i => (hQ _).cutHeight_nonneg) fun z hz => ?_⟩
  · have hz := (hQ _).cutHeight_nonneg hzi
    exact (Fintype.equivFin _).symm.injective
      (((heq ⟨z, hz⟩ _).1 hzi).symm.trans ((heq ⟨z, hz⟩ _).1 hzj))
  · exact mem_iUnion.2 ⟨Fintype.equivFin _ ((⟨z, hz⟩ : X) : ConnectedComponents X),
      (heq ⟨z, hz⟩ _).2 (Equiv.symm_apply_apply _ _).symm⟩

/-- A child is one of a family of all children of its width. -/
theorem IsChildOfWidth.exists_children_mem (hφ : P.IsSheet φ) (hc : P.IsChildOfWidth φ ε P') :
    ∃ (m : ℕ) (Q : Fin m → Piece N), (∀ i, P.IsChildOfWidth φ ε (Q i)) ∧
      Pairwise (Disjoint on fun i => (Q i).side) ∧
      ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x} ∧ ∃ i, Q i = P' := by
  obtain ⟨m, Q, hQ, hd, hU⟩ := hφ.exists_children hc.1
  obtain ⟨z, hz⟩ := P'.isConnected.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.ge (hc.cutHeight_nonneg hz))
  have hside : (Q i).side = P'.side := by
    obtain ⟨-, ⟨a, -, ha⟩, -⟩ := hQ i
    obtain ⟨-, ⟨b, -, hb⟩, -⟩ := hc
    rw [ha, hb, connectedComponentIn_eq (ha.le hi), connectedComponentIn_eq (hb.le hz)]
  have hsides : ∀ j, (update Q i P' j).side = (Q j).side := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, hside]
    · rw [update_of_ne hj]
  refine ⟨m, update Q i P', fun j => ?_, ?_, ?_, i, update_self _ _ _⟩
  · rcases eq_or_ne j i with rfl | hj
    · rwa [update_self]
    · rw [update_of_ne hj]; exact hQ j
  · simpa only [Pairwise, onFun, hsides] using hd
  · simpa only [hsides] using hU

/-! ### The edge of a child -/

omit [SigmaCompactSpace N] in
/-- If the edge of the piece is connected and each component of the sheet meets it, the closed
complement of an admissible cut is connected. -/
theorem IsAdmissibleWidth.isConnected_nonpos [ConnectedSpace N] (h : P.IsAdmissibleWidth φ ε)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hE : IsConnected P.edge) :
    IsConnected {y | P.cutHeight φ ε y ≤ 0} := by
  obtain ⟨e, he⟩ := hE.nonempty
  set f := P.cutHeight φ ε
  have hfle : ∀ y, P.height y ≤ 0 → f y ≤ 0 := fun y hy =>
    sub_nonpos.2 ((mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hy).trans h.1.le)
  refine ⟨⟨e, hfle e (le_of_eq he)⟩, ?_⟩
  -- the closed complement of the piece, joined to the sheet, is connected
  have hK : IsPreconnected {y | P.height y ≤ 0} :=
    isPreconnected_of_isClosed_of_union_eq_univ (isClosed_le P.continuous_height continuous_const)
      P.isCompact_side.isClosed (eq_univ_of_forall fun y => le_total (P.height y) 0)
      ((show P.edge = {y | P.height y ≤ 0} ∩ P.side from Set.ext fun y =>
        ⟨fun h => ⟨h.le, h.ge⟩, fun h => h.1.antisymm h.2⟩) ▸ hE.2)
  set S := {y | P.height y ≤ 0} ∪ P.sheet φ
  have hS : IsPreconnected S := isPreconnected_of_forall e fun y hy => by
    rcases hy with hy | hy
    · exact ⟨_, subset_union_left, le_of_eq he, hy, hK⟩
    obtain ⟨z, hz, hze⟩ := hm y hy
    exact ⟨_ ∪ connectedComponentIn (P.sheet φ) y,
      union_subset_union_right _ (connectedComponentIn_subset _ _), .inl (le_of_eq he),
      .inr (mem_connectedComponentIn hy),
      hK.union z (le_of_eq hze) hz isPreconnected_connectedComponentIn⟩
  -- so is the part of the manifold under the cut
  have hSf : S ⊆ {y | f y ≤ 0} := by
    rintro y (hy | hy)
    · exact hfle y hy
    · show cutGauge φ y * P.height y - ε ≤ 0
      simp [cutGauge, hy.2, h.1.le]
  refine isPreconnected_of_forall e fun y hy => ?_
  rcases le_total (P.height y) 0 with hy0 | hy0
  · exact ⟨S, hSf, .inl (le_of_eq he), .inl hy0, hS⟩
  obtain ⟨z, hz, hze⟩ := h.inter_nonempty hφ hy0 hy
  exact ⟨S ∪ connectedComponentIn {w | 0 ≤ P.height w ∧ P.cutHeight φ ε w ≤ 0} y,
    union_subset hSf ((connectedComponentIn_subset _ _).trans fun w hw => hw.2),
    .inl (.inl (le_of_eq he)), .inr (mem_connectedComponentIn ⟨hy0, hy⟩),
    hS.union z (hze.imp le_of_eq id) hz isPreconnected_connectedComponentIn⟩

/-- In a simply connected manifold the edge of a child is connected, if that of the piece is and
every component of the sheet meets it. -/
theorem IsChildOfWidth.isConnected_edge [SimplyConnectedSpace N] (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hE : IsConnected P.edge) (hc : P.IsChildOfWidth φ ε P') :
    IsConnected P'.edge := by
  have := Manifold.metrizableSpace (𝓡 3) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨e, he⟩ := hE.nonempty
  obtain ⟨hh, -⟩ := hc.1.2 ε ⟨hc.1.1, le_rfl⟩
  have hcont := hh.contMDiff.continuous
  set f := P.cutHeight φ ε
  set X := {y | 0 ≤ f y}
  have := hh.locallyPathConnectedSpace
  have hfe : f e < 0 := by
    show cutGauge φ e * P.height e - ε < 0
    rw [show P.height e = 0 from he, mul_zero, zero_sub, neg_lt_zero]
    exact hc.1.1
  have hL : IsPreconnected {y | f y ≤ 0} := (hc.1.isConnected_nonpos hφ hm hE).2
  have hcl : ∀ y ∈ X, IsClosed (connectedComponentIn X y) := fun y hy => by
    rw [connectedComponentIn_eq_image hy]
    exact hh.isCompact.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  have hopen : ∀ y ∈ X, IsOpen (connectedComponentIn X y ∩ {w | 0 < f w}) := fun y hy => by
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨y, hy⟩ : X)))
    rw [connectedComponentIn_eq_image hy, ← hOc, Subtype.image_preimage_coe, inter_comm X,
      inter_assoc, show X ∩ {w | 0 < f w} = {w | 0 < f w} from
        inter_eq_right.2 fun w (hw : 0 < f w) => (show w ∈ X from hw.le)]
    exact hO.inter (isOpen_lt continuous_const hcont)
  -- each component of the cut reaches its boundary
  have hreach : ∀ y ∈ X, ∃ w ∈ connectedComponentIn X y, f w ≤ 0 := fun y hy => by
    by_contra! hne
    have hpos : connectedComponentIn X y ∩ {w | 0 < f w} = connectedComponentIn X y :=
      inter_eq_left.2 hne
    have huniv := IsClopen.eq_univ ⟨hcl y hy, hpos ▸ hopen y hy⟩ ⟨y, mem_connectedComponentIn hy⟩
    exact hfe.not_ge ((connectedComponentIn_subset X y) (huniv.ge (mem_univ e)))
  obtain ⟨x₀, hx₀, hside⟩ := hc.2.1
  set C := connectedComponentIn X x₀
  -- and the closure of the complement of the child
  set B := (C ∩ {w | 0 < f w})ᶜ
  have hB : IsPreconnected B := isPreconnected_of_forall e fun y hy => by
    have hLB : {w | f w ≤ 0} ⊆ B := fun w hw hw' => (show 0 < f w from hw'.2).not_ge hw
    rcases le_or_gt (f y) 0 with hy0 | hy0
    · exact ⟨_, hLB, hfe.le, hy0, hL⟩
    obtain ⟨z, hz, hz0⟩ := hreach y hy0.le
    refine ⟨_ ∪ connectedComponentIn X y, union_subset hLB fun w hw hw' => hy ⟨?_, hy0⟩,
      .inl hfe.le, .inr (mem_connectedComponentIn hy0.le),
      hL.union z hz0 hz isPreconnected_connectedComponentIn⟩
    rw [show C = connectedComponentIn X y from
      (connectedComponentIn_eq hw'.1).trans (connectedComponentIn_eq hw).symm]
    exact mem_connectedComponentIn hy0.le
  have hCB : C ∩ B = P'.edge := by
    rw [hc.edge_eq, hside]
    exact Set.ext fun w => ⟨fun hw => ⟨hw.1, le_antisymm (not_lt.1 fun h => hw.2 ⟨hw.1, h⟩)
      (connectedComponentIn_subset X x₀ hw.1 : 0 ≤ f w)⟩,
      fun hw => ⟨hw.1, fun h => (h.2 : 0 < f w).ne' hw.2⟩⟩
  rw [← hCB]
  refine ⟨?_, isPreconnected_inter_of_isClosed_of_union_eq_univ (hcl x₀ hx₀)
    (hopen x₀ hx₀).isClosed_compl isPreconnected_connectedComponentIn hB ?_⟩
  · obtain ⟨w, hw, hw0⟩ := hreach x₀ hx₀
    exact ⟨w, hw, fun h => (h.2 : 0 < f w).not_ge hw0⟩
  · exact eq_univ_of_forall fun w => (em (w ∈ C)).imp id fun hw h => hw h.1

theorem IsChild.isConnected_edge [SimplyConnectedSpace N] (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hE : IsConnected P.edge) (hc : P.IsChild φ P') :
    IsConnected P'.edge :=
  have ⟨_, hc⟩ := hc
  hc.isConnected_edge hφ hm hE

end Canon.Sutured.Piece

end
