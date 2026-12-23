import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Canon.Other.Proofs.Lemmas.Manifold.SideCollarBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels

/-!
# The part of a manifold on chosen sides of a collared set

A set of vertices of the tree of a collared set that is kept by the group picks the components of
the complement whose pieces lie in it. When at every point of the set exactly one of the two sides
is picked, these components and the set form a closed manifold part bounded by the set, and the
paths in it keep the vertex of a class.

## Main definitions

* `Canon.TwoSidedCut.closedPart`: the set with the components over chosen vertices.
* `Canon.TwoSidedCut.partVertex`: the vertex on the chosen side of a class.

## Main results

* `Canon.TwoSidedCut.isTopologicalManifoldWithBoundary_closedPart`
* `Canon.TwoSidedCut.partVertex_trans`: paths in the part keep the vertex.
* `Canon.TwoSidedCut.isPathConnected_closedPart`
* `Canon.TwoSidedCut.isPi1Injective_closedPart`
* `Canon.TwoSidedCut.isFlatSide_closedPart_sdiff`
-/

noncomputable section

open Set Topology Filter MulAction
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}
  (O : Set (Piece x₀ C.surfaceᶜ))

/-- The set and the points off it all whose classes lie in vertices of `O`. -/
def closedPart : Set M :=
  C.surface ∪ {x | ∃ h : x ∈ C.surfaceᶜ, ∀ p : Quotient x₀ x, Piece.of h p ∈ O}

theorem surface_subset_closedPart : C.surface ⊆ C.closedPart O := subset_union_left

open scoped Classical in
/-- The vertex of a class: its own off the set, the one on the side of `σ` on it. -/
def partVertex {σ : C.surface → ℝ} (hσ : ∀ s, σ s ≠ 0) (x : M) (p : Quotient x₀ x) :
    Piece x₀ C.surfaceᶜ :=
  if h : x ∈ C.surface then C.side (hσ ⟨x, h⟩) (Piece.of h p) else Piece.of (W := C.surfaceᶜ) h p

theorem partVertex_of_mem {σ : C.surface → ℝ} (hσ : ∀ s, σ s ≠ 0) {x : M} (h : x ∈ C.surface)
    (p : Quotient x₀ x) :
    C.partVertex hσ x p = C.side (hσ ⟨x, h⟩) (Piece.of h p) :=
  dif_pos h

variable {O} (hO : ∀ (g : FundamentalGroup M x₀), ∀ v ∈ O, g • v ∈ O)
include hO

/-- One class decides whether a point is in the part. -/
theorem mem_closedPart_of_mem {x : M} (h : x ∈ C.surfaceᶜ) {p : Quotient x₀ x}
    (hp : Piece.of h p ∈ O) : x ∈ C.closedPart O :=
  .inr ⟨h, fun p' => by
    convert hO (FundamentalGroup.fromPath (p'.trans p.symm))⁻¹ _ hp using 1
    rw [Piece.smul_of, inv_inv]
    refine congrArg (Piece.of h) ?_
    show p' = (p'.trans p.symm).trans p
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]⟩

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M] [T2Space M]

private theorem eventually_mem_closedPart_iff {x : M} (hx : x ∈ C.surfaceᶜ) :
    ∀ᶠ y in 𝓝 x, y ∈ C.closedPart O ↔ x ∈ C.closedPart O := by
  obtain ⟨N, ⟨hN, hxN, hNc⟩, hNS⟩ := (isOpen_isPathConnected_basis x).mem_iff.1
    (C.isCompact.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [hN.mem_nhds hxN] with y hy
  obtain ⟨η, hη⟩ := hNc.joinedIn x hxN y hy
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ x
  have h := Piece.of_trans hx (hNS hy) (qmk γ) η fun t => hNS (hη t)
  refine ⟨fun hy' => ?_, fun hx' => ?_⟩
  · obtain ⟨_, h'⟩ := hy'.resolve_left (hNS hy)
    exact C.mem_closedPart_of_mem hO hx (h ▸ h' _)
  · obtain ⟨_, h'⟩ := hx'.resolve_left hx
    exact C.mem_closedPart_of_mem hO (hNS hy) (h.symm ▸ h' _)

theorem isOpen_closedPart_sdiff : IsOpen (C.closedPart O \ C.surface) :=
  isOpen_iff_eventually.2 fun x hx => by
    filter_upwards [C.eventually_mem_closedPart_iff hO hx.2,
      C.isCompact.isClosed.isOpen_compl.mem_nhds hx.2] with y h hy
    exact ⟨h.2 hx.1, hy⟩

theorem isClosed_closedPart : IsClosed (C.closedPart O) :=
  isOpen_compl_iff.1 <| isOpen_iff_eventually.2 fun x hx => by
    have hxS : x ∈ C.surfaceᶜ := fun h => hx (.inl h)
    filter_upwards [C.eventually_mem_closedPart_iff hO hxS] with y h hy
    exact hx (h.1 hy)

variable {σ : C.surface → ℝ} (hσ : ∀ s, σ s ≠ 0)
  (hin : ∀ (s : C.surface) (p : Quotient x₀ (s : M)), C.side (hσ s) (Piece.of s.2 p) ∈ O)
  (hout : ∀ (s : C.surface) (p : Quotient x₀ (s : M)),
    C.side (neg_ne_zero.2 (hσ s)) (Piece.of s.2 p) ∉ O)
include hin hout

omit [LocallyPathConnectedSpace M] [T2Space M] in
/-- In the collar the part is the closed half on the chosen side. -/
theorem collar_mem_closedPart_iff (t : C.surface) (r : ℝ) :
    C.collar (t, r) ∈ C.closedPart O ↔ 0 ≤ σ t * r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [closedPart, C.collar_mem_surface_iff]
  have hr' : C.collar (t, r) ∈ C.surfaceᶜ := fun h => hr (C.collar_mem_surface_iff.1 h)
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ (C.collar (t, r))
  rcases (mul_ne_zero (hσ t) hr).lt_or_gt with h | h
  · refine iff_of_false (fun hR => ?_) h.not_ge
    refine hout t ((qmk γ).trans (C.out t r).symm) ?_
    have he := C.side_edgeAt (neg_ne_zero.2 (hσ t)) hr (by linarith) (qmk γ)
    rw [edgeAt] at he
    exact he ▸ (hR.resolve_left hr').2 _
  · refine iff_of_true ?_ h.le
    have he := C.side_edgeAt (hσ t) hr h (qmk γ)
    rw [edgeAt] at he
    exact C.mem_closedPart_of_mem hO hr' (he ▸ hin t _)

/-- The part is a manifold bounded by the set. -/
theorem isTopologicalManifoldWithBoundary_closedPart [SecondCountableTopology M]
    (hM : manifoldInterior 3 M = univ) (hS : manifoldInterior 2 C.surface = univ)
    (hσc : IsLocallyConstant σ) :
    IsTopologicalManifoldWithBoundary 3 (C.closedPart O) ∧
      Subtype.val '' manifoldBoundary 3 (C.closedPart O) = C.surface := by
  choose c hc using fun x : C.surface => (hS.symm ▸ mem_univ x : x ∈ manifoldInterior 2 C.surface)
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }
  have hσ' : Continuous σ := hσc.continuous
  let τ : C.surface × ℝ ≃ₜ C.surface × ℝ :=
    { toFun := fun z => (z.1, -σ z.1 * z.2)
      invFun := fun z => (z.1, (-σ z.1)⁻¹ * z.2)
      left_inv := fun z => Prod.ext rfl (inv_mul_cancel_left₀ (neg_ne_zero.2 (hσ _)) _)
      right_inv := fun z => Prod.ext rfl (mul_inv_cancel_left₀ (neg_ne_zero.2 (hσ _)) _)
      continuous_toFun := continuous_fst.prodMk ((hσ'.comp continuous_fst).neg.mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk ((((hσ'.comp continuous_fst).neg).inv₀
        fun z => neg_ne_zero.2 (hσ _)).mul continuous_snd) }
  have hC' : IsOpenEmbedding (C.collar ∘ τ) := C.isOpenEmbedding.comp τ.isOpenEmbedding
  have hmid : (range fun t : C.surface => (C.collar ∘ τ) (t, 0)) = C.surface := by
    ext x
    simp [τ, C.collar_zero]
  obtain ⟨hRm, hRb⟩ := isTopologicalManifoldWithBoundary_of_sideCollar hM hC'
    (U := C.closedPart O)
    (fun p => by
      show C.collar (p.1, -σ p.1 * p.2) ∈ _ ↔ _
      rw [C.collar_mem_closedPart_iff hO hσ hin hout,
        show σ p.1 * (-σ p.1 * p.2) = σ p.1 * σ p.1 * -p.2 by ring,
        mul_nonneg_iff_of_pos_left (mul_self_pos.2 (hσ _)), neg_nonneg])
    (by rw [hmid]; exact C.isOpen_closedPart_sdiff hO)
  exact ⟨hRm, hmid ▸ hRb⟩

omit [LocallyPathConnectedSpace M] in
/-- Paths in the part keep the vertex. -/
theorem partVertex_trans (hσc : IsLocallyConstant σ) {x y : M} (hx : x ∈ C.closedPart O)
    (hy : y ∈ C.closedPart O) (p : Quotient x₀ x) (η : Path x y)
    (hη : ∀ t, η t ∈ C.closedPart O) :
    C.partVertex hσ y (p.trans (qmk η)) = C.partVertex hσ x p := by
  refine apply_trans_eq_of_local (fun z _ q => C.partVertex hσ z q) (fun z hz => ?_) hx hy p η hη
  by_cases hzS : z ∈ C.surface
  · -- near a point of the set, the collar over a neighbourhood where the side is constant
    obtain ⟨N, hN, hzN, hNc⟩ := hσc.exists_open (⟨z, hzS⟩ : C.surface)
    refine ⟨C.collar '' (N ×ˢ univ), (C.isOpenEmbedding.isOpenMap _ (hN.prod isOpen_univ)).mem_nhds
      ⟨(⟨z, hzS⟩, 0), ⟨hzN, trivial⟩, C.collar_zero _⟩, fun x y hx hy q η hη => ?_⟩
    have hsub : ∀ {w}, w ∈ C.collar '' (N ×ˢ univ) → w ∈ range C.collar :=
      fun ⟨a, _, ha⟩ => ⟨a, ha⟩
    have key : ∀ {w : M} (hw : w ∈ C.collar '' (N ×ˢ univ)) (_ : w ∈ C.closedPart O)
        (q : Quotient x₀ w), C.partVertex hσ w q =
          C.side (hσ ⟨z, hzS⟩) (C.collarLabelling.toFun w (hsub hw) q) := by
      rintro _ ⟨⟨t, r⟩, ⟨ht, -⟩, rfl⟩ hwR q
      have hside : ∀ e : Piece x₀ C.surface, C.side (hσ ⟨z, hzS⟩) e = C.side (hσ t) e := fun e => by
        simp only [hNc t ht]
      rw [C.collarLabelling_collar, hside]
      by_cases hr : C.collar (t, r) ∈ C.surface
      · obtain rfl := C.collar_mem_surface_iff.1 hr
        have ht' : (⟨C.collar (t, 0), hr⟩ : C.surface) = t := Subtype.ext (C.collar_zero t)
        rw [C.partVertex_of_mem hσ hr]
        simp only [ht']
        congr 1
        have h := C.edgeAt_of_mem (x₀ := x₀) (x := C.collar (t, 0)) (hx := hr) (z := (t, 0))
          (Prod.ext (Subtype.ext (C.collar_zero t).symm) rfl) rfl q
        rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h
        exact h.symm
      · have hr0 : r ≠ 0 := fun h => hr (C.collar_mem_surface_iff.2 h)
        exact (dif_neg hr).trans (C.side_edgeAt (hσ t) hr0 (lt_of_le_of_ne
          ((C.collar_mem_closedPart_iff hO hσ hin hout t r).1 hwR)
          (mul_ne_zero (hσ t) hr0).symm) q).symm
    have hx' : x ∈ C.collar '' (N ×ˢ univ) := η.source ▸ (hη 0).1
    have hy' : y ∈ C.collar '' (N ×ˢ univ) := η.target ▸ (hη 1).1
    rw [key hx' hx, key hy' hy,
      C.collarLabelling.map_path x y (hsub hx') (hsub hy') q η fun t => hsub (hη t).1]
  · refine ⟨C.surfaceᶜ, C.isCompact.isClosed.isOpen_compl.mem_nhds hzS,
      fun x y hx hy q η hη => ?_⟩
    have hx' : x ∈ C.surfaceᶜ := η.source ▸ (hη 0).1
    have hy' : y ∈ C.surfaceᶜ := η.target ▸ (hη 1).1
    simp only [partVertex, dif_neg hx', dif_neg hy']
    rw [Piece.of_trans hx' hy' q η fun t => (hη t).1]

/-- The part is π₁-injective when the complement of the set is. -/
theorem isPi1Injective_closedPart [SecondCountableTopology M] [CompactSpace M]
    (hM : manifoldInterior 3 M = univ) (hS : manifoldInterior 2 C.surface = univ)
    (hσc : IsLocallyConstant σ) (hinj : IsPi1Injective C.surfaceᶜ) :
    IsPi1Injective (C.closedPart O) := fun x => by
  obtain ⟨hRm, hRb⟩ :=
    C.isTopologicalManifoldWithBoundary_closedPart hO hσ hin hout hM hS hσc
  let K := C.closedPart O
  have : CompactSpace K := isCompact_iff_compactSpace.1 (C.isClosed_closedPart hO).isCompact
  have hint : ∀ z : K, z ∈ manifoldInterior 3 K ↔ (z : M) ∈ C.surfaceᶜ := fun z => by
    rw [show z ∈ manifoldInterior 3 K ↔ z ∉ manifoldBoundary 3 K from not_not.symm,
      mem_compl_iff, ← hRb, Subtype.val_injective.mem_set_image]
  obtain ⟨F, hF0, -, -, hF1⟩ :=
    hRm.exists_push_into_interior isOpen_univ isCompact_univ (subset_univ _)
  let U : Set ↥C.surfaceᶜ := Subtype.val ⁻¹' K
  let ιU : C(U, M) := ⟨fun z => z.1.1, by fun_prop⟩
  let G : C(K, U) := ⟨fun z => ⟨⟨F (1, z), (hint _).1 (hF1 z trivial)⟩, (F (1, z)).2⟩, by fun_prop⟩
  let H : C(U, K) := ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩
  let ι : C(K, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hU : IsClopen U := by
    refine ⟨(C.isClosed_closedPart hO).preimage continuous_subtype_val, ?_⟩
    convert (C.isOpen_closedPart_sdiff hO).preimage
      (continuous_subtype_val : Continuous (Subtype.val : ↥C.surfaceᶜ → M)) using 1
    exact Set.ext fun z => ⟨fun h => ⟨h, z.2⟩, And.left⟩
  let Φ : (ContinuousMap.id K).Homotopy (H.comp G) :=
    { toContinuousMap := F
      map_zero_left := hF0
      map_one_left := fun z => rfl }
  have hG : Function.Injective (FundamentalGroup.map G x) :=
    fundamentalGroup_map_injective_of_comp
      (fundamentalGroup_map_injective_of_homotopic ⟨Φ⟩ (fundamentalGroup_map_id_injective x))
  have hUS : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, ↥C.surfaceᶜ)) (G x)) :=
    (bijective_map_val_of_connectedComponent_subset (L := U) (x := (G x).1) (G x).2
      (hU.connectedComponent_subset (G x).2)).1
  refine fundamentalGroup_map_injective_of_homotopic (f := ιU.comp G) (g := ι)
    ⟨{ toFun := fun q => F (unitInterval.symm q.1, q.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => congrArg (fun t => (F (t, z) : M)) unitInterval.symm_zero
       map_one_left := fun z => by
         show (F (unitInterval.symm 1, z) : M) = z
         rw [unitInterval.symm_one, hF0] }⟩ ?_
  have h : Function.Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, M)).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, ↥C.surfaceᶜ))) (G x)) := fun a b hab =>
    hUS ((hinj _) (by rwa [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]))
  intro a b hab
  exact hG (a₁ := a) (a₂ := b) (h (by
    rwa [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]))

/-- Off the set the part is a flat side, with the part as closure and the set as frontier. -/
theorem isFlatSide_closedPart_sdiff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hS : manifoldInterior 2 C.surface = univ) (hσc : IsLocallyConstant σ) :
    IsFlatSide (C.closedPart O \ C.surface) ∧
      closure (C.closedPart O \ C.surface) = C.closedPart O ∧
      frontier (C.closedPart O \ C.surface) = C.surface := by
  set U := C.closedPart O \ C.surface
  have hcol : ∀ t r, C.collar (t, r) ∈ U ↔ 0 < σ t * r := fun t r => by
    rw [Set.mem_sdiff, C.collar_mem_closedPart_iff hO hσ hin hout, C.collar_mem_surface_iff]
    exact ⟨fun h => lt_of_le_of_ne h.1 (mul_ne_zero (hσ t) h.2).symm,
      fun h => ⟨h.le, right_ne_zero_of_mul h.ne'⟩⟩
  have hcl : closure U = C.closedPart O := by
    refine Subset.antisymm (closure_minimal sdiff_subset (C.isClosed_closedPart hO)) fun x hx => ?_
    by_cases hxS : x ∈ C.surface
    · have hc : Continuous fun u : ℝ => C.collar (⟨x, hxS⟩, u * σ ⟨x, hxS⟩) :=
        C.isOpenEmbedding.continuous.comp (by fun_prop)
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        ((hc.tendsto' 0 x (by rw [zero_mul, C.collar_zero])).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [hcol]
      nlinarith [mul_self_pos.2 (hσ ⟨x, hxS⟩)]
    · exact subset_closure ⟨hx, hxS⟩
  have hfr : frontier U = C.surface := by
    rw [(C.isOpen_closedPart_sdiff hO).frontier_eq, hcl]
    exact Set.ext fun x => ⟨fun h => not_not.1 fun hx => h.2 ⟨h.1, hx⟩,
      fun h => ⟨C.surface_subset_closedPart O h, fun h' => h'.2 h⟩⟩
  refine ⟨⟨C.isOpen_closedPart_sdiff hO, fun x hx => ?_⟩, hcl, hfr⟩
  rw [hfr] at hx
  obtain ⟨N, hN, hxN, hNc⟩ := hσc.exists_open (⟨x, hx⟩ : C.surface)
  obtain ⟨c, hc⟩ : (⟨x, hx⟩ : C.surface) ∈ manifoldInterior 2 C.surface := hS ▸ mem_univ _
  have : Nonempty (C.surface × ℝ) := ⟨(⟨x, hx⟩, 0)⟩
  let L : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun a => !₂[a.2, a.1 0, a.1 1]
      invFun := fun v => (!₂[v 1, v 2], v 0)
      left_inv := fun a => Prod.ext (PiLp.ext fun l => by fin_cases l <;> simp) (by simp)
      right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set K := C.isOpenEmbedding.toOpenPartialHomeomorph C.collar
  refine ⟨K.symm.trans (((c.restrOpen N hN).prod
    (Homeomorph.mulLeft₀ (σ ⟨x, hx⟩) (hσ _)).toOpenPartialHomeomorph).trans
      L.toOpenPartialHomeomorph), ?_, ?_⟩
  · have hK : K.symm x = (⟨x, hx⟩, 0) :=
      C.isOpenEmbedding.injective
        ((K.right_inv (by simpa [K] using C.surface_subset_range hx)).trans
        (C.collar_zero ⟨x, hx⟩).symm)
    simp [K, C.surface_subset_range hx] at hK ⊢
    rw [hK]
    exact ⟨hc, hxN⟩
  · intro y hy
    obtain ⟨hyK, hy'⟩ := hy
    obtain ⟨⟨t, r⟩, rfl⟩ : y ∈ range C.collar := by simpa [K] using hyK
    have hK : K.symm (C.collar (t, r)) = (t, r) := K.left_inv (mem_univ (t, r))
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_symm, mem_inter_iff,
      mem_preimage] at hy'
    rw [hcol]
    have ht : t ∈ N := by
      have := hy'.1
      rw [hK] at this
      exact this.1.2
    show _ ↔ 0 < L ((c (K.symm (C.collar (t, r))).1, σ ⟨x, hx⟩ * (K.symm (C.collar (t, r))).2)) 0
    rw [hK, hNc t ht]
    simp [L]

omit hin hout in
omit [LocallyPathConnectedSpace M] [T2Space M] in
/-- The part is path connected when its vertices are one orbit and every component of the set
reaches it from inside. -/
theorem isPathConnected_closedPart {v : Piece x₀ C.surfaceᶜ} (hv : v ∈ O)
    (hOv : O ⊆ orbit (FundamentalGroup M x₀) v)
    (hcol : ∀ s : C.surface, ∃ r : ℝ, r ≠ 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      C.collar (s, u * r) ∈ C.closedPart O) :
    IsPathConnected (C.closedPart O) := by
  obtain ⟨z, hz, p, rfl⟩ := v.exists_of
  have hzO := C.mem_closedPart_of_mem hO hz hv
  have hoff : ∀ {y}, y ∈ C.closedPart O → y ∉ C.surface → JoinedIn (C.closedPart O) z y := by
    intro y hy hyS
    obtain ⟨_, hy'⟩ := hy.resolve_left hyS
    obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ y
    obtain ⟨g, hg⟩ := hOv (hy' (qmk γ))
    change g • Piece.of hz p = _ at hg
    rw [Piece.smul_of] at hg
    obtain ⟨η, hη, hγ⟩ := Piece.of_eq_of_iff.1 hg
    refine ⟨η, fun u => C.mem_closedPart_of_mem hO (hη u)
      (p := (g⁻¹.toPath.trans p).trans (qmk (initialSegment η u))) ?_⟩
    rw [Piece.of_trans hz (hη u) _ (initialSegment η u) fun w => by
      obtain ⟨w', hw'⟩ : ∃ w', initialSegment η u w = η w' := ⟨_, rfl⟩
      exact hw' ▸ hη w', ← Piece.smul_of]
    exact hO g _ hv
  refine ⟨z, hzO, fun {y} hy => ?_⟩
  by_cases hyS : y ∈ C.surface
  · obtain ⟨r, hr, hcr⟩ := hcol ⟨y, hyS⟩
    refine (hoff (y := C.collar (⟨y, hyS⟩, r)) (by simpa using hcr 1 (by simp)) fun h =>
      hr (C.collar_mem_surface_iff.1 h)).trans (JoinedIn.symm ?_)
    refine ⟨(C.fibrePath ⟨y, hyS⟩ 0 r).cast (C.collar_zero ⟨y, hyS⟩).symm rfl, fun u => ?_⟩
    rw [Path.cast_coe, fibrePath_apply, AffineMap.lineMap_apply_ring', sub_zero, add_zero]
    exact hcr u u.2
  · exact hoff hy hyS

end Canon.TwoSidedCut

end
