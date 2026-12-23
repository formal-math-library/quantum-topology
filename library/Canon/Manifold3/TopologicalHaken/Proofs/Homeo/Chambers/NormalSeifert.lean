/-
A toral piece with an infinite cyclic normal subgroup in every boundary group is Seifert fibred.
-/
import Canon.Bridge.Proofs.TorusTheorem.Assembly
import Canon.Bridge.Proofs.TorusTheorem.ToralPiece
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FixedSubtree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalSlope
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSlope
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.ToralPiece

/-!
# A normal cyclic subgroup of a toral piece gives a fibration

Let a class of infinite order of a toral piece span a normal subgroup and fix every boundary
plane.  It fixes the tree of a least torus decomposition, as a vertex farthest from the fixed ones
would have one plane only.  So it lies in the group of each piece and of each torus, each piece
has a fibration with its slope, and no torus is needed.

## Main results

* `LowDimensionalTopology.Chambers.exists_ne_planes`: a toral piece has two planes.
* `LowDimensionalTopology.Chambers.nonempty_seifertFibration_of_normal`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary curveClass)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece cutSet)

namespace LowDimensionalTopology.Chambers

/-- A toral piece has two planes. -/
theorem exists_ne_planes {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) (x₀ : X) :
    ∃ u w : Piece x₀ (manifoldBoundary 3 X), u ≠ w := by
  by_contra! h
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := hX.isOrientableManifold.1
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨z, hz⟩ := hX.boundary_nonempty
  let γ : Path x₀ z := PathConnectedSpace.somePath _ _
  have hconn : IsConnected (manifoldBoundary 3 X) :=
    ⟨⟨z, hz⟩, isPreconnected_of_forall z fun y hy => by
      obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1
        (h (Piece.of hz (qmk γ)) (Piece.of hy (qmk (PathConnectedSpace.somePath x₀ y))))
      exact ⟨range η, range_subset_iff.2 hη, η.source_mem_range, η.target_mem_range,
        isPreconnected_range η.continuous⟩⟩
  have : ConnectedSpace (manifoldBoundary 3 X) := isConnected_iff_connectedSpace.1 hconn
  have := (hM.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : PathConnectedSpace (manifoldBoundary 3 X) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hns : IsEmpty (manifoldBoundary 3 X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    obtain ⟨e⟩ := hX.nonempty_torus z hz
    exact ⟨fun s => Canon.isEmpty_sphere_homeomorph_torus.false
      (((Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hz).symm).trans
        e).symm.trans s)⟩
  refine hM.not_bijective_map_of_connected_boundary IsEmbedding.subtypeVal Subtype.range_val
    hns ⟨z, hz⟩ (ι := ⟨Subtype.val, continuous_subtype_val⟩) ⟨hX.isPi1Injective _, fun g => ?_⟩
  obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath γ).surjective g
  exact TorusTheorem.mem_range_of_smul_eq ⟨z, hz⟩ γ (h _ _)

variable {M : Type} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ : M}

/-- The collar line from the collared set. -/
def outPath (C : TwoSidedCut M) (y : C.surface) (τ : ℝ) : Path (y : M) (C.collar (y, τ)) :=
  (C.fibrePath y 0 τ).cast (C.collar_zero y).symm rfl

/-- A loop of the set carried along the collar is the pushed loop. -/
theorem mulEquivOfPath_outPath {y : C.surface} (a : FundamentalGroup C.surface y) (τ : ℝ) :
    fundamentalGroupMulEquivOfPath (outPath C y τ)
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)) y a) =
      FundamentalGroup.map (pushMap C τ) y a := by
  induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
  have h := C.out_trans_collar (l.prod (Path.refl τ))
  show (C.out y τ).symm.trans ((qmk (l.map continuous_subtype_val)).trans (C.out y τ)) =
    qmk (l.map (pushMap C τ).continuous)
  rw [show qmk (l.map continuous_subtype_val) = qmk (((l.prod (Path.refl τ)).map
      continuous_fst).map continuous_subtype_val) from rfl, ← h,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]
  rfl

/-- Out along a path and back. -/
theorem mulEquivOfPath_symm {a b : M} (p : Path a b) (f : FundamentalGroup M b) :
    fundamentalGroupMulEquivOfPath p (fundamentalGroupMulEquivOfPath p.symm f) = f := by
  simpa using FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply p.symm f

/-- A class in the group of a subset along a path, moved along the path. -/
theorem exists_map_eq_of_mem_pi1Image {W : Set M} {y : M} (hy : y ∈ W) (δ : Path x₀ y)
    {c : FundamentalGroup M x₀} (h : c ∈ Canon.CharacterVariety.pi1Image W ⟨y, hy⟩ δ) :
    ∃ a, fundamentalGroupMulEquivOfPath δ c =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, M)) ⟨y, hy⟩ a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, (fundamentalGroupMulEquivOfPath δ).apply_symm_apply _⟩

section Fixed

variable [T2Space M] {c : FundamentalGroup M x₀}

/-- A class that fixes every vertex is a loop of the set at every point of it. -/
theorem mem_pi1Image_of_fixed [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hfix : ∀ v : Piece x₀ C.surfaceᶜ, c • v = v) (y : C.surface) (δ : Path x₀ (y : M)) :
    c ∈ Canon.CharacterVariety.pi1Image C.surface y δ :=
  (C.mem_pi1Image_of_smul_ends hloc c y.2 δ).1 (by
    rw [C.endsLabelling_apply, Prod.smul_mk, hfix, hfix])

/-- A class that fixes every vertex is a loop of the height `τ` at every point of that height. -/
theorem exists_loop_height [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hfix : ∀ v : Piece x₀ C.surfaceᶜ, c • v = v) (q : C.surface) (τ : ℝ) {z : M}
    (hz : C.collar (q, τ) = z) (δ : Path x₀ z) :
    ∃ l : Path z z, (∀ t, ∃ q', C.collar (q', τ) = l t) ∧
      fundamentalGroupMulEquivOfPath δ c = FundamentalGroup.fromPath (qmk l) := by
  subst hz
  obtain ⟨a, ha⟩ := exists_map_eq_of_mem_pi1Image q.2 _
    (mem_pi1Image_of_fixed hloc hfix q (δ.trans (outPath C q τ).symm))
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  refine ⟨l.map (pushMap C τ).continuous, fun t => ⟨l t, rfl⟩, ?_⟩
  have h := congrArg (fundamentalGroupMulEquivOfPath (outPath C q τ)) ha
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, mulEquivOfPath_symm] at h
  exact h.trans (mulEquivOfPath_outPath _ τ)

variable {x : M} (hx : x ∈ cutSet C.collar)

omit [T2Space M] in
/-- A class of a piece carried along a path of the piece is carried in the whole space. -/
theorem map_mulEquivOfPath_pieceHom (γ : Path x₀ x) {z : ↥(piece C x)}
    (p : Path (pieceBase hx) z) (u : FundamentalGroup ↥(piece C x) (pieceBase hx)) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(piece C x), M)) z
        (fundamentalGroupMulEquivOfPath p u) =
      fundamentalGroupMulEquivOfPath (γ.trans (p.map continuous_subtype_val))
        (pieceHom hx γ u) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    show fundamentalGroupMulEquivOfPath γ (pieceHom hx γ u) = FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(piece C x), M)) (pieceBase hx) u from
      (fundamentalGroupMulEquivOfPath γ).apply_symm_apply _]
  exact FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ p u

omit [T2Space M] in
/-- A class of a piece that is a loop of a part of the boundary fixes the plane there. -/
theorem smul_plane_of_loop (hinj : Canon.IsPi1Injective (piece C x)) (γ : Path x₀ x)
    (u : FundamentalGroup ↥(piece C x) (pieceBase hx)) {z : ↥(piece C x)}
    (hz : z ∈ manifoldBoundary 3 ↥(piece C x)) (p : Path (pieceBase hx) z) (l : Path (z : M) z)
    (hl : ∀ t, l t ∈ cutSet C.collar)
    (hb : ∀ (t : I) (h : l t ∈ piece C x), (⟨l t, h⟩ : ↥(piece C x)) ∈ manifoldBoundary 3 _)
    (h : fundamentalGroupMulEquivOfPath (γ.trans (p.map continuous_subtype_val))
      (pieceHom hx γ u) = FundamentalGroup.fromPath (qmk l)) :
    u • Piece.of hz (qmk p) = Piece.of hz (qmk p) := by
  have hP := mem_piece_of_path z.2 l hl
  let l' : Path (⟨z, hz⟩ : manifoldBoundary 3 ↥(piece C x)) ⟨z, hz⟩ :=
    ⟨⟨fun t => ⟨⟨l t, hP t⟩, hb t (hP t)⟩, (l.continuous.subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext l.source), Subtype.ext (Subtype.ext l.target)⟩
  refine (Piece.smul_mk_eq_iff u hz p).2 ⟨FundamentalGroup.fromPath (qmk l'), ?_⟩
  refine (MulEquiv.symm_apply_eq (fundamentalGroupMulEquivOfPath p)).2 (hinj z ?_)
  rw [map_mulEquivOfPath_pieceHom hx γ p u, h]
  rfl

include hx in
/-- **One fibration of a piece has the slope of a class that fixes the tree.** -/
theorem exists_seifertFibration_side [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hint : ∀ q, C.collar q ∉ manifoldBoundary 3 M)
    (hX : IsToralPiece ↥(piece C x))
    (hXo : Manifold3.IsOrientableManifold ↥(piece C x))
    (hSA : Nonempty (Manifold3.SeifertFibration ↥(piece C x)) ∨
      Manifold3.IsAtoroidal ↥(piece C x))
    (hbd : manifoldBoundary 3 ↥(piece C x) = Subtype.val ⁻¹'
      (C.collar '' {p | p.2 = 1 ∨ p.2 = -1} ∪ manifoldBoundary 3 M))
    (hinj : Canon.IsPi1Injective (piece C x)) (hc : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal)
    (hW : ∀ w : Piece x₀ (manifoldBoundary 3 M), c • w = w)
    (hfix : ∀ v : Piece x₀ C.surfaceᶜ, c • v = v) (γ : C(Circle, C.surface)) (hγ : Injective γ)
    (o₀ : Path x₀ ((γ 1 : C.surface) : M)) (d : ℤ) (hd : d ≠ 0)
    (ho : fundamentalGroupMulEquivOfPath o₀ c = FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)) (γ 1) (curveClass γ ^ d)) :
    ∃ S : Manifold3.SeifertFibration ↥(piece C x), ∀ s : ℝ, (s = 1 ∨ s = -1) →
      C.collar (γ 1, s) ∈ piece C x → ∀ f : Circle → ↥(piece C x),
        (∀ z, (f z : M) = C.collar (γ z, s)) →
          NormalSurfaces.TorusUniqueness.HasSlope S f := by
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(piece C x) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let γx : Path x₀ x := PathConnectedSpace.somePath _ _
  have hmem : c ∈ (pieceHom hx γx).range := by
    rw [range_pieceHom hx γx, mem_stabilizer_iff]
    exact hfix _
  obtain ⟨u, hu⟩ := hmem
  have hinj' : Injective (pieceHom hx γx) :=
    (fundamentalGroupMulEquivOfPath γx).symm.injective.comp (hinj (pieceBase hx))
  have hu0 : ¬ IsOfFinOrder u := fun h => hc (hu ▸ (pieceHom hx γx).isOfFinOrder h)
  have hun : (Subgroup.zpowers u).Normal := by
    have e : Subgroup.zpowers u = (Subgroup.zpowers c).comap (pieceHom hx γx) := by
      rw [← hu, ← MonoidHom.map_zpowers, Subgroup.comap_map_eq_self_of_injective hinj']
    rw [e]
    exact hn.comap _
  have hWP : ∀ w : Piece (pieceBase hx) (manifoldBoundary 3 ↥(piece C x)), u • w = w := fun w => by
    obtain ⟨z, hz, p, rfl⟩ := w.exists_of
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    let δ := γx.trans (p.map continuous_subtype_val)
    have hz' : (z : M) ∈ C.collar '' {p | p.2 = 1 ∨ p.2 = -1} ∪ manifoldBoundary 3 M := by
      rw [hbd] at hz
      exact hz
    rcases hz' with ⟨⟨q, τ⟩, hτ, hq⟩ | hzM
    · obtain ⟨l, hl, he⟩ := exists_loop_height hloc hfix q τ hq δ
      refine smul_plane_of_loop hx hinj γx u hz p l (fun t => ?_) (fun t h => ?_)
        (by rw [hu]; exact he)
      · obtain ⟨q', e⟩ := hl t
        rw [← e]
        exact NormalSurfaces.TorusUniqueness.mem_cutSet_end C.isOpenEmbedding q' hτ
      · obtain ⟨q', e⟩ := hl t
        rw [hbd]
        exact .inl ⟨(q', τ), hτ, e⟩
    · obtain ⟨a, ha⟩ := exists_map_eq_of_mem_pi1Image hzM δ
        ((Piece.smul_mk_eq_iff c hzM δ).1 (hW _))
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
      refine smul_plane_of_loop hx hinj γx u hz p (l.map continuous_subtype_val) (fun t => ?_)
        (fun t h => by rw [hbd]; exact .inr (l t).2) (by rw [hu]; exact ha)
      rintro ⟨q, -, e⟩
      exact hint q (e ▸ (l t).2)
  obtain ⟨S, hS⟩ := exists_seifertFibration_slope hX hXo hSA (pieceBase hx) u hu0 hun hWP
  refine ⟨S, fun s hs _ f hf => ?_⟩
  let f' : C(Circle, ↥(piece C x)) := ⟨f, IsEmbedding.subtypeVal.continuous_iff.2 (by
    rw [show Subtype.val ∘ f = fun z => C.collar (γ z, s) from funext hf]
    exact C.isOpenEmbedding.continuous.comp (γ.continuous.prodMk continuous_const))⟩
  have hfinj : Injective f' := fun z w hzw => hγ (congrArg Prod.fst (C.isOpenEmbedding.injective
    ((hf z).symm.trans ((congrArg Subtype.val hzw).trans (hf w)))))
  have hfb : ∀ z, f' z ∈ manifoldBoundary 3 ↥(piece C x) := fun z => by
    rw [hbd]
    exact .inl ⟨(γ z, s), hs, (hf z).symm⟩
  let val : C(↥(piece C x), M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the class is a power of the curve, up to inversion, along every path
  have key : ∀ (g : C(Circle, M)), g = (pushMap C s).comp γ → ∀ δ : Path x₀ (g 1),
      ∃ n : ℤ, n ≠ 0 ∧ fundamentalGroupMulEquivOfPath δ c = curveClass g ^ n := by
    rintro g rfl δ
    obtain ⟨δ₀, h0⟩ : ∃ δ₀ : Path x₀ (((pushMap C s).comp γ) 1),
        fundamentalGroupMulEquivOfPath δ₀ c = curveClass ((pushMap C s).comp γ) ^ d :=
      ⟨o₀.trans (outPath C (γ 1) s), by
        rw [NormalSurfaces.TorusUniqueness.curveClass_comp, ← map_zpow]
        exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ c).trans
          ((congrArg _ ho).trans (mulEquivOfPath_outPath _ s))⟩
    let k : FundamentalGroup M x₀ := qmk (δ.trans δ₀.symm)
    have e : fundamentalGroupMulEquivOfPath (δ.trans δ₀.symm) c = k * c * k⁻¹ := rfl
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans] at e
    have hδ : fundamentalGroupMulEquivOfPath δ c =
        fundamentalGroupMulEquivOfPath δ₀ (k * c * k⁻¹) := by
      rw [← e, mulEquivOfPath_symm]
    rcases NormalSurfaces.TorusUniqueness.conj_eq_or_inv hc hn k with h | h
    · exact ⟨d, hd, by rw [hδ, h, h0]⟩
    · exact ⟨-d, neg_ne_zero.2 hd, by rw [hδ, h, map_inv, h0, zpow_neg]⟩
  let l : Path (pieceBase hx) (f' 1) := PathConnectedSpace.somePath _ _
  obtain ⟨n, hn0, hkey⟩ := key (val.comp f') (ContinuousMap.ext hf)
    (γx.trans (l.map continuous_subtype_val))
  refine hS f' hfinj hfb l 1 n one_ne_zero hn0 (hinj _ ?_)
  rw [zpow_one, map_mulEquivOfPath_pieceHom hx γx l u, hu, map_zpow]
  exact hkey.trans (congrArg (· ^ n) (NormalSurfaces.TorusUniqueness.curveClass_comp _ _))

end Fixed

section Tree

variable [T2Space M]

omit [T2Space M] in
/-- Each vertex is the class of a point off the band. -/
theorem exists_of_cutSet (v : Piece x₀ C.surfaceᶜ) :
    ∃ (x : M) (hx : x ∈ cutSet C.collar) (γ : Path x₀ x),
      Piece.of (cutSet_subset_compl C hx) (qmk γ) = v := by
  obtain ⟨y, hy, p, rfl⟩ := v.exists_of
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  by_cases h : y ∈ cutSet C.collar
  · exact ⟨y, h, p, rfl⟩
  obtain ⟨⟨q, t⟩, ht, rfl⟩ := not_not.1 h
  have ht0 : t ≠ 0 := fun h0 => hy (C.collar_mem_surface_iff.2 h0)
  obtain ⟨r, hr, hrt⟩ : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ 0 < r * t := by
    rcases ht0.lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  refine ⟨_, NormalSurfaces.TorusUniqueness.mem_cutSet_end C.isOpenEmbedding q hr,
    p.trans (C.fibrePath q t r), ?_⟩
  rw [Path.Homotopic.Quotient.mk_trans]
  refine Piece.of_trans hy _ _ _ fun τ hmem => ?_
  rw [C.fibrePath_apply, C.collar_mem_surface_iff] at hmem
  have h0 : (0 : ℝ) ≤ (τ : ℝ) := τ.2.1
  have h1 : (τ : ℝ) ≤ 1 := τ.2.2
  rw [AffineMap.lineMap_apply_ring] at hmem
  rcases hr with rfl | rfl
  · rw [one_mul] at hrt
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hrt.le]
  · rw [neg_one_mul, Left.neg_pos_iff] at hrt
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) hrt.le]

variable [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  {c : FundamentalGroup M x₀}

/-- There are finitely many orbits of vertices. -/
theorem exists_finite_representatives :
    ∃ s : Set (Piece x₀ C.surfaceᶜ), s.Finite ∧
      ∀ v, ∃ g : FundamentalGroup M x₀, g • v ∈ s := by
  classical
  have hopen : IsOpen C.surfaceᶜ := C.isCompact.isClosed.isOpen_compl
  have hcl : IsCompact (cutSet C.collar) :=
    (NormalSurfaces.TorusFamily.isClosed_compl_band C.isOpenEmbedding).isCompact
  obtain ⟨t, ht, hcov⟩ := hcl.elim_nhds_subcover (fun y => connectedComponentIn C.surfaceᶜ y)
    fun y hy => hopen.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn (cutSet_subset_compl C hy))
  refine ⟨range fun y : t => Piece.of (cutSet_subset_compl C (ht y y.2))
    (qmk (PathConnectedSpace.somePath x₀ (y : M))), finite_range _, fun v => ?_⟩
  obtain ⟨x, hx, γ, rfl⟩ := exists_of_cutSet v
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  obtain ⟨g, hg⟩ := (C.exists_smul_eq_iff (cutSet_subset_compl C hx)
    (cutSet_subset_compl C (ht y hy)) (qmk γ) (qmk (PathConnectedSpace.somePath x₀ y))).2
    (connectedComponentIn_eq hxy).symm
  exact ⟨g, ⟨y, hy⟩, hg.symm⟩

/-- **A normal class that fixes the boundary planes fixes the tree of the cut.** -/
theorem smul_vertex_eq
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hint : ∀ q, C.collar q ∉ manifoldBoundary 3 M) (hne : (manifoldBoundary 3 M).Nonempty)
    (hpiece : ∀ x ∈ cutSet C.collar, IsToralPiece ↥(piece C x) ∧
      manifoldBoundary 3 ↥(piece C x) = Subtype.val ⁻¹'
        (C.collar '' {p | p.2 = 1 ∨ p.2 = -1} ∪ manifoldBoundary 3 M) ∧
      Canon.IsPi1Injective (piece C x))
    (hc : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal)
    (hW : ∀ w : Piece x₀ (manifoldBoundary 3 M), c • w = w) (v : Piece x₀ C.surfaceᶜ) :
    c • v = v := by
  have hoff : ∀ y ∈ manifoldBoundary 3 M, y ∈ C.surfaceᶜ := fun y hy hyS =>
    hint (⟨y, hyS⟩, 0) (by rwa [C.collar_zero])
  -- the classes of boundary points are fixed
  have hbdfix : ∀ y (hy : y ∈ manifoldBoundary 3 M) (δ : Path x₀ y),
      c • Piece.of (hoff y hy) (qmk δ) = Piece.of (hoff y hy) (qmk δ) := fun y hy δ =>
    (Piece.labelling x₀ C.surfaceᶜ).act_eq_of_mem_pi1Image (hoff y hy) hoff hy δ
      ((Piece.smul_mk_eq_iff c hy δ).1 (hW _))
  refine forall_smul_eq_of_two_neighbours (C.isTree_graph hloc) C.preservesAdj (fun g v hv => ?_)
    ?_ exists_finite_representatives (fun v hv => ?_) v
  · rw [← mul_smul, show c * g = g * (g⁻¹ * c * g⁻¹⁻¹) by group, mul_smul]
    rcases NormalSurfaces.TorusUniqueness.conj_eq_or_inv hc hn g⁻¹ with h | h <;> rw [h]
    · rw [hv]
    · rw [inv_smul_eq_iff.2 hv.symm]
  · obtain ⟨y, hy⟩ := hne
    exact ⟨_, hbdfix y hy (PathConnectedSpace.somePath x₀ y)⟩
  obtain ⟨x, hx, γ, rfl⟩ := exists_of_cutSet v
  obtain ⟨hX, hbd, hinj⟩ := hpiece x hx
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(piece C x) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hmiss : ∀ z : ↥(piece C x), (z : M) ∉ manifoldBoundary 3 M := fun z hz => hv <| by
    let η := (PathConnectedSpace.somePath (pieceBase hx) z).map continuous_subtype_val
    have h : Piece.of (hoff z hz) (qmk (γ.trans η)) =
        Piece.of (cutSet_subset_compl C hx) (qmk γ) := by
      rw [Path.Homotopic.Quotient.mk_trans]
      exact Piece.of_trans _ _ _ η fun t =>
        cutSet_subset_compl C (connectedComponentIn_subset _ _ (Subtype.coe_prop _))
    rw [← h]
    exact hbdfix z hz _
  have hbd' : manifoldBoundary 3 ↥(piece C x) =
      Subtype.val ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}) := by
    rw [hbd, preimage_union, union_eq_left]
    exact fun z hz => absurd hz (hmiss z)
  obtain ⟨f, hadj, hf, -, -⟩ := exists_planes hx hloc hbd' hinj γ
  obtain ⟨a, b, hab⟩ := exists_ne_planes hX (pieceBase hx)
  exact ⟨f a, f b, hadj a, hadj b, fun e => hab (hf e)⟩

end Tree

section Smooth

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]

/-- The theorem on a smooth model. -/
theorem nonempty_seifertFibration_of_normal_smooth (hX : IsToralPiece M)
    (c : FundamentalGroup M x₀) (hc : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal)
    (hW : ∀ w : Piece x₀ (manifoldBoundary 3 M), c • w = w) :
    Nonempty (Manifold3.SeifertFibration M) := by
  have hXo := TorusTheorem.manifold3_isOrientableManifold hX
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hM := Bridge.isOrientableB_halfSpace_of_isOrientableManifold hX.isOrientableManifold
  have hirr := hX.isIrreducible.toManifold3
  have hbeq : manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  have hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := by
    rw [← hbeq]
    exact hX.nonempty_torus
  -- as the boundary is not empty, the closed case of the existence of decompositions is empty
  obtain ⟨𝒯, h, hmin⟩ := Manifold3.exists_isTorusDecomposition_minimal_of_exists
    (NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_family
      (fun X _ hX _ hg =>
        NormalSurfaces.TorusUniqueness.seifertFibration_or_isAtoroidal_of_isToralPiece X hX hg)
      (fun hb => absurd (hbeq.trans hb) hX.boundary_nonempty.ne_empty)
      (NormalSurfaces.TorusUniqueness.exists_family_isGeomAtoroidal hM hirr hbd) hM hirr hbd)
  rcases 𝒯.eq_empty_or_nonempty with rfl | ⟨T, hT⟩
  · -- without tori the piece is Seifert fibred or atoroidal
    obtain ⟨d, hd, -, hpiece⟩ := NormalSurfaces.TorusFamily.exists_collar h
    have hband : (d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = univ :=
      eq_univ_of_forall fun _ ⟨⟨⟨y, hy⟩, _⟩, _⟩ => by simp at hy
    have hp := hpiece x₀ (hband.symm.subset (mem_univ _))
    rw [hband, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hp
    obtain ⟨S, -⟩ := exists_seifertFibration_slope hX hXo
      (hp.imp (fun ⟨F⟩ => ⟨F.map (Homeomorph.Set.univ M)⟩)
        (NormalSurfaces.TorusFamily.isAtoroidal_congr (Homeomorph.Set.univ M))) x₀ c hc hn hW
    exact ⟨S⟩
  refine absurd ?_ (hmin _ (sdiff_singleton_ssubset.2 hT))
  have hne : 𝒯.Nonempty := ⟨T, hT⟩
  have hfin := NormalSurfaces.TorusFamily.finite h
  have hd' := NormalSurfaces.TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT
  have hcpt : IsCompact (⋃₀ 𝒯) :=
    hfin.isCompact_sUnion fun T hT => NormalSurfaces.TorusFamily.isCompact (hinc T hT)
  obtain ⟨c₁, hc₁, hc₁0, -⟩ := NormalSurfaces.TorusFamily.exists_collar h
  obtain ⟨k, hk, hk0, hint⟩ := NormalSurfaces.TorusUniqueness.exists_collar_range_subset hcpt hc₁
    hc₁0 (U := (𝓡∂ 3).interior M) ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp))
    (sUnion_subset fun T hT => NormalSurfaces.TorusFamily.subset_interior_of_mem h hT)
  let C : TwoSidedCut M := ⟨⋃₀ 𝒯, k, hcpt, hk, hk0⟩
  have hint' : ∀ q, C.collar q ∉ manifoldBoundary 3 M := fun q hq => by
    rw [hbeq] at hq
    exact NormalSurfaces.TorusUniqueness.notMem_boundary_band hint q hq
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  have hpiece : ∀ x ∈ cutSet C.collar, IsToralPiece ↥(piece C x) ∧
      (Nonempty (Manifold3.SeifertFibration ↥(piece C x)) ∨
        Manifold3.IsAtoroidal ↥(piece C x)) ∧
      manifoldBoundary 3 ↥(piece C x) = Subtype.val ⁻¹'
        (C.collar '' {p | p.2 = 1 ∨ p.2 = -1} ∪ manifoldBoundary 3 M) ∧
      Canon.IsPi1Injective (piece C x) := fun x hx => by
    obtain ⟨h1, h2⟩ :=
      NormalSurfaces.TorusUniqueness.piece_of_collar hM hirr hbd h hne hk hk0 hint hx
    refine ⟨h1, h2, ?_, NormalSurfaces.TorusUniqueness.isPi1Injective_piece hfin hd' hinc hk hk0 x⟩
    exact (NormalSurfaces.TorusUniqueness.manifoldBoundary_piece hcpt hk hx).trans (by rw [hbeq])
  have hfix := smul_vertex_eq (C := C) hloc hint' hX.boundary_nonempty
    (fun x hx => ⟨(hpiece x hx).1, (hpiece x hx).2.2⟩) hc hn hW
  -- the class is a power of a simple loop of the torus
  obtain ⟨e⟩ := NormalSurfaces.TorusFamily.nonempty_homeomorph (hinc T hT)
  let y₀ : M := (e (1, 1) : M)
  have hy₀ : y₀ ∈ T := Subtype.coe_prop _
  let i : C(T, C.surface) := ⟨inclusion (subset_sUnion_of_mem hT), continuous_inclusion _⟩
  let o : Path x₀ y₀ := PathConnectedSpace.somePath _ _
  obtain ⟨a, ha⟩ := exists_map_eq_of_mem_pi1Image (W := C.surface) ⟨T, hT, hy₀⟩ o
    (mem_pi1Image_of_fixed hloc hfix ⟨y₀, T, hT, hy₀⟩ o)
  obtain ⟨a, rfl⟩ := (Canon.bijective_map_inclusion_of_connectedComponentIn_subset
    (subset_sUnion_of_mem hT) hy₀
    (NormalSurfaces.TorusFamily.connectedComponentIn_sUnion_tori h hT hy₀).subset).2 a
  have ha1 : a ≠ 1 := fun h1 => hc <| by
    rw [h1, map_one, map_one] at ha
    rw [(fundamentalGroupMulEquivOfPath o).injective (ha.trans (map_one _).symm)]
    exact IsOfFinOrder.one
  obtain ⟨γ₀, hγ₀, d, hinj, hd, hda⟩ := exists_primitive_curve e.symm ⟨y₀, hy₀⟩ ha1
  obtain ⟨o₀, ho⟩ : ∃ o₀ : Path x₀ ((i.comp γ₀) 1 : M),
      fundamentalGroupMulEquivOfPath o₀ c = FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)) ((i.comp γ₀) 1)
          (curveClass (i.comp γ₀) ^ d) := by
    have key : ∀ {y : ↥T} (hy : γ₀ 1 = y) (o : Path x₀ (i y : M)),
        fundamentalGroupMulEquivOfPath o c = FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)) (i y)
          (FundamentalGroup.map i y (FundamentalGroup.mapOfEq γ₀ hy
            (Circle.positiveGenerator 1) ^ d)) →
        ∃ o₀ : Path x₀ (i (γ₀ 1) : M), fundamentalGroupMulEquivOfPath o₀ c = FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)) (i (γ₀ 1))
          (curveClass (i.comp γ₀) ^ d) := by
      rintro y rfl o ho
      refine ⟨o, ho.trans (congrArg _ ?_)⟩
      rw [map_zpow, NormalSurfaces.TorusUniqueness.curveClass_comp,
        NormalSurfaces.TorusUniqueness.curveClass_eq_mapOfEq]
    exact key hγ₀ o (ha.trans (by rw [hda]; rfl))
  refine NormalSurfaces.TorusUniqueness.isTorusDecomposition_sdiff_of_hasSlope hM h hT hk hk0
    (i.comp γ₀) (fun z => (γ₀ z).2) fun s hs => ?_
  have hx : k ((i.comp γ₀) 1, s) ∈ cutSet C.collar :=
    NormalSurfaces.TorusUniqueness.mem_cutSet_end hk _ hs
  obtain ⟨hP, hSA, hPb, hPi⟩ := hpiece _ hx
  exact exists_seifertFibration_side hx hloc hint' hP
    (TorusTheorem.manifold3_isOrientableManifold hP) hSA hPb hPi hc hn hW hfix (i.comp γ₀)
    (fun _ _ e => hinj (inclusion_injective (subset_sUnion_of_mem hT) e)) o₀ d hd ho

end Smooth

/-- **A toral piece with an infinite cyclic normal subgroup in every boundary group is Seifert
fibred.** -/
theorem nonempty_seifertFibration_of_normal {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (x₀ : X) (c : FundamentalGroup X x₀) (hc : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal) (hW : ∀ w : Piece x₀ (manifoldBoundary 3 X), c • w = w) :
    Nonempty (Manifold3.SeifertFibration X) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨N, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  have hN := TorusTheorem.isToralPiece_of_homeomorph hX e
  have := hN.isOrientableManifold.1.t2Space
  have := hN.isOrientableManifold.1.secondCountable
  let E : FundamentalGroup X x₀ ≃* FundamentalGroup N (e x₀) :=
    MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e x₀)
  obtain ⟨F⟩ := nonempty_seifertFibration_of_normal_smooth hN (E c)
    (fun h => hc (E.symm_apply_apply c ▸ E.symm.toMonoidHom.isOfFinOrder h))
    (by
      have := hn.map E.toMonoidHom E.surjective
      rwa [MonoidHom.map_zpowers] at this) fun w => by
      obtain ⟨z', hz', p, rfl⟩ := w.exists_of
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      obtain ⟨z, rfl⟩ := e.surjective z'
      have hz : z ∈ manifoldBoundary 3 X := by
        rwa [← e.injective.mem_set_image, Canon.image_manifoldBoundary e]
      let δ : Path x₀ z :=
        (p.map e.symm.continuous).cast (e.symm_apply_apply x₀).symm (e.symm_apply_apply z).symm
      have hδ : δ.map e.continuous = p := Path.ext (funext fun t => e.apply_symm_apply _)
      obtain ⟨hy, hmap⟩ := TorusTheorem.map_range_boundaryVal e ⟨z, hz⟩
      have hm := hmap _ (TorusTheorem.mem_range_of_smul_eq ⟨z, hz⟩ δ (hW _))
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath] at hm
      obtain ⟨b, hb⟩ := hm
      refine (Piece.smul_mk_eq_iff _ hz' p).2 ⟨b, (MulEquiv.symm_apply_eq
        (fundamentalGroupMulEquivOfPath p)).2 (hb.trans ?_)⟩
      rw [← hδ]
      rfl
  exact ⟨F.map e.symm⟩

end LowDimensionalTopology.Chambers

end
