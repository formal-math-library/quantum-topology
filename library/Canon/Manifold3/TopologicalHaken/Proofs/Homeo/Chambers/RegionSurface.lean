/-
Pieces of a closed surface with a normalised loop.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.VertexFibre
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.FreeNormal
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups

/-!
# Pieces of surfaces

A closed orientable surface is cut along injective circles with a collar.  A piece is then a
compact surface bounded by the ends of the band and injective on fundamental groups.  When it
has a loop that is not trivial and that every loop of the piece keeps or inverts, it is an annulus
between two ends, or it is a whole component and a torus.

## Main results

* `LowDimensionalTopology.Chambers.isPi1Injective_piece_of_nhds`: the pieces are injective.
* `LowDimensionalTopology.Chambers.surfacePiece_facts`: surfaces whose boundaries are the ends in them.
* `LowDimensionalTopology.Chambers.exists_annulus_or_torus_of_normal`: the two kinds.
-/

noncomputable section

open Set Function Topology
open scoped Manifold unitInterval
open Canon (TwoSidedCut manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary
  IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet isClosed_band isClosed_piece isClosed_ends)

namespace LowDimensionalTopology.Chambers

section Generic

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] (C : TwoSidedCut Z)

/-- The complement of a collared set retracts onto the complement of the open band. -/
theorem exists_pushCompl :
    ∃ r : C(↥C.surfaceᶜ, ↥(cutSet C.collar)),
      ∀ y (hy : y ∈ cutSet C.collar), r ⟨y, cutSet_subset_compl C hy⟩ = ⟨y, hy⟩ := by
  classical
  have hc := C.isOpenEmbedding
  have hcl := isClosed_band C.isCompact hc
  let out : Z → Z := Function.extend C.collar (fun p => C.collar (p.1, outHeight p.2)) id
  have hon : ∀ p, out (C.collar p) = C.collar (p.1, outHeight p.2) :=
    fun p => hc.injective.extend_apply _ _ p
  have hoff : ∀ y ∈ cutSet C.collar, out y = y := fun y hy => by
    by_cases h : y ∈ range C.collar
    · obtain ⟨p, rfl⟩ := h
      rw [hon, outHeight_of_one_le (not_lt.1 fun h' => hy ⟨p, abs_lt.1 h', rfl⟩)]
    · exact Function.extend_apply' _ _ y h
  have hmem : ∀ y, out y ∈ cutSet C.collar := fun y => by
    by_cases h : y ∈ range C.collar
    · obtain ⟨p, rfl⟩ := h
      rw [hon]
      rintro ⟨q, hq, e⟩
      rw [hc.injective e] at hq
      exact absurd (abs_lt.2 hq) (not_lt.2 (one_le_abs_outHeight _))
    · have hy : y ∈ cutSet C.collar := fun ⟨p, _, e⟩ => h ⟨p, e⟩
      exact (hoff y hy).symm ▸ hy
  have hcont : ∀ y ∈ C.surfaceᶜ, ContinuousAt out y := fun y hy => by
    by_cases h : y ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      have ht : t ≠ 0 := fun h0 => hy (C.collar_mem_surface_iff.2 h0)
      refine hc.continuousAt_iff.1 ?_
      rw [show out ∘ C.collar = fun p => C.collar (p.1, outHeight p.2) from funext hon]
      exact hc.continuous.continuousAt.comp (continuousAt_fst.prodMk
        ((continuousAt_outHeight ht).comp (f := Prod.snd) (x := (s, t)) continuousAt_snd))
    · refine continuousAt_id.congr (Filter.eventually_of_mem
        (hcl.isOpen_compl.mem_nhds fun hm => h (image_subset_range _ _ hm)) fun z hz =>
          (hoff z fun ⟨p, hp, e⟩ => hz ⟨p, Ioo_subset_Icc_self hp, e⟩).symm)
  exact ⟨⟨fun y : ↥C.surfaceᶜ => ⟨out y, hmem y⟩, Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun y : ↥C.surfaceᶜ =>
      (hcont y y.2).comp continuous_subtype_val.continuousAt) _⟩,
    fun y hy => Subtype.ext (hoff y hy)⟩

/-- **A piece beside injective circles or surfaces is injective on fundamental groups.** -/
theorem isPi1Injective_piece_of_nhds
    (hnice : ∀ y : Z, ∀ O ∈ 𝓝 y,
      ∃ N : Set Z, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hinj : IsPi1Injective C.surface) (x : Z) : IsPi1Injective (piece C x) := by
  have hcompl : ∀ y : ↥C.surfaceᶜ, Injective (FundamentalGroup.map (subVal C.surfaceᶜ) y) :=
    Canon.injective_map_compl_of_collar C.isCompact.isClosed hnice hinj isOpen_univ
      (fun _ => trivial) (fun _ _ _ _ => trivial) (k := fun p => C.collar p.1)
      (C.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) C.collar_zero
  obtain ⟨r, hr⟩ := exists_pushCompl C
  intro z
  let L : Set ↥(cutSet C.collar) := Subtype.val ⁻¹' piece C x
  have hPZ : piece C x ⊆ cutSet C.collar := connectedComponentIn_subset _ _
  let i : C(↥(cutSet C.collar), ↥C.surfaceᶜ) :=
    ⟨inclusion (cutSet_subset_compl C), continuous_inclusion _⟩
  let k : C(↥(piece C x), L) := ⟨fun w => ⟨⟨w.1, hPZ w.2⟩, w.2⟩, by fun_prop⟩
  have hk : Injective (FundamentalGroup.map k z) :=
    Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨fun w => ⟨w.1.1, w.2⟩, by fun_prop⟩ : C(L, ↥(piece C x))))
      (Canon.fundamentalGroup_map_id_injective _)
  have hi : Injective (FundamentalGroup.map i (k z).1) := by
    refine Canon.fundamentalGroup_map_injective_of_comp (g := r) ?_
    rw [show r.comp i = ContinuousMap.id _ from ContinuousMap.ext fun w => hr w w.2]
    exact Canon.fundamentalGroup_map_id_injective _
  have hval := (Canon.bijective_map_val_of_connectedComponent_subset (L := L) (x := (k z).1) z.2
    (fun w hw => by
      show (w : Z) ∈ piece C x
      rw [show piece C x = connectedComponentIn (cutSet C.collar) z.1 from
        connectedComponentIn_eq z.2, connectedComponentIn_eq_image (hPZ z.2)]
      exact ⟨w, hw, rfl⟩)).1
  intro a b hab
  have e := fun q => Canon.fundamentalGroup_map_comp_apply (subVal C.surfaceᶜ)
    (i.comp ((subVal L).comp k)) z q
  have h1 := hcompl _ ((e a).symm.trans (hab.trans (e b)))
  have e2 := fun q => Canon.fundamentalGroup_map_comp_apply i ((subVal L).comp k) z q
  have h2 := hi ((e2 a).symm.trans (h1.trans (e2 b)))
  have e3 := fun q => Canon.fundamentalGroup_map_comp_apply (subVal L) k z q
  exact hk (hval ((e3 a).symm.trans (h2.trans (e3 b))))

end Generic

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] {C : TwoSidedCut Z} {x : Z}

/-- A piece is the cut space near each of its points. -/
theorem exists_isOpen_inter_piece [LocallyConnectedSpace Z] (hx : x ∈ cutSet C.collar) :
    ∃ O, IsOpen O ∧ O ∩ cutSet C.collar = piece C x := by
  have := NormalSurfaces.TorusFamily.locallyConnectedSpace_compl_band C.isOpenEmbedding
    (isClosed_band C.isCompact C.isOpenEmbedding)
  obtain ⟨O, hO, hO'⟩ := IsInducing.subtypeVal.isOpen_iff.1
    (isOpen_connectedComponent (x := (⟨x, hx⟩ : ↥(cutSet C.collar))))
  refine ⟨O, hO, ?_⟩
  show _ = connectedComponentIn _ x
  rw [connectedComponentIn_eq_image hx, ← hO', Subtype.image_preimage_coe, inter_comm]

/-- Off the ends a piece is open. -/
theorem mem_interior_piece [LocallyConnectedSpace Z] (hx : x ∈ cutSet C.collar) {z : Z}
    (hz : z ∈ piece C x) (hze : z ∉ C.collar '' {p | p.2 = 1 ∨ p.2 = -1}) :
    z ∈ interior (piece C x) := by
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_piece hx
  have hzB : z ∉ C.collar '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    rintro ⟨p, hp, rfl⟩
    refine connectedComponentIn_subset _ _ hz ⟨p, ⟨?_, ?_⟩, rfl⟩
    · exact hp.1.lt_of_ne fun e => hze ⟨p, .inr e.symm, rfl⟩
    · exact hp.2.lt_of_ne fun e => hze ⟨p, .inl e, rfl⟩
  refine mem_interior.2 ⟨O ∩ (C.collar '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ, fun y ⟨hyO, hyB⟩ => ?_,
    hO.inter (isClosed_band C.isCompact C.isOpenEmbedding).isOpen_compl,
    (hOeq.superset hz).1, hzB⟩
  exact hOeq ▸ ⟨hyO, fun ⟨p, hp, e⟩ => hyB ⟨p, Ioo_subset_Icc_self hp, e⟩⟩

variable [SecondCountableTopology Z] (hint : manifoldInterior 2 Z = univ)
  (hsurf : manifoldInterior 1 C.surface = univ) (hx : x ∈ cutSet C.collar)

include hint hsurf hx

/-- A piece of a closed surface is a surface with boundary, bounded by the ends in it. -/
theorem surfacePiece_facts :
    IsTopologicalManifoldWithBoundary 2 ↥(piece C x) ∧
      manifoldBoundary 2 ↥(piece C x) =
        Subtype.val ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}) ∧
      ∃ ι : OpenPartialHomeomorph ↥(piece C x) Z, manifoldInterior 2 ↥(piece C x) ⊆ ι.source := by
  have hc := C.isOpenEmbedding
  have := (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hint).locallyPathConnectedSpace
  set P := piece C x with hP
  set E := C.collar '' {p : C.surface × ℝ | p.2 = 1 ∨ p.2 = -1} with hE
  -- the inclusion of the interior
  let J : Set P := Subtype.val ⁻¹' interior P
  have hJ : IsOpen J := isOpen_interior.preimage continuous_subtype_val
  have : Nonempty P := ⟨pieceBase hx⟩
  have hincl : IsOpenEmbedding fun z : J => ((z : P) : Z) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    rw [range_comp' (Subtype.val : P → Z), Subtype.range_coe, Subtype.image_preimage_coe,
      inter_eq_right.2 interior_subset]
    exact isOpen_interior
  have hι : ∃ ι : OpenPartialHomeomorph P Z, ι.source = J := by
    by_cases hJ0 : Nonempty J
    · exact ⟨(hJ.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
        (hincl.toOpenPartialHomeomorph _), by simp⟩
    · exfalso
      have hne : ∀ z ∈ P, z ∈ E := fun z hz => by_contra fun hze =>
        hJ0 ⟨⟨⟨z, hz⟩, mem_interior_piece hx hz hze⟩⟩
      obtain ⟨⟨s, ε⟩, hε, hp⟩ := hne x (mem_connectedComponentIn hx)
      -- a point a little further out is in the piece and is no end
      let g : ℝ → Z := fun δ => C.collar (s, ε * δ)
      have hg : g '' Ici 1 ⊆ cutSet C.collar := by
        rintro _ ⟨δ, hδ, rfl⟩ ⟨q, hq, e⟩
        rw [hc.injective e] at hq
        rcases hε with h | h <;> simp only at h <;> subst h <;>
          linarith [hq.1, hq.2, mem_Ici.1 hδ]
      have h2 : g 2 ∈ P := (isPreconnected_Ici.image g
        (hc.continuous.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
          ⟨1, mem_Ici.2 le_rfl, by simp [g, hp]⟩ hg ⟨2, mem_Ici.2 one_le_two, rfl⟩
      obtain ⟨q, hq, e⟩ := hne _ h2
      rw [hc.injective e] at hq
      rcases hε with h | h <;> simp only at h <;> subst h <;> norm_num at hq
  obtain ⟨ι, hιs⟩ := hι
  -- charts at the ends
  have hend : ∀ y : P, (y : Z) ∈ E → ∃ c : OpenPartialHomeomorph P (EuclideanHalfSpace 2),
      y ∈ c.source ∧ (c y).val 0 = 0 := by
    rintro y ⟨⟨s, ε⟩, hε, hp⟩
    have hεε : ε * ε = 1 := by rcases hε with h | h <;> simp only at h <;> subst h <;> norm_num
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hεε
    obtain ⟨O, hO, hOeq : O ∩ cutSet C.collar = P⟩ := exists_isOpen_inter_piece hx
    obtain ⟨k, hk⟩ : s ∈ manifoldInterior 1 C.surface := hsurf ▸ mem_univ _
    have : Nonempty (C.surface × ℝ) := ⟨(s, ε)⟩
    let L : EuclideanSpace ℝ (Fin 1) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun a => !₂[a.2, a.1 0]
        invFun := fun v => (!₂[v 1], v 0)
        left_inv := fun a => Prod.ext (PiLp.ext fun l => by fin_cases l; simp) (by simp)
        right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let h : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ε hε0).trans (Homeomorph.addRight (-1))
    let K := hc.toOpenPartialHomeomorph C.collar
    have hB : IsOpen (O ∩ C.collar '' {p | 0 < ε * p.2}) :=
      hO.inter (hc.isOpenMap _ (isOpen_lt continuous_const (by fun_prop)))
    let e : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin 2)) :=
      (K.symm.trans ((k.prod h.toOpenPartialHomeomorph).trans
        L.toOpenPartialHomeomorph)).restrOpen _ hB
    have hK : ∀ p : C.surface × ℝ, K.symm (C.collar p) = p := fun p => K.left_inv (mem_univ p)
    have he0 : ∀ u t, e (C.collar (u, t)) 0 = ε * t - 1 := fun u t => by
      show L ((k.prod h.toOpenPartialHomeomorph) (K.symm (C.collar (u, t)))) 0 = ε * t - 1
      rw [hK]
      simp [L, h, sub_eq_add_neg]
    have hiff : ∀ z ∈ e.source, z ∈ P ↔ 0 ≤ e z 0 := by
      rintro _ ⟨-, hzO, ⟨u, t⟩, ht, rfl⟩
      have ht' : 0 < ε * t := ht
      rw [he0, ← hOeq, sub_nonneg]
      refine ⟨fun hz => not_lt.1 fun hlt => hz.2 ⟨(u, t), abs_lt.1 ?_, rfl⟩,
        fun hle => ⟨hzO, ?_⟩⟩
      · rw [show |t| = |ε * t| by
          rw [abs_mul, show |ε| = 1 by rcases hε with h | h <;> simp only at h <;> simp [h],
            one_mul], abs_of_pos ht']
        exact hlt
      · rintro ⟨q, hq, hqe⟩
        rw [hc.injective hqe] at hq
        rcases hε with h | h <;> simp only at h <;> subst h <;> linarith [hq.1, hq.2]
    have hsrc : (y : Z) ∈ e.source := by
      rw [← hp]
      refine ⟨?_, (hOeq.symm ▸ (hp ▸ y.2) :).1, (s, ε), by show 0 < ε * ε; linarith, rfl⟩
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage, hK]
      exact ⟨⟨(s, ε), trivial, rfl⟩, ⟨⟨hk, trivial⟩, trivial⟩⟩
    refine ⟨Canon.halfChart e y hiff, hsrc, ?_⟩
    have hr : e y ∈ range (𝓡∂ 2) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hiff y hsrc).1 y.2
    show ((𝓡∂ 2).symm (e y)).val 0 = 0
    rw [show ((𝓡∂ 2).symm (e y)).val = e y from (𝓡∂ 2).right_inv hr, ← hp, he0, hεε, sub_self]
  have hoff : ∀ y : P, (y : Z) ∉ E → y ∈ manifoldInterior 2 P := fun y hy =>
    (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff ι
      (hιs ▸ mem_interior_piece hx y.2 hy)).2 (hint ▸ mem_univ _)
  have hman : IsTopologicalManifoldWithBoundary 2 P := ⟨inferInstance, inferInstance, fun y => by
    by_cases hy : (y : Z) ∈ E
    · exact (hend y hy).imp fun c hc' => hc'.1
    · exact Canon.exists_halfSpace_chart_of_mem_manifoldInterior (hoff y hy)⟩
  have hbd : manifoldBoundary 2 P = Subtype.val ⁻¹' E := by
    ext y
    exact ⟨fun hy => by_contra fun h => hy (hoff y h),
      fun hy => hman.mem_manifoldBoundary_iff.2 (hend y hy)⟩
  refine ⟨hman, hbd, ι, fun y hy => ?_⟩
  rw [hιs]
  exact mem_interior_piece hx y.2 fun h => (hbd.superset h) hy

/-- A piece of an orientable surface is orientable. -/
theorem isOrientableManifold_surfacePiece (hor : Canon.IsOrientableManifold 2 Z) :
    Canon.IsOrientableManifold 2 ↥(piece C x) := by
  obtain ⟨hman, -, ι, hι⟩ := surfacePiece_facts hint hsurf hx
  exact Canon.isOrientableManifold_of_partialHomeomorph hman hor ι hι

/-- **The two kinds of pieces with a normalised loop**: annuli between two ends, and tori that
are whole components. -/
theorem exists_annulus_or_torus_of_normal [CompactSpace Z] (hor : Canon.IsOrientableManifold 2 Z)
    (hinj : IsPi1Injective C.surface) {t : FundamentalGroup Z x} (ht1 : t ≠ 1)
    (htmem : t ∈ (FundamentalGroup.map (subVal (piece C x)) (pieceBase hx)).range)
    (hnorm : ∀ a ∈ (FundamentalGroup.map (subVal (piece C x)) (pieceBase hx)).range,
      a * t * a⁻¹ = t ∨ a * t * a⁻¹ = t⁻¹) :
    (∃ j : C(Circle × I, Z), Injective j ∧ range j = piece C x ∧
      ∀ p, j p ∈ C.collar '' {p | p.2 = 1 ∨ p.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1) ∨
    (piece C x = connectedComponent x ∧ Nonempty (↥(piece C x) ≃ₜ Circle × Circle)) := by
  classical
  have := (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hint).locallyPathConnectedSpace
  obtain ⟨hman, hbd, -⟩ := surfacePiece_facts hint hsurf hx
  have horP := isOrientableManifold_surfacePiece hint hsurf hx hor
  have : CompactSpace ↥(piece C x) :=
    isCompact_iff_compactSpace.1 (isClosed_piece C.isOpenEmbedding hx).isCompact
  have : ConnectedSpace ↥(piece C x) :=
    Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 hx)
  set f := FundamentalGroup.map (subVal (piece C x)) (pieceBase hx) with hf
  have hfinj : Injective f := isPi1Injective_piece_of_nhds C
    ((Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hint).exists_simplyConnected_nhds_of_isOpenEmbedding IsOpenEmbedding.id) hinj x _
  obtain ⟨u, rfl⟩ := htmem
  have hu : u ≠ 1 := fun h => ht1 (by rw [h, map_one])
  have hn : ∀ g, g * u * g⁻¹ = u ∨ g * u * g⁻¹ = u⁻¹ := fun g =>
    (hnorm (f g) ⟨g, rfl⟩).imp (fun h => hfinj (by rw [map_mul, map_mul, map_inv]; exact h))
      fun h => hfinj (by rw [map_mul, map_mul, map_inv, map_inv]; exact h)
  have : Nontrivial (FundamentalGroup ↥(piece C x) (pieceBase hx)) := nontrivial_of_ne u 1 hu
  rcases (manifoldBoundary 2 ↥(piece C x)).eq_empty_or_nonempty with hb | hb
  · refine Or.inr ⟨?_, TorusTheorem.nonempty_homeomorph_torus_of_commute horP
      (Canon.manifoldBoundary_eq_empty_iff.1 hb) (x := pieceBase hx) fun a b => ?_⟩
    · refine Subset.antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponent
          (mem_connectedComponentIn hx)) (IsClopen.connectedComponent_subset
            ⟨isClosed_piece C.isOpenEmbedding hx, isOpen_iff_mem_nhds.2 fun z hz =>
              mem_interior_iff_mem_nhds.1 (mem_interior_piece hx hz fun h =>
                notMem_empty _ (hb.subset (hbd.superset
                  (show (⟨z, hz⟩ : ↥(piece C x)) ∈ Subtype.val ⁻¹' _ from h))))⟩
            (mem_connectedComponentIn hx))
    · by_contra hab
      refine hu (TorusTheorem.eq_one_of_forall_commute_sq horP
        (Canon.manifoldBoundary_eq_empty_iff.1 hb) ⟨a, b, hab⟩ fun g => ?_)
      refine mul_inv_eq_iff_eq_mul.1 ?_
      rw [show g * g * u * (g * g)⁻¹ = g * (g * u * g⁻¹) * g⁻¹ by group]
      rcases hn g with h | h
      · rw [h, h]
      · rw [h, ← conj_inv, h, inv_inv]
  · obtain ⟨g, b, hT, -, hfree⟩ := horP.exists_isSurfaceOfType (pieceBase hx)
    have hb0 : 0 < b := by
      obtain ⟨q⟩ := hT.boundaryComponents
      obtain ⟨y, hy⟩ := hb
      exact Fin.pos_iff_nonempty.2 ⟨q (ConnectedComponents.mk ⟨y, hy⟩)⟩
    obtain ⟨d⟩ := hfree hb0
    have := IsFreeGroup.ofMulEquiv d.symm
    obtain ⟨E⟩ := horP.nonempty_homeomorph_annulus_of_commute hb
      (x := pieceBase hx) (NormalSurfaces.TorusUniqueness.commute_of_forall_conj_eq_or_inv hu hn)
    refine Or.inl ⟨⟨fun p => (E p : Z), continuous_subtype_val.comp E.continuous⟩,
      Subtype.val_injective.comp E.injective, ?_, fun p => ?_⟩
    · show range (Subtype.val ∘ E) = _
      rw [range_comp, E.surjective.range_eq, image_univ, Subtype.range_coe]
    · show (E p : Z) ∈ _ ↔ _
      rw [← mem_preimage, ← hbd, ← Canon.image_manifoldBoundary E,
        E.injective.mem_set_image, Canon.Annulus.mem_boundary_iff]
      exact or_congr (by simp) (by simp)

end LowDimensionalTopology.Chambers

end
