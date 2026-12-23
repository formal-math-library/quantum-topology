/-
Networks with their corners in a collar.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Surface.InteriorModelUnoriented
import Canon.Manifold3.Fibration.Proofs.CollarCore
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Exists

/-!
# Networks with their corners in a collar

A network of segments about the part of a surface above a depth in the collar is carried, by a
diffeomorphism supported there, to one whose corners all lie at small depths.

## Main result

* `Manifold3.exists_lowNetwork`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.ChartSegment

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A segment carried by a diffeomorphism. -/
noncomputable def map (h : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X) (p : ChartSegment X) : ChartSegment X where
  chart := h ∘ p.chart
  isLocalDiffeomorph x := (p.isLocalDiffeomorph x).comp (K := 𝓡 2) (P := X)
    (h.isLocalDiffeomorph _)
  injective_chart := h.injective.comp p.injective_chart
  start := p.start
  dir := p.dir
  dir_ne_zero := p.dir_ne_zero

/-- The carried segment is the image. -/
theorem carrier_map (h : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X) (p : ChartSegment X) :
    (p.map h).carrier = h '' p.carrier :=
  image_comp h p.point _

/-- The carried segments cover the image. -/
theorem carriers_map (h : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X) (G : Set (ChartSegment X)) :
    carriers (map h '' G) = h '' carriers G := by
  simp only [carriers, biUnion_image, carrier_map, image_iUnion₂]

end Canon.ChartSegment

namespace Manifold3

open Canon (ChartSegment)

variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
  {B : Type*} [TopologicalSpace B] [CompactSpace B]
  {c : EuclideanHalfSpace 1 × B → P}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {ι : X → P}

omit [T2Space P] [CompactSpace P] [ConnectedSpace P] [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace B]
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] in
/-- The points of positive depth are interior. -/
theorem mem_range_of_depth_pos (hc : IsOpenEmbedding c)
    (hbot : range (fun b => c (Manifold.halfLineMk 0, b)) = (𝓡∂ 2).boundary P)
    (hrange : range ι = (𝓡∂ 2).interior P) {x : P} (hx : 0 < Manifold.collarDepth c x) :
    x ∈ range ι := by
  rw [hrange, ← ModelWithCorners.compl_boundary, ← hbot]
  rintro ⟨b, rfl⟩
  rw [Manifold.collarDepth_apply hc.injective, Manifold.halfLineCoord_mk_of_nonneg le_rfl] at hx
  simp at hx

/-- **A network with low corners.**  About the part of the interior at depth at least `5/16` there
are finitely many segments whose ends and common points have depth less than `5/16`, and outside
which every point of that part lies in an embedded plane free of them with frontier on them. -/
theorem exists_lowNetwork (hc : IsOpenEmbedding c) [Nonempty B]
    (hbot : range (fun b => c (Manifold.halfLineMk 0, b)) = (𝓡∂ 2).boundary P)
    (hι : IsOpenEmbedding ι) (hrange : range ι = (𝓡∂ 2).interior P) :
    ∃ G : Set (ChartSegment X), G.Finite ∧
      (∀ p ∈ G, Manifold.collarDepth c (ι (p.point 0)) < 5 / 16 ∧
        Manifold.collarDepth c (ι (p.point 1)) < 5 / 16) ∧
      (∀ p ∈ G, ∀ q ∈ G, p ≠ q → ∀ x ∈ p.carrier ∩ q.carrier,
        Manifold.collarDepth c (ι x) < 5 / 16) ∧
      ∀ x, 5 / 16 ≤ Manifold.collarDepth c (ι x) → x ∉ ChartSegment.carriers G →
        ∃ ψ : ℝ × ℝ → X, IsOpenEmbedding ψ ∧ x ∈ range ψ ∧
          Disjoint (range ψ) (ChartSegment.carriers G) ∧
          closure (range ψ) \ range ψ ⊆ ChartSegment.carriers G := by
  set d := Manifold.collarDepth c
  have hdc : Continuous d := Manifold.continuous_collarDepth hc
  have hKc : IsCompact (ι ⁻¹' {x | 1 / 4 ≤ d x}) :=
    hι.isInducing.isCompact_preimage' (isClosed_le continuous_const hdc).isCompact fun x hx =>
      mem_range_of_depth_pos hc hbot hrange (lt_of_lt_of_le (by norm_num) hx)
  obtain ⟨G, M, hN, hKM⟩ := Canon.exists_isSegmentNetwork (P := (∅ : Set X)) hKc finite_empty
  -- the part above depth `1/4` is connected
  let W : Set X := ι ⁻¹' {x | 1 / 4 < d x}
  have hWo : IsOpen W := (isOpen_lt continuous_const hdc).preimage hι.continuous
  have hWc : IsPreconnected W := by
    obtain ⟨e, Q, -, he⟩ :=
      Manifold.exists_homeomorph_collarCore hc (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have := Manifold.connectedSpace_interior (J := 𝓡∂ 2) (F := P)
    have h1 : {x | 1 / 4 < d x} =
        range fun y : (𝓡∂ 2).interior P => ((e.symm y : {x | 1 / 4 ≤ d x}) : P) := by
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · refine ⟨⟨e ⟨x, le_of_lt (show 1 / 4 < d x from hx)⟩, ?_⟩, by simp⟩
        rw [← ModelWithCorners.compl_boundary, ← hbot]
        exact fun h => (ne_of_gt (show 1 / 4 < d x from hx)) ((he ⟨x, _⟩).2 h)
      · rintro ⟨y, rfl⟩
        refine lt_of_le_of_ne (show 1 / 4 ≤ d _ from (e.symm y).2) fun h => ?_
        have := (he (e.symm y)).1 h.symm
        rw [e.apply_symm_apply, hbot] at this
        have hy : (y : P) ∈ ((𝓡∂ 2).boundary P)ᶜ := ModelWithCorners.compl_boundary.symm.subset y.2
        exact hy this
    rw [← hι.isInducing.isPreconnected_image, show ι '' W = {x | 1 / 4 < d x} from
      image_preimage_eq_of_subset fun x hx => mem_range_of_depth_pos hc hbot hrange
        (lt_trans (by norm_num) (show 1 / 4 < d x from hx)), h1]
    exact (isConnected_range (by fun_prop)).isPreconnected
  -- the corners are moved to depths less than `5/16`
  set Z : Set X := ((⋃ p ∈ G, {p.point 0, p.point 1}) ∪
    ⋃ p ∈ G, ⋃ q ∈ G \ {p}, p.carrier ∩ q.carrier) ∩ W
  have hZ : Z.Finite := ((hN.finite.biUnion fun p _ => by simp).union
    (hN.finite.biUnion fun p hp => (hN.finite.subset sdiff_subset).biUnion fun q hq =>
      hN.finite_inter p hp q hq.1 (Ne.symm hq.2))).inter_of_left _
  set T : Set X := ι ⁻¹' {x | d x ∈ Ioo (1 / 4) (5 / 16)}
  have hT : T.Infinite := by
    obtain ⟨b⟩ : Nonempty B := inferInstance
    have hdr : ∀ r ∈ Ioo (1 / 4 : ℝ) (5 / 16), d (c (Manifold.halfLineMk r, b)) = r :=
      fun r hr => by
        rw [show d = Manifold.collarDepth c from rfl, Manifold.collarDepth_apply hc.injective,
          Manifold.halfLineCoord_mk_of_nonneg
          (by linarith [hr.1]), min_eq_left (by linarith [hr.2])]
    have hsub : Ioo (1 / 4 : ℝ) (5 / 16) ⊆ (d ∘ ι) '' T := fun r hr => by
      obtain ⟨x, hx⟩ := mem_range_of_depth_pos hc hbot hrange (x := c (Manifold.halfLineMk r, b))
        (show 0 < d _ by rw [hdr r hr]; linarith [hr.1])
      refine ⟨x, ?_, by simp [hx, hdr r hr]⟩
      show d (ι x) ∈ Ioo (1 / 4) (5 / 16)
      rwa [hx, hdr r hr]
    exact fun h => (Ioo_infinite (by norm_num : (1 / 4 : ℝ) < 5 / 16)) ((h.image _).subset hsub)
  have : Finite Z := hZ.to_subtype
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin Z
  obtain ⟨h, hhZ, hhW, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (by simp) hWo hWc (fun x _ => BoundarylessManifold.isInteriorPoint)
    (x := fun z : Z => (z : X)) (y := fun z : Z => ((hT.natEmbedding _ (num z)) : X))
    Subtype.val_injective (Subtype.val_injective.comp ((hT.natEmbedding _).injective.comp
      (Fin.val_injective.comp num.injective)))
    (fun z => z.2.2) fun z => (hT.natEmbedding _ (num z)).2.1
  have hlow : ∀ x, x ∈ ((⋃ p ∈ G, {p.point 0, p.point 1}) ∪
      ⋃ p ∈ G, ⋃ q ∈ G \ {p}, p.carrier ∩ q.carrier) → d (ι (h x)) < 5 / 16 := fun x hx => by
    by_cases hxW : x ∈ W
    · rw [hhZ ⟨x, hx, hxW⟩]
      exact (hT.natEmbedding _ _).2.2
    · rw [hhW x hxW]
      exact lt_of_le_of_lt (not_lt.1 hxW) (by norm_num)
  refine ⟨ChartSegment.map h '' G, hN.finite.image _, ?_, ?_, fun x hx hxG => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hlow _ (.inl (mem_biUnion hp (.inl rfl))), hlow _ (.inl (mem_biUnion hp (.inr rfl)))⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne x hx
    rw [ChartSegment.carrier_map, ChartSegment.carrier_map,
      ← image_inter (show Injective ⇑h from h.injective)] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hlow y (.inr (mem_biUnion hp (mem_biUnion ⟨hq, fun e => hne (e ▸ rfl)⟩ hy)))
  rw [ChartSegment.carriers_map] at hxG ⊢
  obtain ⟨y, rfl⟩ : ∃ y, h y = x := h.surjective x
  have hyM : y ∈ M := by
    refine hKM ?_
    by_cases hyW : y ∈ W
    · exact le_of_lt (show 1 / 4 < d (ι y) from hyW)
    · rw [hhW y hyW] at hx
      exact le_trans (by norm_num) hx
  obtain ⟨ψ, hψ, hψi, hyψ, -, hψG, hψcl⟩ :=
    hN.exists_cell y ⟨hyM, fun hy => hxG ⟨y, hy, rfl⟩⟩
  refine ⟨h ∘ ψ, h.toHomeomorph.isOpenEmbedding.comp (.of_continuous_injective_isOpenMap
    hψ.contMDiff.continuous hψi hψ.isOpenMap), ?_, ?_, ?_⟩
  · rw [range_comp]
    exact mem_image_of_mem h hyψ
  · rw [range_comp]
    exact (disjoint_image_iff (show Injective ⇑h from h.injective)).2 hψG
  · rw [range_comp, show closure (h '' range ψ) = h '' closure (range ψ) from
      (h.toHomeomorph.image_closure _).symm, ← image_sdiff (show Injective ⇑h from h.injective)]
    exact image_mono hψcl

end Manifold3
