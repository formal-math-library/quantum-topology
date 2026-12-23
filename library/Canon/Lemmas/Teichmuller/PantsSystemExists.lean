/-
Every punctured surface of negative Euler characteristic has a pants decomposition.
-/
import Canon.Lemmas.BordismPresentation.Markings.Complete.PantsChart
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Exists
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.Surface.PuncturedType
import Canon.Teichmuller.TwistCoordinate

/-!
# Pants systems exist

A compact surface with one boundary circle in place of each puncture is cut into pairs of pants,
and its planar points form a copy of the punctured surface; the curves are carried over.

## Main results

* `Teichmuller.exists_isPantsSystem`: a pants system with finitely many curves.
-/

open Set Topology Metric Surface BordismPresentation.Markings

noncomputable section

namespace Teichmuller

/-- A compact surface of each type `(g, n, 0)`. -/
private theorem exists_compact_isOfType (g n : ℕ) :
    ∃ K : Set (standard g), IsCompact K ∧ IsOfType K g n 0 := by
  have : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  have hc : IsCompact (standard g) := StandardModel.isCompact_carrier g
  have hcs : CompactSpace ↥(standard g) := isCompact_iff_compactSpace.1 hc
  obtain ⟨x⟩ : Nonempty (standard g) := inferInstance
  obtain ⟨D, P, hD, hDd, hDP, hP⟩ :=
    exists_discs_points (X := standard g) (x := x) (StandardModel.exists_chart g x) n 0
  refine ⟨((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ, ?_,
    D, P, hD, hDd, hDP, hP, ⟨Homeomorph.refl _⟩⟩
  rw [Finset.card_eq_zero.1 hP, Finset.coe_empty, union_empty]
  exact hcs.isCompact_univ.of_isClosed_subset
    (isOpen_iUnion fun j => (hD j).isOpenMap _ isOpen_ball).isClosed_compl (subset_univ _)

section Piece

variable {K : Type*} [TopologicalSpace K] [T2Space K] (P : PantsCutting K)
  {ψ : ℂ → K} (hψ : ψ ∈ P.maps)

/-- The open pair of pants of a map of the cutting, seen among the planar points. -/
private def piece (ψ : ℂ → K) : Set {x : K // IsPlanarAt x} :=
  Subtype.val ⁻¹' (ψ '' Planar.openHoledDisc 2 Planar.pantsHoles)

include hψ in
/-- It is a pair of pants. -/
private theorem isOfType_piece : IsOfType (piece ψ) 0 0 3 := by
  set O := Planar.openHoledDisc 2 Planar.pantsHoles with hOdef
  have hO : IsOpen O := by rw [hOdef, ← PantsModel.inner_eq]; exact PantsModel.pants.isOpen_inner
  have hsub : O ⊆ Planar.holedDisc 2 Planar.pantsHoles := fun z hz =>
    ⟨ball_subset_closedBall hz.1, fun h => hz.2 (by
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨w, hw, ball_subset_closedBall hzw⟩)⟩
  have hK : IsCompact (Planar.holedDisc 2 Planar.pantsHoles) :=
    (isCompact_closedBall (0 : ℂ) 2).diff (isOpen_biUnion fun _ _ => isOpen_ball)
  have hopen : ∀ B : Set ℂ, IsOpen B → B ⊆ O → IsOpen (ψ '' B) := by
    intro B hB hBO
    have he : ψ '' B = ψ '' O \ ψ '' (Planar.holedDisc 2 Planar.pantsHoles \ B) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (hBO hz), ?_⟩
        rintro ⟨w, ⟨hw, hwB⟩, h⟩
        by_cases hwO : w ∈ O
        · exact hwB (P.injOn ψ hψ hwO (hBO hz) h ▸ hz)
        · obtain ⟨k, hk⟩ := exists_side_of_notMem_openPants hw hwO
          obtain ⟨h1, h2⟩ := P.image_subset ψ hψ (mem_image_of_mem ψ (hBO hz))
          have hw' := mem_image_of_mem ψ hk
          rcases P.circle ψ hψ _ (circles_eq_range_sideModel.symm ▸ mem_range_self k) with hc | hc
          · exact h2 ⟨_, hc, h ▸ hw'⟩
          · exact hc _ hw' (h ▸ h1)
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        exact mem_image_of_mem _ (not_not.1 fun h => hy (mem_image_of_mem _ ⟨hsub hz, h⟩))
    rw [he]
    exact (P.isOpen_image ψ hψ).sdiff
      ((hK.diff hB).image_of_continuousOn ((P.continuousOn ψ hψ).mono sdiff_subset)).isClosed
  let f : O → {x : K // IsPlanarAt x} := fun z =>
    ⟨ψ z, (P.image_subset ψ hψ (mem_image_of_mem ψ z.2)).1⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (((P.continuousOn ψ hψ).mono hsub).domRestrict.subtype_mk _)
    (fun z w h => Subtype.ext (P.injOn ψ hψ z.2 w.2 (congrArg Subtype.val h))) fun B hB => by
      have h := (hopen _ (hO.isOpenMap_subtype_val B hB) (Subtype.coe_image_subset _ _)).preimage
        (continuous_subtype_val : Continuous (Subtype.val : {x : K // IsPlanarAt x} → K))
      convert h using 1
      ext y
      exact ⟨fun ⟨z, hz, e⟩ => ⟨z, ⟨z, hz, rfl⟩, congrArg Subtype.val e⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, e⟩ => ⟨z, hz, Subtype.ext e⟩⟩
  have hr : range f = piece ψ := by
    ext y
    exact ⟨fun ⟨z, e⟩ => ⟨z, z.2, congrArg Subtype.val e⟩,
      fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, Subtype.ext e⟩⟩
  have hval : IsEmbedding fun x : (PantsModel.lift '' PantsModel.pants.inner : Set _) =>
      ((x : PantsModel.Pants) : ℂ) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range (fun x : (PantsModel.lift '' PantsModel.pants.inner : Set _) =>
      ((x : PantsModel.Pants) : ℂ)) = O := by
    ext z
    constructor
    · rintro ⟨⟨_, w, hw, rfl⟩, rfl⟩
      show (PantsModel.lift w : ℂ) ∈ O
      rw [PantsModel.val_lift (PantsModel.pants.inner_subset_carrier hw)]
      rw [hOdef, ← PantsModel.inner_eq]
      exact hw
    · intro hz
      have hz' : z ∈ PantsModel.pants.inner := PantsModel.inner_eq ▸ hz
      exact ⟨⟨_, mem_image_of_mem _ hz'⟩,
        PantsModel.val_lift (PantsModel.pants.inner_subset_carrier hz')⟩
  exact PantsModel.isOfType_pantsInterior.of_homeomorph
    (((hval.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
      hf.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr))

omit [T2Space K] in
include hψ in
/-- The open pair of pants is connected. -/
private theorem isPreconnected_piece : IsPreconnected (piece ψ) := by
  have hval : Subtype.val '' piece ψ = ψ '' Planar.openHoledDisc 2 Planar.pantsHoles :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, (P.image_subset ψ hψ hx).1⟩, rfl⟩
  refine IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected hval).mpr ?_)
  rw [← PantsModel.inner_eq]
  refine PantsModel.isPreconnected_inner.image _ ((P.continuousOn ψ hψ).mono ?_)
  rw [PantsModel.inner_eq]
  exact fun z hz => ⟨ball_subset_closedBall hz.1, fun h => hz.2 (by
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨w, hw, ball_subset_closedBall hzw⟩)⟩

end Piece

/-- **Pants systems exist.**  A surface of genus `g` with `n` punctures, `2 < 2 g + n`, has a
pants system of finitely many curves. -/
theorem exists_isPantsSystem {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n) :
    ∃ (m : ℕ) (c : Fin m → C(Circle, S)), IsPantsSystem c := by
  obtain ⟨K, hK, hKt⟩ := exists_compact_isOfType g n
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨P⟩ := nonempty_pantsCutting hKt (by omega)
  have hQ : IsOfType {x : K // IsPlanarAt x} g 0 n := by simpa using hKt.setOf_isPlanarAt
  obtain ⟨Φ⟩ := nonempty_homeomorph_of_isOfType hQ hS.isOfType
  have : Finite P.curves := P.finite_curves
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin P.curves
  choose γ hγ hγr using fun d : P.curves => P.isSimpleClosedCurve d d.2
  have hmem : ∀ (d : P.curves) z, γ d z ∈ (d : Set K) := fun d z => hγr d ▸ mem_range_self z
  let δ : P.curves → C(Circle, {x : K // IsPlanarAt x}) := fun d =>
    ⟨fun z => ⟨γ d z, P.isPlanarAt d d.2 _ (hmem d z)⟩, (hγ d).continuous.subtype_mk _⟩
  let c : Fin m → C(Circle, S) := fun i =>
    (Φ : C({x : K // IsPlanarAt x}, S)).comp (δ (e.symm i))
  have hU : ∀ q, Φ q ∈ (⋃ i, range (c i)) ↔ (q : K) ∈ ⋃₀ P.curves := by
    intro q
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, z, hz⟩
      exact ⟨_, (e.symm i).2, congrArg Subtype.val (Φ.injective hz) ▸ hmem _ z⟩
    · rintro ⟨d, hd, hq⟩
      obtain ⟨z, hz⟩ := (hγr ⟨d, hd⟩).symm.subset hq
      refine ⟨e ⟨d, hd⟩, z, congrArg Φ (Subtype.ext ?_)⟩
      simp only [Equiv.symm_apply_apply]
      exact hz
  refine ⟨m, c, fun i => Φ.isEmbedding.comp (IsEmbedding.of_comp (δ _).continuous
    continuous_subtype_val (hγ _)), fun i j hij => ?_, fun y hy => ?_, ⟨g, n, hS.isOfType⟩,
    inferInstance⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have hzw : γ (e.symm j) w = γ (e.symm i) z := congrArg Subtype.val (Φ.injective hw)
    exact disjoint_left.1 (P.pairwise_disjoint (e.symm i).2 (e.symm j).2
      fun h => hij (e.symm.injective (Subtype.ext h))) (hmem _ z) (hzw ▸ hmem _ w)
  · obtain ⟨q, rfl⟩ := Φ.surjective y
    obtain ⟨ψ, hψ, hq⟩ := P.cover _ q.2 fun h => hy ((hU q).2 h)
    have hopen : ∀ φ ∈ P.maps, IsOpen (Φ '' piece φ) := fun φ hφ =>
      Φ.isOpenMap _ ((P.isOpen_image φ hφ).preimage continuous_subtype_val)
    have hoff : Φ '' piece ψ ⊆ (⋃ i, range (c i))ᶜ := by
      rintro _ ⟨r, hr, rfl⟩ h
      exact (P.image_subset ψ hψ hr).2 ((hU r).1 h)
    have hcomp : connectedComponentIn (⋃ i, range (c i))ᶜ (Φ q) = Φ '' piece ψ := by
      refine Subset.antisymm ?_ (((isPreconnected_piece P hψ).image _
        Φ.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hq) hoff)
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen ψ hψ)
        (isOpen_biUnion fun φ (hφ : φ ∈ P.maps \ {ψ}) => hopen φ hφ.1) ?_ ?_
        ⟨Φ q, mem_connectedComponentIn hy, mem_image_of_mem _ hq⟩
      · refine disjoint_iUnion₂_right.2 fun φ hφ => (disjoint_image_iff Φ.injective).2 ?_
        exact disjoint_left.2 fun r hr hr' =>
          hφ.2 (P.eq_of_inter_nonempty φ hφ.1 ψ hψ ⟨_, hr', hr⟩)
      · intro y' hy'
        obtain ⟨r, rfl⟩ := Φ.surjective y'
        obtain ⟨φ, hφ, hr⟩ := P.cover _ r.2 fun h =>
          connectedComponentIn_subset _ _ hy' ((hU r).2 h)
        by_cases hφψ : φ = ψ
        · exact Or.inl (mem_image_of_mem _ (hφψ ▸ hr))
        · exact Or.inr (mem_biUnion (x := φ) ⟨hφ, hφψ⟩ (mem_image_of_mem _ hr))
    rw [hcomp]
    exact (isOfType_piece P hψ).of_homeomorph (Φ.image _)

end Teichmuller

end
