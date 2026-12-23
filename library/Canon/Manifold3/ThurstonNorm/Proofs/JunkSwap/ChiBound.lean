/-
The swap of a part of complexity zero does not raise the complexity of the sheet.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Surfaces

/-!
# The complexity of the swapped sheet

A connected part of the double sum of a piece reduced pair that has complexity zero and reaches
the crossing consists of pieces of weight zero only.  So each open and closed part of the swapped
sheet has an Euler characteristic no lower than that of an open and closed part of the sheet, and
its complexity is at most that of the sheet.

## Main results

* `Manifold3.JunkSwap.IsPart.eulerBound_swap`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

/-- A surface with a complexity has finitely many components. -/
theorem finite_connectedComponents_of_hasChiMinus {S : Type*} [TopologicalSpace S] {c : ℕ}
    (h : Surface.HasChiMinus S c) : Finite (ConnectedComponents S) := by
  obtain ⟨k, C, g, n, -, -, hcover, htype, -⟩ := h
  have hne : ∀ j, Nonempty (C j) := fun j => (htype j).connectedSpace.toNonempty
  refine Finite.of_surjective
    (fun j : Fin k => ConnectedComponents.mk (Classical.choice (hne j)).1) fun q => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.superset (mem_univ x))
  have := (htype j).connectedSpace
  exact ⟨j, ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponent hj
      (Classical.choice (hne j)).2)⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w δ : ℝ} {D : CrossingFlows f g r} {T : Set N}

/-- Membership in a piece is unchanged by the projection off the crossing. -/
theorem IsSheetPiece.side_mem_iff {X : Set N} (hX : IsSheetPiece f g X) {x : N}
    (hg : g x = 1) (hne : phase f x ≠ 0) : D.side x ∈ X ↔ x ∈ X := by
  rcases le_or_gt (r / 2) |phase f x| with hge | hlt
  · rw [D.side_of_level hg hge]
  · have hu : |phase f x| < r := by linarith [D.pos]
    rw [side_eq_place D hg hlt hne, hX.mem_iff_foot D hg hu hne]
    exact ⟨fun h => ⟨D.foot_mem (mem_crossingBox_of_level D hg hu), h⟩, fun h => h.2⟩

/-- A piece without ends is open and closed in any set that is on the sheet away from it. -/
theorem IsSheetPiece.isClopen_of_endless {Y : Set N} (hY : IsSheetPiece f g Y)
    (he : ∀ s, endSet D Y s = ∅) {Z : Set N}
    (hZ : ∀ x ∈ Z, r / 2 < |phase f x| → g x = 1) :
    IsClopen (Subtype.val ⁻¹' Y : Set Z) := by
  have hr := D.pos
  have hfar : ∀ x ∈ Y, r ≤ |phase f x| := fun x hx => by
    by_contra hlt
    have hne : phase f x ≠ 0 := fun h0 => (hY.subset hx).2 (Circle.phase_eq_zero_iff.1 h0)
    have := (hY.mem_iff_foot D (hY.subset hx).1 (not_le.1 hlt) hne).1 hx
    rw [he] at this
    exact this
  obtain ⟨W, hW, hWY⟩ := isOpen_induced_iff.1 hY.isClopen.isOpen
  have hWY' : ∀ x, g x = 1 → f x ≠ 1 → (x ∈ W ↔ x ∈ Y) := fun x hg hf =>
    Set.ext_iff.1 hWY ⟨x, hg, hf⟩
  have hne1 : ∀ {x : N}, r / 2 < |phase f x| → f x ≠ 1 := fun {x} hx hf => by
    rw [Circle.phase_eq_zero_iff.2 hf, abs_zero] at hx
    linarith
  refine ⟨?_, ?_⟩
  · -- closed: it is closed in the far part of the sheet
    set F : Set N := {x | g x = 1 ∧ r ≤ |phase f x|}
    have hF : IsClosed F := (isClosed_eq g.continuous continuous_const).inter
      (isClosed_le continuous_const (Circle.continuous_abs_phase f.continuous))
    have hsub : F ⊆ cutSheet f g := fun x hx => ⟨hx.1, hne1 (by linarith [hx.2])⟩
    have h := hF.isClosedEmbedding_subtypeVal.isClosedMap _
      (hY.isClopen.isClosed.preimage (continuous_inclusion hsub))
    rw [show Subtype.val '' (inclusion hsub ⁻¹' (Subtype.val ⁻¹' Y)) = Y from Set.ext fun x =>
      ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, (hY.subset hx).1, hfar x hx⟩, hx, rfl⟩⟩] at h
    exact h.preimage continuous_subtype_val
  · rw [show (Subtype.val ⁻¹' Y : Set Z) = Subtype.val ⁻¹' (W ∩ {x | r / 2 < |phase f x|}) from
      Set.ext fun x => ⟨fun hx => ⟨(hWY' x (hY.subset hx).1 (hY.subset hx).2).2 hx,
          show r / 2 < _ by linarith [hfar x hx]⟩,
        fun hx => (hWY' x (hZ x x.2 hx.2) (hne1 hx.2)).1 hx.1⟩]
    exact (hW.inter (isOpen_lt continuous_const
      (Circle.continuous_abs_phase f.continuous))).preimage continuous_subtype_val

/-- The pieces of a connected part of the double sum that reaches the crossing all have ends. -/
theorem isTouched_sidePiece (hw : 0 < w) (hwr : w < r / 4) (hTsub : T ⊆ doubleSum w f g)
    (hconn : IsConnected T) {x₀ : N} (hx₀ : x₀ ∈ T)
    (hu : |phase f x₀| < r) : IsTouched D (sidePiece D T) := fun Y hY hYX hne => by
  by_contra hcon
  push Not at hcon
  have hr := D.pos
  have hfar : ∀ x ∈ Y, r ≤ |phase f x| := fun x hx => by
    by_contra hlt
    have h0 : phase f x ≠ 0 := fun h0 => (hY.subset hx).2 (Circle.phase_eq_zero_iff.1 h0)
    have := (hY.mem_iff_foot D (hY.subset hx).1 (not_le.1 hlt) h0).1 hx
    rw [hcon] at this
    exact this
  have hYT : Y ⊆ T := fun x hx => by
    obtain ⟨hx1, hx2⟩ := hYX hx
    rwa [D.side_of_level hx1.1 (by linarith [hfar x hx])] at hx2
  have hcl := hY.isClopen_of_endless (Z := T) hcon fun x hx hu' =>
    (mem_doubleSum_iff_of_fst_off hw (by linarith [D.le]) (by linarith)).1 (hTsub hx)
  have hpre : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
  rcases isClopen_iff.1 hcl with he | he
  · obtain ⟨y, hy⟩ := hne
    exact he.subset (show (⟨y, hYT hy⟩ : T) ∈ _ from hy)
  · have := hfar x₀ (he.superset (mem_univ (⟨x₀, hx₀⟩ : T)))
    linarith

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]

namespace IsPart

variable (h : IsPart D T w δ) (hfg : Circle.IsTransversePair f g)
  (o : Manifold.Orientation (𝓡∂ 3) N) (hr : IsPieceReduced f g) (hr' : IsPieceReduced g f)
  (hconn : IsConnected T) (hchi : Surface.HasChiMinus ↥T 0)
  (hbox : (T ∩ crossingBox f g r).Nonempty)

include h hfg o hr hr' hconn hchi hbox

/-- The pieces of the first sheet in the part have weight zero. -/
theorem weight_eq_zero {Y : Set N} (hY : IsSheetPiece g f Y) (hYT : Y ⊆ sidePiece D.symm T)
    {m : ℤ} (hm : HasPieceWeight D.symm Y m) : m = 0 := by
  obtain ⟨x₀, hx₀, hu, hv⟩ := hbox
  have hTc : IsClosed T := by
    have h' := (isClosed_doubleSum h.pos h.lt_half).isClosedEmbedding_subtypeVal.isClosedMap _
      h.isClopen.isClosed
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 h.subset] at h'
  have hTsub' : T ⊆ doubleSum w g f := by
    rw [show doubleSum w g f = doubleSum w f g by simp only [doubleSum, sumMap_comm]]
    exact h.subset
  have hsh := h.isSheeted_part
  have hsnd : IsSideSaturated D.symm 0 w T := by
    have := hsh.snd
    rwa [show shiftMap D 0 ⁻¹' T = T from Set.ext fun x => by
      rw [mem_preimage, shiftMap_zero]] at this
  have htX := isTouched_sidePiece (D := D) h.pos h.lt_quarter h.subset hconn hx₀ hu
  have htY := isTouched_sidePiece (D := D.symm) h.pos h.lt_quarter hTsub' hconn hx₀ hv
  have hYp := hsnd.isSheetPiece_sidePiece
  obtain ⟨p, mX, mY, hp, hmX, hmY, hsum⟩ := h.exists_weights_part hfg o Subset.rfl
    (by rw [Subtype.coe_preimage_self]; exact isClopen_univ)
  obtain ⟨χ, hχ, hle⟩ := DoubleSum.EulerBound.of_hasChiMinus hchi T hTc
    ⟨univ, isOpen_univ, (inter_univ T).symm⟩
  have hp0 : 0 ≤ p := by
    have := hp.unique hχ
    push_cast at hle
    omega
  have hX0 := hsh.fst.isSheetPiece_sidePiece.weight_nonpos hfg o hr' htX hmX
  obtain ⟨n, hn⟩ := (hYp.diff hY).exists_hasPieceWeight hfg.symm D.symm o
  have hm0 := hY.weight_nonpos hfg.symm o hr (fun U hU hUY => htY U hU (hUY.trans hYT)) hm
  have hn0 := (hYp.diff hY).weight_nonpos hfg.symm o hr
    (fun U hU hUY => htY U hU (hUY.trans sdiff_subset)) hn
  have := hmY.unique (hm.add hYp hY hYT hn)
  omega

/-- **The swapped sheet has the Euler bound of the sheet.** -/
theorem eulerBound_swap {c : ℕ} (hc : Surface.HasChiMinus ↥(g ⁻¹' {1}) c) :
    DoubleSum.EulerBound {x | swapMap D T w δ x = 1} c := by
  rintro P hPc ⟨W, hW, rfl⟩
  set S2 := {x | swapMap D T w δ x = 1}
  have hcl : IsClopen (Subtype.val ⁻¹' (S2 ∩ W) : Set S2) := by
    refine ⟨hPc.preimage continuous_subtype_val, ?_⟩
    rw [show (Subtype.val ⁻¹' (S2 ∩ W) : Set S2) = Subtype.val ⁻¹' W from
      Set.ext fun x => and_iff_right x.2]
    exact hW.preimage continuous_subtype_val
  obtain ⟨p, mX, mY, hp, hmX, hmY, hsum⟩ := h.exists_weights_swap hfg o inter_subset_left hcl
  refine ⟨p, hp, ?_⟩
  have hsh := h.isSheeted_swap.of_isClopen h.isSmall inter_subset_left hcl
  have hY0 : mY = 0 := h.weight_eq_zero hfg o hr hr' hconn hchi hbox
    hsh.snd.isSheetPiece_sidePiece
    (by
      rw [← h.sidePiece_symm_swap]
      exact fun y hy => ⟨hy.1, hy.2.1⟩) hmY
  -- the part of the sheet made of the components with a crossing or a piece of the part
  set S : Set N := g ⁻¹' {1}
  set X := sidePiece D (S2 ∩ W)
  have hS : IsClosed S := isClosed_singleton.preimage g.continuous
  have := finite_connectedComponents_of_hasChiMinus hc
  set A : Set (ConnectedComponents S) :=
    ConnectedComponents.mk '' (Subtype.val ⁻¹' (crossingSet f g ∪ X))
  set Q' : Set S := ConnectedComponents.mk ⁻¹' A
  set Q : Set N := Subtype.val '' Q'
  have hQS : Q ⊆ S := Subtype.coe_image_subset S Q'
  have hQ : IsClopen (Subtype.val ⁻¹' Q : Set S) := by
    have e : (Subtype.val ⁻¹' Q : Set S) = Q' := preimage_image_eq Q' Subtype.val_injective
    rw [e]
    have hcomp : ∀ B : Set (ConnectedComponents S), IsClosed (ConnectedComponents.mk ⁻¹' B) :=
      fun B => by
        rw [← biUnion_of_singleton B, preimage_iUnion₂]
        refine (Set.toFinite B).isClosed_biUnion fun b _ => ?_
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe b
        rw [connectedComponents_preimage_singleton]
        exact isClosed_connectedComponent
    exact ⟨hcomp A, isClosed_compl_iff.1 (by rw [← preimage_compl]; exact hcomp Aᶜ)⟩
  obtain ⟨q, mQ, hq, hmQ, hqsum⟩ := exists_weights_level D hfg o hQS hQ
  have hpc := isSheetPiece_cutSheet f g
  have hQp : IsSheetPiece f g (cutSheet f g ∩ Q) := by
    refine ⟨inter_subset_left, ?_⟩
    have hsub : cutSheet f g ⊆ S := fun x hx => hx.1
    rw [show (Subtype.val ⁻¹' (cutSheet f g ∩ Q) : Set (cutSheet f g)) =
      inclusion hsub ⁻¹' (Subtype.val ⁻¹' Q) from Set.ext fun x => and_iff_right x.2]
    exact hQ.preimage (continuous_inclusion hsub)
  have hside : sidePiece D Q = cutSheet f g ∩ Q := by
    ext x
    refine and_congr_right fun hx => ?_
    have hne : phase f x ≠ 0 := fun h0 => hx.2 (Circle.phase_eq_zero_iff.1 h0)
    obtain ⟨h1, h2, -⟩ := side_far D hx.1 hne
    refine Iff.trans ?_ ((hQp.side_mem_iff (D := D) hx.1 hne).trans (and_iff_right hx))
    refine (and_iff_right ⟨h1, fun hf => ?_⟩).symm
    rw [Circle.phase_eq_zero_iff.2 hf, abs_zero] at h2
    linarith [D.pos]
  rw [hside] at hmQ
  have hXQ : X ⊆ cutSheet f g ∩ Q := fun x hx =>
    ⟨hx.1, ⟨x, hx.1.1⟩, ⟨⟨x, hx.1.1⟩, Or.inr hx, rfl⟩, rfl⟩
  have hXp := hsh.fst.isSheetPiece_sidePiece
  obtain ⟨mR, hmR⟩ := (hQp.diff hXp).exists_hasPieceWeight hfg D o
  have hR0 : mR ≤ 0 := by
    refine (hQp.diff hXp).weight_nonpos hfg o hr' (fun Y hY hYR hne => ?_) hmR
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ := hne
    have hYS : Y ⊆ S := fun x hx => (hY.subset hx).1
    have hclY := hY.isClopen_of_endless (Z := S) hcon fun x hx _ => hx
    obtain ⟨z, hz, hzy⟩ := (hYR hy).1.2
    obtain ⟨v, hv, hvz⟩ := hz
    have hvy : (v : S) ∈ connectedComponent z := ConnectedComponents.coe_eq_coe'.1 hvz
    have hzY : z ∈ (Subtype.val ⁻¹' Y : Set S) := show (z : N) ∈ Y from hzy ▸ hy
    have hvY : (v : N) ∈ Y := hclY.connectedComponent_subset hzY hvy
    rcases hv with hv | hv
    · exact (hY.subset hvY).2 hv.1
    · exact (hYR hvY).2 hv
  have hQsum := hmQ.unique (hmX.add hQp hXp hXQ hmR)
  obtain ⟨χ, hχ, hle⟩ := DoubleSum.EulerBound.of_hasChiMinus hc Q
    (by
      have h' := hS.isClosedEmbedding_subtypeVal.isClosedMap _ hQ.isClosed
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hQS] at h')
    (by
      obtain ⟨V, hV, hVQ⟩ := isOpen_induced_iff.1 hQ.isOpen
      exact ⟨V, hV, by
        rw [← Subtype.image_preimage_coe, hVQ, Subtype.image_preimage_coe, inter_eq_right.2 hQS]⟩)
  have := hq.unique hχ
  omega

end IsPart

end Manifold3.JunkSwap

end
