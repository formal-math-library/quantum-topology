/-
Crosscut moves of a curve diagram: images, symmetry, the homeomorphism of a move, simple diagrams.
-/
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Alexander
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Lemmas.MarkedSurface.RoundCircle
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Crosscut moves

A crosscut move (`MarkedSurface.IsCrosscutMove`) replaces, in a closed disc `B` of a planar chart
without marked points, the crosscut `L ∩ B` of a set `L` by another crosscut `L' ∩ B` with the
same end points.

The disc lies in a planar chart, so its interior is open (invariance of domain in the plane).
Read in a parametrisation of the disc by the closed unit disc, the two crosscuts are exchanged by
a homeomorphism of the closed unit disc that fixes the unit circle (the Schoenflies theorem with
a crosscut, `Jordan.IsCut.exists_homeomorph_cell`); carried back to the disc and extended by the
identity, it is a homeomorphism of the space that realises the move.  The boundary circle of
such a disc is locally a line: a homeomorphism of the plane carries its picture in the chart
onto the unit circle (`Jordan.exists_homeomorph_image_ball`).

## Main results

* `MarkedSurface.IsCrosscutMove.image`: the image of a crosscut move under a homeomorphism that
  fixes the marked points is a crosscut move.
* `MarkedSurface.IsCrosscutMove.symm`: the relation is symmetric.
* `MarkedSurface.IsDisk.isOpen_diff_of_subset_source`: the interior of a closed disc in a planar
  chart is open.
* `MarkedSurface.IsCrosscutMove.exists_homeomorph`: a crosscut move is the effect of a
  homeomorphism that fixes every point outside the open disc.
* `MarkedSurface.IsCrosscutMove.isSimpleDiagram`: a crosscut move of a simple diagram gives a
  simple diagram.
* `MarkedSurface.IsDisk.isSimpleDiagram`: the boundary circle of a closed disc in a planar chart,
  without marked points, is a simple diagram.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Images and symmetry -/

/-- The image of a crosscut move under a homeomorphism that fixes the marked points is a
crosscut move. -/
theorem IsCrosscutMove.image {B C L L' : Set S} (h : IsCrosscutMove M B C L L') (φ : S ≃ₜ S)
    (hφ : ∀ x ∈ M, φ x = x) : IsCrosscutMove M (φ '' B) (φ '' C) (φ '' L) (φ '' L') := by
  obtain ⟨e, he⟩ := h.chart
  obtain ⟨U, hU, hCU, hLU⟩ := h.eqOn
  obtain ⟨a, b, hab, hLC, hσ, hσ'⟩ := h.arcs
  refine ⟨h.isDisk.image φ, ⟨φ.symm.transOpenPartialHomeomorph e, ?_⟩, ?_,
    ⟨φ '' U, φ.isOpenMap U hU, ?_, ?_⟩, ⟨φ a, φ b, φ.injective.ne hab, ?_, ?_, ?_⟩,
    h.transverse.image_of_forall_eq φ hφ⟩
  · rintro _ ⟨x, hx, rfl⟩
    show φ.symm (φ x) ∈ e.source
    rw [φ.symm_apply_apply]
    exact he hx
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hm
    have hx' : φ x = x := φ.injective (hφ _ hm)
    exact Set.disjoint_left.1 h.disjoint hx (hx' ▸ hm)
  · rw [← φ.image_compl, ← image_union]
    exact image_mono hCU
  · rw [← image_inter φ.injective, ← image_inter φ.injective, hLU]
  · rw [← image_inter φ.injective, hLC, image_pair]
  · rw [← image_inter φ.injective]
    exact hσ.image φ.continuous.continuousOn φ.injective.injOn
  · rw [← image_inter φ.injective]
    exact hσ'.image φ.continuous.continuousOn φ.injective.injOn

/-- The relation "`L'` comes from `L` by a crosscut move in the disc `B`" is symmetric. -/
theorem IsCrosscutMove.symm {B C L L' : Set S} (h : IsCrosscutMove M B C L L') :
    IsCrosscutMove M B C L' L := by
  obtain ⟨U, hU, hCU, hLU⟩ := h.eqOn
  obtain ⟨a, b, hab, hLC, hσ, hσ'⟩ := h.arcs
  have hCU' : C ⊆ U := subset_union_left.trans hCU
  have hiff : ∀ x ∈ U, (x ∈ L' ↔ x ∈ L) := fun x hx =>
    ⟨fun hxL => ((hLU ▸ ⟨hxL, hx⟩ : x ∈ L ∩ U)).1, fun hxL => ((hLU ▸ ⟨hxL, hx⟩ : x ∈ L' ∩ U)).1⟩
  have hLC' : L' ∩ C = L ∩ C := by
    ext x
    exact ⟨fun hx => ⟨(hiff x (hCU' hx.2)).1 hx.1, hx.2⟩,
      fun hx => ⟨(hiff x (hCU' hx.2)).2 hx.1, hx.2⟩⟩
  refine ⟨h.isDisk, h.chart, h.disjoint, ⟨U, hU, hCU, hLU.symm⟩,
    ⟨a, b, hab, hLC'.trans hLC, hσ', hσ⟩, ?_⟩
  rw [transverse_comm]
  exact (transverse_comm.1 h.transverse).congr_of_isClosed hU.isClosed_compl
    (fun x hx hxU => hxU (hCU' hx)) fun x hx => hiff x (not_not.1 hx)

/-! ### The interior of a disc in a planar chart -/

/-- The interior of a closed disc that lies in the domain of a planar chart is open (invariance
of domain in the plane). -/
theorem IsDisk.isOpen_diff_of_subset_source {B C : Set S} (hB : IsDisk B C)
    (e : OpenPartialHomeomorph S ℂ) (he : B ⊆ e.source) : IsOpen (B \ C) := by
  obtain ⟨φ, ψ, hφc, -, hψφ, -, -, hφB, hφC, -⟩ := hB.exists_param
  have hφi : InjOn φ (closedBall 0 1) := LeftInvOn.injOn hψφ
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hφs : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ e.source := fun z hz =>
    he (hφB ▸ mem_image_of_mem φ hz)
  have hBC : B \ C = φ '' ball 0 1 := by
    rw [← hφB, ← hφC, ← hφi.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  have hkc : ContinuousOn (fun z => e (φ z)) (ball 0 1) :=
    e.continuousOn.comp (hφc.mono hsub) fun z hz => hφs z (hsub hz)
  have hki : InjOn (fun z => e (φ z)) (ball 0 1) := fun z hz w hw hzw =>
    hφi (hsub hz) (hsub hw) (e.injOn (hφs z (hsub hz)) (hφs w (hsub hw)) hzw)
  have hV := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hkc hki
  have h : B \ C = e.source ∩ e ⁻¹' ((fun z => e (φ z)) '' ball 0 1) := by
    rw [hBC]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hφs z (hsub hz), z, hz, rfl⟩
    · rintro ⟨hx, z, hz, hzx⟩
      exact ⟨z, hz, e.injOn (hφs z (hsub hz)) hx hzx⟩
  rw [h]
  exact e.isOpen_inter_preimage hV

/-! ### The homeomorphism of a crosscut move -/

/-- Two crosscuts of the closed unit disc with the same end points are exchanged by a
homeomorphism of the disc that fixes every point of the unit circle (the Schoenflies theorem
with a crosscut). -/
theorem exists_homeomorph_closedBall_of_crosscuts {Λ Λ' : Set ℂ} {p q : ℂ}
    (hΛ : Jordan.IsArc Λ p q) (hΛB : Λ ⊆ closedBall 0 1) (hΛS : Λ ∩ sphere 0 1 = {p, q})
    (hΛ' : Jordan.IsArc Λ' p q) (hΛB' : Λ' ⊆ closedBall 0 1)
    (hΛS' : Λ' ∩ sphere 0 1 = {p, q}) :
    ∃ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z) ∧
      ∀ z : closedBall (0 : ℂ) 1, (k z : ℂ) ∈ Λ' ↔ (z : ℂ) ∈ Λ := by
  have hp : p ∈ sphere (0 : ℂ) 1 := (hΛS ▸ mem_insert p {q} : p ∈ Λ ∩ sphere 0 1).2
  have hq : q ∈ sphere (0 : ℂ) 1 :=
    (hΛS ▸ mem_insert_of_mem p (mem_singleton q) : q ∈ Λ ∩ sphere 0 1).2
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ :=
    (Jordan.isJordanCurve_sphere one_pos).exists_arcs hp hq hΛ.ne
  have hcut : ∀ {A : Set ℂ}, Jordan.IsArc A p q → A ⊆ closedBall 0 1 →
      A ∩ sphere 0 1 = {p, q} → Jordan.IsCut (sphere 0 1) J₁ J₂ A p q := by
    intro A hA hAB hAS
    refine ⟨Jordan.isJordanCurve_sphere one_pos, h₁, h₂, hun, hint, hA, fun z hz => ?_⟩
    rw [Jordan.inside_sphere one_pos]
    by_cases hzs : z ∈ sphere (0 : ℂ) 1
    · exact Or.inr (hAS ▸ ⟨hz, hzs⟩)
    · refine Or.inl (mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hAB hz)) ?_))
      exact fun h => hzs (mem_sphere_zero_iff_norm.2 h)
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHΛ⟩ :=
    (hcut hΛ hΛB hΛS).exists_homeomorph_cell (hcut hΛ' hΛB' hΛS') (h₀ := id) continuousOn_id
      (injOn_id _) (image_id _) (image_id _) rfl rfl
  rw [cell_sphere] at hHc hHinj hHimg
  have hmem : ∀ z : closedBall (0 : ℂ) 1, H z ∈ closedBall (0 : ℂ) 1 := fun z =>
    hHimg.subset (mem_image_of_mem H z.2)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let k₀ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z => ⟨H z, hmem z⟩
  have hk₀c : Continuous k₀ := (continuousOn_iff_continuous_domRestrict.1 hHc).subtype_mk _
  have hk₀i : Function.Injective k₀ := fun z w hzw =>
    Subtype.ext (hHinj z.2 w.2 (congrArg Subtype.val hzw))
  have hk₀s : Function.Surjective k₀ := fun w => by
    obtain ⟨z, hz, hzw⟩ := hHimg.superset w.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k₀ ⟨hk₀i, hk₀s⟩) hk₀c,
    fun z hz => ?_, fun z => ?_⟩
  · apply Subtype.ext
    show H z = z
    exact hHeq (mem_sphere_zero_iff_norm.2 hz)
  · show H z ∈ Λ' ↔ (z : ℂ) ∈ Λ
    rw [← hHΛ]
    constructor
    · rintro ⟨w, hw, hwz⟩
      rwa [← hHinj (hΛB hw) z.2 hwz]
    · exact fun hz => mem_image_of_mem H hz

/-- A homeomorphism of the closed unit disc that fixes every point of the unit circle, carried
by an embedding of the disc whose image has open interior and extended by the identity, is a
homeomorphism of the space. -/
theorem exists_homeomorph_of_isEmbedding_closedBall [T2Space S] (f : closedBall (0 : ℂ) 1 → S)
    (hf : IsEmbedding f) (hDo : IsOpen (range f \ f '' {z | ‖(z : ℂ)‖ = 1}))
    (k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hk : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z) :
    ∃ u : S ≃ₜ S, (∀ z, u (f z) = f (k z)) ∧
      ∀ x, x ∉ range f \ f '' {z | ‖(z : ℂ)‖ = 1} → u x = x := by
  have hk' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k.symm z = z := fun z hz => by
    rw [k.symm_apply_eq, hk z hz]
  set Φ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun p => k p.2 with hΦ
  set Ψ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun p => k.symm p.2
    with hΨ
  have hΦc : Continuous Φ := k.continuous.comp continuous_snd
  have hΨc : Continuous Ψ := k.symm.continuous.comp continuous_snd
  have hΦ1 : ∀ (t : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → Φ (t, z) = z :=
    fun _ z hz => hk z hz
  have hΨ1 : ∀ (t : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → Ψ (t, z) = z :=
    fun _ z hz => hk' z hz
  have hc : ∀ {Θ : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1},
      Continuous (discExtend f hf Θ) → Continuous fun x => discExtend f hf Θ (0, x) :=
    fun h => h.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨⟨fun x => discExtend f hf Φ (0, x), fun x => discExtend f hf Ψ (0, x),
      fun x => discExtend_discExtend f hf (fun _ z => k.symm_apply_apply z) 0 x,
      fun x => discExtend_discExtend f hf (fun _ z => k.apply_symm_apply z) 0 x⟩,
      hc (continuous_discExtend f hf hDo hΦc hΦ1), hc (continuous_discExtend f hf hDo hΨc hΨ1)⟩,
    fun z => discExtend_apply f hf Φ 0 z, fun x hx => discExtend_of_notMem_diff f hf hΦ1 0 hx⟩

/-- A crosscut move is the effect of a homeomorphism which fixes every point outside the open
disc of the move. -/
theorem IsCrosscutMove.exists_homeomorph [T2Space S] {B C L L' : Set S}
    (h : IsCrosscutMove M B C L L') :
    ∃ u : S ≃ₜ S, (∀ x, x ∉ B \ C → u x = x) ∧ u '' L = L' := by
  obtain ⟨e, he⟩ := h.chart
  obtain ⟨U, hU, hCU, hLU⟩ := h.eqOn
  obtain ⟨a, b, hab, hLC, hσ, hσ'⟩ := h.arcs
  have hDo : IsOpen (B \ C) := h.isDisk.isOpen_diff_of_subset_source e he
  have hCB : C ⊆ B := h.isDisk.circle_subset_disc
  obtain ⟨φ, ψ, hφc, hψc, hψφ, hφψ, hψmem, hφB, hφC, -⟩ := h.isDisk.exists_param
  have hφi : InjOn φ (closedBall 0 1) := LeftInvOn.injOn hψφ
  have hψi : InjOn ψ B := LeftInvOn.injOn hφψ
  -- the two sets agree on the circle and off the disc
  have hiff : ∀ x ∈ U, (x ∈ L' ↔ x ∈ L) := fun x hx =>
    ⟨fun hxL => ((hLU ▸ ⟨hxL, hx⟩ : x ∈ L ∩ U)).1, fun hxL => ((hLU ▸ ⟨hxL, hx⟩ : x ∈ L' ∩ U)).1⟩
  have hLC' : L' ∩ C = {a, b} := by
    rw [← hLC]
    ext x
    exact ⟨fun hx => ⟨(hiff x (hCU (Or.inl hx.2))).1 hx.1, hx.2⟩,
      fun hx => ⟨(hiff x (hCU (Or.inl hx.2))).2 hx.1, hx.2⟩⟩
  -- the two crosscuts in the closed unit disc
  have harc : ∀ {σ : Set S}, Jordan.IsArc σ a b → σ ⊆ B → σ ∩ C = {a, b} →
      Jordan.IsArc (ψ '' σ) (ψ a) (ψ b) ∧ ψ '' σ ⊆ closedBall 0 1 ∧
        ψ '' σ ∩ sphere 0 1 = {ψ a, ψ b} := by
    intro σ hσa hσB hσC
    refine ⟨hσa.image (hψc.mono hσB) (hψi.mono hσB), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hψmem x (hσB hx)
    · ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        have hxC : x ∈ C := by
          rw [← hφC]
          exact ⟨ψ x, hz, hφψ x (hσB hx)⟩
        have hxab : x ∈ ({a, b} : Set S) := hσC ▸ ⟨hx, hxC⟩
        rcases hxab with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have key : ∀ x ∈ σ ∩ C, ψ x ∈ ψ '' σ ∩ sphere 0 1 := by
          rintro x ⟨hx, hxC⟩
          refine ⟨mem_image_of_mem ψ hx, ?_⟩
          rw [← hφC] at hxC
          obtain ⟨w, hw, rfl⟩ := hxC
          rwa [hψφ w (sphere_subset_closedBall hw)]
        rintro (rfl | rfl)
        · exact key a (hσC ▸ Or.inl rfl)
        · exact key b (hσC ▸ Or.inr rfl)
  have hLBC : L ∩ B ∩ C = {a, b} := by rw [inter_assoc, inter_eq_right.2 hCB, hLC]
  have hLBC' : L' ∩ B ∩ C = {a, b} := by rw [inter_assoc, inter_eq_right.2 hCB, hLC']
  obtain ⟨hΛ, hΛB, hΛS⟩ := harc hσ inter_subset_right hLBC
  obtain ⟨hΛ', hΛB', hΛS'⟩ := harc hσ' inter_subset_right hLBC'
  obtain ⟨k, hk, hkΛ⟩ := exists_homeomorph_closedBall_of_crosscuts hΛ hΛB hΛS hΛ' hΛB' hΛS'
  -- the embedding of the closed unit disc
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set f : closedBall (0 : ℂ) 1 → S := fun z => φ z with hf
  have hfc : Continuous f := continuousOn_iff_continuous_domRestrict.1 hφc
  have hfi : Function.Injective f := fun z w hzw => Subtype.ext (hφi z.2 w.2 hzw)
  have hfe : IsEmbedding f := (hfc.isClosedEmbedding hfi).isEmbedding
  have hfB : range f = B := by
    rw [← hφB]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hfC : f '' {z | ‖(z : ℂ)‖ = 1} = C := by
    rw [← hφC]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  obtain ⟨u, huf, hu⟩ := exists_homeomorph_of_isEmbedding_closedBall f hfe
    (by rw [hfB, hfC]; exact hDo) k hk
  rw [hfB, hfC] at hu
  refine ⟨u, hu, ?_⟩
  -- the homeomorphism carries `L` onto `L'`
  have hmem : ∀ x, x ∈ L ↔ u x ∈ L' := by
    intro x
    by_cases hxB : x ∈ B
    · have hz : ψ x ∈ closedBall (0 : ℂ) 1 := hψmem x hxB
      have hux : u x = φ (k ⟨ψ x, hz⟩) := by
        have h1 := huf ⟨ψ x, hz⟩
        rwa [show f ⟨ψ x, hz⟩ = x from hφψ x hxB] at h1
      have huB : u x ∈ B := by
        rw [hux, ← hφB]
        exact mem_image_of_mem φ (k ⟨ψ x, hz⟩).2
      have hψu : ψ (u x) = k ⟨ψ x, hz⟩ := by rw [hux, hψφ _ (k ⟨ψ x, hz⟩).2]
      have h1 : ψ x ∈ ψ '' (L ∩ B) ↔ x ∈ L :=
        ⟨fun ⟨y, hy, hyx⟩ => hψi hy.2 hxB hyx ▸ hy.1, fun hxL => mem_image_of_mem ψ ⟨hxL, hxB⟩⟩
      have h2 : ψ (u x) ∈ ψ '' (L' ∩ B) ↔ u x ∈ L' :=
        ⟨fun ⟨y, hy, hyx⟩ => hψi hy.2 huB hyx ▸ hy.1, fun hxL => mem_image_of_mem ψ ⟨hxL, huB⟩⟩
      rw [← h1, ← h2, hψu]
      exact (hkΛ ⟨ψ x, hz⟩).symm
    · rw [hu x fun hx => hxB hx.1]
      exact (hiff x (hCU (Or.inr hxB))).symm
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).1 hx
  · intro hy
    exact ⟨u.symm y, (hmem _).2 (by rwa [u.apply_symm_apply]), u.apply_symm_apply y⟩

/-! ### Simple diagrams -/

/-- A homeomorphism that fixes the marked points carries a simple diagram to a simple
diagram. -/
theorem IsSimpleDiagram.image_of_forall_eq {K : Set S} (h : IsSimpleDiagram M K) (g : S ≃ₜ S)
    (hg : ∀ x ∈ M, g x = x) : IsSimpleDiagram M (g '' K) := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h1 := h.1.image g
    rwa [image_marked_eq_of_fixed g hg] at h1
  · have hg' : ∀ x ∈ M, g.symm x = x := fun x hx => by rw [g.symm_apply_eq, hg x hx]
    have h1 := hp.image_of_forall_eq g.symm hg'
    have h2 : g.symm '' (g '' K) = K := by
      rw [image_image]
      simp
    rw [h2] at h1
    exact h.2 _ h1

/-- A crosscut move of a simple diagram gives a simple diagram. -/
theorem IsCrosscutMove.isSimpleDiagram [T2Space S] {B C L L' : Set S}
    (h : IsCrosscutMove M B C L L') (hL : IsSimpleDiagram M L) : IsSimpleDiagram M L' := by
  obtain ⟨u, hu, rfl⟩ := h.exists_homeomorph
  exact hL.image_of_forall_eq u fun x hx =>
    hu x fun hxB => Set.disjoint_left.1 h.disjoint hxB.1 hx

/-- The boundary circle of a closed disc that lies in the domain of a planar chart is locally a
line at each of its points: a homeomorphism of the plane carries its picture in the chart onto
the unit circle. -/
theorem IsDisk.planarAt_circle_of_subset_source {B C : Set S} (hB : IsDisk B C)
    (e : OpenPartialHomeomorph S ℂ) (he : B ⊆ e.source) {p : S} (hp : p ∈ C) :
    PlanarAt C p {z | z.im = 0} := by
  obtain ⟨φ, ψ, hφc, -, hψφ, -, -, hφB, hφC, -⟩ := hB.exists_param
  have hφi : InjOn φ (closedBall 0 1) := LeftInvOn.injOn hψφ
  have hφs : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ e.source := fun z hz =>
    he (hφB ▸ mem_image_of_mem φ hz)
  set γ : ℂ → ℂ := fun z => e (φ z) with hγ
  have hγc : ContinuousOn γ (closedBall 0 1) := e.continuousOn.comp hφc hφs
  have hγi : InjOn γ (closedBall 0 1) := fun z hz w hw hzw =>
    hφi hz hw (e.injOn (hφs z hz) (hφs w hw) hzw)
  have hcomp : IsCompact (γ '' closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hγc
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ MapsTo γ (closedBall 0 1) (ball 0 R) := by
    obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_ball 0
    exact ⟨max R₀ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun z hz =>
      ball_subset_ball (le_max_left _ _) (hR₀ (mem_image_of_mem γ hz))⟩
  obtain ⟨Ψ, -, hΨ⟩ := Jordan.exists_homeomorph_image_ball one_pos hR1 hγc hγi hR
  -- the closed unit disc goes to the closed unit disc
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Ψ (γ z)‖ ≤ 1 := by
    intro z hz
    have h1 : Ψ (γ z) ∈ closure ((fun w => Ψ (γ w)) '' ball 0 1) := by
      have hc := (Ψ.continuous.comp_continuousOn hγc z hz).mono ball_subset_closedBall
      refine hc.mem_closure_image ?_
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    have h2 : (fun w => Ψ (γ w)) '' ball 0 1 = ball 0 1 := (image_image Ψ γ _).symm.trans hΨ
    rw [h2, closure_ball (0 : ℂ) one_ne_zero] at h1
    exact mem_closedBall_zero_iff.1 h1
  -- the unit circle goes onto the unit circle
  have hiff : ∀ z ∈ closedBall (0 : ℂ) 1, (‖Ψ (γ z)‖ = 1 ↔ ‖z‖ = 1) := by
    intro z hz
    constructor
    · intro h1
      by_contra hne
      have hzb : z ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) hne)
      have h2 : Ψ (γ z) ∈ ball (0 : ℂ) 1 := hΨ ▸ mem_image_of_mem Ψ (mem_image_of_mem γ hzb)
      exact (mem_ball_zero_iff.1 h2).ne h1
    · intro h1
      refine le_antisymm (hcl z hz) (not_lt.1 fun hlt => ?_)
      have h2 : Ψ (γ z) ∈ Ψ '' (γ '' ball 0 1) := by
        rw [hΨ]
        exact mem_ball_zero_iff.2 hlt
      obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := h2
      have hwz' : w = z := hγi (ball_subset_closedBall hw) hz (Ψ.injective hwz)
      rw [hwz', mem_ball_zero_iff, h1] at hw
      exact lt_irrefl _ hw
  have hsurj : ∀ w : ℂ, ‖w‖ = 1 → ∃ z, ‖z‖ = 1 ∧ Ψ (γ z) = w := by
    intro w hw
    have h1 : w ∈ closure (Ψ '' (γ '' ball 0 1)) := by
      rw [hΨ, closure_ball (0 : ℂ) one_ne_zero]
      exact mem_closedBall_zero_iff.2 hw.le
    have h2 : w ∈ Ψ '' (γ '' closedBall 0 1) :=
      closure_minimal (image_mono (image_mono ball_subset_closedBall))
        (hcomp.image Ψ.continuous).isClosed h1
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h2
    exact ⟨z, (hiff z hz).1 hw, rfl⟩
  -- the chart
  obtain ⟨z₀, hz₀, rfl⟩ := (hφC ▸ hp : p ∈ φ '' sphere 0 1)
  have hz₀' : z₀ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz₀
  have hq : ‖Ψ (e (φ z₀))‖ = 1 := (hiff z₀ hz₀').2 (mem_sphere_zero_iff_norm.1 hz₀)
  obtain ⟨e₁, hq₁, hq0, he₁⟩ := exists_chart_unit_circle hq
  rw [image_inter_source_eq_iff] at he₁
  refine ⟨(e.transHomeomorph Ψ).trans e₁, ⟨hφs z₀ hz₀', hq₁⟩, hq0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hxe, hx₁⟩
  have hxe' : x ∈ e.source := hxe
  have hx₁' : Ψ (e x) ∈ e₁.source := hx₁
  have h3 : x ∈ C ↔ ‖Ψ (e x)‖ = 1 := by
    constructor
    · intro hxC
      obtain ⟨z, hz, rfl⟩ := (hφC ▸ hxC : x ∈ φ '' sphere 0 1)
      exact (hiff z (sphere_subset_closedBall hz)).2 (mem_sphere_zero_iff_norm.1 hz)
    · intro hn
      obtain ⟨z, hz, hzx⟩ := hsurj _ hn
      have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      have hxz : φ z = x := e.injOn (hφs z hz') hxe' (Ψ.injective hzx)
      rw [← hφC, ← hxz]
      exact mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 hz)
  rw [h3]
  exact he₁ _ hx₁'

/-- The boundary circle of a closed disc in a planar chart, without marked points, is a simple
diagram. -/
theorem IsDisk.isSimpleDiagram [T2Space S] {B C : Set S} (h : IsDisk B C)
    (he : ∃ e : OpenPartialHomeomorph S ℂ, B ⊆ e.source) (hBM : Disjoint B M) :
    IsSimpleDiagram M C := by
  obtain ⟨e, he⟩ := he
  have hCB : C ⊆ B := h.circle_subset_disc
  have hCM : ∀ p ∈ C, p ∉ M := fun p hp hpM => Set.disjoint_left.1 hBM (hCB hp) hpM
  refine ⟨⟨?_, fun p hp _ => Or.inl (h.planarAt_circle_of_subset_source e he hp),
    fun p hp hpM => absurd hpM (hCM p hp), ?_⟩, fun p hp => h.not_planarAt_cross p hp.2.2⟩
  · obtain ⟨φ, -, hφc, -, -, -, -, -, hφC, -⟩ := h.exists_param
    rw [← hφC]
    exact (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn (hφc.mono sphere_subset_closedBall)
  · have h0 : C ∩ M = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      exact hCM x
    rw [h0]
    exact finite_empty

end MarkedSurface
