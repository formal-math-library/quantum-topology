import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Open.GluingMap
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceModel

/-!
# The interior of the trace of integral surgery

Four-space minus the rays over a link in the three-sphere, from the unit sphere outwards, is glued
with one two-handle for each component: a handle minus its cocore is carried to the cone over the
tube of its component. The result is a connected oriented four-manifold without boundary, with a
height which is the norm on four-space and `exp (|w|² - |z|²)` on the handles.

## Main definitions

* `Canon.RokhlinTrace.ballPart`, `Canon.RokhlinTrace.attach`, `Canon.RokhlinTrace.gluingMap`;
* `Canon.RokhlinTrace.TraceInterior`, with `traceOrientation` and `height`.
-/

noncomputable section

open Set Function Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.RokhlinTrace

open SpinBall Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-! ### The ball -/

/-- Four-space off the rays over the link from the unit sphere outwards. -/
def ballPart (L : Link) : Opens V :=
  ⟨{x | ‖x‖ < 1} ∪ ({0}ᶜ ∩ Ball.direction ⁻¹' L.sphereImageᶜ),
    (isOpen_lt continuous_norm continuous_const).union
      (Ball.contMDiffOn_direction.continuousOn.isOpen_inter_preimage isOpen_compl_singleton
        L.isClosed_sphereImage.isOpen_compl)⟩

theorem mem_ballPart_iff {x : V} :
    x ∈ ballPart L ↔ ‖x‖ < 1 ∨ x ≠ 0 ∧ Ball.direction x ∉ L.sphereImage :=
  Iff.rfl

theorem zero_mem_ballPart : (0 : V) ∈ ballPart L :=
  .inl (by simp)

theorem direction_polarChart (p : SphereThree × ℝ) : Ball.direction (polarChart p) = p.1 :=
  congrArg Prod.fst (polarChart.left_inv (mem_univ p))

theorem polarChart_ne_zero (p : SphereThree × ℝ) : polarChart p ≠ 0 :=
  norm_pos_iff.1 (norm_polarChart p ▸ Real.exp_pos _)

theorem polarChart_mem_ballPart {p : SphereThree × ℝ} :
    polarChart p ∈ ballPart L ↔ p.2 < 0 ∨ p.1 ∉ L.sphereImage := by
  rw [mem_ballPart_iff, norm_polarChart, direction_polarChart, Real.exp_lt_one_iff,
    and_iff_right (polarChart_ne_zero p)]

/-- The ball piece is star-shaped about the origin. -/
theorem starConvex_ballPart : StarConvex ℝ (0 : V) (ballPart L : Set V) := by
  refine starConvex_zero_iff.2 fun x hx t ht₀ ht₁ ↦ ?_
  rcases lt_or_ge ‖t • x‖ 1 with h | h
  · exact .inl h
  have hn : ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁
  obtain ⟨hx0, hd⟩ := (mem_ballPart_iff.1 hx).resolve_left (by linarith)
  have ht : 0 < t := ht₀.lt_of_ne fun e ↦ by simp [← e] at h; linarith
  have he : t • x ≠ 0 := smul_ne_zero ht.ne' hx0
  refine .inr ⟨he, ?_⟩
  have : Ball.direction (t • x) = Ball.direction x := Subtype.ext (by
    rw [Ball.coe_direction he, Ball.coe_direction hx0, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      smul_smul, mul_inv, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one])
  show Ball.direction (t • x) ∈ L.sphereImageᶜ
  rwa [this]

instance : ConnectedSpace (ballPart L) :=
  isConnected_iff_connectedSpace.1
    (starConvex_ballPart.isPathConnected zero_mem_ballPart).isConnected

/-! ### Attaching the handles -/

instance {n : ℕ} [NeZero n] : Nonempty (Handles n) := ⟨handlePoint 0 0⟩

/-- The part of the handles off their cocores. -/
def handleDomain (n : ℕ) : Set (Handles n) :=
  {b | (handleCoord b).1 ≠ 0}

theorem isOpen_handleDomain (n : ℕ) : IsOpen (handleDomain n) :=
  isOpen_ne.preimage (continuous_fst.comp contMDiff_handleCoord.continuous)

/-- The point of four-space to which a point of a handle off the cocore is attached. -/
def attach (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (b : Handles L.numComponents) : V :=
  polarChart (sphereTube τ (slot b) (handleTube (handleCoord b)).1, (handleTube (handleCoord b)).2)

theorem attach_mem (h : L.IsOpenTubeFamily τ) {b : Handles L.numComponents}
    (hb : b ∈ handleDomain L.numComponents) : attach τ b ∈ ballPart L := by
  refine polarChart_mem_ballPart.2 ?_
  rcases handleTube_mem hb with hz | hη
  · exact .inr (h.sphereTube_notMem hz)
  · exact .inl hη

theorem injOn_attach (h : L.IsOpenTubeFamily τ) :
    InjOn (attach τ) (handleDomain L.numComponents) := by
  intro b hb c hc e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (polarChart.injOn (mem_univ _) (mem_univ _) e)
  obtain ⟨hs, ht⟩ := h.sphereTube_eq e₁
  exact handleCoord_injective hs (handleChart.injOn hb hc (Prod.ext ht e₂))

/-- Attaching is a local diffeomorphism off the cocores. -/
theorem isLocalDiffeomorphAt_attach (h : L.IsOpenTubeFamily τ) {b : Handles L.numComponents}
    (hb : b ∈ handleDomain L.numComponents) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (attach τ) b := by
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞ handleTube
      (handleCoord b) := ⟨handleChart, hb, fun _ _ ↦ rfl⟩
  have h₂ := (h.isLocalDiffeomorph_sphereTube (slot b) (handleTube (handleCoord b)).1).prodMap
    ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (handleTube (handleCoord b)).2)
  have h₃ : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ polarChart
      (sphereTube τ (slot b) (handleTube (handleCoord b)).1, (handleTube (handleCoord b)).2) :=
    ⟨polarChart, mem_univ _, fun _ _ ↦ rfl⟩
  refine ((((isLocalDiffeomorph_handleCoord b).comp _ _ h₁).comp _ _ h₂).comp _ _ h₃
    ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_slot_eq b] with c hc
  simp [attach, hc, Prod.map]

variable [NeZero L.numComponents]

open scoped Classical in
/-- Attaching, as a map into the ball piece. -/
def attachLift (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (b : Handles L.numComponents) : ballPart L :=
  if hb : attach τ b ∈ ballPart L then ⟨_, hb⟩ else ⟨0, zero_mem_ballPart⟩

omit [NeZero L.numComponents] in
theorem coe_attachLift (h : L.IsOpenTubeFamily τ) {b : Handles L.numComponents}
    (hb : b ∈ handleDomain L.numComponents) : (attachLift τ b : V) = attach τ b := by
  simp [attachLift, attach_mem h hb]

omit [NeZero L.numComponents] in
theorem isLocalDiffeomorphAt_attachLift (h : L.IsOpenTubeFamily τ) {b : Handles L.numComponents}
    (hb : b ∈ handleDomain L.numComponents) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (attachLift τ) b := by
  have he : Subtype.val ∘ attachLift τ =ᶠ[𝓝 b] attach τ := by
    filter_upwards [(isOpen_handleDomain _).mem_nhds hb] with c hc using coe_attachLift h hc
  refine ((ballPart L).isLocalDiffeomorph_val _).of_comp ?_
    ((isLocalDiffeomorphAt_attach h hb).congr_of_eventuallyEq he)
  exact IsInducing.subtypeVal.continuousAt_iff.2
    ((isLocalDiffeomorphAt_attach h hb).contMDiffAt.continuousAt.congr he.symm)

/-- The handles off their cocores, glued to the cones over the tubes. -/
def gluingMap (h : L.IsOpenTubeFamily τ) :
    PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) (Handles L.numComponents) (ballPart L) ∞ :=
  IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := attachLift τ)
    (U := handleDomain L.numComponents)
    (fun b ↦ isLocalDiffeomorphAt_attachLift h b.2)
    (fun b hb c hc e ↦ injOn_attach h hb hc (by
      rw [← coe_attachLift h hb, ← coe_attachLift h hc, e]))
    (isOpen_handleDomain _)

theorem mem_source_gluingMap {h : L.IsOpenTubeFamily τ} {b : Handles L.numComponents} :
    b ∈ (gluingMap h).source ↔ (handleCoord b).1 ≠ 0 :=
  Iff.rfl

theorem coe_gluingMap (h : L.IsOpenTubeFamily τ) {b : Handles L.numComponents}
    (hb : b ∈ (gluingMap h).source) : (gluingMap h b : V) = attach τ b :=
  coe_attachLift h hb

/-- The attached region is the part of the ball piece over the open tubes. -/
theorem mem_target_gluingMap (h : L.IsOpenTubeFamily τ) {a : ballPart L} (i : Fin L.numComponents)
    (p : Circle × ℂ) (ha : (a : V) ≠ 0) (hp : sphereTube τ i p = Ball.direction (a : V)) :
    a ∈ (gluingMap h).target := by
  set q : (Circle × ℂ) × ℝ := (p, Real.log ‖(a : V)‖) with hq
  have hmem : q ∈ handleTarget := by
    by_cases hp0 : p.2 = 0
    · refine .inr ?_
      rcases mem_ballPart_iff.1 a.2 with hlt | ⟨-, hd⟩
      · exact Real.log_neg (norm_pos_iff.2 ha) hlt
      · refine absurd ?_ hd
        rw [← hp, h.mem_sphereImage_iff]
        exact ⟨i, p.1, congrArg _ (Prod.ext rfl hp0.symm)⟩
    · exact .inl hp0
  have hdom : handlePoint i (handleUntube q) ∈ (gluingMap h).source :=
    mem_source_gluingMap.2 (by
      rw [handleCoord_handlePoint]
      exact handleChart.map_target hmem)
  have he : gluingMap h (handlePoint i (handleUntube q)) = a := by
    refine Subtype.ext ?_
    rw [coe_gluingMap h hdom, attach, slot_handlePoint, handleCoord_handlePoint,
      handleTube_handleUntube hmem, hq, hp]
    exact polarChart.right_inv ha
  exact he ▸ (gluingMap h).map_source hdom

/-! ### The glued manifold -/

/-- The interior of the trace: the ball piece with the handles glued to it. -/
abbrev TraceInterior (h : L.IsOpenTubeFamily τ) : Type :=
  OpenGluing (gluingMap h)

instance (h : L.IsOpenTubeFamily τ) : T2Space (TraceInterior h) := by
  refine OpenGluing.t2Space fun a ha b hb ↦ ?_
  have hz : (handleCoord b).1 = 0 := not_not.1 hb
  have hcz : Continuous fun x : Handles L.numComponents ↦ (handleCoord x).1 :=
    continuous_fst.comp contMDiff_handleCoord.continuous
  have hcw : Continuous fun x : Handles L.numComponents ↦ (handleCoord x).2 :=
    continuous_snd.comp contMDiff_handleCoord.continuous
  rcases lt_or_ge ‖(a : V)‖ 1 with hlt | hge
  · obtain ⟨c, hac, hc1⟩ := exists_between hlt
    have hc0 : 0 < c := (norm_nonneg _).trans_lt hac
    refine ⟨_, (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).mem_nhds
      (show ‖(a : V)‖ < c from hac),
      {x | ‖(handleCoord x).1‖ ^ 2 < -Real.log c},
      (isOpen_lt (hcz.norm.pow 2) continuous_const).mem_nhds
        (show ‖(handleCoord b).1‖ ^ 2 < -Real.log c by simpa [hz] using Real.log_neg hc0 hc1),
      fun x (hx : ‖(handleCoord x).1‖ ^ 2 < -Real.log c) hxs hU ↦ ?_⟩
    have hU : ‖(gluingMap h x : V)‖ < c := hU
    rw [coe_gluingMap h hxs, attach, norm_polarChart, ← Real.lt_log_iff_exp_lt hc0] at hU
    simp only [handleTube] at hU
    nlinarith [sq_nonneg ‖(handleCoord x).2‖]
  · have ha0 : (a : V) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hge)
    let K := ⋃ i, sphereTube τ i '' (univ ×ˢ closedBall (0 : ℂ) 1)
    have hK : IsClosed K := isClosed_iUnion_of_finite fun i ↦
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        (h.isOpenEmbedding_sphereTube i).continuous).isClosed
    have haK : Ball.direction (a : V) ∉ K := fun hm ↦ by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hm
      exact ha (mem_target_gluingMap h i p ha0 hp)
    refine ⟨Subtype.val ⁻¹' ({0}ᶜ ∩ Ball.direction ⁻¹' Kᶜ),
      ((Ball.contMDiffOn_direction.continuousOn.isOpen_inter_preimage isOpen_compl_singleton
        hK.isOpen_compl).preimage continuous_subtype_val).mem_nhds ⟨ha0, haK⟩,
      {x | ‖(handleCoord x).1‖ * ‖(handleCoord x).2‖ < 1},
      (isOpen_lt (hcz.norm.mul hcw.norm) continuous_const).mem_nhds
        (show ‖(handleCoord b).1‖ * ‖(handleCoord b).2‖ < 1 by simp [hz]),
      fun x (hx : ‖(handleCoord x).1‖ * ‖(handleCoord x).2‖ < 1) hxs hU ↦ hU.2 ?_⟩
    rw [coe_gluingMap h hxs, attach, direction_polarChart]
    refine mem_iUnion.2 ⟨slot x, _, ⟨mem_univ _, ?_⟩, rfl⟩
    simpa [handleTube] using hx.le

instance (h : L.IsOpenTubeFamily τ) : ConnectedSpace (TraceInterior h) := by
  have : PreconnectedSpace (TraceInterior h) := by
    refine ⟨isPreconnected_of_forall (OpenGluing.left _ ⟨0, zero_mem_ballPart⟩) fun x _ ↦ ?_⟩
    have hl : IsPreconnected (range (OpenGluing.left (gluingMap h))) :=
      isPreconnected_range OpenGluing.isOpenEmbedding_left.continuous
    obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
    · exact ⟨range (OpenGluing.left (gluingMap h)), subset_univ _, mem_range_self _,
        mem_range_self _, hl⟩
    · have hr : IsPreconnected (range (OpenGluing.right (gluingMap h) ∘ handlePoint (slot b))) :=
        isPreconnected_range (OpenGluing.isOpenEmbedding_right.continuous.comp
          (contMDiff_handlePoint _).continuous)
      have hm : handlePoint (slot b) (1, 0) ∈ (gluingMap h).source :=
        mem_source_gluingMap.2 (by simp [handleCoord_handlePoint])
      refine ⟨range (OpenGluing.left (gluingMap h)) ∪
          range (OpenGluing.right (gluingMap h) ∘ handlePoint (slot b)), subset_univ _,
        .inl (mem_range_self _),
        .inr ⟨handleCoord b, congrArg (OpenGluing.right (gluingMap h)) (handlePoint_handleCoord b)⟩,
        hl.union (OpenGluing.left (gluingMap h) (gluingMap h (handlePoint (slot b) (1, 0))))
          (mem_range_self _) ⟨(1, 0), OpenGluing.right_of_mem hm⟩ hr⟩
  exact { toPreconnectedSpace := this, toNonempty := ⟨OpenGluing.left _ ⟨0, zero_mem_ballPart⟩⟩ }

/-- Whether attaching preserves the standard orientation in a handle. -/
def SlotPreserves (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) : Prop :=
  PreservesOrientationAt ((standardOrientation 4).restrict (Handles L.numComponents))
    ((standardOrientation 4).restrict (ballPart L)) (gluingMap h) (handlePoint i (1, 0))

open scoped Classical in
/-- The orientation of the handles that attaching respects. -/
def handleOrientation (h : L.IsOpenTubeFamily τ) :
    ManifoldOrientation 𝓘(ℝ, V) (Handles L.numComponents) where
  orient b := if SlotPreserves h (slot b)
    then ((standardOrientation 4).restrict (Handles L.numComponents)).orient b
    else (-(standardOrientation 4).restrict (Handles L.numComponents)).orient b
  eventually_preserves b := by
    by_cases hs : SlotPreserves h (slot b)
    · filter_upwards [eventually_slot_eq b,
        ((standardOrientation 4).restrict (Handles L.numComponents)).eventually_preserves b]
        with c hc hp
      simpa [hc, hs] using hp
    · filter_upwards [eventually_slot_eq b,
        (-(standardOrientation 4).restrict (Handles L.numComponents)).eventually_preserves b]
        with c hc hp
      simpa only [hc, hs, if_false] using hp

theorem preservesOrientationAt_gluingMap (h : L.IsOpenTubeFamily τ)
    (b : Handles L.numComponents) (hb : b ∈ (gluingMap h).source) :
    PreservesOrientationAt (handleOrientation h) ((standardOrientation 4).restrict (ballPart L))
      (gluingMap h) b := by
  classical
  have hbij : ∀ c ∈ (gluingMap h).source,
      Bijective (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (gluingMap h) c) := fun c hc ↦
    bijective_differential (n := ∞) ⟨gluingMap h, hc, fun _ _ ↦ rfl⟩ (by simp)
  have hsmooth : ∀ c ∈ (gluingMap h).source,
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) 1 (gluingMap h) c := fun c hc ↦
    ((gluingMap h).contMDiffOn.contMDiffAt ((gluingMap h).open_source.mem_nhds hc)).of_le (by simp)
  let S := handlePoint (slot b) '' (({0}ᶜ : Set ℂ) ×ˢ univ)
  have hS : IsPreconnected S :=
    (((isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) _
      ).isPreconnected).prod isPreconnected_univ).image _
      (contMDiff_handlePoint _).continuous.continuousOn
  have hsub : S ⊆ (gluingMap h).source := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_source_gluingMap.2 (by rw [handleCoord_handlePoint]; exact hp.1)
  have h₁ : handlePoint (slot b) (1, 0) ∈ S := ⟨_, ⟨by simp, mem_univ _⟩, rfl⟩
  have hbS : b ∈ S := ⟨handleCoord b, ⟨hb, mem_univ _⟩, handlePoint_handleCoord b⟩
  unfold PreservesOrientationAt handleOrientation
  dsimp only
  split_ifs with hs
  · exact PreservesOrientationAt.of_isPreconnected hS (fun c hc ↦ hsmooth c (hsub hc))
      (fun c hc ↦ hbij c (hsub hc)) h₁ hs hbS
  · exact PreservesOrientationAt.of_isPreconnected
      (o := -(standardOrientation 4).restrict (Handles L.numComponents)) hS
      (fun c hc ↦ hsmooth c (hsub hc)) (fun c hc ↦ hbij c (hsub hc)) h₁
      (preservesOrientationAt_neg_left_iff.2
        ((preservesOrientationAt_or_neg (hbij _ (hsub h₁))).resolve_left hs)) hbS

/-- The orientation of the interior of the trace, standard on the ball piece. -/
def traceOrientation (h : L.IsOpenTubeFamily τ) : ManifoldOrientation 𝓘(ℝ, V) (TraceInterior h) :=
  OpenGluing.orientation (preservesOrientationAt_gluingMap h)

/-- The norm on the ball piece, continued to the handles. -/
def height (h : L.IsOpenTubeFamily τ) : TraceInterior h → ℝ :=
  OpenGluing.desc _ (fun a ↦ ‖(a : V)‖) fun b ↦
    Real.exp (‖(handleCoord b).2‖ ^ 2 - ‖(handleCoord b).1‖ ^ 2)

@[simp]
theorem height_left (h : L.IsOpenTubeFamily τ) (a : ballPart L) :
    height h (OpenGluing.left _ a) = ‖(a : V)‖ :=
  rfl

@[simp]
theorem height_right (h : L.IsOpenTubeFamily τ) (b : Handles L.numComponents) :
    height h (OpenGluing.right _ b) =
      Real.exp (‖(handleCoord b).2‖ ^ 2 - ‖(handleCoord b).1‖ ^ 2) :=
  OpenGluing.desc_right (fun c hc ↦ by
    rw [coe_gluingMap h hc, attach, norm_polarChart]
    rfl) b

theorem continuous_height (h : L.IsOpenTubeFamily τ) : Continuous (height h) := by
  refine continuous_coinduced_dom.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · exact continuous_norm.comp continuous_subtype_val
  · have hc := contMDiff_handleCoord (n := L.numComponents).continuous
    exact ((Real.continuous_exp.comp
      (((continuous_snd.comp hc).norm.pow 2).sub ((continuous_fst.comp hc).norm.pow 2)))).congr
        fun b ↦ (height_right h b).symm

end Canon.RokhlinTrace

end
