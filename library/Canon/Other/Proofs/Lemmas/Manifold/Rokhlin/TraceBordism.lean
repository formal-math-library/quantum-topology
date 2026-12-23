import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed

/-!
# The trace of integral surgery as a filling

The surgered manifold times a half-line is glued to the interior of the trace along the part above
height one, its boundary going to infinite height. The result is a connected compact oriented
four-manifold bounded by the surgered manifold.

## Main definitions

* `Canon.RokhlinTrace.traceBordism g`: the filling, with `intoTrace g` of the interior.
-/

noncomputable section

open Set Function Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.RokhlinTrace

open Canon.Manifold SpinBall Link.IsOpenTubeFamily

variable {L : Link} [NeZero L.numComponents]
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The interior of the trace, read in the model of collared four-manifolds. -/
abbrev CollaredInterior (h : L.IsOpenTubeFamily τ) : Type :=
  Remodelled (TraceInterior h) (interiorModel 3)

instance (h : L.IsOpenTubeFamily τ) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1))
      (CollaredInterior h) :=
  Remodelled.chartedSpace rfl

instance (h : L.IsOpenTubeFamily τ) : IsManifold (collarModel 3) ∞ (CollaredInterior h) :=
  Remodelled.isManifold rfl (contMDiff_interiorModel 3) (contMDiffOn_interiorModel_symm 3)

/-- The interior of the trace in the model of collared four-manifolds is the same manifold. -/
def toCollared (h : L.IsOpenTubeFamily τ) :
    TraceInterior h ≃ₘ^∞⟮𝓘(ℝ, V), collarModel 3⟯ CollaredInterior h :=
  (Remodelled.exists_diffeomorph rfl (contMDiff_interiorModel 3)
    (contMDiffOn_interiorModel_symm 3)).choose

variable {M : ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}

/-- A point of the collar off the boundary, with the inverse of its distance as height. -/
def collarHeight (p : M.Collar) : M.carrier × ℝ :=
  (p.1, (halfLineCoord p.2)⁻¹)

theorem isLocalDiffeomorphAt_collarHeight {p : M.Collar} (hp : 0 < halfLineCoord p.2) :
    IsLocalDiffeomorphAt (collarModel 3) ((𝓡 3).prod 𝓘(ℝ)) ∞ collarHeight p := by
  have h₂ : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t⁻¹) (halfLineCoord p.2) :=
    ⟨{ toFun := fun t ↦ t⁻¹
       invFun := fun t ↦ t⁻¹
       source := Ioi 0
       target := Ioi 0
       map_source' := fun t (ht : 0 < t) ↦ show 0 < t⁻¹ from inv_pos.2 ht
       map_target' := fun t (ht : 0 < t) ↦ show 0 < t⁻¹ from inv_pos.2 ht
       left_inv' := fun t _ ↦ inv_inv t
       right_inv' := fun t _ ↦ inv_inv t
       open_source := isOpen_Ioi
       open_target := isOpen_Ioi
       contMDiffOn_toFun := (contDiffOn_inv ℝ |>.mono fun t ht ↦ ne_of_gt ht).contMDiffOn
       contMDiffOn_invFun := (contDiffOn_inv ℝ |>.mono fun t ht ↦ ne_of_gt ht).contMDiffOn },
      hp, fun _ _ ↦ rfl⟩
  exact ((Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph p.1).prodMap
    ((isLocalDiffeomorphAt_halfLineCoord hp).comp _ _ h₂)

/-- The point of the interior of the trace at a point of the collar off the boundary. -/
def attachCollar (g : L.IsSurgeryGluing M.orientation τ ψ σ) (p : M.Collar) :
    CollaredInterior g.tubes :=
  toCollared g.tubes ((collarEndDiffeo g).symm (collarHeight p))

theorem collarHeight_mem_target (g : L.IsSurgeryGluing M.orientation τ ψ σ) {p : M.Collar}
    (hp : 0 < halfLineCoord p.2) : collarHeight p ∈ (collarEndDiffeo g).target := by
  rw [target_collarEndDiffeo]
  exact inv_pos.2 hp

theorem isLocalDiffeomorphAt_attachCollar (g : L.IsSurgeryGluing M.orientation τ ψ σ)
    {p : M.Collar} (hp : 0 < halfLineCoord p.2) :
    IsLocalDiffeomorphAt (collarModel 3) (collarModel 3) ∞ (attachCollar g) p :=
  ((isLocalDiffeomorphAt_collarHeight hp).comp _ _
    ⟨(collarEndDiffeo g).symm, collarHeight_mem_target g hp, fun _ _ ↦ rfl⟩).comp _ _
      ((toCollared g.tubes).isLocalDiffeomorph _)

theorem injOn_attachCollar (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    InjOn (attachCollar g) {p | 0 < halfLineCoord p.2} := by
  intro p hp q hq e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((collarEndDiffeo g).symm.injOn (collarHeight_mem_target g hp)
    (collarHeight_mem_target g hq) ((toCollared g.tubes).injective e))
  exact Prod.ext e₁ (halfLineCoord_injective (inv_injective e₂))

/-- The collar off the boundary, glued to the part of the interior above height one. -/
def collarGluing (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    PartialDiffeomorph (collarModel 3) (collarModel 3) M.Collar (CollaredInterior g.tubes) ∞ :=
  haveI := g.connectedSpace
  IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := attachCollar g)
    (U := {p : M.Collar | 0 < halfLineCoord p.2})
    (fun p ↦ isLocalDiffeomorphAt_attachCollar g p.2) (injOn_attachCollar g)
    (isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_snd))

theorem mem_source_collarGluing {g : L.IsSurgeryGluing M.orientation τ ψ σ} {p : M.Collar} :
    p ∈ (collarGluing g).source ↔ 0 < halfLineCoord p.2 :=
  Iff.rfl

/-- Above height one the interior is glued to the collar by `collarEnd`. -/
theorem collarGluing_eq (g : L.IsSurgeryGluing M.orientation τ ψ σ) {x : TraceInterior g.tubes}
    (hx : 1 < height g.tubes x) :
    ((collarEnd g x).1, halfLineMk (Real.log (height g.tubes x))⁻¹) ∈ (collarGluing g).source ∧
      collarGluing g ((collarEnd g x).1, halfLineMk (Real.log (height g.tubes x))⁻¹) =
        toCollared g.tubes x := by
  have hl : 0 < (Real.log (height g.tubes x))⁻¹ := inv_pos.2 (Real.log_pos hx)
  have hc : halfLineCoord (halfLineMk (Real.log (height g.tubes x))⁻¹) =
      (Real.log (height g.tubes x))⁻¹ := by simp [hl.le]
  refine ⟨mem_source_collarGluing.2 (hl.trans_eq hc.symm), congrArg (toCollared g.tubes) ?_⟩
  rw [collarHeight, hc, inv_inv, ← collarEnd_snd g hx]
  exact (collarEndDiffeo g).left_inv hx

/-- The height of a glued point of the collar. -/
theorem log_height_attachCollar (g : L.IsSurgeryGluing M.orientation τ ψ σ) {p : M.Collar}
    (hp : 0 < halfLineCoord p.2) :
    1 < height g.tubes ((collarEndDiffeo g).symm (collarHeight p)) ∧
      Real.log (height g.tubes ((collarEndDiffeo g).symm (collarHeight p))) =
        (halfLineCoord p.2)⁻¹ := by
  have hm := collarHeight_mem_target g hp
  have hH : 1 < height g.tubes ((collarEndDiffeo g).symm (collarHeight p)) :=
    (collarEndDiffeo g).map_target hm
  refine ⟨hH, ?_⟩
  rw [← collarEnd_snd g hH, ← collarEndDiffeo_apply]
  exact congrArg Prod.snd ((collarEndDiffeo g).right_inv hm)

/-- The carrier of the trace. -/
abbrev TraceCarrier (g : L.IsSurgeryGluing M.orientation τ ψ σ) : Type :=
  OpenGluing (collarGluing g)

instance (g : L.IsSurgeryGluing M.orientation τ ψ σ) : T2Space (TraceCarrier g) := by
  have : T2Space (EuclideanHalfSpace 1) :=
    .of_injective_continuous halfLineCoord_injective continuous_halfLineCoord
  refine OpenGluing.t2Space fun a ha b hb ↦ ?_
  have hle : height g.tubes ((toCollared g.tubes).symm a) ≤ 1 := not_lt.1 fun hlt ↦ ha (by
    have h := collarGluing_eq g hlt
    rw [Diffeomorph.apply_symm_apply] at h
    exact h.2 ▸ (collarGluing g).map_source h.1)
  have hc : halfLineCoord b.2 = 0 :=
    le_antisymm (not_lt.1 hb) (halfLineCoord_nonneg _)
  refine ⟨_, ((isOpen_lt (continuous_height g.tubes) continuous_const).preimage
      (toCollared g.tubes).symm.continuous).mem_nhds
      (show height g.tubes ((toCollared g.tubes).symm a) < Real.exp 1 from
        hle.trans_lt (Real.one_lt_exp_iff.2 one_pos)),
    {p | halfLineCoord p.2 < 1},
    (isOpen_lt (continuous_halfLineCoord.comp continuous_snd) continuous_const).mem_nhds
      (show halfLineCoord b.2 < 1 by rw [hc]; exact one_pos),
    fun p (hp1 : halfLineCoord p.2 < 1) hps hU ↦ ?_⟩
  obtain ⟨hH, hl⟩ := log_height_attachCollar g (mem_source_collarGluing.1 hps)
  have hU : height g.tubes ((toCollared g.tubes).symm (attachCollar g p)) < Real.exp 1 := hU
  rw [attachCollar, Diffeomorph.symm_apply_apply, ← Real.log_lt_iff_lt_exp (by linarith), hl,
    inv_lt_one₀ (mem_source_collarGluing.1 hps)] at hU
  linarith

/-- A compact part of the interior contains all points of height at most `exp 1`. -/
theorem exists_isCompact_height_le (h : L.IsOpenTubeFamily τ) :
    ∃ K : Set (TraceInterior h), IsCompact K ∧ ∀ x, height h x ≤ Real.exp 1 → x ∈ K := by
  let O := ⋃ i, sphereTube τ i '' (univ ×ˢ ball (0 : ℂ) 1)
  have hO : IsOpen O := isOpen_iUnion fun i ↦
    (h.isOpenEmbedding_sphereTube i).isOpenMap _ (isOpen_univ.prod isOpen_ball)
  let A : Set V := {x | Real.exp (-1) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 1}
  have hA : IsClosed A := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hA0 : A ⊆ {0}ᶜ := fun x hx (e : x = 0) ↦
    (Real.exp_pos (-1)).not_ge (by simpa [e] using hx.1)
  let S : Set V := closedBall 0 (Real.exp (-1)) ∪ (A ∩ Ball.direction ⁻¹' Oᶜ)
  have hS : IsCompact S := (isCompact_closedBall _ _).union
    ((isCompact_closedBall (0 : V) (Real.exp 1)).of_isClosed_subset
      ((Ball.contMDiffOn_direction.continuousOn.mono hA0).preimage_isClosed_of_isClosed hA
        hO.isClosed_compl) fun x hx ↦ mem_closedBall_zero_iff.2 hx.1.2)
  have hsub : S ⊆ ballPart L := by
    rintro x (hx | ⟨hx, hd⟩)
    · exact .inl ((mem_closedBall_zero_iff.1 hx).trans_lt (Real.exp_lt_one_iff.2 (by norm_num)))
    · refine .inr ⟨hA0 hx, fun hm ↦ hd ?_⟩
      obtain ⟨i, e, he⟩ := h.mem_sphereImage_iff.1 hm
      exact mem_iUnion.2 ⟨i, _, ⟨mem_univ e, mem_ball_self one_pos⟩, he⟩
  let KA : Set (ballPart L) := Subtype.val ⁻¹' S
  have hKA : IsCompact KA := IsInducing.subtypeVal.isCompact_iff.2 (by
    show IsCompact (Subtype.val '' ((Subtype.val : ballPart L → V) ⁻¹' S))
    rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])])
  let KB : Set (Handles L.numComponents) := ⋃ i, handlePoint i '' closedBall 0 2
  have hKB : IsCompact KB := isCompact_iUnion fun i ↦
    (isCompact_closedBall _ _).image (contMDiff_handlePoint i).continuous
  have hmemB : ∀ b : Handles L.numComponents, ‖(handleCoord b).1‖ ≤ 2 →
      ‖(handleCoord b).2‖ ≤ 2 → b ∈ KB := fun b h₁ h₂ ↦
    mem_iUnion.2 ⟨slot b, handleCoord b, mem_closedBall_zero_iff.2 (max_le h₁ h₂),
      handlePoint_handleCoord b⟩
  refine ⟨OpenGluing.left _ '' KA ∪ OpenGluing.right _ '' KB,
    (hKA.image OpenGluing.isOpenEmbedding_left.continuous).union
      (hKB.image OpenGluing.isOpenEmbedding_right.continuous), fun x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases hS' : (a : V) ∈ S
    · exact .inl ⟨a, hS', rfl⟩
    obtain ⟨h₁, h₂⟩ : (a : V) ∉ closedBall 0 (Real.exp (-1)) ∧
        (a : V) ∉ A ∩ Ball.direction ⁻¹' Oᶜ := not_or.1 hS'
    rw [mem_closedBall_zero_iff, not_le] at h₁
    have hlo : -1 < Real.log ‖(a : V)‖ :=
      (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h₁)).2 h₁
    have hhi : Real.log ‖(a : V)‖ ≤ 1 :=
      (Real.log_le_iff_le_exp ((Real.exp_pos _).trans h₁)).2 hx
    have hdO : Ball.direction (a : V) ∈ O := by
      by_contra hd
      exact h₂ ⟨⟨h₁.le, hx⟩, hd⟩
    obtain ⟨i, p, ⟨-, hp⟩, hpd⟩ := mem_iUnion.1 hdO
    have ha0 : (a : V) ≠ 0 := fun e ↦ by
      rw [e, norm_zero] at h₁
      exact (Real.exp_pos _).not_gt h₁
    have hat := mem_target_gluingMap h i p ha0 hpd
    set b := (gluingMap h).symm a
    have hb : b ∈ (gluingMap h).source := (gluingMap h).map_target hat
    have hba : gluingMap h b = a := (gluingMap h).right_inv hat
    refine .inr ⟨b, ?_, by rw [OpenGluing.right_of_mem hb, hba]⟩
    have e : attach τ b = (a : V) := by rw [← coe_gluingMap h hb, hba]
    have e₁ := congrArg Ball.direction e
    have e₂ := congrArg (fun v ↦ Real.log ‖v‖) e
    simp only [attach, direction_polarChart, norm_polarChart, Real.log_exp] at e₁ e₂
    obtain ⟨-, hq⟩ := h.sphereTube_eq (e₁.trans hpd.symm)
    have hzw : ‖(handleCoord b).1‖ * ‖(handleCoord b).2‖ < 1 := by
      have := mem_ball_zero_iff.1 hp
      rw [← hq] at this
      simpa [handleTube] using this
    have hη : ‖(handleCoord b).2‖ ^ 2 - ‖(handleCoord b).1‖ ^ 2 = Real.log ‖(a : V)‖ := e₂
    have hz0 := norm_nonneg (handleCoord b).1
    have hw0 := norm_nonneg (handleCoord b).2
    refine hmemB b ?_ ?_ <;> nlinarith
  · refine .inr ⟨b, ?_, rfl⟩
    have hz : (handleCoord b).1 = 0 := not_not.1 hb
    rw [height_right, Real.exp_le_exp, hz, norm_zero] at hx
    refine hmemB b (by simp [hz]) ?_
    nlinarith [norm_nonneg (handleCoord b).2]

instance (g : L.IsSurgeryGluing M.orientation τ ψ σ) : CompactSpace (TraceCarrier g) := by
  obtain ⟨K, hK, hKmem⟩ := exists_isCompact_height_le g.tubes
  have hI : IsCompact ((univ : Set M.carrier) ×ˢ (halfLineMk '' Icc 0 1)) :=
    isCompact_univ.prod (isCompact_Icc.image continuous_halfLineMk)
  refine OpenGluing.compactSpace (hK.image (toCollared g.tubes).continuous) hI fun x ↦ ?_
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  · rcases le_or_gt (height g.tubes ((toCollared g.tubes).symm a)) (Real.exp 1) with hle | hgt
    · exact .inl ⟨a, ⟨_, hKmem _ hle, Diffeomorph.apply_symm_apply _ a⟩, rfl⟩
    · have h1 : 1 < height g.tubes ((toCollared g.tubes).symm a) :=
        (Real.one_lt_exp_iff.2 one_pos).trans hgt
      have hl : 1 < Real.log (height g.tubes ((toCollared g.tubes).symm a)) :=
        (Real.lt_log_iff_exp_lt (one_pos.trans h1)).2 hgt
      obtain ⟨hs, he⟩ := collarGluing_eq g h1
      rw [Diffeomorph.apply_symm_apply] at he
      exact .inr ⟨_, ⟨mem_univ _, _,
        ⟨inv_nonneg.2 (one_pos.trans hl).le, inv_le_one_of_one_le₀ hl.le⟩, rfl⟩,
        (OpenGluing.right_of_mem hs).trans (congrArg _ he)⟩
  · have hc : halfLineCoord b.2 = 0 := le_antisymm (not_lt.1 hb) (halfLineCoord_nonneg _)
    exact .inr ⟨b, ⟨mem_univ _, 0, ⟨le_rfl, zero_le_one⟩,
      halfLineCoord_injective (by simp [hc])⟩, rfl⟩

/-- The orientation of the interior in the model of collared four-manifolds. -/
def collaredOrientation (h : L.IsOpenTubeFamily τ) :
    ManifoldOrientation (collarModel 3) (CollaredInterior h) :=
  (traceOrientation h).comap (toCollared h).symm
    ((toCollared h).symm.contMDiff.of_le (by simp))
    fun x ↦ bijective_differential ((toCollared h).symm.isLocalDiffeomorph x) (by simp)

open scoped Classical in
/-- The orientation of the interior which the collar respects. -/
def outwardOrientation (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    ManifoldOrientation (collarModel 3) (CollaredInterior g.tubes) :=
  if ∀ p ∈ (collarGluing g).source,
      PreservesOrientationAt M.collarOrientation (collaredOrientation g.tubes) (collarGluing g) p
  then collaredOrientation g.tubes else -collaredOrientation g.tubes

theorem preservesOrientationAt_collarGluing (g : L.IsSurgeryGluing M.orientation τ ψ σ)
    (p : M.Collar) (hp : p ∈ (collarGluing g).source) :
    PreservesOrientationAt M.collarOrientation (outwardOrientation g) (collarGluing g) p := by
  unfold outwardOrientation
  split_ifs with hall
  · exact hall p hp
  obtain ⟨q, hq, hneg⟩ : ∃ q ∈ (collarGluing g).source, ¬PreservesOrientationAt M.collarOrientation
      (collaredOrientation g.tubes) (collarGluing g) q := by
    push Not at hall
    exact hall
  have := g.connectedSpace
  let S : Set M.Collar := Prod.map id halfLineMk '' ((univ : Set M.carrier) ×ˢ Ioi 0)
  have hS : IsPreconnected S := (isPreconnected_univ.prod isPreconnected_Ioi).image _
    ((continuous_id.prodMap continuous_halfLineMk)).continuousOn
  have hsub : S ⊆ (collarGluing g).source := by
    rintro _ ⟨⟨m, t⟩, ⟨-, ht⟩, rfl⟩
    exact mem_source_collarGluing.2 (by simpa [(le_of_lt ht : (0 : ℝ) ≤ t)] using ht)
  have hmem : ∀ r ∈ (collarGluing g).source, r ∈ S := fun r hr ↦
    ⟨(r.1, halfLineCoord r.2), ⟨mem_univ _, mem_source_collarGluing.1 hr⟩,
      Prod.ext rfl (halfLineMk_coord _)⟩
  have hbij : ∀ r ∈ (collarGluing g).source,
      Bijective (differential (collarModel 3) (collarModel 3) (collarGluing g) r) := fun r hr ↦
    bijective_differential (n := ∞) ⟨collarGluing g, hr, fun _ _ ↦ rfl⟩ (by simp)
  exact PreservesOrientationAt.of_isPreconnected hS
    (fun r hr ↦ ((collarGluing g).contMDiffOn.contMDiffAt
      ((collarGluing g).open_source.mem_nhds (hsub hr))).of_le (by simp))
    (fun r hr ↦ hbij r (hsub hr)) (hmem q hq)
    ((preservesOrientationAt_or_neg (hbij q hq)).resolve_left hneg) (hmem p hp)

theorem boundary_collaredInterior (h : L.IsOpenTubeFamily τ) :
    (collarModel 3).boundary (CollaredInterior h) = ∅ := by
  rw [← (toCollared h).image_boundary (by simp), ModelWithCorners.Boundaryless.boundary_eq_empty,
    image_empty]

/-- The boundary of the trace is the zero section of the collar. -/
theorem boundary_traceCarrier (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    (collarModel 3).boundary (TraceCarrier g) =
      OpenGluing.right (collarGluing g) '' {p | p.2 = 0} := by
  have hcollar : (collarModel 3).boundary M.Collar = {p | halfLineCoord p.2 = 0} :=
    boundary_prod_halfLine
  ext x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
    · have : a ∈ (collarModel 3).boundary (CollaredInterior g.tubes) :=
        ((OpenGluing.isLocalDiffeomorph_left a).isBoundaryPoint_iff (by simp)).2 hx
      simp [boundary_collaredInterior] at this
    · exact ⟨b, halfLineCoord_eq_zero.1 (le_antisymm (not_lt.1 hb) (halfLineCoord_nonneg _)), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ((OpenGluing.isLocalDiffeomorph_right p).isBoundaryPoint_iff (by simp)).1 ?_
    show p ∈ (collarModel 3).boundary M.Collar
    rw [hcollar]
    exact halfLineCoord_eq_zero.2 hp

/-- The trace of integral surgery: the ball with two-handles, bounded by the surgered manifold. -/
def traceBordism (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    Bordism M (ClosedOrientedManifold.empty 3) where
  carrier := TraceCarrier g
  orientation := OpenGluing.orientation (preservesOrientationAt_collarGluing g)
  inCollar := OpenGluing.right _
  outCollar := isEmptyElim
  isOpenEmbedding_inCollar := OpenGluing.isOpenEmbedding_right
  isOpenEmbedding_outCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isLocalDiffeomorph_inCollar := OpenGluing.isLocalDiffeomorph_right
  isLocalDiffeomorph_outCollar := isEmptyElim
  isOrientationPreserving_inCollar := OpenGluing.isOrientationPreserving_right _
  isOrientationReversing_outCollar := isEmptyElim
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by
    refine (boundary_traceCarrier g).trans ?_
    simp [Set.eq_empty_of_isEmpty]

/-- The inclusion of the interior in the trace. -/
def intoTrace (g : L.IsSurgeryGluing M.orientation τ ψ σ) (x : TraceInterior g.tubes) :
    (traceBordism g).carrier :=
  OpenGluing.left (collarGluing g) (toCollared g.tubes x)

theorem isLocalDiffeomorph_intoTrace (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    IsLocalDiffeomorph 𝓘(ℝ, V) (collarModel 3) ∞ (intoTrace g) := fun x ↦
  ((toCollared g.tubes).isLocalDiffeomorph x).comp (K := collarModel 3)
    (P := TraceCarrier g) (OpenGluing.isLocalDiffeomorph_left _)

theorem isOpenEmbedding_intoTrace (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    IsOpenEmbedding (intoTrace g) :=
  OpenGluing.isOpenEmbedding_left.comp (toCollared g.tubes).toHomeomorph.isOpenEmbedding

/-- The interior fills the trace off the boundary. -/
theorem range_intoTrace (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    range (intoTrace g) = (traceBordism g).inBoundaryᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ ⟨m, hm⟩
    have h := (OpenGluing.left_eq_right_iff (Φ := collarGluing g)).1 hm.symm
    simpa using mem_source_collarGluing.1 h.1
  · intro hx
    obtain ⟨a, rfl⟩ | ⟨⟨m, s⟩, hb, rfl⟩ := OpenGluing.exists_left_or_right (Φ := collarGluing g) x
    · exact ⟨(toCollared g.tubes).symm a,
        congrArg (OpenGluing.left _) (Diffeomorph.apply_symm_apply _ a)⟩
    · refine absurd ⟨m, ?_⟩ hx
      have hs : s = 0 :=
        halfLineCoord_eq_zero.1 (le_antisymm (not_lt.1 hb) (halfLineCoord_nonneg _))
      rw [hs]
      rfl

/-- Off the boundary the collar is the inverse of the end map, the distance inverted. -/
theorem inCollar_traceBordism (g : L.IsSurgeryGluing M.orientation τ ψ σ) {p : M.Collar}
    (hp : 0 < halfLineCoord p.2) :
    (traceBordism g).inCollar p =
      intoTrace g ((collarEndDiffeo g).symm (p.1, (halfLineCoord p.2)⁻¹)) :=
  OpenGluing.right_of_mem (Φ := collarGluing g) hp

/-- The interior is in the trace with its orientation or with the opposite one. -/
theorem intoTrace_preserves_or_reverses (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    IsOrientationPreserving (traceOrientation g.tubes) (traceBordism g).orientation (intoTrace g) ∨
      IsOrientationReversing (traceOrientation g.tubes) (traceBordism g).orientation
        (intoTrace g) := by
  have hc : IsOrientationPreserving (collaredOrientation g.tubes) (traceOrientation g.tubes)
      (toCollared g.tubes).symm :=
    (traceOrientation g.tubes).isOrientationPreserving_comap _ _ _
  have hl := OpenGluing.isOrientationPreserving_left (preservesOrientationAt_collarGluing g)
  have hd₁ : MDifferentiable 𝓘(ℝ, V) (collarModel 3) (toCollared g.tubes) :=
    (toCollared g.tubes).mdifferentiable (by simp)
  have hd₂ : MDifferentiable (collarModel 3) (collarModel 3)
      (OpenGluing.left (collarGluing g)) :=
    OpenGluing.isLocalDiffeomorph_left.contMDiff.mdifferentiable (by simp)
  have hc' : IsOrientationPreserving (traceOrientation g.tubes) (collaredOrientation g.tubes)
      (toCollared g.tubes) := hc.symm_diffeomorph
  by_cases hall : ∀ p ∈ (collarGluing g).source,
      PreservesOrientationAt M.collarOrientation (collaredOrientation g.tubes) (collarGluing g) p
  · refine .inl (hl.comp ?_ hd₂ hd₁)
    rw [show outwardOrientation g = collaredOrientation g.tubes from if_pos hall]
    exact hc'
  · refine .inr ?_
    have hl' : IsOrientationPreserving (collaredOrientation g.tubes)
        (-OpenGluing.orientation (preservesOrientationAt_collarGluing g))
        (OpenGluing.left (collarGluing g)) := by
      rw [← isOrientationPreserving_neg_neg_iff, neg_neg,
        ← show outwardOrientation g = -collaredOrientation g.tubes from if_neg hall]
      exact hl
    exact hl'.comp hc' hd₂ hd₁

/-- The trace is connected. -/
instance (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    ConnectedSpace (traceBordism g).carrier := by
  have := g.connectedSpace
  have hl : IsPreconnected (range (intoTrace g)) :=
    isPreconnected_range (isOpenEmbedding_intoTrace g).continuous
  have hs : Surjective (Prod.map (id : M.carrier → M.carrier) halfLineMk) :=
    surjective_id.prodMap fun x ↦ ⟨_, halfLineMk_coord x⟩
  have hr : IsPreconnected (range (traceBordism g).inCollar) := by
    rw [← hs.range_comp (traceBordism g).inCollar]
    exact isPreconnected_range ((traceBordism g).isOpenEmbedding_inCollar.continuous.comp
      (continuous_id.prodMap continuous_halfLineMk))
  obtain ⟨m⟩ := (inferInstance : Nonempty M.carrier)
  have hm : 0 < halfLineCoord (halfLineMk 1) := by simp
  have hx : (traceBordism g).inCollar (m, halfLineMk 1) ∈ range (intoTrace g) :=
    ⟨_, (inCollar_traceBordism g (p := (m, halfLineMk 1)) hm).symm⟩
  have hu := hl.union _ hx (mem_range_self _) hr
  have : PreconnectedSpace (traceBordism g).carrier := ⟨by
    convert hu
    refine (eq_univ_of_forall fun x ↦ ?_).symm
    obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right (Φ := collarGluing g) x
    · exact .inl ⟨(toCollared g.tubes).symm a,
        congrArg (OpenGluing.left _) (Diffeomorph.apply_symm_apply _ a)⟩
    · exact .inr ⟨b, rfl⟩⟩
  exact { toPreconnectedSpace := this, toNonempty := ⟨(traceBordism g).inCollar (m, 0)⟩ }

end Canon.RokhlinTrace

end
