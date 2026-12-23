/-
The total space of a family of model curves without nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Glue

/-!
# The total space of the model curves

Over the unit ball of `ℂ^d`, for parameters that depend analytically on the point and smooth all
nodes, the constant family of cores and the models vary in one complex manifold, glued fibrewise
as in `CoverDiscs.model`.  The projection onto the ball is proper.

## Main definitions

* `CoverDiscs.IsSmoothingFamily`, `CoverDiscs.familyPieces`, `CoverDiscs.family`.
* `CoverDiscs.familyProj`, `CoverDiscs.fibreIncl`.

## Main results

* `CoverDiscs.isManifold_family`, `CoverDiscs.t2Space_family`.
* `CoverDiscs.isCompact_familyProj_preimage`.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {c N n : ℕ}

/-- When the same nodes are smoothed, the annuli go to the same models. -/
theorem pieceSource_congr {w w' : Param c N n} (h : SameNodes w w') (s : Cut c N) :
    pieceSource w s = pieceSource w' s := by
  rcases s with j | ⟨k, b⟩
  · rfl
  · simp only [pieceSource, (h k : _ ↔ _)]

/-- Over a compact set of parameters that smooth all nodes, the models up to radius `3 / 2` form a
compact set. -/
theorem isCompact_family_pieceRoom_le {E : Type*} [NormedAddCommGroup E] {w : E → Param c N n}
    {K : Set E} (hK : IsCompact K) (hw : ContinuousOn w K) (hsmall : ∀ b ∈ K, ‖w b‖ < 1 / 8)
    (ht : ∀ b ∈ K, ∀ k, ((w b).2.1 k).2 ≠ 0) (q : Cut c N) :
    IsCompact {x : E × ℂ | x.1 ∈ K ∧ x.2 ∈ pieceRoom (w x.1) q ∧
      pieceRadius (w x.1) q x.2 ≤ 3 / 2} := by
  refine (hK.prod (isCompact_closedBall (0 : ℂ) 3)).of_isClosed_subset ?_ fun x hx =>
    ⟨hx.1, mem_closedBall_zero_iff.2
      (norm_lt_three (hsmall x.1 hx.1) (hx.2.2.trans_lt (by norm_num))).le⟩
  have hKc : IsClosed (K ×ˢ (univ : Set ℂ)) := hK.isClosed.prod isClosed_univ
  have hfst : ContinuousOn (fun x : E × ℂ => w x.1) (K ×ˢ univ) :=
    hw.comp continuousOn_fst fun x hx => hx.1
  have hle : ∀ {h₁ h₂ : E × ℂ → ℝ}, ContinuousOn h₁ (K ×ˢ univ) → ContinuousOn h₂ (K ×ˢ univ) →
      IsClosed {x : E × ℂ | x.1 ∈ K ∧ h₁ x ≤ h₂ x} := fun h₁ h₂ => by
    have := (h₂.sub h₁).preimage_isClosed_of_isClosed hKc isClosed_Ici (t := Ici (0 : ℝ))
    refine (congrArg IsClosed (Set.ext fun x => ?_)).mp this
    simp
  rcases q with j | ⟨k, b⟩
  · have hc : ContinuousOn (fun x : E × ℂ => (w x.1).1 j) (K ×ˢ univ) :=
      ((continuous_apply j).comp continuous_fst).comp_continuousOn hfst
    refine (congrArg IsClosed (Set.ext fun x => ?_)).mp (hle
      (Real.continuous_sqrt.comp_continuousOn ((continuousOn_snd.pow 2).add hc).norm)
      (continuousOn_const (c := (3 / 2 : ℝ))))
    simp [pieceRoom, pieceRadius]
  · cases b with
    | true =>
      convert isClosed_empty
      ext x
      simp only [pieceRoom, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hx h => absurd h (by simp [ht x.1 hx k])
    | false =>
      have hc : ContinuousOn (fun x : E × ℂ => (w x.1).2.1 k) (K ×ˢ univ) :=
        ((continuous_apply k).comp (continuous_fst.comp continuous_snd)).comp_continuousOn hfst
      refine (congrArg IsClosed (Set.ext fun x => ?_)).mp (hle
        (h₁ := fun x => ‖x.2 * x.2 + ((w x.1).2.1 k).2 + ((w x.1).2.1 k).1 * x.2‖)
        (h₂ := fun x => 3 / 2 * ‖x.2‖) ?_ (continuousOn_const.mul continuousOn_snd.norm))
      · rcases x with ⟨b, u⟩
        simp only [mem_ofPred_eq]
        refine and_congr_right fun hb => ?_
        rcases eq_or_ne u 0 with rfl | hu
        · simp [pieceRoom, ht b hb k]
        · simp only [pieceRoom, pieceRadius, mem_ofPred_eq, hu, ne_eq, not_false_eq_true, and_self,
            or_true, true_and]
          rw [iff_comm, ← mul_le_mul_iff_of_pos_right (norm_pos_iff.2 hu), ← norm_mul]
          refine Eq.to_iff ?_
          congr 2
          field_simp
      · exact (((continuousOn_snd.mul continuousOn_snd).add
            (continuous_snd.comp_continuousOn hc)).add
              ((continuous_fst.comp_continuousOn hc).mul continuousOn_snd)).norm

/-- The unit ball of `ℂ^d`, as an open set. -/
def unitBall (d : ℕ) : Opens (Fin d → ℂ) :=
  ⟨ball 0 1, isOpen_ball⟩

namespace CoverDiscs

variable {g : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {d : ℕ}
  {w : (Fin d → ℂ) → Param F.crit C.nodes n}

/-- Small parameters that depend analytically on a point of the unit ball and smooth all nodes. -/
structure IsSmoothingFamily (w : (Fin d → ℂ) → Param F.crit C.nodes n) : Prop where
  analyticAt : ∀ b ∈ unitBall d, AnalyticAt ℂ w b
  norm_lt : ∀ b ∈ unitBall d, ‖w b‖ < 1 / 8
  smoothed : ∀ b ∈ unitBall d, ∀ k, ((w b).2.1 k).2 ≠ 0

/-- Near a point of the ball the same nodes are smoothed: all. -/
theorem IsSmoothingFamily.eventually_sameNodes (hw : F.IsSmoothingFamily w) {b : Fin d → ℂ}
    (hb : b ∈ unitBall d) : ∀ᶠ b' in 𝓝 b, SameNodes (w b') (w b) := by
  filter_upwards [(unitBall d).2.mem_nhds hb] with b' hb' k
  simp [hw.smoothed b' hb' k, hw.smoothed b hb k]

variable (hw : F.IsSmoothingFamily w)

/-- The models over the ball. -/
def familyPieces : Opens (unitBall d × ℂ) :=
  ⟨{x | x.2 ∈ F.pieces (w x.1)}, by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    have hc : Continuous fun x : unitBall d × ℂ => ((x.1 : Fin d → ℂ), x.2 - F.shift p) := by
      fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_mem_pieceDom (hw.analyticAt _ x.1.2)
      (hw.eventually_sameNodes F x.1.2) p hp)] with y hy
    exact mem_iUnion.2 ⟨p, hy⟩⟩

/-- The gluing map over the ball. -/
def familyMap (x : unitBall d × F.core) : F.familyPieces hw :=
  ⟨(x.1, (F.gluingMap (w x.1) (hw.norm_lt _ x.1.2) x.2 : ℂ)),
    (F.gluingMap (w x.1) (hw.norm_lt _ x.1.2) x.2).2⟩

/-- Its inverse. -/
def familyInv (y : F.familyPieces hw) : unitBall d × F.core :=
  (y.1.1, F.gluingInv (w y.1.1) (hw.norm_lt _ y.1.1.2) ⟨y.1.2, y.2⟩)

/-- In a collar the gluing map over the ball is analytic. -/
theorem contMDiffAt_familyMap {x : unitBall d × F.core} {s : Cut F.crit C.nodes}
    (hs : (x.2 : C.carrier) ∈ F.collar s) :
    ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
      (F.familyMap hw) x := by
  rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
  refine ContMDiffAt.prodMk contMDiffAt_fst ?_
  obtain ⟨h₀, h₁, -, -⟩ := F.mem_collar hs
  have hn := hw.eventually_sameNodes F x.1.2
  have hφ : AnalyticAt ℂ
      (fun p : (Fin d → ℂ) × ℂ => F.shift (pieceSource (w x.1) s) + toPiece (w p.1) s p.2)
      ((x.1 : Fin d → ℂ), F.coord (.inl s) x.2) :=
    analyticAt_const.add (analyticAt_toPiece (hw.analyticAt _ x.1.2) (hw.norm_lt _ x.1.2) hn s h₁)
  have hin : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, (Fin d → ℂ) × ℂ) ω
      (fun x : unitBall d × F.core => ((x.1 : Fin d → ℂ), F.coord (.inl s) x.2)) x :=
    (contMDiff_subtype_val.contMDiffAt.comp x contMDiffAt_fst).prodMk_space
      (((F.contMDiffOn_coord _).contMDiffAt ((F.coord _).open_source.mem_nhds h₀)).comp x
        (contMDiff_subtype_val.contMDiffAt.comp x contMDiffAt_snd))
  refine (hφ.contDiffAt.contMDiffAt.comp x hin).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
    ((F.isOpen_collar s).mem_nhds hs), (continuous_subtype_val.comp
      continuous_fst).continuousAt.eventually hn] with x' hx' hn'
  replace hn' : SameNodes (w x'.1) (w x.1) := hn'
  exact (F.gluingMap_eq _ _ hx').trans (by rw [pieceSource_congr hn']; rfl)

/-- The glued part of a model over the ball is open. -/
theorem eventually_mem_edge {b : Fin d → ℂ} (hb : b ∈ unitBall d) {p : Cut F.crit C.nodes} {u : ℂ}
    (hu : u ∈ F.edge (w b) p) (hw : F.IsSmoothingFamily w) :
    ∀ᶠ x : (Fin d → ℂ) × ℂ in 𝓝 (b, u), x.2 ∈ F.edge (w x.1) p :=
  (eventually_mem_pieceDom (hw.analyticAt b hb) (hw.eventually_sameNodes F hb) p hu.1).and
    (continuousAt_const.eventually_lt (continuousAt_pieceRadius (hw.analyticAt b hb)
      (hw.eventually_sameNodes F hb) p hu.1.1) hu.2)

/-- On a glued part the inverse over the ball is analytic. -/
theorem contMDiffAt_familyInv {y : F.familyPieces hw} {p : Cut F.crit C.nodes}
    (hp : y.1.2 - F.shift p ∈ F.edge (w y.1.1) p) :
    ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
      (F.familyInv hw) y := by
  obtain ⟨-, -, e₃⟩ := to_fromPiece (hw.norm_lt _ y.1.1.2) hp.1.1 hp.2
  have hn := hw.eventually_sameNodes F y.1.1.2
  have ha := hw.analyticAt _ y.1.1.2
  refine ContMDiffAt.prodMk (contMDiffAt_fst.comp y contMDiff_subtype_val.contMDiffAt) ?_
  rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
  set s := fromSide (w y.1.1) p (y.1.2 - F.shift p)
  have hin : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, (Fin d → ℂ) × ℂ) ω
      (fun y : F.familyPieces hw => ((y.1.1 : Fin d → ℂ), y.1.2 - F.shift p)) y :=
    (contMDiff_subtype_val.contMDiffAt.comp y
      (contMDiffAt_fst.comp y contMDiff_subtype_val.contMDiffAt)).prodMk_space
      ((contDiffAt_id.sub contDiffAt_const).contMDiffAt.comp y
        (contMDiffAt_snd.comp y contMDiff_subtype_val.contMDiffAt))
  have hout : ContMDiffAt 𝓘(ℂ, (Fin d → ℂ) × ℂ) 𝓘(ℂ) ω
      (fun x : (Fin d → ℂ) × ℂ => (F.coord (.inl s)).symm (fromPiece (w x.1) p x.2))
      ((y.1.1 : Fin d → ℂ), y.1.2 - F.shift p) :=
    ContMDiffAt.comp (f := fun x : (Fin d → ℂ) × ℂ => fromPiece (w x.1) p x.2)
      (x := ((y.1.1 : Fin d → ℂ), y.1.2 - F.shift p))
      ((F.contMDiffOn_coord_symm (.inl s)).contMDiffAt ((F.coord _).open_target.mem_nhds
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2 (e₃.trans_le hp.1.2.le)))))
      (analyticAt_fromPiece ha (hw.norm_lt _ y.1.1.2) hn p hp.1.1 hp.2).contDiffAt.contMDiffAt
  refine (hout.comp y hin).congr_of_eventuallyEq ?_
  filter_upwards [hin.continuousAt.eventually (F.eventually_mem_edge y.1.1.2 hp hw),
    hin.continuousAt.eventually (eventually_fromSide_eq ha (hw.norm_lt _ y.1.1.2) hn p hp.1.1 hp.2)]
    with y' hy' hs'
  exact (F.gluingInv_eq _ _ hy').trans (by rw [hs']; rfl)

/-- The gluing data over the ball. -/
def family : Manifold.OpenGluing (unitBall d × F.core) (F.familyPieces hw) where
  U := ⟨{x | ∃ s, (x.2 : C.carrier) ∈ F.collar s}, by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun s => (F.isOpen_collar s).preimage
      (continuous_subtype_val.comp continuous_snd)⟩
  V := ⟨{y | ∃ p, y.1.2 - F.shift p ∈ F.edge (w y.1.1) p}, by
    refine isOpen_iff_mem_nhds.2 fun y ⟨p, hp⟩ => ?_
    have hc : Continuous fun y : F.familyPieces hw =>
      ((y.1.1 : Fin d → ℂ), y.1.2 - F.shift p) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (F.eventually_mem_edge y.1.1.2 hp hw)] with y' hy'
    exact ⟨p, hy'⟩⟩
  σ := F.familyMap hw
  τ := F.familyInv hw
  σ_mem x hx := (F.model _ (hw.norm_lt _ x.1.2)).σ_mem x.2 hx
  τ_mem y hy := (F.model _ (hw.norm_lt _ y.1.1.2)).τ_mem ⟨y.1.2, y.2⟩ hy
  τ_σ x hx := Prod.ext rfl ((F.model _ (hw.norm_lt _ x.1.2)).τ_σ x.2 hx)
  σ_τ y hy := Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((F.model _ (hw.norm_lt _ y.1.1.2)).σ_τ ⟨y.1.2, y.2⟩ hy)))
  continuousOn_σ := fun _ ⟨_, hs⟩ =>
    (F.contMDiffAt_familyMap hw hs).continuousAt.continuousWithinAt
  continuousOn_τ := fun _ ⟨_, hp⟩ =>
    (F.contMDiffAt_familyInv hw hp).continuousAt.continuousWithinAt

/-- The gluing over the ball is analytic. -/
theorem contMDiffAt_family :
    (∀ x ∈ (F.family hw).U, ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.family hw).σ x) ∧
    ∀ y ∈ (F.family hw).V, ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.family hw).τ y :=
  ⟨fun _ ⟨_, hs⟩ => F.contMDiffAt_familyMap hw hs,
    fun _ ⟨_, hp⟩ => F.contMDiffAt_familyInv hw hp⟩

/-- The total space is a complex manifold. -/
theorem isManifold_family :
    IsManifold (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.family hw).Space :=
  isManifold_openGluing (F.contMDiffAt_family hw).1 (F.contMDiffAt_family hw).2

/-- The inclusions of the constant core and of the models are local biholomorphisms. -/
theorem isLocalDiffeomorph_family :
    IsLocalDiffeomorph (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (F.family hw).inl ∧
      IsLocalDiffeomorph (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (F.family hw).inr :=
  isLocalDiffeomorph_openGluing (F.contMDiffAt_family hw).1 (F.contMDiffAt_family hw).2

/-- The projection of the total space. -/
def familyProj (x : (F.family hw).Space) : Fin d → ℂ :=
  Sum.elim (fun a : unitBall d × F.core => (a.1 : Fin d → ℂ))
    (fun y => (y.1.1.1 : Fin d → ℂ)) x.val

/-- The projection on the models. -/
@[simp]
theorem familyProj_inr (y : F.familyPieces hw) :
    F.familyProj hw ((F.family hw).inr y) = y.1.1 := by
  by_cases hy : y ∈ (F.family hw).V
  · rw [(F.family hw).inr_of_mem hy]
    rfl
  · rw [(F.family hw).inr_of_notMem hy]
    rfl

/-- The projection lands in the ball. -/
theorem familyProj_mem (x : (F.family hw).Space) : F.familyProj hw x ∈ unitBall d := by
  obtain ⟨a | y, rfl⟩ := (F.family hw).surjective_proj x
  · exact a.1.2
  · exact (congrArg (· ∈ unitBall d) (F.familyProj_inr hw y)).mpr y.1.1.2

/-- The fibre over a point, as the model curve. -/
def fibreIncl (b : unitBall d) (x : F.Carrier (w b) (hw.norm_lt _ b.2)) : (F.family hw).Space :=
  Sum.elim (fun a => (F.family hw).inl (b, a))
    (fun y => (F.family hw).inr ⟨(b, y.1.1), y.1.2⟩) x.val

/-- The inclusion of a fibre on the core. -/
@[simp]
theorem fibreIncl_ofCore (b : unitBall d) (a : F.core) :
    F.fibreIncl hw b (F.ofCore (w b) (hw.norm_lt _ b.2) a) = (F.family hw).inl (b, a) :=
  rfl

/-- The inclusion of a fibre on the models. -/
theorem fibreIncl_ofPiece (b : unitBall d) (y : F.pieces (w b)) :
    F.fibreIncl hw b (F.ofPiece (w b) (hw.norm_lt _ b.2) y) =
      (F.family hw).inr ⟨(b, (y : ℂ)), y.2⟩ := by
  by_cases hy : y ∈ (F.model (w b) (hw.norm_lt _ b.2)).V
  · rw [ofPiece, (F.model _ _).inr_of_mem hy,
      (F.family hw).inr_of_mem (y := ⟨(b, (y : ℂ)), y.2⟩) hy]
    rfl
  · rw [ofPiece, (F.model _ _).inr_of_notMem hy]
    rfl

/-- The total space is Hausdorff. -/
theorem t2Space_family : T2Space (F.family hw).Space := by
  refine (F.family hw).t2Space fun x y hx hy => ?_
  have hA : IsOpen {x : unitBall d × F.core | ∀ s : Cut F.crit C.nodes,
      (x.2 : C.carrier) ∉ (F.coord (.inl s)).symm '' closedBall 0 (3 / 2)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun s =>
      ((F.isCompact_closedDisc _ (by norm_num)).isClosed.isOpen_compl).preimage
        (continuous_subtype_val.comp continuous_snd)
  have hB : IsOpen {y : F.familyPieces hw | ∀ p, y.1.2 - F.shift p ∈ pieceDom (w y.1.1) p →
      pieceRadius (w y.1.1) p (y.1.2 - F.shift p) < 3 / 2} := by
    refine isOpen_iff_mem_nhds.2 fun y' hy' => ?_
    obtain ⟨p, hp⟩ := mem_iUnion.1 y'.2
    have hc : Continuous fun y : F.familyPieces hw =>
      ((y.1.1 : Fin d → ℂ), y.1.2 - F.shift p) := by fun_prop
    have hn := hw.eventually_sameNodes F y'.1.1.2
    filter_upwards [hc.continuousAt.eventually ((continuousAt_pieceRadius
        (hw.analyticAt _ y'.1.1.2) hn p hp.1).eventually_lt continuousAt_const (hy' p hp)),
      hc.continuousAt.eventually (eventually_mem_pieceDom (hw.analyticAt _ y'.1.1.2) hn p hp)]
      with y'' h₁ h₂ q hq
    obtain rfl := piece_unique (hw.norm_lt _ y''.1.1.2) h₂ hq
    exact h₁
  refine ⟨_, _, hA, hB, ?_, ?_, ?_⟩
  · rintro s ⟨z, hz, he⟩
    rw [mem_closedBall_zero_iff] at hz
    have hlt : ‖z‖ < 2 := hz.trans_lt (by norm_num)
    have h1 : 1 < ‖z‖ := (F.symm_mem_core_iff hlt.le).1 (he ▸ x.2.2) rfl
    exact hx ⟨s, he ▸ F.symm_mem_collar h1 hlt⟩
  · intro p hp
    by_contra h
    exact hy ⟨p, hp, by linarith [not_lt.1 h]⟩
  · rintro x' hx' ⟨s, hs⟩ hσ
    obtain ⟨h₀, h₁, h₂, h₄⟩ := F.mem_collar hs
    have hb := hw.norm_lt _ x'.1.2
    have hlt : pieceRadius (w x'.1) _
        ((F.gluingMap (w x'.1) hb x'.2 : ℂ) - _) < 3 / 2 :=
      hσ _ (F.gluingMap_mem_edge (w x'.1) hb hs).1
    rw [F.gluingMap_eq _ hb hs, add_sub_cancel_left, pieceRadius_toPiece hb s h₁] at hlt
    exact hx' s ⟨_, mem_closedBall_zero_iff.2 hlt.le, h₄⟩

/-- The projection is proper over the ball. -/
theorem isCompact_familyProj_preimage {K : Set (Fin d → ℂ)} (hK : IsCompact K)
    (hKb : K ⊆ unitBall d) : IsCompact (F.familyProj hw ⁻¹' K) := by
  have := C.compactSpace
  set K₁ : Set C.carrier := {x | ∀ s : Cut F.crit C.nodes,
    x ∉ (F.coord (.inl s)).symm '' ball 0 (3 / 2)}
  have hK₁ : IsClosed K₁ := by
    simp only [K₁, ofPred_forall]
    exact isClosed_iInter fun s => (F.isOpen_image_symm _ isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).isClosed_compl
  have hsub₁ : K₁ ⊆ F.core := by
    intro x hx hx'
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hx'
    exact hx s ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)), rfl⟩
  have hA : IsCompact ((Subtype.val ⁻¹' K : Set (unitBall d)) ×ˢ
      (Subtype.val ⁻¹' K₁ : Set F.core)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKb)).prod
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hK₁.isCompact (by simpa using hsub₁))
  set K₂ : Set ((Fin d → ℂ) × ℂ) := ⋃ p : Cut F.crit C.nodes,
    (fun x : (Fin d → ℂ) × ℂ => (x.1, F.shift p + x.2)) ''
    {x : (Fin d → ℂ) × ℂ |
      x.1 ∈ K ∧ x.2 ∈ pieceRoom (w x.1) p ∧ pieceRadius (w x.1) p x.2 ≤ 3 / 2}
  have hwc : ContinuousOn w K := fun b hb =>
    (hw.analyticAt b (hKb hb)).continuousAt.continuousWithinAt
  have hK₂ : IsCompact K₂ := isCompact_iUnion fun p => (isCompact_family_pieceRoom_le hK hwc
    (fun b hb => hw.norm_lt b (hKb hb)) (fun b hb => hw.smoothed b (hKb hb)) p).image (by fun_prop)
  have hemb : Topology.IsInducing fun y : F.familyPieces hw => ((y.1.1 : Fin d → ℂ), y.1.2) :=
    (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).comp
      Topology.IsInducing.subtypeVal
  have hsub₂ : K₂ ⊆ range fun y : F.familyPieces hw => ((y.1.1 : Fin d → ℂ), y.1.2) := by
    refine iUnion_subset fun p => ?_
    rintro _ ⟨⟨b, u⟩, ⟨hb, hu, hr⟩, rfl⟩
    exact ⟨⟨(⟨b, hKb hb⟩, F.shift p + u), shift_add_mem ⟨hu, hr.trans_lt (by norm_num)⟩⟩, rfl⟩
  have hB : IsCompact ((fun y : F.familyPieces hw => ((y.1.1 : Fin d → ℂ), y.1.2)) ⁻¹' K₂) :=
    hemb.isCompact_preimage' hK₂ hsub₂
  convert (hA.image (F.family hw).continuous_inl).union
    (hB.image (F.family hw).continuous_inr) using 1
  ext q
  constructor
  · intro hq
    obtain ⟨a | y, rfl⟩ := (F.family hw).surjective_proj q
    · have hq' : (a.1 : Fin d → ℂ) ∈ K := hq
      by_cases ha : (a.2 : C.carrier) ∈ K₁
      · exact Or.inl ⟨a, ⟨hq', ha⟩, rfl⟩
      · obtain ⟨s, z, hz, he⟩ : ∃ s : Cut F.crit C.nodes,
            (a.2 : C.carrier) ∈ (F.coord (.inl s)).symm '' ball 0 (3 / 2) := by
          by_contra h
          exact ha (not_exists.1 h)
        rw [mem_ball_zero_iff] at hz
        have h1 : 1 < ‖z‖ := (F.symm_mem_core_iff (hz.le.trans (by norm_num))).1 (he ▸ a.2.2) rfl
        have hs : (a.2 : C.carrier) ∈ F.collar s :=
          he ▸ F.symm_mem_collar h1 (hz.trans (by norm_num))
        have hb := hw.norm_lt _ a.1.2
        refine Or.inr ⟨F.familyMap hw a, ?_, (F.family hw).inr_σ ⟨s, hs⟩⟩
        refine mem_iUnion.2 ⟨pieceSource (w a.1) s,
          (_, (F.gluingMap (w a.1) hb a.2 : ℂ) - F.shift (pieceSource (w a.1) s)),
          ⟨hq', (F.gluingMap_mem_edge _ hb hs).1.1, ?_⟩, Prod.ext rfl (add_sub_cancel _ _)⟩
        rw [F.gluingMap_eq _ hb hs, add_sub_cancel_left, ← he,
          (F.coord_symm (hz.le.trans (by norm_num))).2, pieceRadius_toPiece hb s h1]
        exact hz.le
    · have hq' : (y.1.1 : Fin d → ℂ) ∈ K := by
        have := hq
        rwa [mem_preimage, show (F.family hw).proj (Sum.inr y) = (F.family hw).inr y from rfl,
          F.familyProj_inr] at this
      obtain ⟨p, hp⟩ := mem_iUnion.1 y.2
      by_cases hle : pieceRadius (w y.1.1) p (y.1.2 - F.shift p) ≤ 3 / 2
      · exact Or.inr ⟨y, mem_iUnion.2 ⟨p, (_, y.1.2 - F.shift p), ⟨hq', hp.1, hle⟩,
          Prod.ext rfl (add_sub_cancel _ _)⟩, rfl⟩
      · have he : y.1.2 - F.shift p ∈ F.edge (w y.1.1) p := ⟨hp, by linarith [not_le.1 hle]⟩
        refine Or.inl ⟨F.familyInv hw y, ⟨hq', fun s => ?_⟩,
          ((F.family hw).inr_of_mem ⟨p, he⟩).symm⟩
        have hb := hw.norm_lt _ y.1.1.2
        obtain ⟨-, -, e₃⟩ := to_fromPiece hb hp.1 he.2
        change (F.gluingInv (w y.1.1) hb ⟨y.1.2, y.2⟩ : C.carrier) ∉ _
        rw [F.gluingInv_eq (y := ⟨y.1.2, y.2⟩) _ hb he]
        rintro ⟨z, hz, hzs⟩
        rw [mem_ball_zero_iff] at hz
        obtain ⟨-, rfl⟩ :=
          F.eq_of_symm_eq (hz.le.trans (by norm_num)) (e₃.trans_le hp.2.le) hzs
        linarith
  · rintro (⟨a, ha, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ha.1
    · rw [mem_preimage, F.familyProj_inr]
      obtain ⟨p, x, hx, he⟩ := mem_iUnion.1 hy
      have h : x.1 = (y.1.1 : Fin d → ℂ) := congrArg Prod.fst he
      exact h ▸ hx.1

end CoverDiscs

end StableMappingClass.Moduli
