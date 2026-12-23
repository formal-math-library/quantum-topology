/-
The models of a model curve in coordinates that pass to the limit.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Points
import Mathlib.Analysis.Complex.AbsMax

/-!
# Model points

At a node the model of the second branch is absent when `t ≠ 0` and is a disc when `t = 0`.  In
the coordinate `t / u` on the neck for the second branch both cases are one formula, so for every
cut disc `s` the model point of coordinate `u` depends continuously on the parameters.

## Main definitions

* `modelDom w s`, `modelCoord w s`, `collarRoot w s`; `CoverDiscs.modelPoint`.

## Main results

* `CoverDiscs.modelPoint_collarRoot`: how the models are glued to the collars.
* `CoverDiscs.norm_le_of_collars`: the maximum modulus principle on the models.
* `eventually_mem_modelDom`, `tendsto_modelCoord_collarRoot`: the dependence on the parameters.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {c N n : ℕ} {w : Param c N n}

/-- The numbers allowed as coordinates in a model. -/
def modelRoom (w : Param c N n) : Cut c N → Set ℂ
  | .inl _ => univ
  | .inr (k, _) => {u | (w.2.1 k).2 = 0 ∨ u ≠ 0}

/-- The coordinates of the model points of a cut disc. -/
def modelDom (w : Param c N n) (s : Cut c N) : Set ℂ :=
  {u | u ∈ modelRoom w s ∧ pieceRadius w s u < 2}

/-- The numbers where the coordinates depend continuously on all parameters. -/
def modelCore (w : Param c N n) : Cut c N → Set ℂ
  | .inl j => modelDom w (.inl j)
  | .inr p => modelDom w (.inr p) \ {0}

open scoped Classical in
/-- The number in the piece glued at `s` of the model point of coordinate `u`. -/
def modelCoord (w : Param c N n) : Cut c N → ℂ → ℂ
  | .inl _, u => u
  | .inr (k, b), u => if b = true ∧ (w.2.1 k).2 ≠ 0 then (w.2.1 k).2 / u else u

/-- The coordinate of the model point glued to the point `z` of the collar at `s`. -/
def collarRoot (w : Param c N n) : Cut c N → ℂ → ℂ
  | .inl j, z => critRoot (-w.1 j) z
  | .inr (k, _), z => neckRoot (z - (w.2.1 k).1) (w.2.1 k).2

/-- Model points lie in the pieces, at the same radius. -/
theorem modelCoord_mem {s : Cut c N} {u : ℂ} (hu : u ∈ modelRoom w s) :
    modelCoord w s u ∈ pieceRoom w (pieceSource w s) ∧
      pieceRadius w (pieceSource w s) (modelCoord w s u) = pieceRadius w s u := by
  rcases s with j | ⟨k, b⟩
  · exact ⟨trivial, rfl⟩
  · by_cases ht : (w.2.1 k).2 = 0
    · simp [modelCoord, pieceSource, pieceRoom, pieceRadius, ht]
    · have hu0 : u ≠ 0 := hu.resolve_left ht
      rcases b with _ | _
      · simp [modelCoord, pieceSource, pieceRoom, pieceRadius, hu0]
      · simp [modelCoord, pieceSource, pieceRoom, pieceRadius, ht, hu0, div_div_cancel₀ ht,
          add_comm ((w.2.1 k).2 / u) u]

/-- The collar is glued by `toPiece`. -/
theorem modelCoord_collarRoot (s : Cut c N) (z : ℂ) :
    modelCoord w s (collarRoot w s z) = toPiece w s z := by
  rcases s with j | ⟨k, b⟩ <;> rfl

/-- The collar goes into the models, with its radius. -/
theorem collarRoot_mem (hw : ‖w‖ < 1 / 8) (s : Cut c N) {z : ℂ} (h₁ : 1 < ‖z‖) :
    collarRoot w s z ∈ modelRoom w s ∧ pieceRadius w s (collarRoot w s z) = ‖z‖ := by
  rcases s with j | ⟨k, b⟩
  · refine ⟨trivial, ?_⟩
    simp only [pieceRadius, collarRoot]
    rw [critRoot_sq (norm_crit_lt_sq hw j h₁), neg_add_cancel_right, norm_pow,
      Real.sqrt_sq (norm_nonneg z)]
  · have h := four_norm_lt_sub_sq hw k h₁
    refine ⟨Or.inr (neckRoot_ne_zero h), ?_⟩
    simp only [pieceRadius, collarRoot]
    rw [neckRoot_add_div h, sub_add_cancel]

/-- A piece that is its own source has the same points and coordinates. -/
theorem modelCoord_of_source {p : Cut c N} (hp : pieceSource w p = p) (u : ℂ) :
    modelCoord w p u = u := by
  rcases p with j | ⟨k, b⟩
  · rfl
  · simp only [pieceSource, Sum.inr.injEq, Prod.mk.injEq, true_and] at hp
    simp only [modelCoord, ite_eq_right_iff, and_imp]
    intro hb ht
    simp [hb, ht] at hp

/-- The points of a piece are model coordinates. -/
theorem pieceDom_subset_modelDom {p : Cut c N} : pieceDom w p ⊆ modelDom w p := by
  rcases p with j | ⟨k, b⟩
  · exact fun u hu => hu
  · exact fun u hu => ⟨hu.1.imp id And.left, hu.2⟩

/-- The radius is continuous in parameters and coordinate off the punctures. -/
theorem continuousAt_radius (w : Param c N n) {s : Cut c N} {u : ℂ} (hu : u ∈ modelCore w s) :
    ContinuousAt (fun q : Param c N n × ℂ => pieceRadius q.1 s q.2) (w, u) := by
  rcases s with j | ⟨k, b⟩
  · simp only [pieceRadius]
    fun_prop
  · have hu0 : u ≠ 0 := hu.2
    simp only [pieceRadius]
    fun_prop (disch := exact hu0)

/-- The parts used in the limit are open. -/
theorem isOpen_modelCore (w : Param c N n) (s : Cut c N) : IsOpen (modelCore w s) := by
  refine isOpen_iff_mem_nhds.2 fun u hu => ?_
  have h := (continuousAt_radius w hu).comp (f := fun v : ℂ => (w, v)) (x := u)
    (Continuous.prodMk_right w).continuousAt
  rcases s with j | ⟨k, b⟩
  · filter_upwards [h.eventually_lt continuousAt_const hu.2] with v hv
    exact ⟨trivial, hv⟩
  · filter_upwards [h.eventually_lt continuousAt_const hu.1.2, eventually_ne_nhds hu.2]
      with v hv hv0
    exact ⟨⟨Or.inr hv0, hv⟩, hv0⟩

/-- Near a compact set of coordinates off the punctures nearby parameters have model points of
radius bounded away from `2`. -/
theorem eventually_mem_modelDom {w₀ : Param c N n} {s : Cut c N} {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ modelCore w₀ s) {σ : ℝ} (hσ : ∀ u ∈ K, pieceRadius w₀ s u < σ) (hσ2 : σ ≤ 2) :
    ∀ᶠ w in 𝓝 w₀, ∀ u ∈ K, u ∈ modelCore w s ∧ pieceRadius w s u < σ := by
  refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
  have h := (continuousAt_radius w₀ (hKs hu)).eventually_lt continuousAt_const (hσ u hu)
  rcases s with j | ⟨k, b⟩
  · filter_upwards [h] with q hq
    exact ⟨⟨trivial, hq.trans_le hσ2⟩, hq⟩
  · filter_upwards [h, continuousAt_snd.eventually_ne (hKs hu).2] with q hq hq0
    exact ⟨⟨⟨Or.inr hq0, hq.trans_le hσ2⟩, hq0⟩, hq⟩

/-- The gluing is continuous in the parameters, also when a node is smoothed in the limit, in the
coordinates of the side that stays. -/
theorem tendsto_modelCoord_collarRoot {α : Type*} {l : Filter α} {v : α → Param c N n}
    {w₀ : Param c N n} (hlim : Tendsto v l (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1 / 8) (s : Cut c N) {z : ℂ}
    (hz : 1 < ‖z‖) :
    Tendsto (fun a => collarRoot (v a) s z) l (𝓝 (collarRoot w₀ s z)) := by
  rcases s with j | ⟨k, b⟩
  · have h := (analyticAt_critRoot (norm_crit_lt_sq hw₀ j hz)).continuousAt
    exact (h.comp (f := fun w : Param c N n => (-w.1 j, z)) (x := w₀)
      (by fun_prop)).tendsto.comp hlim
  · have h := (analyticAt_neckRoot (four_norm_lt_sub_sq hw₀ k hz)).continuousAt
    exact (h.comp (f := fun w : Param c N n => (z - (w.2.1 k).1, (w.2.1 k).2)) (x := w₀)
      (by fun_prop)).tendsto.comp hlim

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) (w : Param F.crit C.nodes n)
  (hw : ‖w‖ < 1 / 8)

open scoped Classical in
/-- The model point of coordinate `u` at a cut disc. -/
def modelPoint (s : Cut F.crit C.nodes) (u : ℂ) : F.Carrier w hw :=
  F.ofPiece w hw (if h : F.shift (pieceSource w s) + modelCoord w s u ∈ F.pieces w then ⟨_, h⟩
    else F.somePiece w hw)

variable {F w hw}

/-- A model point is the point of the pieces at its number. -/
theorem modelPoint_eq {s : Cut F.crit C.nodes} {u : ℂ} {y : F.pieces w}
    (h : (y : ℂ) = F.shift (pieceSource w s) + modelCoord w s u) :
    F.modelPoint w hw s u = F.ofPiece w hw y := by
  have hmem : F.shift (pieceSource w s) + modelCoord w s u ∈ F.pieces w := h ▸ y.2
  rw [modelPoint, dif_pos hmem]
  exact congrArg _ (Subtype.ext h.symm)

/-- The number of a model point lies in the pieces. -/
theorem modelPoint_mem {s : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ modelDom w s) :
    F.shift (pieceSource w s) + modelCoord w s u ∈ F.pieces w :=
  shift_add_mem ⟨(modelCoord_mem hu.1).1, (modelCoord_mem hu.1).2.trans_lt hu.2⟩

/-- The models are glued to the collars by the roots. -/
theorem modelPoint_collarRoot (s : Cut F.crit C.nodes) {z : ℂ} (h₁ : 1 < ‖z‖) (h₂ : ‖z‖ < 2)
    {x : F.core} (hx : (x : C.carrier) = (F.coord (.inl s)).symm z) :
    F.modelPoint w hw s (collarRoot w s z) = F.ofCore w hw x := by
  have hs : (x : C.carrier) ∈ F.collar s := hx ▸ F.symm_mem_collar h₁ h₂
  rw [(F.ofCore_eq_ofPiece w hw).2 ⟨⟨s, hs⟩, rfl⟩]
  refine modelPoint_eq ?_
  rw [F.gluingMap_eq w hw hs, modelCoord_collarRoot, hx, (F.coord_symm h₂.le).2]

/-- Outside radius `1` a model point is a point of a collar, of the same radius. -/
theorem exists_collar {s : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ modelDom w s)
    (hr : 1 < pieceRadius w s u) :
    ∃ (s' : Cut F.crit C.nodes) (z : ℂ) (x : F.core), ‖z‖ = pieceRadius w s u ∧
      (x : C.carrier) = (F.coord (.inl s')).symm z ∧
      F.ofCore w hw x = F.modelPoint w hw s u := by
  obtain ⟨hm, hrad⟩ := modelCoord_mem hu.1
  obtain ⟨e₁, e₂, e₃⟩ := to_fromPiece hw hm (hrad.symm ▸ hr)
  set z := fromPiece w (pieceSource w s) (modelCoord w s u)
  set s' := fromSide w (pieceSource w s) (modelCoord w s u)
  rw [hrad] at e₃
  have h₁ : 1 < ‖z‖ := e₃.symm ▸ hr
  have h₂ : ‖z‖ < 2 := e₃.trans_lt hu.2
  refine ⟨s', z, ⟨_, F.collar_subset_core s' (F.symm_mem_collar h₁ h₂)⟩, e₃, rfl, ?_⟩
  rw [← modelPoint_collarRoot s' h₁ h₂ rfl]
  exact (modelPoint_eq (y := ⟨_, modelPoint_mem hu⟩) (by
    rw [modelCoord_collarRoot, e₁, e₂])).trans (modelPoint_eq rfl).symm

/-- The model points depend holomorphically on the coordinate. -/
theorem mdifferentiableAt_modelPoint {s : Cut F.crit C.nodes} {u : ℂ}
    (hu : ∀ᶠ v in 𝓝 u, v ∈ modelDom w s) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.modelPoint w hw s) u := by
  classical
  set φ : ℂ → ℂ := fun v => F.shift (pieceSource w s) + modelCoord w s v
  have hφ : AnalyticAt ℂ φ u := by
    refine analyticAt_const.add ?_
    rcases s with j | ⟨k, b⟩
    · exact analyticAt_id
    · by_cases hb : b = true ∧ (w.2.1 k).2 ≠ 0
      · exact (analyticAt_const.div analyticAt_id (hu.self_of_nhds.1.resolve_left hb.2)).congr
          (Eventually.of_forall fun v => (if_pos hb).symm)
      · exact analyticAt_id.congr (Eventually.of_forall fun v => (if_neg hb).symm)
  have hmem : ∀ᶠ v in 𝓝 u, φ v ∈ F.pieces w := hu.mono fun v hv => modelPoint_mem hv
  set ψ : ℂ → F.pieces w := fun v => if h : φ v ∈ F.pieces w then ⟨φ v, h⟩ else F.somePiece w hw
  have hψ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ u := by
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    refine hφ.contDiffAt.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with v hv
    simp only [ψ, comp_apply, dif_pos hv]
  exact ((((F.isLocalDiffeomorph_ofCore_ofPiece w hw).2 (ψ u)).contMDiffAt).comp u
    hψ).mdifferentiableAt (by simp)

/-- A point of the core off the closed cut discs is no model point. -/
theorem ofCore_ne_modelPoint {x : F.core}
    (hx : ∀ s : Cut F.crit C.nodes, (x : C.carrier) ∉ (F.coord (.inl s)).symm '' closedBall 0 2)
    (s : Cut F.crit C.nodes) (u : ℂ) : F.ofCore w hw x ≠ F.modelPoint w hw s u := fun h => by
  obtain ⟨⟨s', z, hz, he⟩, -⟩ := (F.ofCore_eq_ofPiece w hw).1 h
  exact hx s' ⟨z, ball_subset_closedBall hz.1, he⟩

/-- At a node that is not smoothed the coordinate `0` gives the distinguished point. -/
theorem modelPoint_zero {k : Fin C.nodes} (hk : (w.2.1 k).2 = 0) (b : Bool) :
    F.modelPoint w hw (.inr (k, b)) 0 = F.specialPoint w hw (.inr (k, b)) := by
  refine modelPoint_eq ?_
  rcases b with _ | _ <;> simp [specialPiece, specialValue, modelCoord, halfPow, hk]

/-- **The maximum modulus principle on the models.**  A function holomorphic at all model points
and bounded on the collar images of the radii from `3/2` to `ρ` has the same bound at all model
points of radius at most `ρ`. -/
theorem norm_le_of_collars {Φ : F.Carrier w hw → ℂ}
    (hΦ : ∀ (s : Cut F.crit C.nodes) (u : ℂ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ (F.modelPoint w hw s u))
    {ρ M : ℝ} (hρ : 3 / 2 ≤ ρ)
    (hM : ∀ (s : Cut F.crit C.nodes) (z : ℂ) (x : F.core), 3 / 2 ≤ ‖z‖ → ‖z‖ ≤ ρ →
      (x : C.carrier) = (F.coord (.inl s)).symm z → ‖Φ (F.ofCore w hw x)‖ ≤ M)
    {s : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ modelDom w s) (hur : pieceRadius w s u ≤ ρ) :
    ‖Φ (F.modelPoint w hw s u)‖ ≤ M := by
  have houter : ∀ (s : Cut F.crit C.nodes), ∀ u ∈ modelDom w s, 3 / 2 ≤ pieceRadius w s u →
      pieceRadius w s u ≤ ρ → ‖Φ (F.modelPoint w hw s u)‖ ≤ M := by
    intro s u hu h₁ h₂
    obtain ⟨s', z, x, hz, hx, he⟩ := exists_collar (hw := hw) hu (by linarith)
    exact he ▸ hM s' z x (hz.symm ▸ h₁) (hz.symm ▸ h₂) hx
  rcases le_or_gt (3 / 2) (pieceRadius w s u) with h | h
  · exact houter s u hu h hur
  -- read the point in its piece
  set q := pieceSource w s
  set v := modelCoord w s u
  obtain ⟨hm, hrad⟩ := modelCoord_mem hu.1
  have hv : v ∈ pieceDom w q := ⟨hm, hrad.trans_lt hu.2⟩
  have hq : pieceSource w q = q := F.pieceSource_self w ⟨_, hv⟩
  have hgv : F.modelPoint w hw s u = F.modelPoint w hw q v :=
    (modelPoint_eq (y := ⟨_, modelPoint_mem hu⟩) rfl).trans (modelPoint_eq (by
      rw [hq, modelCoord_of_source hq])).symm
  rw [hgv]
  set T := {v | v ∈ pieceRoom w q ∧ pieceRadius w q v ≤ 3 / 2}
  set W := {v | v ∈ pieceDom w q ∧ pieceRadius w q v < 3 / 2}
  have hWT : closure W ⊆ T :=
    closure_minimal (fun v hv => ⟨hv.1.1, hv.2.le⟩) (isCompact_pieceRoom_le hw q).isClosed
  have hTD : T ⊆ pieceDom w q := fun v hv => ⟨hv.1, hv.2.trans_lt (by norm_num)⟩
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun v hv => ?_
    have hc := (continuousAt_pieceRadius (w := fun _ : ℂ => w) (b := 0) analyticAt_const
      (Eventually.of_forall fun _ _ => Iff.rfl) q hv.1.1).comp
      (f := fun v : ℂ => ((0 : ℂ), v)) (x := v) (Continuous.prodMk_right 0).continuousAt
    filter_upwards [(isOpen_pieceDom w q).mem_nhds hv.1,
      hc.eventually_lt continuousAt_const hv.2] with v' h₁ h₂
    exact ⟨h₁, h₂⟩
  have hd : ∀ v ∈ pieceDom w q, DifferentiableAt ℂ (fun v => Φ (F.modelPoint w hw q v)) v :=
    fun v hv => mdifferentiableAt_iff_differentiableAt.1 ((hΦ q v).comp v
      (mdifferentiableAt_modelPoint (((isOpen_pieceDom w q).eventually_mem hv).mono
        fun _ h => pieceDom_subset_modelDom h)))
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := W)
    (f := fun v => Φ (F.modelPoint w hw q v)) ?_ ?_ (fun v hv => ?_)
    (subset_closure ⟨hv, hrad.trans_lt h⟩)
  · exact (isBounded_ball (x := (0 : ℂ)) (r := 3)).subset fun v hv =>
      mem_ball_zero_iff.2 (norm_lt_three hw (hv.1.2))
  · exact ⟨fun v hv => (hd v hv.1).differentiableWithinAt, fun v hv =>
      (hd v (hTD (hWT hv))).continuousAt.continuousWithinAt⟩
  · have hvT := hWT hv.1
    have heq : pieceRadius w q v = 3 / 2 := by
      refine le_antisymm hvT.2 (not_lt.1 fun hlt => hv.2 ?_)
      rw [hWo.interior_eq]
      exact ⟨hTD hvT, hlt⟩
    exact houter q v (pieceDom_subset_modelDom (hTD hvT)) heq.ge (heq.trans_le hρ)

end CoverDiscs

end StableMappingClass.Moduli
