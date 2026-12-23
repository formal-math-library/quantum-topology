/-
Limits of functions on a varying model curve.
-/
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit.Averages
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit.ModelPoint
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing
import Mathlib.Analysis.Complex.MeanValue

/-!
# Holomorphic functions on a family of model curves

For parameters tending to `w₀` and points tending to points of the core off the discs, functions
that are holomorphic off these points and stay bounded on the compact subsets of the core away
from the limiting points converge along every finer ultrafilter to such a function of the curve at
`w₀`, also on the models.  When a node is smoothed in the family the means on the two sides of the
neck are equal, so the limit has equal values at the two branches.

## Main definitions

* `CoverDiscs.IsHolomorphicFamily`: the families.
* `CoverDiscs.limitFun`: the limit.

## Main results

* `CoverDiscs.IsHolomorphicFamily.mdifferentiableAt_limitFun`,
  `CoverDiscs.IsHolomorphicFamily.limitFun_node`: it is a function of the same kind.
* `CoverDiscs.IsHolomorphicFamily.tendstoUniformlyOn_limitFun`,
  `CoverDiscs.IsHolomorphicFamily.tendstoUniformlyOn_limitFun_modelPoint`: convergence.
-/

open Set Metric Filter Topology Function TopologicalSpace Real Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
variable {α ι : Type*} {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {p : α → ι → F.core} {p₀ : ι → F.core} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
  {w₀ : Param F.crit C.nodes n}

/-- The parameters tend to `w₀` and the points `p` to points of the core off the closed discs; the
functions are holomorphic off the points `p` and have equal values at the nodes that are not
smoothed, and they are bounded on each compact subset of the core away from the limiting points. -/
structure IsHolomorphicFamily (l : Filter α) (w₀ : Param F.crit C.nodes n)
    (hw : ∀ a, ‖w a‖ < 1 / 8) (p : α → ι → F.core) (p₀ : ι → F.core)
    (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) : Prop where
  tendsto : Tendsto w l (𝓝 w₀)
  tendsto_pole : ∀ j, Tendsto (fun a => p a j) l (𝓝 (p₀ j))
  notMem_disc : ∀ (j : ι) (s : Cut F.crit C.nodes),
    (p₀ j : C.carrier) ∉ (F.coord (.inl s)).symm '' closedBall 0 2
  mdifferentiableAt : ∀ᶠ a in l, ∀ P, (∀ j, F.ofCore (w a) (hw a) (p a j) ≠ P) →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Φ a) P
  node_eq : ∀ᶠ a in l, ∀ k, Φ a (F.node (w a) (hw a) k).1 = Φ a (F.node (w a) (hw a) k).2
  bounded : ∀ K : Set F.core, IsCompact K → (∀ j, p₀ j ∉ K) →
    ∃ M, ∀ᶠ a in l, ∀ x ∈ K, ‖Φ a (F.ofCore (w a) (hw a) x)‖ ≤ M

/-- The value on the core, as a function on the curve. -/
def familyValue (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) (a : α) : C.carrier → ℂ :=
  Function.extend Subtype.val (fun x : F.core => Φ a (F.ofCore (w a) (hw a) x)) 0

/-- On the core it is the value there. -/
theorem familyValue_apply (a : α) (x : F.core) :
    familyValue Φ a x = Φ a (F.ofCore (w a) (hw a) x) :=
  Subtype.val_injective.extend_apply _ _ x

section Core

variable {v : Param F.crit C.nodes n} {hv : ‖v‖ < 1 / 8}

/-- A function on a model curve is holomorphic at a point of the core when it is so read on the
curve. -/
theorem mdifferentiableAt_ofCore {G : F.Carrier v hv → ℂ} {gf : C.carrier → ℂ} {x : F.core}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) gf x)
    (he : ∀ᶠ y : F.core in 𝓝 x, G (F.ofCore v hv y) = gf y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (F.ofCore v hv x) := by
  have hc := (F.isLocalDiffeomorph_ofCore_ofPiece v hv).1 x
  have h2 : hc.localInverse (F.ofCore v hv x) = x :=
    hc.localInverse_left_inv hc.localInverse_mem_target
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : F.core => gf y) x :=
    hg.comp x ((contMDiff_subtype_val (n := ω) x).mdifferentiableAt (by simp))
  refine ((h2.symm ▸ h1).comp (F.ofCore v hv x)
    (hc.localInverse_contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  have h3 : Tendsto hc.localInverse (𝓝 (F.ofCore v hv x)) (𝓝 x) := by
    have := hc.localInverse_contMDiffAt.continuousAt
    rwa [ContinuousAt, h2] at this
  filter_upwards [hc.localInverse_eventuallyEq_right, h3.eventually he] with y hy hy'
  simp only [comp_apply]
  rw [← hy', show F.ofCore v hv (hc.localInverse y) = y from hy]

/-- A function of a model curve read on the core is holomorphic where it is. -/
theorem mdifferentiableAt_extend {G : F.Carrier v hv → ℂ} {x : F.core}
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (F.ofCore v hv x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (Function.extend Subtype.val (fun y : F.core => G (F.ofCore v hv y)) 0) (x : C.carrier) := by
  classical
  set ψ : C.carrier → F.core := fun y => if h : y ∈ F.core then ⟨y, h⟩ else x
  have hmem : ∀ᶠ y in 𝓝 (x : C.carrier), y ∈ F.core := F.core.isOpen.mem_nhds x.2
  have hψ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ (x : C.carrier) := by
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    simp only [ψ, comp_apply, dif_pos hy, id]
  have hψx : ψ x = x := dif_pos x.2
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ F.ofCore v hv) (ψ x) := by
    rw [hψx]
    exact hG.comp x (((F.isLocalDiffeomorph_ofCore_ofPiece v hv).1 x).mdifferentiableAt (by simp))
  refine (h1.comp (x : C.carrier) (hψ.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with y hy
  simp only [ψ, comp_apply, dif_pos hy]
  exact Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩

/-- A coordinate of the curve at a point of the core is one of every model curve. -/
theorem exists_coreChart (x : F.core) {e : OpenPartialHomeomorph C.carrier ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) (hx : (x : C.carrier) ∈ e.source)
    (v : Param F.crit C.nodes n) (hv : ‖v‖ < 1 / 8) :
    ∃ E : OpenPartialHomeomorph (F.Carrier v hv) ℂ,
      E ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (F.Carrier v hv) ∧
      ∀ y : F.core, (y : C.carrier) ∈ e.source →
        F.ofCore v hv y ∈ E.source ∧ E (F.ofCore v hv y) = e y := by
  have := F.riemannSurface_carrier v hv
  have : Nonempty F.core := ⟨x⟩
  set S := F.ofCore v hv '' {y : F.core | (y : C.carrier) ∈ e.source}
  set u : F.Carrier v hv → ℂ := fun P => e (invFun (F.ofCore v hv) P : F.core)
  have hinv : ∀ y : F.core, invFun (F.ofCore v hv) (F.ofCore v hv y) = y :=
    leftInverse_invFun (F.model v hv).inl_injective
  have hS : IsOpen S := (F.model v hv).isOpenEmbedding_inl.isOpenMap _
    (e.open_source.preimage continuous_subtype_val)
  have hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u S := by
    rintro _ ⟨y, hy, rfl⟩
    refine (mdifferentiableAt_ofCore (gf := e) ((contMDiffAt_of_mem_maximalAtlas (n := ω) he
      hy).mdifferentiableAt (by simp)) ?_).mdifferentiableWithinAt
    exact Eventually.of_forall fun z => by simp only [u, hinv]
  obtain ⟨E, hE, hsrc, -, heq⟩ := Necks.exists_chart_of_injOn hS hu (by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    simp only [u, hinv] at h
    rw [Subtype.ext (e.injOn hy hy' h)]) ⟨_, mem_image_of_mem _ hx⟩
  exact ⟨E, hE, fun y hy => ⟨hsrc ▸ mem_image_of_mem _ hy, by rw [heq]; simp only [u, hinv]⟩⟩

end Core

section Limits

variable {u : Ultrafilter α}

/-- The limit on the models off the punctures. -/
def modelLim (u : Ultrafilter α) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) (s : Cut F.crit C.nodes)
    (z : ℂ) : ℂ :=
  limUnder (u : Filter α) fun a => Φ a (F.modelPoint (w a) (hw a) s z)

/-- The limit on the core. -/
def coreLim (u : Ultrafilter α) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) (x : C.carrier) : ℂ :=
  limUnder (u : Filter α) fun a => familyValue Φ a x

open scoped Classical in
/-- The limit on a model, extended over the point of a node that is not smoothed. -/
def pieceLim (u : Ultrafilter α) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ)
    (w₀ : Param F.crit C.nodes n) : Cut F.crit C.nodes → ℂ → ℂ
  | .inl j => modelLim u Φ (.inl j)
  | .inr (k, b) =>
    if (w₀.2.1 k).2 = 0 then update (modelLim u Φ (.inr (k, b))) 0
      (limUnder (𝓝[≠] 0) (modelLim u Φ (.inr (k, b))))
    else modelLim u Φ (.inr (k, b))

/-- Off the punctures the extended limit is the limit. -/
theorem pieceLim_eq {s : Cut F.crit C.nodes} {z : ℂ} (hz : z ∈ modelCore w₀ s) :
    pieceLim u Φ w₀ s z = modelLim u Φ s z := by
  rcases s with j | ⟨k, b⟩
  · rfl
  · simp only [pieceLim]
    split_ifs
    exacts [update_of_ne hz.2 _ _, rfl]

open scoped Classical in
/-- The limit as a function on the limiting model curve. -/
def limitFun (u : Ultrafilter α) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ)
    (w₀ : Param F.crit C.nodes n) (hw₀ : ‖w₀‖ < 1 / 8) (p₀ : ι → F.core) :
    F.Carrier w₀ hw₀ → ℂ :=
  (F.model w₀ hw₀).desc (fun x => if x ∈ range p₀ then 0 else coreLim u Φ x) fun y =>
    if hy : ∃ q, (y : ℂ) - F.shift q ∈ pieceDom w₀ q then
      pieceLim u Φ w₀ hy.choose ((y : ℂ) - F.shift hy.choose)
    else 0

open scoped Classical in
/-- The limit on the core. -/
theorem limitFun_ofCore (hw₀ : ‖w₀‖ < 1 / 8) (x : F.core) :
    limitFun u Φ w₀ hw₀ p₀ (F.ofCore w₀ hw₀ x) = if x ∈ range p₀ then 0 else coreLim u Φ x :=
  rfl

end Limits

namespace IsHolomorphicFamily

variable [Finite ι] {u : Ultrafilter α}

/-- Eventually the poles avoid a compact set away from the limiting poles. -/
theorem eventually_notMem {l : Filter α} (h : IsHolomorphicFamily l w₀ hw p p₀ Φ) {K : Set F.core}
    (hK : IsCompact K) (hK₀ : ∀ j, p₀ j ∉ K) : ∀ᶠ a in l, ∀ j, p a j ∉ K :=
  eventually_all.2 fun j =>
    (h.tendsto_pole j).eventually (hK.isClosed.isOpen_compl.mem_nhds (hK₀ j))

/-- Eventually the functions are holomorphic at every model point. -/
theorem eventually_model {l : Filter α} (h : IsHolomorphicFamily l w₀ hw p p₀ Φ) :
    ∀ᶠ a in l, ∀ (s : Cut F.crit C.nodes) (z : ℂ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Φ a) (F.modelPoint (w a) (hw a) s z) := by
  have hcl : IsClosed (⋃ s : Cut F.crit C.nodes, (F.coord (.inl s)).symm '' closedBall 0 2) :=
    isClosed_iUnion_of_finite fun s => (F.isCompact_closedDisc _ le_rfl).isClosed
  have hev : ∀ᶠ a in l, ∀ j, ∀ s : Cut F.crit C.nodes,
      (p a j : C.carrier) ∉ (F.coord (.inl s)).symm '' closedBall 0 2 := by
    refine eventually_all.2 fun j => ((continuous_subtype_val.tendsto _).comp
      (h.tendsto_pole j)).eventually (p := fun x : C.carrier => ∀ s : Cut F.crit C.nodes,
        x ∉ (F.coord (.inl s)).symm '' closedBall 0 2) ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds
      (show (p₀ j : C.carrier) ∈ _ from fun hx => by
        obtain ⟨s, hs⟩ := mem_iUnion.1 hx
        exact h.notMem_disc j s hs)] with x hx s hs
    exact hx (mem_iUnion.2 ⟨s, hs⟩)
  filter_upwards [h.mdifferentiableAt, hev] with a ha hp s z
  exact ha _ fun j => ofCore_ne_modelPoint (hp j) s z

/-- On the models the functions are bounded up to every radius below `2`. -/
theorem exists_model_bound {l : Filter α} (h : IsHolomorphicFamily l w₀ hw p p₀ Φ) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) (hρ2 : ρ < 2) :
    ∃ M, ∀ᶠ a in l, ∀ (s : Cut F.crit C.nodes), ∀ z ∈ modelDom (w a) s,
      pieceRadius (w a) s z ≤ ρ → ‖Φ a (F.modelPoint (w a) (hw a) s z)‖ ≤ M := by
  set A : Set ℂ := closedBall 0 ρ \ ball 0 (3 / 2)
  have hA : IsCompact A := (isCompact_closedBall 0 ρ).diff isOpen_ball
  set K : Set F.core :=
    Subtype.val ⁻¹' ⋃ s : Cut F.crit C.nodes, (F.coord (.inl s)).symm '' A
  have hA2 : ∀ z ∈ A, ‖z‖ ≤ 2 ∧ 1 < ‖z‖ := fun z hz => by
    simp only [A, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨by linarith, by linarith⟩
  have hsub : (⋃ s : Cut F.crit C.nodes, (F.coord (.inl s)).symm '' A) ⊆
      (F.core : Set C.carrier) := by
    refine iUnion_subset fun s => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (F.symm_mem_core_iff (hA2 z hz).1).2 fun _ => (hA2 z hz).2
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_iUnion fun s => hA.image_of_continuousOn ((F.coord _).continuousOn_symm.mono
      fun z hz => F.closedBall_subset _ (mem_closedBall_zero_iff.2 (hA2 z hz).1)))
    (by simpa using hsub)
  obtain ⟨M, hM⟩ := h.bounded K hK fun j hj => by
    obtain ⟨s, z, hz, he⟩ := mem_iUnion.1 hj
    exact h.notMem_disc j s ⟨z, mem_closedBall_zero_iff.2 (hA2 z hz).1, he⟩
  refine ⟨M, ?_⟩
  filter_upwards [hM, h.eventually_model] with a ha hd s z hz hr
  exact norm_le_of_collars hd hρ (fun s' v x h₁ h₂ hx => ha x (mem_iUnion.2 ⟨s', v,
    ⟨mem_closedBall_zero_iff.2 h₂, by simpa using h₁⟩, hx.symm⟩)) hz hr

/-- On the models the functions converge, off the punctures, to a holomorphic limit. -/
theorem tendstoUniformlyOn_modelLim (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    (s : Cut F.crit C.nodes) :
    DifferentiableOn ℂ (modelLim u Φ s) (modelCore w₀ s) ∧
      ∀ K ⊆ modelCore w₀ s, IsCompact K → TendstoUniformlyOn
        (fun a z => Φ a (F.modelPoint (w a) (hw a) s z)) (modelLim u Φ s) (u : Filter α) K := by
  refine differentiableOn_limUnder_of_bounded u (isOpen_modelCore w₀ s) fun c hc => ?_
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 ((isOpen_modelCore w₀ s).mem_nhds hc)
  have hcont : ContinuousOn (pieceRadius w₀ s) (closedBall c r) := fun z hz =>
    ((continuousAt_radius w₀ (hrsub hz)).comp (f := fun v : ℂ => (w₀, v)) (x := z)
      (Continuous.prodMk_right w₀).continuousAt).continuousWithinAt
  obtain ⟨z₁, hz₁, hmax⟩ :=
    (isCompact_closedBall c r).exists_isMaxOn (nonempty_closedBall.2 hr.le) hcont
  have hlt : pieceRadius w₀ s z₁ < 2 := by
    rcases s with j | ⟨k, b⟩
    exacts [(hrsub hz₁).2, (hrsub hz₁).1.2]
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_between (max_lt hlt (by norm_num : (3 / 2 : ℝ) < 2))
  obtain ⟨M, hM⟩ := h.exists_model_bound (le_of_lt ((le_max_right _ _).trans_lt hσ₁)) hσ₂
  refine ⟨r, hr, M, ?_⟩
  filter_upwards [hM, h.eventually_model, h.tendsto.eventually (eventually_mem_modelDom
    (isCompact_closedBall c r) hrsub
    (fun z hz => (hmax hz).trans_lt ((le_max_left _ _).trans_lt hσ₁)) hσ₂.le)] with a ha hd hmem
  have hdom : ∀ z ∈ closedBall c r, z ∈ modelDom (w a) s := fun z hz => by
    rcases s with j | ⟨k, b⟩
    exacts [(hmem z hz).1, (hmem z hz).1.1]
  refine ⟨fun z hz => (mdifferentiableAt_iff_differentiableAt.1 ((hd s z).comp z
    (mdifferentiableAt_modelPoint ?_))).differentiableWithinAt,
    fun z hz => ha s z (hdom z (ball_subset_closedBall hz))
      (hmem z (ball_subset_closedBall hz)).2.le⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with v hv using hdom v (ball_subset_closedBall hv)

/-- Model values at points tending to a point off the punctures tend to the limit there. -/
theorem tendsto_modelValue (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {s : Cut F.crit C.nodes} {z₀ : ℂ} (hz₀ : z₀ ∈ modelCore w₀ s) {z : α → ℂ}
    (hz : Tendsto z (u : Filter α) (𝓝 z₀)) :
    Tendsto (fun a => Φ a (F.modelPoint (w a) (hw a) s (z a))) (u : Filter α)
      (𝓝 (modelLim u Φ s z₀)) := by
  obtain ⟨hd, hlim⟩ := h.tendstoUniformlyOn_modelLim s
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 ((isOpen_modelCore w₀ s).mem_nhds hz₀)
  exact (hlim _ hrsub (isCompact_closedBall z₀ r)).tendsto_comp
    ((hd.continuousOn.mono hrsub).continuousWithinAt (mem_closedBall_self hr.le))
    (tendsto_nhdsWithin_iff.2 ⟨hz, hz (closedBall_mem_nhds z₀ hr)⟩)

/-- On the core the functions converge near each point away from the limiting poles to a
holomorphic limit. -/
theorem exists_nhds_coreLim (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ) {x : F.core}
    (hx : ∀ j, p₀ j ≠ x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coreLim u Φ) (x : C.carrier) ∧
      ∃ V ∈ 𝓝 x, TendstoUniformlyOn (fun a (y : F.core) => Φ a (F.ofCore (w a) (hw a) y))
        (fun y => coreLim u Φ y) (u : Filter α) V := by
  set e := chartAt ℂ (x : C.carrier) with he
  have hxe : (x : C.carrier) ∈ e.source := mem_chart_source ℂ _
  have hU : IsOpen (e.source ∩ ((F.core : Set C.carrier) \ range fun j => (p₀ j : C.carrier))) :=
    e.open_source.inter (F.core.isOpen.sdiff (finite_range _).isClosed)
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
    ((e.isOpen_image_of_subset_source hU inter_subset_left).mem_nhds
      ⟨(x : C.carrier), ⟨hxe, x.2, fun ⟨j, hj⟩ => hx j (Subtype.ext hj)⟩, rfl⟩)
  have hsymm : ∀ z ∈ closedBall (e x) r, z ∈ e.target ∧ e.symm z ∈ F.core ∧
      ∀ j, (p₀ j : C.carrier) ≠ e.symm z := fun z hz => by
    obtain ⟨y, ⟨hye, hyc, hyp⟩, rfl⟩ := hrsub hz
    rw [e.left_inv hye]
    exact ⟨e.map_source hye, hyc, fun j hj => hyp ⟨j, hj⟩⟩
  set K : Set F.core := Subtype.val ⁻¹' (e.symm '' closedBall (e x) r)
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hsymm z hz).1))
    (by simpa using image_subset_iff.2 fun z hz => (hsymm z hz).2.1)
  have hK₀ : ∀ j, p₀ j ∉ K := fun j ⟨z, hz, hzj⟩ => (hsymm z hz).2.2 j hzj.symm
  obtain ⟨M, hM⟩ := h.bounded K hK hK₀
  have hbd : ∀ᶠ a in (u : Filter α), DifferentiableOn ℂ (fun z => familyValue Φ a (e.symm z))
      (ball (e x) r) ∧ ∀ z ∈ ball (e x) r, ‖familyValue Φ a (e.symm z)‖ ≤ M := by
    filter_upwards [hM, h.mdifferentiableAt, h.eventually_notMem hK hK₀] with a ha hmem hp
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨hzt, hzc, -⟩ := hsymm z (ball_subset_closedBall hz)
      have hd := mdifferentiableAt_extend (G := Φ a) (x := ⟨_, hzc⟩)
        (hmem _ fun j hj => hp j ⟨z, ball_subset_closedBall hz, by
          rw [(F.model (w a) (hw a)).inl_injective hj]⟩)
      exact (mdifferentiableAt_iff_differentiableAt.1 (hd.comp z
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
          (n := ω) (x : C.carrier))).mdifferentiableOn (by simp) z hzt
          |>.mdifferentiableAt (e.open_target.mem_nhds hzt)))).differentiableWithinAt
    · obtain ⟨hzt, hzc, -⟩ := hsymm z (ball_subset_closedBall hz)
      rw [familyValue_apply (x := ⟨_, hzc⟩)]
      exact ha _ ⟨z, ball_subset_closedBall hz, rfl⟩
  obtain ⟨hd, hlim⟩ := differentiableOn_limUnder_of_bounded u (D := ball (e x) r) isOpen_ball
    fun c hc => ⟨r - dist c (e x), sub_pos.2 hc, M, hbd.mono fun a ha =>
      ⟨ha.1.mono (ball_subset (by simp)), fun z hz => ha.2 z (ball_subset (by simp) hz)⟩⟩
  have hV : e.source ∩ e ⁻¹' closedBall (e x) (r / 2) ∈ 𝓝 (x : C.carrier) :=
    inter_mem (e.open_source.mem_nhds hxe)
      ((e.continuousAt hxe).preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hr)))
  refine ⟨?_, _, preimage_nhds_coe hV, ?_⟩
  · refine ((mdifferentiableAt_iff_differentiableAt.2 (hd.differentiableAt
      (ball_mem_nhds _ hr))).comp (x : C.carrier) ((contMDiffAt_of_mem_maximalAtlas (n := ω)
        (IsManifold.chart_mem_maximalAtlas (x : C.carrier)) hxe).mdifferentiableAt
          (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    simp only [comp_apply, coreLim]
    rw [e.left_inv hy]
  · have h2 := hlim (closedBall (e x) (r / 2)) (closedBall_subset_ball (half_lt_self hr))
      (isCompact_closedBall _ _)
    rw [Metric.tendstoUniformlyOn_iff] at h2 ⊢
    intro ε hε
    filter_upwards [h2 ε hε] with a ha y hy
    have h3 := ha (e y) hy.2
    rw [e.left_inv hy.1, familyValue_apply] at h3
    exact h3
where
  /-- Neighbourhoods in the core. -/
  preimage_nhds_coe {x : F.core} {V : Set C.carrier} (hV : V ∈ 𝓝 (x : C.carrier)) :
      Subtype.val ⁻¹' V ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV

/-- On the second branch of a node smoothed in the limit the limit is the one on the first. -/
theorem modelLim_source (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    (s : Cut F.crit C.nodes) {z : ℂ} (hz : z ∈ modelCore w₀ s) :
    modelCoord w₀ s z ∈ modelCore w₀ (pieceSource w₀ s) ∧
      modelLim u Φ (pieceSource w₀ s) (modelCoord w₀ s z) = modelLim u Φ s z := by
  rcases s with j | ⟨k, b⟩
  · exact ⟨hz, rfl⟩
  by_cases hb : b = true ∧ (w₀.2.1 k).2 ≠ 0
  · have hz0 : z ≠ 0 := hz.2
    have hsrc : pieceSource w₀ (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, false) := by
      simp [pieceSource, hb.2]
    have hmc : modelCoord w₀ (.inr (k, b) : Cut F.crit C.nodes) z = (w₀.2.1 k).2 / z := if_pos hb
    rw [hsrc, hmc]
    have hmem : (w₀.2.1 k).2 / z ∈ modelCore w₀ (.inr (k, false) : Cut F.crit C.nodes) := by
      refine ⟨⟨Or.inr (div_ne_zero hb.2 hz0), ?_⟩, div_ne_zero hb.2 hz0⟩
      simp only [pieceRadius, div_div_cancel₀ hb.2, add_comm ((w₀.2.1 k).2 / z) z]
      exact hz.1.2
    have ht : Tendsto (fun a => ((w a).2.1 k).2) (u : Filter α) (𝓝 (w₀.2.1 k).2) :=
      ((by fun_prop : Continuous fun v : Param F.crit C.nodes n => (v.2.1 k).2).tendsto w₀).comp
        h.tendsto
    refine ⟨hmem, tendsto_nhds_unique ((h.tendsto_modelValue hmem (ht.div_const z)).congr' ?_)
      (h.tendsto_modelValue hz tendsto_const_nhds)⟩
    filter_upwards [ht.eventually_ne hb.2,
      h.tendsto.eventually (eventually_mem_modelDom isCompact_singleton
        (singleton_subset_iff.2 hz) (fun y hy => (mem_singleton_iff.1 hy).symm ▸ hz.1.2) le_rfl)]
      with a ha hmem'
    have hzd := (hmem' z rfl).1.1
    refine congrArg _ ((modelPoint_eq (y := ⟨_, modelPoint_mem hzd⟩) ?_).trans
      (modelPoint_eq rfl).symm)
    simp [pieceSource, modelCoord, ha, hb.1]
  · have hsrc : pieceSource w₀ (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) := by
      rcases b with _ | _
      · simp [pieceSource]
      · simp only [true_and, not_not] at hb
        simp [pieceSource, hb]
    rw [hsrc, modelCoord_of_source hsrc]
    exact ⟨hz, rfl⟩

/-- At a collar the limit on the core is the limit on the model. -/
theorem coreLim_eq (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ) (hw₀ : ‖w₀‖ < 1 / 8)
    (s : Cut F.crit C.nodes) {z : ℂ} (h₁ : 1 < ‖z‖) (h₂ : ‖z‖ < 2) :
    collarRoot w₀ s z ∈ modelCore w₀ s ∧
      coreLim u Φ ((F.coord (.inl s)).symm z) = modelLim u Φ s (collarRoot w₀ s z) := by
  have hmem : collarRoot w₀ s z ∈ modelCore w₀ s := by
    obtain ⟨hm, hr⟩ := collarRoot_mem hw₀ s h₁
    rcases s with j | ⟨k, b⟩
    · exact ⟨hm, hr.trans_lt h₂⟩
    · exact ⟨⟨hm, hr.trans_lt h₂⟩, neckRoot_ne_zero (four_norm_lt_sub_sq hw₀ k h₁)⟩
  refine ⟨hmem, Tendsto.limUnder_eq ((h.tendsto_modelValue hmem
    (tendsto_modelCoord_collarRoot h.tendsto hw₀ s h₁)).congr' (Eventually.of_forall fun a => ?_))⟩
  have hc : (F.coord (.inl s)).symm z ∈ F.core :=
    F.collar_subset_core s (F.symm_mem_collar h₁ h₂)
  exact (congrArg (Φ a) (modelPoint_collarRoot s h₁ h₂ (x := ⟨_, hc⟩) rfl)).trans
    (familyValue_apply a ⟨_, hc⟩).symm

/-- The limit is holomorphic on the whole of each model. -/
theorem differentiableAt_pieceLim (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    (hw₀ : ‖w₀‖ < 1 / 8) {s : Cut F.crit C.nodes} {z : ℂ} (hz : z ∈ modelDom w₀ s) :
    DifferentiableAt ℂ (pieceLim u Φ w₀ s) z := by
  obtain ⟨hd, -⟩ := h.tendstoUniformlyOn_modelLim s
  by_cases hcore : z ∈ modelCore w₀ s
  · refine (hd.differentiableAt ((isOpen_modelCore w₀ s).mem_nhds hcore)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_modelCore w₀ s).mem_nhds hcore] with y hy using pieceLim_eq hy
  rcases s with j | ⟨k, b⟩
  · exact absurd hz hcore
  obtain rfl : z = 0 := by
    by_contra hne
    exact hcore ⟨hz, hne⟩
  have ht : (w₀.2.1 k).2 = 0 := hz.1.resolve_right (fun h0 => h0 rfl)
  -- the limit is bounded near the puncture
  have hball : ∀ y ∈ ball (0 : ℂ) (1 / 2), y ≠ 0 →
      y ∈ modelCore w₀ (.inr (k, b) : Cut F.crit C.nodes) ∧
      pieceRadius w₀ (.inr (k, b) : Cut F.crit C.nodes) y < 3 / 2 := by
    intro y hy hy0
    have hr : pieceRadius w₀ (.inr (k, b) : Cut F.crit C.nodes) y < 3 / 2 := by
      simp only [pieceRadius, ht, zero_div, add_zero]
      linarith [norm_add_le y (w₀.2.1 k).1, (Param.norm_node_lt hw₀ k).1,
        mem_ball_zero_iff.1 hy]
    exact ⟨⟨⟨Or.inr hy0, hr.trans (by norm_num)⟩, hy0⟩, hr⟩
  obtain ⟨M, hM⟩ := h.exists_model_bound le_rfl (by norm_num : (3 / 2 : ℝ) < 2)
  have hbdd : ∀ y ∈ ball (0 : ℂ) (1 / 2) \ {0},
      ‖modelLim u Φ (.inr (k, b)) y‖ ≤ M := fun y hy => by
    obtain ⟨hyc, hyr⟩ := hball y hy.1 hy.2
    refine le_of_tendsto (h.tendsto_modelValue hyc tendsto_const_nhds).norm ?_
    filter_upwards [hM, h.tendsto.eventually (eventually_mem_modelDom isCompact_singleton
      (singleton_subset_iff.2 hyc) (σ := 3 / 2)
      (fun y' hy' => (mem_singleton_iff.1 hy').symm ▸ hyr) (by norm_num))] with a ha hmem
    exact ha _ y (hmem y rfl).1.1 (hmem y rfl).2.le
  have heq : pieceLim u Φ w₀ (.inr (k, b)) = update (modelLim u Φ (.inr (k, b))) 0
      (limUnder (𝓝[≠] 0) (modelLim u Φ (.inr (k, b)))) := by
    simp only [pieceLim, ht, if_true]
  rw [heq]
  refine (Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 (by norm_num))
    (hd.mono fun y hy => (hball y hy.1 hy.2).1) ?_).differentiableAt
      (ball_mem_nhds 0 (by norm_num))
  exact ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hbdd y hy⟩

/-- **The two branches of a node have one limit value**: across a neck the mean on a circle is
one constant. -/
theorem pieceLim_zero (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ) (hw₀ : ‖w₀‖ < 1 / 8)
    {k : Fin C.nodes} (hk : (w₀.2.1 k).2 = 0) :
    pieceLim u Φ w₀ (.inr (k, false)) 0 = pieceLim u Φ w₀ (.inr (k, true)) 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 2 := ⟨_, rfl⟩
  have hsph : ∀ b, ∀ y ∈ sphere (0 : ℂ) r, y ∈ modelCore w₀ (.inr (k, b) : Cut F.crit C.nodes) := by
    intro b y hy
    have hy' : ‖y‖ = r := mem_sphere_zero_iff_norm.1 hy
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero, hr] at hy'; norm_num at hy'
    refine ⟨⟨Or.inr hy0, ?_⟩, hy0⟩
    simp only [pieceRadius, hk, zero_div, add_zero]
    linarith [norm_add_le y (w₀.2.1 k).1, (Param.norm_node_lt hw₀ k).1]
  -- the value at the puncture is the limit of the means
  have hmean : ∀ b, Tendsto
      (fun a => circleAverage (fun z => Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z)) 0 r)
      (u : Filter α) (𝓝 (pieceLim u Φ w₀ (.inr (k, b)) 0)) := by
    intro b
    obtain ⟨hd, hlim⟩ := h.tendstoUniformlyOn_modelLim (.inr (k, b))
    have hdp : DiffContOnCl ℂ (pieceLim u Φ w₀ (.inr (k, b))) (ball 0 |r|) := by
      refine DifferentiableOn.diffContOnCl fun y hy => ?_
      have hy' := closure_ball_subset_closedBall hy
      refine (h.differentiableAt_pieceLim hw₀ ⟨Or.inl hk, ?_⟩).differentiableWithinAt
      rw [mem_closedBall_zero_iff, abs_of_pos (by norm_num [hr] : 0 < r)] at hy'
      simp only [pieceRadius, hk, zero_div, add_zero]
      linarith [norm_add_le y (w₀.2.1 k).1, (Param.norm_node_lt hw₀ k).1]
    rw [← hdp.circleAverage, circleAverage_congr_sphere (f₂ := modelLim u Φ (.inr (k, b)))
      fun y hy => pieceLim_eq (hsph b y (by rwa [abs_of_pos (by norm_num [hr] : 0 < r)] at hy))]
    refine tendsto_circleAverage (by norm_num [hr])
      (hlim _ (hsph b) (isCompact_sphere 0 r)) ?_ (hd.continuousOn.mono (hsph b))
    filter_upwards [h.eventually_model, h.tendsto.eventually (eventually_mem_modelDom
      (isCompact_sphere 0 r) (hsph b) (σ := 2) (fun y hy => (hsph b y hy).1.2) le_rfl)]
      with a hd' hmem y hy
    refine (mdifferentiableAt_iff_differentiableAt.1 ((hd' _ y).comp y
      (mdifferentiableAt_modelPoint ?_))).continuousAt.continuousWithinAt
    exact ((isOpen_modelCore (w a) _).eventually_mem (hmem y hy).1).mono fun v hv => hv.1
  refine tendsto_nhds_unique (hmean false) ((hmean true).congr' ?_)
  have hδ : ∀ᶠ a in (u : Filter α), ‖((w a).2.1 k).2‖ ≤ r ^ 2 :=
    (((by fun_prop : Continuous fun v : Param F.crit C.nodes n => ‖(v.2.1 k).2‖).tendsto
      w₀).comp h.tendsto).eventually (ge_mem_nhds (by rw [hk, norm_zero, hr]; norm_num))
  filter_upwards [h.node_eq, h.eventually_model, hδ] with a hmem hd ht
  set G := fun b z => Φ a (F.modelPoint (w a) (hw a) (.inr (k, b)) z) with hG
  have hrd : ∀ b, ∀ z : ℂ, ((w a).2.1 k).2 = 0 ∨ z ≠ 0 → ‖z‖ ≤ r →
      ‖((w a).2.1 k).2 / z‖ ≤ r →
      z ∈ modelDom (w a) (.inr (k, b) : Cut F.crit C.nodes) := by
    intro b z hz h₁ h₂
    refine ⟨hz, ?_⟩
    simp only [pieceRadius]
    linarith [norm_add_le (z + ((w a).2.1 k).2 / z) ((w a).2.1 k).1,
      norm_add_le z (((w a).2.1 k).2 / z), (Param.norm_node_lt (hw a) k).1]
  have hdiff : ∀ b z, (∀ᶠ y in 𝓝 z, y ∈ modelDom (w a) (.inr (k, b) : Cut F.crit C.nodes)) →
      DifferentiableAt ℂ (G b) z := fun b z hz =>
    mdifferentiableAt_iff_differentiableAt.1 ((hd _ z).comp z (mdifferentiableAt_modelPoint hz))
  change circleAverage (G true) 0 r = circleAverage (G false) 0 r
  by_cases ht0 : ((w a).2.1 k).2 = 0
  · have hval : ∀ b, circleAverage (G b) 0 r = G b 0 := by
      intro b
      refine DiffContOnCl.circleAverage (DifferentiableOn.diffContOnCl fun y hy => ?_)
      have hy' := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hy)
      rw [abs_of_pos (by norm_num [hr] : 0 < r)] at hy'
      refine (hdiff b y ?_).differentiableWithinAt
      have hlt : ‖y‖ < 1 := by rw [hr] at hy'; linarith
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hlt] with v hv
      refine ⟨Or.inl ht0, ?_⟩
      simp only [pieceRadius, ht0, zero_div, add_zero]
      linarith [norm_add_le v ((w a).2.1 k).1, (Param.norm_node_lt (hw a) k).1]
    rw [hval, hval, hG]
    simp only [modelPoint_zero ht0]
    have := hmem ((F.keptEquiv (w a)).symm ⟨k, ht0⟩)
    simp only [node, Equiv.apply_symm_apply] at this
    exact this.symm
  · have hpos : 0 < ‖((w a).2.1 k).2‖ / r :=
      div_pos (norm_pos_iff.2 ht0) (by norm_num [hr])
    have hle : ‖((w a).2.1 k).2‖ / r ≤ r := by
      rw [div_le_iff₀ (by norm_num [hr]), ← sq]
      exact ht
    have hflip : ∀ v ∈ sphere (0 : ℂ) r, G true v = G false (((w a).2.1 k).2 / v) := by
      intro v hv
      have hv' : ‖v‖ = r := mem_sphere_zero_iff_norm.1 hv
      have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero, hr] at hv'; norm_num at hv'
      have hvd := hrd true v (Or.inr hv0) hv'.le (by rw [norm_div, hv']; exact hle)
      simp only [hG]
      exact congrArg _ ((modelPoint_eq (y := ⟨_, modelPoint_mem hvd⟩) rfl).trans
        (modelPoint_eq (by simp [pieceSource, modelCoord, ht0])).symm)
    rw [circleAverage_congr_sphere (f₂ := fun v => G false (((w a).2.1 k).2 / v))
      fun v hv => hflip v (by rwa [abs_of_pos (by norm_num [hr] : 0 < r)] at hv),
      circleAverage_comp_div]
    refine (circleAverage_eq_of_annulus hpos hle fun y hy =>
      (hdiff false y ?_).differentiableWithinAt).symm
    have hy0 : y ≠ 0 := norm_pos_iff.1 (hpos.trans_le hy.1)
    have hy2 : ‖((w a).2.1 k).2 / y‖ ≤ r := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hy0)]
      calc ‖((w a).2.1 k).2‖ = ‖((w a).2.1 k).2‖ / r * r := by
            rw [div_mul_cancel₀ _ (by norm_num [hr] : r ≠ 0)]
        _ ≤ ‖y‖ * r := mul_le_mul_of_nonneg_right hy.1 (by norm_num [hr])
        _ = r * ‖y‖ := mul_comm _ _
    exact ((isOpen_modelCore (w a) (.inr (k, false))).eventually_mem
      (show y ∈ modelCore (w a) (.inr (k, false) : Cut F.crit C.nodes) from
        ⟨hrd false y (Or.inr hy0) hy.2 hy2, hy0⟩)).mono fun v hv => hv.1

variable {hw₀ : ‖w₀‖ < 1 / 8}

/-- The limit on the models. -/
theorem limitFun_ofPiece (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ) {y : F.pieces w₀}
    {q : Cut F.crit C.nodes} (hq : (y : ℂ) - F.shift q ∈ pieceDom w₀ q) :
    limitFun u Φ w₀ hw₀ p₀ (F.ofPiece w₀ hw₀ y) = pieceLim u Φ w₀ q ((y : ℂ) - F.shift q) := by
  classical
  have hy : ∃ q, (y : ℂ) - F.shift q ∈ pieceDom w₀ q := ⟨q, hq⟩
  have hpiece : ∀ y : F.pieces w₀, ∀ q, (y : ℂ) - F.shift q ∈ pieceDom w₀ q →
      (if hy : ∃ q, (y : ℂ) - F.shift q ∈ pieceDom w₀ q then
        pieceLim u Φ w₀ hy.choose ((y : ℂ) - F.shift hy.choose) else 0) =
        pieceLim u Φ w₀ q ((y : ℂ) - F.shift q) := fun y q hq => by
    have hy : ∃ q, (y : ℂ) - F.shift q ∈ pieceDom w₀ q := ⟨q, hq⟩
    obtain rfl := piece_unique hw₀ hq hy.choose_spec
    rw [dif_pos hy]
  refine ((F.model w₀ hw₀).desc_inr (fun x hx => ?_) y).trans (hpiece y q hq)
  obtain ⟨s, hs⟩ := hx
  obtain ⟨-, h₁, h₂, h₄⟩ := F.mem_collar hs
  have hxp : x ∉ range p₀ := by
    rintro ⟨j, rfl⟩
    exact h.notMem_disc j s ⟨_, mem_closedBall_zero_iff.2 h₂.le, h₄⟩
  obtain ⟨hmem, hlim⟩ := h.coreLim_eq hw₀ s h₁ h₂
  obtain ⟨hmem', hsrc⟩ := h.modelLim_source s hmem
  rw [if_neg hxp]
  refine Eq.trans ?_ (hpiece _ _ (F.gluingMap_mem_edge w₀ hw₀ hs).1).symm
  rw [F.gluingMap_eq w₀ hw₀ hs, add_sub_cancel_left, ← modelCoord_collarRoot, pieceLim_eq hmem',
    hsrc, ← hlim, h₄]

/-- The limit at a model point off the punctures. -/
theorem limitFun_modelPoint (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {s : Cut F.crit C.nodes} {z : ℂ} (hz : z ∈ modelCore w₀ s) :
    limitFun u Φ w₀ hw₀ p₀ (F.modelPoint w₀ hw₀ s z) = modelLim u Φ s z := by
  obtain ⟨hmem, hsrc⟩ := h.modelLim_source s hz
  have hzd : z ∈ modelDom w₀ s := by
    rcases s with j | ⟨k, b⟩
    exacts [hz, hz.1]
  rw [modelPoint_eq (y := ⟨_, modelPoint_mem hzd⟩) rfl,
    h.limitFun_ofPiece (q := pieceSource w₀ s) (by
      simp only [add_sub_cancel_left]
      exact ⟨(modelCoord_mem hzd.1).1, (modelCoord_mem hzd.1).2.trans_lt hzd.2⟩)]
  simp only [add_sub_cancel_left]
  rw [pieceLim_eq hmem, hsrc]

/-- The limit is holomorphic off the limiting points. -/
theorem mdifferentiableAt_limitFun (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {P : F.Carrier w₀ hw₀} (hP : ∀ j, F.ofCore w₀ hw₀ (p₀ j) ≠ P) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (limitFun u Φ w₀ hw₀ p₀) P := by
  have := F.riemannSurface_carrier w₀ hw₀
  obtain ⟨x | y, rfl⟩ := (F.model w₀ hw₀).surjective_proj P
  · have hx : ∀ j, p₀ j ≠ x := fun j hj => hP j (by subst hj; rfl)
    refine mdifferentiableAt_ofCore (gf := coreLim u Φ) (h.exists_nhds_coreLim hx).1 ?_
    filter_upwards [(finite_range p₀).isClosed.isOpen_compl.mem_nhds
      (show x ∈ (range p₀)ᶜ from fun ⟨j, hj⟩ => hx j hj)] with y hy
    rw [limitFun_ofCore, if_neg hy]
  · obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
    have hc := (F.isLocalDiffeomorph_ofCore_ofPiece w₀ hw₀).2 y
    have h2 : hc.localInverse (F.ofPiece w₀ hw₀ y) = y :=
      hc.localInverse_left_inv hc.localInverse_mem_target
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun y : F.pieces w₀ => pieceLim u Φ w₀ q ((y : ℂ) - F.shift q)) y :=
      (mdifferentiableAt_iff_differentiableAt.2
        ((h.differentiableAt_pieceLim hw₀ (pieceDom_subset_modelDom hq)).comp (y : ℂ)
          (differentiableAt_id.sub_const _))).comp y
        ((contMDiff_subtype_val (n := ω) y).mdifferentiableAt (by simp))
    refine ((h2.symm ▸ h1).comp (F.ofPiece w₀ hw₀ y)
      (hc.localInverse_contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    have h3 : Tendsto hc.localInverse (𝓝 (F.ofPiece w₀ hw₀ y)) (𝓝 y) := by
      have := hc.localInverse_contMDiffAt.continuousAt
      rwa [ContinuousAt, h2] at this
    filter_upwards [hc.localInverse_eventuallyEq_right, h3.eventually
      (((isOpen_pieceDom w₀ q).preimage (by fun_prop : Continuous fun y : F.pieces w₀ =>
        (y : ℂ) - F.shift q)).mem_nhds hq)] with P hPy hPq
    simp only [comp_apply]
    rw [← h.limitFun_ofPiece hPq,
      show F.ofPiece w₀ hw₀ (hc.localInverse P) = P from hPy]

/-- The limit at the branches of the nodes that are not smoothed. -/
theorem limitFun_specialPoint (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {k : Fin C.nodes} (hk : (w₀.2.1 k).2 = 0) (b : Bool) :
    limitFun u Φ w₀ hw₀ p₀ (F.specialPoint w₀ hw₀ (.inr (k, b))) =
      pieceLim u Φ w₀ (.inr (k, b)) 0 := by
  have hsrc : pieceSource w₀ (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) := by
    simp [pieceSource, hk]
  have hsv : F.specialValue w₀ (.inr (k, b)) = 0 := by
    rcases b with _ | _ <;> simp [specialValue, halfPow, hk]
  have hmem := (specialValue_mem (F := F) hw₀ (.inr (k, b))).1
  rw [hsrc, hsv] at hmem
  rw [specialPoint, h.limitFun_ofPiece (q := .inr (k, b)) (by
    simp only [specialPiece, hsrc, hsv, add_zero, sub_self]
    exact hmem)]
  simp only [specialPiece, hsrc, hsv, add_zero, sub_self]

/-- The limit has equal values at the two branches of each node. -/
theorem limitFun_node (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ) (k) :
    limitFun u Φ w₀ hw₀ p₀ (F.node w₀ hw₀ k).1 = limitFun u Φ w₀ hw₀ p₀ (F.node w₀ hw₀ k).2 := by
  obtain ⟨⟨k, hk⟩, hkk⟩ : ∃ kk, F.keptEquiv w₀ k = kk := ⟨_, rfl⟩
  simp only [node, hkk, h.limitFun_specialPoint hk]
  exact h.pieceLim_zero hw₀ hk

/-- On compact subsets of the core away from the limiting points the functions converge
uniformly. -/
theorem tendstoUniformlyOn_limitFun (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ)
    {K : Set F.core} (hK : IsCompact K) (hK₀ : ∀ j, p₀ j ∉ K) :
    TendstoUniformlyOn (fun a x => Φ a (F.ofCore (w a) (hw a) x))
      (fun x => limitFun u Φ w₀ hw₀ p₀ (F.ofCore w₀ hw₀ x)) (u : Filter α) K := by
  classical
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 fun U hU x hx => ?_
  obtain ⟨-, V, hV, hVu⟩ := h.exists_nhds_coreLim fun j hj => hK₀ j (hj ▸ hx)
  refine ⟨V ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
  filter_upwards [hVu U hU] with a ha y hy
  rw [limitFun_ofCore, if_neg fun ⟨j, hj⟩ => hK₀ j (hj ▸ hy.2)]
  exact ha y hy.1

/-- On compact subsets of the models away from their punctures the functions converge
uniformly. -/
theorem tendstoUniformlyOn_limitFun_modelPoint
    (h : IsHolomorphicFamily (u : Filter α) w₀ hw p p₀ Φ) {s : Cut F.crit C.nodes} {K : Set ℂ}
    (hKs : K ⊆ modelCore w₀ s) (hK : IsCompact K) :
    TendstoUniformlyOn (fun a z => Φ a (F.modelPoint (w a) (hw a) s z))
      (fun z => limitFun u Φ w₀ hw₀ p₀ (F.modelPoint w₀ hw₀ s z)) (u : Filter α) K :=
  ((h.tendstoUniformlyOn_modelLim s).2 K hKs hK).congr_right fun _ hz =>
    (h.limitFun_modelPoint (hKs hz)).symm

end IsHolomorphicFamily

end CoverDiscs

end StableMappingClass.Moduli
