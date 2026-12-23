/-
Bounds on functions with moved poles on the model curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Mathlib.Analysis.Complex.AbsMax

/-!
# Bounds from circles round the poles

Fix closed discs round the poles of the cover, apart and off all discs at cuts and marks.  A
function on a model curve with simple poles moved inside these discs is bounded outside them by
its bound on their circles, and inside, times the distance from the pole, by the radius times
that bound.  So a family of such functions with one bound on the circles is locally bounded in the
parameters on compact subsets of the core off the poles.

## Main results

* `CoverDiscs.exists_poleRadius`: the discs.
* `CoverDiscs.exists_locallyBounded`: the local bounds.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {M : ℕ} {δ : ℝ}

/-- Discs of twice the radius `δ` in the charts at the poles are apart and off all discs of
radius `2` at cuts and marks. -/
def IsPoleRadius (F : CoverDiscs C) (P : Finset C.carrier) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ p : P, closedBall (chartAt ℂ (p : C.carrier) p) (2 * δ) ⊆
      (chartAt ℂ (p : C.carrier)).target ∧
    (chartAt ℂ (p : C.carrier)).symm '' closedBall (chartAt ℂ (p : C.carrier) p) (2 * δ) ⊆
      F.testSet 2) ∧
    Pairwise (Disjoint on fun p : P =>
      (chartAt ℂ (p : C.carrier)).symm '' closedBall (chartAt ℂ (p : C.carrier) p) (2 * δ))

/-- Small enough discs at the poles are apart and off the discs at cuts and marks. -/
theorem exists_poleRadius (hF : F.Normalises f P r) : ∃ δ, IsPoleRadius F P δ := by
  classical
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : P,
      closedBall (chartAt ℂ (p : C.carrier) p) (2 * δ) ⊆ (chartAt ℂ (p : C.carrier)).target ∧
        (chartAt ℂ (p : C.carrier)).symm '' closedBall (chartAt ℂ (p : C.carrier) p) (2 * δ) ⊆
          F.testSet 2 ∩ U p := by
    refine eventually_all.2 fun p => ?_
    have hN : (F.testSet 2 ∩ U p) ∈ 𝓝 (p : C.carrier) :=
      inter_mem ((F.isOpen_testSet le_rfl).mem_nhds fun s => hF.pole_notMem p p.2 s)
        ((hU p).2.mem_nhds (hU p).1)
    have hs := (chartAt ℂ (p : C.carrier)).continuousAt_symm (mem_chart_target ℂ (p : C.carrier))
    rw [ContinuousAt, (chartAt ℂ (p : C.carrier)).left_inv (mem_chart_source ℂ _)] at hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((chartAt ℂ (p : C.carrier)).open_target.mem_nhds (mem_chart_target ℂ (p : C.carrier)))
      (hs hN))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by linarith)] with δ hδ
    have hsub := (closedBall_subset_ball (show 2 * δ < ε by linarith [hδ.2])).trans hball
    exact ⟨fun z hz => (hsub hz).1, image_subset_iff.2 fun z hz => (hsub hz).2⟩
  obtain ⟨δ, hδ, hpos⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, hpos, fun p => ⟨(hδ p).1, (hδ p).2.trans inter_subset_left⟩,
    fun p p' hne => (hd p.2 p'.2 fun he => hne (Subtype.ext he)).mono
      ((hδ p).2.trans inter_subset_right) ((hδ p').2.trans inter_subset_right)⟩

variable {q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ))} {hq : ‖q.1‖ < 1 / 8}
  {G : F.Carrier q.1 hq → ℂ} {B : ℝ}

/-- A moved pole lies in the disc of its pole. -/
theorem movedPole_mem_disc {p : P} (hp : ‖q.2.1 p‖ < δ) :
    chartAt ℂ (p : C.carrier) p + q.2.1 p ∈ ball (chartAt ℂ (p : C.carrier) p) δ ∧
      movedPole P p q.2 ∈
        (chartAt ℂ (p : C.carrier)).symm '' ball (chartAt ℂ (p : C.carrier) p) δ := by
  have h : chartAt ℂ (p : C.carrier) p + q.2.1 p ∈ ball (chartAt ℂ (p : C.carrier) p) δ := by
    simpa [dist_eq_norm] using hp
  exact ⟨h, _, h, rfl⟩

/-- The corresponding points of a model curve vary continuously on the core. -/
theorem continuousOn_corePoint {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) :
    ContinuousOn (F.corePoint w hw) F.core := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (F.model w hw).continuous_inl.congr fun z => (F.corePoint_eq hw z.2).symm

/-- The corresponding points of an open subset of the core form an open set. -/
theorem isOpen_image_corePoint {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    {U : Set C.carrier} (hU : IsOpen U) (hUc : U ⊆ F.core) : IsOpen (F.corePoint w hw '' U) := by
  have e : F.corePoint w hw '' U = F.ofCore w hw '' (Subtype.val ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hUc hx⟩, hx, (F.corePoint_eq hw _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, F.corePoint_eq hw x.2⟩
  rw [e]
  exact (F.model w hw).isOpenEmbedding_inl.isOpenMap _ (hU.preimage continuous_subtype_val)

/-- **Outside the discs** a function with poles inside them is bounded as on their circles. -/
theorem norm_le_outside [Nonempty P] (hδ : IsPoleRadius F P δ)
    (hconn : ConnectedSpace (Quot fun x y => ∃ l, F.node q.1 hq l = (x, y)))
    (hG : G ∈ polarFunctions (F.node q.1 hq) (F.polePoint P q hq))
    (hnear : ∀ p, ‖q.2.1 p‖ < δ)
    (hB : ∀ p : P, ∀ z ∈ sphere (chartAt ℂ (p : C.carrier) p) δ,
      ‖G (F.corePoint q.1 hq ((chartAt ℂ (p : C.carrier)).symm z))‖ ≤ B)
    {x : C.carrier} (hx : x ∈ F.core)
    (hout : ∀ p : P, x ∉
      (chartAt ℂ (p : C.carrier)).symm '' ball (chartAt ℂ (p : C.carrier) p) δ) :
    ‖G (F.corePoint q.1 hq x)‖ ≤ B := by
  have := C.compactSpace
  let _ := F.riemannSurface_carrier q.1 hq
  have := F.compactSpace_carrier q.1 hq
  obtain ⟨hpos, hdisc, -⟩ := hδ
  have hcl : ∀ p : P, closedBall (chartAt ℂ (p : C.carrier) p) δ ⊆
      closedBall (chartAt ℂ (p : C.carrier) p) (2 * δ) := fun p =>
    closedBall_subset_closedBall (by linarith)
  have hcore : ∀ p : P, (chartAt ℂ (p : C.carrier)).symm ''
      closedBall (chartAt ℂ (p : C.carrier) p) δ ⊆ F.core := fun p =>
    (image_mono (hcl p)).trans ((hdisc p).2.trans (F.testSet_subset_core one_le_two))
  set U : Set C.carrier := ⋃ p : P,
    (chartAt ℂ (p : C.carrier)).symm '' ball (chartAt ℂ (p : C.carrier) p) δ with hU
  set V : Set C.carrier := ⋃ p : P,
    (chartAt ℂ (p : C.carrier)).symm '' closedBall (chartAt ℂ (p : C.carrier) p) δ with hV
  have hUV : U ⊆ V := iUnion_mono fun p => image_mono ball_subset_closedBall
  have hVc : V ⊆ F.core := iUnion_subset hcore
  have hUo : IsOpen U := isOpen_iUnion fun p =>
    (chartAt ℂ (p : C.carrier)).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans ((hcl p).trans (hdisc p).1))
  have hVk : IsCompact V := isCompact_iUnion fun p =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ (p : C.carrier)).continuousOn_symm.mono ((hcl p).trans (hdisc p).1))
  set W := F.corePoint q.1 hq '' U with hW
  have hWo : IsOpen W := isOpen_image_corePoint hq hUo (hUV.trans hVc)
  have hpW : ∀ p, F.polePoint P q hq p ∈ W := fun p =>
    ⟨_, mem_iUnion.2 ⟨p, (movedPole_mem_disc (hnear p)).2⟩, rfl⟩
  have hxS : F.corePoint q.1 hq x ∈ Wᶜ := by
    rintro ⟨z, hz, he⟩
    obtain rfl : z = x := by
      rw [F.corePoint_eq hq hx, F.corePoint_eq hq (hVc (hUV hz))] at he
      exact congrArg Subtype.val ((F.model q.1 hq).inl_injective he)
    obtain ⟨p, hp⟩ := mem_iUnion.1 hz
    exact hout p hp
  refine norm_le_of_glued (node := F.node q.1 hq) hconn (S := Wᶜ) hWo.isClosed_compl
    (fun hu => (hu.symm.subset (mem_univ (F.polePoint P q hq (Classical.arbitrary P))))
      (hpW _))
    (fun l => ⟨?_, ?_⟩) (hG.1.mono fun z (hz : z ∈ interior Wᶜ) ⟨p, hp⟩ =>
      interior_subset hz (hp ▸ hpW p))
    (hG.1.continuousOn.mono fun z (hz : z ∈ Wᶜ) ⟨p, hp⟩ => hz (hp ▸ hpW p))
    hG.2.2.2 (fun z hz => ?_) _ hxS
  · rintro ⟨z, hz, he⟩
    rw [F.corePoint_eq hq (hVc (hUV hz))] at he
    exact F.specialPoint_ne_ofCore q.1 hq _ _ he
  · rintro ⟨z, hz, he⟩
    rw [F.corePoint_eq hq (hVc (hUV hz))] at he
    exact F.specialPoint_ne_ofCore q.1 hq _ _ he
  · rw [frontier_compl, hWo.frontier_eq] at hz
    obtain ⟨e, he, rfl⟩ :=
      ((hVk.image_of_continuousOn ((continuousOn_corePoint hq).mono hVc)).isClosed
        |>.closure_subset_iff.2 (image_mono hUV)) hz.1
    obtain ⟨p, v, hv, rfl⟩ := mem_iUnion.1 he
    exact hB p v (mem_sphere.2 ((mem_closedBall.1 hv).eq_or_lt.resolve_right fun hlt =>
      hz.2 ⟨_, mem_iUnion.2 ⟨p, v, hlt, rfl⟩, rfl⟩))

/-- **Inside a disc** a function with one pole there is, times the distance from the pole, at
most the diameter times the bound on the circle. -/
theorem norm_mul_le_inside (hδ : IsPoleRadius F P δ)
    (hG : G ∈ polarFunctions (F.node q.1 hq) (F.polePoint P q hq))
    (hnear : ∀ p, ‖q.2.1 p‖ < δ) (p : P)
    (hB : ∀ z ∈ sphere (chartAt ℂ (p : C.carrier) p) δ,
      ‖G (F.corePoint q.1 hq ((chartAt ℂ (p : C.carrier)).symm z))‖ ≤ B)
    {z : ℂ} (hz : z ∈ closedBall (chartAt ℂ (p : C.carrier) p) δ)
    (hne : z ≠ chartAt ℂ (p : C.carrier) p + q.2.1 p) :
    ‖G (F.corePoint q.1 hq ((chartAt ℂ (p : C.carrier)).symm z))‖ *
      dist z (chartAt ℂ (p : C.carrier) p + q.2.1 p) ≤ 2 * δ * B := by
  obtain ⟨hpos, hdisc, hdis⟩ := hδ
  let _ := F.riemannSurface_carrier q.1 hq
  set e := chartAt ℂ (p : C.carrier) with he
  set c := e p + q.2.1 p with hc
  have hsub : ∀ v ∈ ball (e p) (2 * δ), v ∈ e.target ∧ e.symm v ∈ F.core := fun v hv =>
    ⟨(hdisc p).1 (ball_subset_closedBall hv), F.testSet_subset_core one_le_two
      ((hdisc p).2 ⟨v, ball_subset_closedBall hv, rfl⟩)⟩
  have h2 : ball (e p) δ ⊆ ball (e p) (2 * δ) := ball_subset_ball (by linarith)
  have h2' : closedBall (e p) δ ⊆ ball (e p) (2 * δ) := closedBall_subset_ball (by linarith)
  have hc2 : c ∈ ball (e p) (2 * δ) := h2 (movedPole_mem_disc (hnear p)).1
  have hp0 : (p : C.carrier) ∈ F.core := by
    have h := (hsub _ (mem_ball_self (by linarith : 0 < 2 * δ))).2
    rwa [e.left_inv (mem_chart_source ℂ _)] at h
  obtain ⟨E, hE, hEe⟩ := exists_coreChart ⟨(p : C.carrier), hp0⟩
    (IsManifold.chart_mem_maximalAtlas (p : C.carrier)) (mem_chart_source ℂ _) q.1 hq
  have hval : ∀ v ∈ ball (e p) (2 * δ), F.corePoint q.1 hq (e.symm v) ∈ E.source ∧
      E (F.corePoint q.1 hq (e.symm v)) = v := fun v hv => by
    obtain ⟨h1, h3⟩ := hEe ⟨e.symm v, (hsub v hv).2⟩ (e.map_target (hsub v hv).1)
    rw [F.corePoint_eq hq (hsub v hv).2]
    exact ⟨h1, h3.trans (e.right_inv (hsub v hv).1)⟩
  have hinv : ∀ v ∈ ball (e p) (2 * δ), E.symm v = F.corePoint q.1 hq (e.symm v) := fun v hv => by
    have h := E.left_inv (hval v hv).1
    rwa [(hval v hv).2] at h
  have hEc : E (F.polePoint P q hq p) = c := (hval c hc2).2
  obtain ⟨H, hHd, hHeq⟩ := polarFunctions.exists_eq_div hG hE
    (j := p) (hval c hc2).1 (U := ball (e p) (2 * δ)) isOpen_ball (by rw [hEc]; exact hc2)
    (fun v hv => (hval v hv).2 ▸ E.map_source (hval v hv).1)
    (fun v hv hvc ⟨p', hp'⟩ => by
      rw [hinv v hv] at hp'
      have hp'2 : chartAt ℂ (p' : C.carrier) p' + q.2.1 p' ∈
          closedBall (chartAt ℂ (p' : C.carrier) p') (2 * δ) :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
          (movedPole_mem_disc (hnear p')).1
      have hcore : movedPole P p' q.2 ∈ F.core :=
        F.testSet_subset_core one_le_two ((hdisc p').2 ⟨_, hp'2, rfl⟩)
      rw [polePoint, F.corePoint_eq hq hcore, F.corePoint_eq hq (hsub v hv).2] at hp'
      have hp' : movedPole P p' q.2 = e.symm v :=
        congrArg Subtype.val ((F.model q.1 hq).inl_injective hp')
      obtain rfl : p' = p := by_contra fun hne => Set.disjoint_left.1 (hdis hne)
        ⟨_, hp'2, rfl⟩ ⟨v, ball_subset_closedBall hv, hp'.symm⟩
      refine hvc ?_
      rw [hEc]
      exact e.symm.injOn (hsub v hv).1 (hsub c hc2).1 hp'.symm)
  rw [hEc] at hHeq
  have hH : ∀ v ∈ closedBall (e p) δ, v ≠ c →
      ‖H v‖ = ‖G (F.corePoint q.1 hq (e.symm v))‖ * dist v c := fun v hv hvc => by
    have h := hHeq v (h2' hv) hvc
    rw [hinv v (h2' hv)] at h
    rw [h, norm_div, dist_eq_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hvc))]
  rw [← hH z hz hne]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (e p) δ) isBounded_ball
    ⟨hHd.mono h2, hHd.continuousOn.mono (closure_ball_subset_closedBall.trans h2')⟩
    (fun v hv => ?_) (by rwa [closure_ball _ hpos.ne'])
  rw [frontier_ball _ hpos.ne'] at hv
  have hcd : dist c (e p) < δ := (movedPole_mem_disc (hnear p)).1
  have hvc : v ≠ c := fun h => by
    rw [h] at hv
    exact hcd.ne (mem_sphere.1 hv)
  rw [hH v (sphere_subset_closedBall hv) hvc, mul_comm]
  refine mul_le_mul ?_ (hB v hv) (norm_nonneg _) (by linarith)
  linarith [dist_triangle_right v c (e p), mem_sphere.1 hv]

variable {G' : ∀ (q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ))) (hq : ‖q.1‖ < 1 / 8),
    F.Carrier q.1 hq → ℂ}
  {q₀ : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ))}

/-- **Local bounds.**  A family bounded on the circles round the poles is, near each parameter,
bounded on each compact subset of the core off the poles there. -/
theorem exists_locallyBounded [Nonempty P] (hδ : IsPoleRadius F P δ) (hB0 : 0 ≤ B)
    (hev : ∀ᶠ q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ)) in 𝓝 q₀,
      ∀ hq : ‖q.1‖ < 1 / 8,
      ConnectedSpace (Quot fun x y => ∃ l, F.node q.1 hq l = (x, y)) ∧
      G' q hq ∈ polarFunctions (F.node q.1 hq) (F.polePoint P q hq) ∧
      (∀ p, ‖q.2.1 p‖ < δ) ∧ ∀ p : P, ∀ z ∈ sphere (chartAt ℂ (p : C.carrier) p) δ,
        ‖G' q hq (F.corePoint q.1 hq ((chartAt ℂ (p : C.carrier)).symm z))‖ ≤ B)
    {K : Set C.carrier} (hK : IsCompact K) (hKc : K ⊆ F.core)
    (hKp : ∀ p, movedPole P p q₀.2 ∉ K) :
    ∃ B', ∀ᶠ q in 𝓝 q₀, ∀ hq : ‖q.1‖ < 1 / 8, ∀ x ∈ K,
      ‖G' q hq (F.corePoint q.1 hq x)‖ ≤ B' := by
  classical
  have := C.compactSpace
  have hpos := hδ.1
  have hη : ∀ p : P, ∃ η > 0, ∀ z ∈ closedBall (chartAt ℂ (p : C.carrier) p) δ,
      (chartAt ℂ (p : C.carrier)).symm z ∈ K →
        η ≤ dist z (chartAt ℂ (p : C.carrier) p + q₀.2.1 p) := fun p => by
    have hA : IsClosed (closedBall (chartAt ℂ (p : C.carrier) p) δ ∩
        (chartAt ℂ (p : C.carrier)).symm ⁻¹' K) :=
      ((chartAt ℂ (p : C.carrier)).continuousOn_symm.mono
        ((closedBall_subset_closedBall (by linarith)).trans (hδ.2.1 p).1))
        |>.preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hA.isOpen_compl
      (chartAt ℂ (p : C.carrier) p + q₀.2.1 p) fun h => hKp p h.2
    exact ⟨η, hη, fun z hz hzK => not_lt.1 fun hlt => hball (mem_ball.2 hlt) ⟨hz, hzK⟩⟩
  choose η hη hfar using hη
  have hclose : ∀ᶠ q in 𝓝 q₀, ∀ p : P, dist (q.2.1 p) (q₀.2.1 p) < η p / 2 :=
    eventually_all.2 fun p => by
      have hc : Continuous fun q : Param F.crit C.nodes n × ((P → ℂ) × (Fin M → ℂ)) =>
          q.2.1 p := by
        fun_prop
      exact hc.continuousAt.eventually (ball_mem_nhds _ (half_pos (hη p)))
  refine ⟨B + ∑ p : P, 2 * δ * B / (η p / 2), ?_⟩
  filter_upwards [hev, hclose] with q hq hqc hq' x hx
  obtain ⟨hconn, hG, hnear, hB⟩ := hq hq'
  have hnn : ∀ p : P, 0 ≤ 2 * δ * B / (η p / 2) := fun p => by
    have := hη p
    positivity
  by_cases hout : ∀ p : P, x ∉
      (chartAt ℂ (p : C.carrier)).symm '' ball (chartAt ℂ (p : C.carrier) p) δ
  · exact (norm_le_outside hδ hconn hG hnear hB (hKc hx) hout).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hnn p))
  obtain ⟨p, z, hz, rfl⟩ : ∃ p : P, x ∈
      (chartAt ℂ (p : C.carrier)).symm '' ball (chartAt ℂ (p : C.carrier) p) δ :=
    not_forall_not.1 hout
  have hd : η p / 2 ≤ dist z (chartAt ℂ (p : C.carrier) p + q.2.1 p) := by
    have h1 := hfar p z (ball_subset_closedBall hz) hx
    have h2 := dist_triangle z (chartAt ℂ (p : C.carrier) p + q.2.1 p)
      (chartAt ℂ (p : C.carrier) p + q₀.2.1 p)
    rw [dist_add_left] at h2
    linarith [hqc p]
  have hpos' := half_pos (hη p)
  have h := norm_mul_le_inside hδ hG hnear p (hB p) (ball_subset_closedBall hz)
    fun he => (hpos'.trans_le hd).ne' (dist_eq_zero.2 he)
  refine le_trans ?_ (le_add_of_nonneg_left hB0)
  refine le_trans ?_ (Finset.single_le_sum (fun p _ => hnn p) (Finset.mem_univ p))
  rw [le_div_iff₀ hpos']
  exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans h

end StableMappingClass.Moduli.CoverDiscs
