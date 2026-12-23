import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Sides
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Choosing a side over a family of loops

Over a family of loops in the surface, one member of which stays in a trivialised part, a side of
the zero section can be chosen continuously and periodically: the points at height `1/2` form a
double covering.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {p : M → F} {s : F → M} {U : Set F}

namespace SideHeight

variable (R : SideHeight I J p s U) (C : FibreChart I J p s) (hps : ∀ x, p (s x) = x)

include hps

/-- Heights towards the side of a point grow strictly, measured on that side in any chart. -/
lemma strictMonoOn_height {m : M} (hU : p m ∈ U) (hC : p m ∈ C.dom) (hm : C.height m ≠ 0) :
    StrictMonoOn (fun k => C.height m * C.height (R.map (m, k))) (Ioo (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun k hk => ?_) fun k hk => ?_
  · exact (continuousAt_const.mul (R.differentiableAt_height C hps hU hC hm
      (abs_lt.2 hk)).continuousAt).continuousWithinAt
  · rw [interior_Ioo] at hk
    rw [deriv_const_mul_field]
    exact R.deriv_pos C m k hU hC hm (abs_lt.2 hk)

/-- A positive height stays on the side of the point. -/
lemma height_mul_height_map_pos {m : M} {h : ℝ} (hU : p m ∈ U) (hC : p m ∈ C.dom)
    (hm : C.height m ≠ 0) (h0 : 0 < h) (h1 : h < 1) :
    0 < C.height m * C.height (R.map (m, h)) := by
  have hne : m ≠ s (p m) := fun e => hm ((C.height_eq_zero_iff hC hps).2 e)
  have := R.strictMonoOn_height C hps hU hC hm (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
    ⟨by linarith, h1⟩ h0
  simpa [R.map_zero m hU hne, C.height_section _ hC] using this

end SideHeight

/-- Over a periodic family of points, one member of which stays in the domain of a chart, a side
of the section may be chosen continuously and periodically. -/
theorem IsIntervalBundleWithZeroSection.exists_sideLift
    (hb : IsIntervalBundleWithZeroSection I J p s)
    (R : SideHeight I J p s U) {Γ : ℝ × ℝ → F} (hΓ : Continuous Γ)
    (hper : ∀ a, Periodic (fun t => Γ (a, t)) 1) (hΓU : ∀ q, Γ q ∈ U)
    {C : FibreChart I J p s} {a₁ : ℝ} (hloop : ∀ t, Γ (a₁, t) ∈ C.dom) :
    ∃ m : ℝ × ℝ → M, Continuous m ∧ (∀ a, Periodic (fun t => m (a, t)) 1) ∧
      ∀ q, p (m q) = Γ q ∧ m q ≠ s (p (m q)) := by
  classical
  have hch : ∀ b, ∃ C : FibreChart I J p s, b ∈ C.dom := hb.exists_fibreChart
  obtain ⟨hp, hs, hps, -⟩ := hb
  let Z : Set M := {m | p m ∈ U ∧ m ≠ s (p m) ∧ R.map (m, 1 / 2) = m}
  let π : Z → U := fun z => ⟨p z, z.2.1⟩
  have hπ : Continuous π := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hne : ∀ (D : FibreChart I J p s) (m : M), m ∈ Z → p m ∈ D.dom → D.height m ≠ 0 :=
    fun D m hm hD h0 => hm.2.1 ((D.height_eq_zero_iff hD hps).1 h0)
  have hsame : ∀ (D : FibreChart I J p s) (m m' : M), m ∈ Z → m' ∈ Z → p m' = p m →
      p m ∈ D.dom → 0 < D.height m * D.height m' → m' = m := fun D m m' hm hm' he hD hpos => by
    rw [← hm'.2.2, ← hm.2.2]
    exact R.map_congr D m m' _ hm.1 he hD hpos
  -- the lift of a point to the side given by a chart
  have hlift : ∀ (D : FibreChart I J p s) (y : F), y ∈ U → y ∈ D.dom → ∀ a : ℝ,
      a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → a ≠ 0 →
      R.map (D.point (y, a), 1 / 2) ∈ Z ∧ p (R.map (D.point (y, a), 1 / 2)) = y ∧
        0 < a * D.height (R.map (D.point (y, a), 1 / 2)) := fun D y hyU hyD a ha ha0 => by
    set m := D.point (y, a)
    have hpm : p m = y := D.proj_point y hyD a ha
    have hhm : D.height m = a := D.height_point y hyD a ha
    have hm0 : m ≠ s (p m) := fun e => ha0 (by
      rw [← hhm, e, hpm, D.height_section y hyD])
    have hpR : p (R.map (m, 1 / 2)) = y := by
      rw [R.proj_map m _ (hpm ▸ hyU) hm0 (by norm_num), hpm]
    have hpos := R.height_mul_height_map_pos D hps (hpm ▸ hyU) (hpm ▸ hyD) (by rwa [hhm])
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    refine ⟨⟨hpR ▸ hyU, fun e => ?_, R.map_congr D m _ _ (hpm ▸ hyU) (by rw [hpR, hpm])
      (hpm ▸ hyD) hpos⟩, hpR, hhm ▸ hpos⟩
    rw [e, hpR, D.height_section y hyD, mul_zero] at hpos
    exact hpos.false
  have hcov : IsCoveringMap π := fun x => by
    obtain ⟨D, hD⟩ := hch x
    let V : Set U := Subtype.val ⁻¹' (D.dom : Set F)
    let sgn : Bool → ℝ := fun b => if b then 1 / 4 else -(1 / 4)
    have hsgn : ∀ b, sgn b ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ sgn b ≠ 0 := fun b => by
      cases b <;> norm_num [sgn]
    let back : V × Bool → π ⁻¹' V := fun v =>
      ⟨⟨R.map (D.point (v.1.1.1, sgn v.2), 1 / 2),
          (hlift D _ v.1.1.2 v.1.2 _ (hsgn v.2).1 (hsgn v.2).2).1⟩, by
        show p _ ∈ D.dom
        rw [(hlift D _ v.1.1.2 v.1.2 _ (hsgn v.2).1 (hsgn v.2).2).2.1]
        exact v.1.2⟩
    refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
      ⟨inferInstance, V, hD, D.dom.isOpen.preimage continuous_subtype_val,
      (D.dom.isOpen.preimage continuous_subtype_val).preimage hπ,
      { toFun := fun z => (⟨π z.1, z.2⟩, decide (0 < D.height z.1.1))
        invFun := back
        left_inv := fun z => ?_
        right_inv := fun v => ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hlift D _ z.1.2.1 z.2 _
        (hsgn (decide (0 < D.height z.1.1))).1 (hsgn (decide (0 < D.height z.1.1))).2
      refine Subtype.ext (Subtype.ext (hsame D _ _ z.1.2 h1 h2 z.2 ?_))
      show 0 < D.height z.1.1 *
        D.height (R.map (D.point (p z.1.1, sgn (decide (0 < D.height z.1.1))), 1 / 2))
      rcases (hne D _ z.1.2 z.2).lt_or_gt with h | h
      · simp only [not_lt.2 h.le, decide_false, sgn, Bool.false_eq_true, if_false] at h3 ⊢
        exact mul_pos_of_neg_of_neg h (by linarith)
      · simp only [h, decide_true, sgn, if_true] at h3 ⊢
        exact mul_pos h (by linarith)
    · obtain ⟨h1, h2, h3⟩ := hlift D _ v.1.1.2 v.1.2 _ (hsgn v.2).1 (hsgn v.2).2
      refine Prod.ext (Subtype.ext (Subtype.ext h2)) ?_
      rcases v with ⟨v, _ | _⟩
      · simp only [sgn, Bool.false_eq_true, if_false] at h3
        simpa [back, sgn] using (by nlinarith : D.height (R.map (D.point (v.1.1,
          -(1 / 4)), 1 / 2)) ≤ 0)
      · simp only [sgn, if_true] at h3
        simpa [back, sgn] using (by nlinarith : 0 < D.height (R.map (D.point (v.1.1,
          1 / 4), 1 / 2)))
    · refine ((hπ.comp continuous_subtype_val).subtype_mk _).prodMk ?_
      refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_)
      have hc : ContinuousAt (fun z : π ⁻¹' V => D.height z.1.1) z :=
        (D.contMDiffAt_height _ z.2).continuousAt.comp_of_eq
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt rfl
      rcases (hne D _ z.1.2 z.2).lt_or_gt with h | h
      · filter_upwards [hc.eventually_lt_const h] with w hw
        simp [not_lt.2 hw.le, not_lt.2 h.le]
      · filter_upwards [hc.eventually_const_lt h] with w hw
        simp [hw, h]
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine continuous_prod_of_discrete_right.2 fun b => continuous_iff_continuousAt.2 fun v => ?_
      have hval : Continuous fun v : V => (v.1.1, sgn b) :=
        (continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const
      have hpt : ContinuousAt (fun v : V => D.point (v.1.1, sgn b)) v :=
        (D.contMDiffAt_point _ v.2 _ (hsgn b).1).continuousAt.comp_of_eq hval.continuousAt rfl
      have hpm : p (D.point (v.1.1, sgn b)) = v.1.1 := D.proj_point _ v.2 _ (hsgn b).1
      refine (R.contMDiffAt_map _ (1 / 2) (by rw [hpm]; exact v.1.2) (fun e => (hsgn b).2 ?_)
        (by norm_num)).continuousAt.comp_of_eq (hpt.prodMk continuousAt_const) rfl
      rw [← D.height_point _ v.2 _ (hsgn b).1, e, hpm, D.height_section _ v.2]
  obtain ⟨h1, -, -⟩ :=
    hlift C _ (hΓU (a₁, 0)) (hloop 0) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨fun q => (⟨Γ q, hΓU q⟩ : U), hΓ.subtype_mk _⟩ (a₁, 0) ⟨_, h1⟩
    (Subtype.ext (hlift C _ (hΓU (a₁, 0)) (hloop 0) (1 / 4) (by norm_num) (by norm_num)).2.1)
  have hGp : ∀ q, p (G q).1 = Γ q := fun q =>
    congrArg Subtype.val (congrFun hG q)
  -- the side is constant along the loop in the chart
  have hcl : ∀ t, 0 < C.height (G (a₁, 0)).1 * C.height (G (a₁, t)).1 := fun t => by
    have hcont : Continuous fun t => C.height (G (a₁, t)).1 :=
      continuous_iff_continuousAt.2 fun t => (C.contMDiffAt_height _
        (by rw [hGp]; exact hloop t)).continuousAt.comp_of_eq
          ((continuous_subtype_val.comp G.continuous).comp
            (continuous_const.prodMk continuous_id)).continuousAt rfl
    have hn : ∀ t, C.height (G (a₁, t)).1 ≠ 0 := fun t =>
      hne C _ (G (a₁, t)).2 (by rw [hGp]; exact hloop t)
    by_contra hle
    have h0 := mul_self_pos.2 (hn 0)
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
      (continuous_const.mul hcont).continuousOn ⟨not_lt.1 hle, h0.le⟩
    exact mul_ne_zero (hn 0) (hn u) hu
  let G' : ℝ × ℝ → Z := fun q => G (q.1, q.2 + 1)
  have heq : G' = G := hcov.eq_of_comp_eq
    (G.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) G.continuous
    (funext fun q => Subtype.ext (by
      show p (G (q.1, q.2 + 1)).1 = p (G q).1
      rw [hGp, hGp]; exact hper q.1 q.2))
    (a₁, 0) (Subtype.ext (hsame C _ _ (G (a₁, 0)).2 (G (a₁, 0 + 1)).2
      (by rw [hGp, hGp]; exact hper a₁ 0) (by rw [hGp]; exact hloop 0) (hcl _)))
  exact ⟨fun q => (G q).1, continuous_subtype_val.comp G.continuous,
    fun a t => congrArg Subtype.val (congrFun heq (a, t)), fun q => ⟨hGp q, (G q).2.2.1⟩⟩

end Canon
