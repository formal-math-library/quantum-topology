/-
A cap with a projective core.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Published5.CapBall
import Canon.Lemmas.Published5.ConcentricNeck
import Canon.Lemmas.Published5.ReplaceMetric
import Canon.Lemmas.Published5.ShellNeck
import Canon.Published5.RicciSurgery.Cap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-!
# A cap with a projective core

The complement of an open ball in real projective three-space is the quotient of the product of the
two-sphere and an interval by the antipodal map. It is no ball, since the path between two opposite
points of the two-sphere becomes a loop that does not contract.

* `Published5.isCore_compl_chartBall`: it is a core.
* `Published5.isEmpty_homeomorph_compl_chartBall`: it is no ball.
* `Published5.exists_isCap_compl_chartBall`: some metric has a cap with this core.
-/

open scoped Manifold ContDiff
open Metric Set FinRealProjectiveSpace

noncomputable section

namespace Published5

open RicciSurgery

/-- The point of `ℝ⁴` with the coordinate `t`, then those of `w`. -/
def withHead (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons t w.ofLp)

theorem ext_head {v w : EuclideanSpace ℝ (Fin 4)} (h : v 0 = w 0)
    (h' : ∀ i : Fin 3, v i.succ = w i.succ) : v = w := by
  ext a
  cases a using Fin.cases
  exacts [h, h' _]

theorem withHead_ne_zero {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) (t : ℝ) :
    withHead w t ≠ 0 := fun h => hw (by
  ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.succ) h)

/-- The line through the point `(t, w)` of `ℝ⁴`. -/
def lineThrough {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) (t : ℝ) : FinRealProjectiveSpace 3 :=
  Projectivization.mk ℝ (withHead w t) (withHead_ne_zero hw t)

theorem continuous_lineThrough {X : Type*} [TopologicalSpace X] {w : X → EuclideanSpace ℝ (Fin 3)}
    (hw : Continuous w) (h0 : ∀ x, w x ≠ 0) {t : X → ℝ} (ht : Continuous t) :
    Continuous fun x => lineThrough (h0 x) (t x) := by
  have h : Continuous fun x => withHead (w x) (t x) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by
      cases a using Fin.cases with
      | zero => exact ht
      | succ i => exact (PiLp.continuous_apply 2 _ i).comp hw)
  exact (isQuotientMap_mk 3).continuous.comp (h.subtype_mk fun x => withHead_ne_zero (h0 x) _)

theorem lineThrough_eq_iff {w w' : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) (hw' : w' ≠ 0)
    {t t' : ℝ} : lineThrough hw t = lineThrough hw' t' ↔ ∃ a : ℝ, a • w' = w ∧ a * t' = t := by
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).trans (exists_congr fun a => ⟨fun h => ⟨?_, ?_⟩,
    fun h => ?_⟩)
  · ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.succ) h
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  · refine ext_head h.2 fun i => ?_
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h.1

/-- The ball of radius `R` about the first point of projective space. -/
abbrev chartBall (R : ℝ) : Set (FinRealProjectiveSpace 3) :=
  (affineChart (n := 3) 0).symm '' ball 0 R

theorem affineLift_zero (y : EuclideanSpace ℝ (Fin 3)) : affineLift 0 y = withHead y 1 :=
  ext_head (affineLift_apply_same 0 y) fun i => affineLift_apply_succAbove 0 y i

/-- The line through `(t, w)` lies in the ball of radius `R` exactly when `‖w‖ < R |t|`. -/
theorem mk_mem_chartBall {R : ℝ} {w : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : withHead w t ≠ 0) : (Projectivization.mk ℝ (withHead w t) h : FinRealProjectiveSpace 3) ∈
      chartBall R ↔ ‖w‖ < R * |t| := by
  constructor
  · rintro ⟨y, hy, hy'⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hy'.symm
    rw [affineLift_zero] at ha
    have ht : a * 1 = t := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) ha
    have hw' : a • y = w := by
      ext i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.succ) ha
    have ha0 : a ≠ 0 := fun h' => h (by rw [← ha, h', zero_smul])
    rw [← ht, ← hw', norm_smul, Real.norm_eq_abs, mul_comm, mul_one]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hy) (abs_pos.2 ha0)
  · intro hw
    have ht : t ≠ 0 := by
      rintro rfl
      rw [abs_zero, mul_zero] at hw
      exact hw.not_ge (norm_nonneg w)
    refine ⟨t⁻¹ • w, ?_, (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨t⁻¹, ?_⟩⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_lt_iff₀ (abs_pos.2 ht),
        mul_comm]
      exact hw
    · rw [affineLift_zero]
      exact ext_head (inv_mul_cancel₀ ht) fun i => rfl

/-- The complement of an open ball in real projective three-space is a core: the quotient of the
product of the two-sphere and an interval by the antipodal map. -/
theorem isCore_compl_chartBall {R : ℝ} (hR : 0 < R) : IsCore (chartBall R)ᶜ := by
  have h0 (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : (w : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    ne_zero_of_mem_unit_sphere w
  refine .inr ⟨fun p => lineThrough (h0 p.1) (p.2 / R), continuous_lineThrough
    (continuous_subtype_val.comp continuous_fst) _
    ((continuous_subtype_val.comp continuous_snd).div_const R), ?_, fun p q => ?_⟩
  · ext x
    constructor
    · rintro ⟨p, rfl⟩ h
      refine ((mk_mem_chartBall (withHead_ne_zero (h0 p.1) _)).1 h).not_ge ?_
      rw [norm_eq_of_mem_sphere, abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR.ne']
      exact mem_closedBall_zero_iff.1 p.2.2
    · induction x using Projectivization.ind with
      | h v hv =>
      obtain ⟨w, t, rfl⟩ : ∃ w t, withHead w t = v :=
        ⟨WithLp.toLp 2 fun i => v i.succ, v 0, ext_head rfl fun _ => rfl⟩
      intro hx
      replace hx : R * |t| ≤ ‖w‖ := not_lt.1 fun h => hx ((mk_mem_chartBall hv).2 h)
      have hn : 0 < ‖w‖ := norm_pos_iff.2 fun hw => hv (by
        subst hw
        rw [norm_zero] at hx
        exact ext_head (abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hx hR)
          (abs_nonneg t))) fun _ => rfl)
      refine ⟨⟨⟨‖w‖⁻¹ • w, ?_⟩, ⟨‖w‖⁻¹ * (R * t), ?_⟩⟩,
        (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖w‖⁻¹, ext_head ?_ fun i => rfl⟩⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_norm, norm_mul,
          Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hn, mul_one]
        exact hx
      · change ‖w‖⁻¹ * t = ‖w‖⁻¹ * (R * t) / R
        field_simp
  · refine (lineThrough_eq_iff _ _).trans ⟨?_, ?_⟩
    · rintro ⟨a, h, h'⟩
      have ha : |a| = 1 := by
        have := congrArg norm h
        rwa [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
          Real.norm_eq_abs] at this
      have hq : a * q.2 = p.2 := by
        rw [← mul_div_assoc] at h'
        exact (div_left_inj' hR.ne').1 h'
      rcases (abs_eq zero_le_one).1 ha with rfl | rfl
      · exact .inl (Prod.ext (Subtype.ext (by rw [← h, one_smul]))
          (Subtype.ext (by rw [← hq, one_mul])))
      · exact .inr (Prod.ext (Subtype.ext (by
          change _ = -(p.1 : EuclideanSpace ℝ (Fin 3))
          rw [← h, neg_one_smul, neg_neg])) (Subtype.ext (by
          change _ = -(p.2 : ℝ)
          rw [← hq, neg_one_mul, neg_neg])))
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _, one_mul _⟩
      · refine ⟨-1, ?_, ?_⟩
        · change (-1 : ℝ) • -(p.1 : EuclideanSpace ℝ (Fin 3)) = _
          rw [neg_one_smul, neg_neg]
        · change -1 * (-(p.2 : ℝ) / R) = _
          ring

/-- The projection of the sphere onto real projective space is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj 3) :=
  isLocalHomeomorph_iff_isCoveringMap.1 isLocalDiffeomorph_proj.isLocalHomeomorph

/-- The complement of an open ball in real projective three-space is no ball: the path between two
opposite points of the two-sphere becomes a loop that does not contract. -/
theorem isEmpty_homeomorph_compl_chartBall (R : ℝ) :
    IsEmpty (((chartBall R)ᶜ : Set (FinRealProjectiveSpace 3)) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun h => ?_⟩
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    (nonempty_closedBall.2 zero_le_one)
  have : SimplyConnectedSpace ((chartBall R)ᶜ : Set (FinRealProjectiveSpace 3)) :=
    h.toHomotopyEquiv.simplyConnectedSpace
  have hS : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨u⟩ := hS.nonempty
  let γ := PathConnectedSpace.somePath u (-u)
  have hc (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ‖withHead w 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    change √(‖(0 : ℝ)‖ ^ 2 + ∑ i, ‖(w : EuclideanSpace ℝ (Fin 3)) i‖ ^ 2) = 1
    rw [norm_zero, zero_pow two_ne_zero, zero_add, ← EuclideanSpace.norm_eq, norm_eq_of_mem_sphere]
  let c (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨withHead w 0, mem_sphere_zero_iff_norm.2 (hc w)⟩
  have hcc : Continuous c := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by
    cases a using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)).subtype_mk _
  have hcn : c (-u) = -c u := Subtype.ext (ext_head neg_zero.symm fun i => rfl)
  have hcV (w) : proj 3 (c w) ∉ chartBall R := fun h => by
    have := (mk_mem_chartBall _).1 h
    rw [abs_zero, mul_zero] at this
    exact this.not_ge (norm_nonneg _)
  let δ : Path (⟨proj 3 (c u), hcV u⟩ : ((chartBall R)ᶜ : Set (FinRealProjectiveSpace 3)))
      ⟨proj 3 (c u), hcV u⟩ :=
    { toFun := fun t => ⟨proj 3 (c (γ t)), hcV _⟩
      continuous_toFun := ((continuous_proj 3).comp (hcc.comp γ.continuous)).subtype_mk _
      source' := by simp
      target' := Subtype.ext (by
        change proj 3 (c (γ 1)) = _
        rw [γ.target, hcn]
        exact proj_eq_proj_iff.2 (.inr rfl)) }
  have key := (SimplyConnectedSpace.paths_homotopic δ (.refl _)).map
    (⟨_, continuous_subtype_val⟩ : C(((chartBall R)ᶜ : Set (FinRealProjectiveSpace 3)), _))
  have h0 : δ.map continuous_subtype_val 0 = proj 3 (c u) := Path.source _
  have h1 := isCoveringMap_proj.liftPath_apply_one_eq_of_homotopicRel key (c u) h0 rfl
  have h2 : (⟨c ∘ γ, hcc.comp γ.continuous⟩ : C(unitInterval, _)) =
      isCoveringMap_proj.liftPath _ (c u) h0 :=
    (isCoveringMap_proj.eq_liftPath_iff' h0).2 ⟨rfl, congrArg c γ.source⟩
  have h3 : ContinuousMap.const unitInterval (c u) = isCoveringMap_proj.liftPath _ (c u) rfl :=
    (isCoveringMap_proj.liftPath_const rfl).symm
  have h4 : c (γ 1) = c u :=
    (DFunLike.congr_fun h2 1).trans (h1.trans (DFunLike.congr_fun h3 1).symm)
  rw [γ.target, hcn] at h4
  exact ne_neg_of_mem_unit_sphere ℝ (c u) h4.symm

/-- Real projective three-space has a metric with a cap whose core is the complement of a ball. -/
theorem exists_isCap_compl_chartBall {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : RiemannianMetric 3 (FinRealProjectiveSpace 3)) (x : FinRealProjectiveSpace 3)
      (e : OpenPartialHomeomorph (FinRealProjectiveSpace 3) (EuclideanSpace ℝ (Fin 3))),
      IsCap ε g x (chartBall (neckRadius ε ^ 2))ᶜ e := by
  have h1 : 1 < neckRadius ε :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hε) (Real.sqrt_pos.2 two_pos))
  set R := neckRadius ε ^ 2 with hRdef
  have hR : 1 < R := one_lt_pow₀ h1 two_ne_zero
  have hR0 : 0 < R := one_pos.trans hR
  obtain ⟨h⟩ := FloerAnalysis.exists_riemannianMetric (M := FinRealProjectiveSpace 3)
    (E := EuclideanSpace ℝ (Fin 3))
  have hf := affineChart_mem_maximalAtlas (n := 3) 0
  set f := affineChart (n := 3) 0
  have hft (s) : s ⊆ f.target := subset_univ s
  obtain ⟨F, hF, -⟩ := exists_metric_replace h hf hR0 (lt_two_mul_self hR0) (hft _)
  obtain ⟨G, hG⟩ := exists_metric_capFactor (E := EuclideanSpace ℝ (Fin 3))
    (contDiff_closing one_pos zero_le_two)
  obtain ⟨z, e, he, hes⟩ := exists_isNeck_shell (g := F G) hf hε (hft _) fun y hy hy1 => by
    rw [hF G y hy, hG y]
    ext u v
    rw [radialMetric_apply, capFactor_closing_eq (one_le_pow₀ hy1)]
    rfl
  have hV : IsClosed (chartBall R)ᶜ :=
    (f.isOpen_image_symm_of_subset_target isOpen_ball (hft _)).isClosed_compl
  have hU (r : ℝ) : IsOpen (f.symm '' closedBall 0 r)ᶜ :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (f.continuousOn_symm.mono (hft _))).isClosed.isOpen_compl
  have hVU : (chartBall R)ᶜ ⊆ (f.symm '' closedBall 0 1)ᶜ :=
    compl_subset_compl.2 (image_mono (closedBall_subset_ball hR))
  have hes' : e.source = (f.symm '' closedBall 0 1)ᶜ \ (chartBall R)ᶜ := by
    rw [hes, (f.symm.injOn.mono (hft _)).image_sdiff_subset (closedBall_subset_ball hR),
      sdiff_compl, inter_comm]
    rfl
  refine ⟨F G, lineThrough (w := EuclideanSpace.single 0 1) (by simp) 0, e,
    isCore_compl_chartBall hR0, ⟨z, he⟩, ?_, ?_, ?_⟩
  · rw [hes', inter_closure_sdiff hV (hU 1) hVU]
  · rw [hes', union_sdiff_cancel hVU]
    exact hU 1
  · refine interior_maximal (compl_subset_compl.2 (image_mono ball_subset_closedBall)) (hU R) ?_
    rintro ⟨y, -, hy⟩
    have : _ ∈ affineDomain 3 0 := hy ▸ f.map_target (mem_univ y)
    exact this rfl

end Published5
