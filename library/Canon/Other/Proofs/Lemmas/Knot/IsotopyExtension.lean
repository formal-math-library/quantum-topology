import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Isotopy extension for knots

A smooth family of knots is realised by an ambient isotopy, so its members have one knot type.
The proof moves a knot to each sufficiently close one by the flow-free isotopy
`x ↦ x + φ τ • X x`, where `X` is a vector field with small derivative carrying one curve onto
the other.
-/

noncomputable section

open scoped ContDiff Manifold NNReal Topology
open Set Filter Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A vector field with derivative of norm at most `1/2` everywhere gives an ambient isotopy
from the identity to `x ↦ x + X x`. -/
theorem exists_ambientIsotopy_of_small {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ ψ : AmbientIsotopy, ∀ x, ψ.toFun 1 x = x + X x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, h₀, h₁, -⟩ := exists_isotopy_of_small hX hsmall
  exact ⟨⟨T, U, hT, hU, hUT, hTU, h₀⟩, h₁⟩

/-- Near a point of a smooth regular closed simple curve there is a smooth function inverting
the curve modulo the period. -/
theorem Knot.exists_local_parameter (K : Knot) (t₀ : ℝ) :
    ∃ U ∈ 𝓝 (K.curve t₀), ∃ τ : E → ℝ, ContDiffOn ℝ ∞ τ U ∧
      ∀ t, K.curve t ∈ U → ((τ (K.curve t) : ℝ) : UnitAddCircle) = t := by
  set γ := K.curve with hγ
  have hv := K.deriv_curve_ne_zero t₀
  set v := deriv γ t₀ with hvdef
  let l : E →L[ℝ] ℝ := innerSL ℝ v
  have hlv : l v ≠ 0 := by simpa [l] using hv
  have hf : ContDiff ℝ ∞ (l ∘ γ) := l.contDiff.comp K.contDiff_curve
  have hfd : HasFDerivAt (l ∘ γ)
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (l v) hlv) : ℝ →L[ℝ] ℝ)) t₀ := by
    have := l.hasFDerivAt.comp_hasDerivAt t₀
      ((K.contDiff_curve.differentiable (by simp) t₀).hasDerivAt)
    refine this.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [hvdef, hγ, ContinuousLinearEquiv.unitsEquivAut]
  set g := hf.contDiffAt.toOpenPartialHomeomorph (l ∘ γ) hfd (by simp) with hg
  have hsrc := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (g.open_source.mem_nhds hsrc)
  set d := min r (1 / 2) with hd
  have hdpos : 0 < d := lt_min hr (by norm_num)
  set C := γ '' (Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ Metric.ball t₀ d) with hC
  have hCc : IsClosed C :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image K.contDiff_curve.continuous).isClosed
  have hnC : γ t₀ ∉ C := by
    rintro ⟨t, ⟨ht, htb⟩, e⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq).mp (K.coe_eq_of_curve_eq e))
    simp at hk
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at htb
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [ht.2]
    · rw [show t - t₀ = 0 by simp at hk; linarith, abs_zero] at htb
      linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith [ht.1]
  set V := g.target ∩ g.symm ⁻¹' {t | deriv (l ∘ γ) t ≠ 0} with hVdef
  have hV : V ∈ 𝓝 (l (γ t₀)) := by
    refine (g.isOpen_inter_preimage_symm
      (isOpen_ne_fun (hf.continuous_deriv (by simp)) continuous_const)).mem_nhds
      ⟨hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hfd (by simp), ?_⟩
    show deriv (l ∘ γ) (g.symm (l (γ t₀))) ≠ 0
    rw [show g.symm (l (γ t₀)) = t₀ from g.left_inv hsrc, hfd.hasDerivAt.deriv]
    simp [ContinuousLinearEquiv.unitsEquivAut]
    simpa using hlv
  have hVs : ∀ y ∈ V, ContDiffAt ℝ ∞ g.symm y := fun y hy =>
    g.contDiffAt_symm (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hy.2)) hy.1
      (((hf.differentiable (by simp) (g.symm y)).hasDerivAt).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun x => by simp [ContinuousLinearEquiv.unitsEquivAut]))
      hf.contDiffAt
  have : ∀ᶠ y in 𝓝 (γ t₀), y ∉ C ∧ l y ∈ V :=
    Filter.Eventually.and (hCc.isOpen_compl.mem_nhds hnC) (l.continuous.continuousAt.eventually hV)
  refine ⟨_, this, g.symm ∘ l, fun y hy =>
    (((hVs _ hy.2).comp y l.contDiff.contDiffAt)).contDiffWithinAt, fun t ht => ?_⟩
  set t' := t - round (t - t₀) with ht'
  have hper : γ t' = γ t := by
    simpa [ht'] using (K.periodic_curve.int_mul (round (t - t₀))).sub_eq t
  have hmem : t' ∈ Icc (t₀ - 1 / 2) (t₀ + 1 / 2) := by
    have := abs_sub_round (t - t₀)
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  have hball' : t' ∈ Metric.ball t₀ r := by
    have hb : t' ∈ Metric.ball t₀ d := by
      by_contra h
      exact ht.1 ⟨t', ⟨hmem, h⟩, hper⟩
    exact Metric.ball_subset_ball (min_le_left _ _) hb
  have : g.symm (l (γ t)) = t' := by rw [← hper]; exact g.left_inv (hball hball')
  show ((g.symm (l (γ t)) : ℝ) : UnitAddCircle) = t
  rw [this, ht', AddCircle.coe_sub]
  simp [show ((round (t - t₀) : ℝ) : UnitAddCircle) = 0 from
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨round (t - t₀), by simp⟩]

/-- Knots in a smooth family have the type of each sufficiently close member. -/
theorem Knot.eventually_type_eq {H : ℝ → ℝ → E} (hH : ContDiff ℝ ∞ (uncurry H)) {u₀ : ℝ}
    {K₀ : Knot} (hK₀ : K₀.curve = H u₀) :
    ∀ᶠ u in 𝓝 u₀, ∀ K : Knot, K.curve = H u → K.type = K₀.type := by
  classical
  let T : ℝ × E → Set E := fun p => {v | (p.1 = u₀ → v = 0) ∧
    ∀ t, Periodic (H p.1) 1 → K₀.curve t = p.2 → v = H p.1 t - H u₀ t}
  have hT : ∀ p, Convex ℝ (T p) := fun p v hv w hw a b _ _ hab =>
    ⟨fun h => by rw [hv.1 h, hw.1 h]; simp,
      fun t hp ht => by rw [hv.2 t hp ht, hw.2 t hp ht, ← add_smul, hab, one_smul]⟩
  have himg : IsClosed (range K₀.curve) :=
    (K₀.periodic_curve.compact_of_continuous one_ne_zero K₀.contDiff_curve.continuous).isClosed
  have hloc : ∀ p, ∃ U ∈ 𝓝 p, ∃ g : ℝ × E → E,
      ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ g U ∧ ∀ q ∈ U, g q ∈ T q := by
    intro p
    by_cases hp : p.2 ∈ range K₀.curve
    · obtain ⟨t₀, ht₀⟩ := hp
      obtain ⟨U, hU, τ, hτ, hτU⟩ := K₀.exists_local_parameter t₀
      rw [ht₀] at hU
      refine ⟨Prod.snd ⁻¹' U, continuous_snd.continuousAt hU,
        fun q => H q.1 (τ q.2) - H u₀ (τ q.2), ?_, fun q hq => ⟨fun h => by simp [h],
        fun t hper ht => ?_⟩⟩
      · rw [contMDiffOn_iff_contDiffOn]
        have hτ' : ContDiffOn ℝ ∞ (fun q : ℝ × E => τ q.2) (Prod.snd ⁻¹' U) :=
          hτ.comp contDiff_snd.contDiffOn fun q hq => hq
        exact (hH.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hτ')).sub
          (hH.comp_contDiffOn (contDiffOn_const.prodMk hτ'))
      · have hc := hτU t (ht ▸ hq)
        rw [ht] at hc
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hc)
        simp at hk
        have hτt : τ q.2 = t - k := by linarith
        have hper₀ : Periodic (H u₀) 1 := hK₀ ▸ K₀.periodic_curve
        show H q.1 (τ q.2) - H u₀ (τ q.2) = _
        rw [hτt]
        have e1 := (hper.int_mul k).sub_eq t
        have e2 := (hper₀.int_mul k).sub_eq t
        simp at e1 e2
        rw [e1, e2]
    · exact ⟨Prod.snd ⁻¹' (range K₀.curve)ᶜ,
        continuous_snd.continuousAt (himg.isOpen_compl.mem_nhds hp), fun _ => 0,
        contMDiffOn_const, fun q hq => ⟨fun _ => rfl, fun t _ ht => absurd ⟨t, ht⟩ hq⟩⟩
  obtain ⟨X₀, hX₀⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × E) hT hloc
  have hXs : ContDiff ℝ ∞ X₀ := contMDiff_iff_contDiff.mp X₀.contMDiff
  obtain ⟨R, hR, hsub⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (K₀.periodic_curve.compact_of_continuous one_ne_zero
      K₀.contDiff_curve.continuous).isBounded |>.imp fun R h => (⟨le_max_right R 1, h⟩ :
        (1 : ℝ) ≤ max R 1 ∧ _)
  let χ : ContDiffBump (0 : E) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  set X : ℝ × E → E := fun p => χ p.2 • X₀ p with hX
  have hXd : ContDiff ℝ ∞ X := (χ.contDiff.comp contDiff_snd).smul hXs
  have hout : ∀ p : ℝ × E, max R 1 + 1 < ‖p.2‖ → X p = 0 := fun p hp => by
    rw [hX]
    simp [χ.zero_of_le_dist (x := p.2) (by simpa [dist_eq_norm] using hp.le)]
  have hslice : ∀ u, ContDiff ℝ ∞ fun x => X (u, x) := fun u =>
    hXd.comp (contDiff_const.prodMk contDiff_id)
  have hfd : ∀ u x, fderiv ℝ (fun y => X (u, y)) x =
      (fderiv ℝ X (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun u x =>
    ((hXd.differentiable (by simp) (u, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right u x)).fderiv
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ Metric.closedBall (0 : E) (max R 1 + 1),
      ‖fderiv ℝ (fun y => X (u, y)) x‖₊ < 1 / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun p : ℝ × E => ‖fderiv ℝ (fun y => X (p.1, y)) p.2‖₊ := by
      simp_rw [hfd]
      exact (((hXd.continuous_fderiv (by simp))).clm_comp continuous_const).nnnorm
    have h0 : fderiv ℝ (fun y => X (u₀, y)) x = 0 := by
      rw [show (fun y => X (u₀, y)) = fun _ => (0 : E) from
        funext fun y => by simp [hX, (hX₀ (u₀, y)).1 rfl]]
      simp
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [h0]))
  filter_upwards [hev] with u hu K hK
  have hsmall : ∀ x, ‖fderiv ℝ (fun y => X (u, y)) x‖₊ ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : E) (max R 1 + 1)
    · exact (hu x hx).le
    · have he : (fun y => X (u, y)) =ᶠ[𝓝 x] fun _ => (0 : E) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        exact hout (u, y) (by simpa using hy)
      simp [he.fderiv_eq]
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_small (hslice u) hsmall
  refine (Knot.type_eq_of_ambientIsotopy ψ .id fun t => ?_).symm
  have hd : X₀ (u, K₀.curve t) = H u t - H u₀ t :=
    (hX₀ (u, K₀.curve t)).2 t (hK ▸ K.periodic_curve) rfl
  have hχ : χ (K₀.curve t) = 1 := χ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (le_max_left _ _) (hsub ⟨t, rfl⟩))
  rw [hψ, hX]
  show K₀.curve t + χ (K₀.curve t) • X₀ (u, K₀.curve t) = K.curve t
  rw [hχ, one_smul, hd, hK, hK₀]
  exact add_sub_cancel _ _

/-- The members of a smooth family of knots over an interval have one knot type. -/
theorem Knot.type_eq_of_family {H : ℝ → ℝ → E} (hH : ContDiff ℝ ∞ (uncurry H)) {a b : ℝ}
    (hfam : ∀ u ∈ uIcc a b, ∃ K : Knot, K.curve = H u) {Ka Kb : Knot} (ha : Ka.curve = H a)
    (hb : Kb.curve = H b) : Ka.type = Kb.type := by
  choose K hK using hfam
  let f : uIcc a b → KnotType := fun u => (K u u.2).type
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).mpr fun u => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (Knot.eventually_type_eq hH (hK u u.2))] with v hv
    exact hv _ (hK v v.2)
  have hpre : PreconnectedSpace (uIcc a b) :=
    Subtype.preconnectedSpace isPreconnected_uIcc
  calc Ka.type = f ⟨a, left_mem_uIcc⟩ := Knot.type_eq_of_curve_eq (ha.trans (hK _ _).symm)
    _ = f ⟨b, right_mem_uIcc⟩ := hf.apply_eq_of_isPreconnected isPreconnected_univ
          (mem_univ _) (mem_univ _)
    _ = Kb.type := Knot.type_eq_of_curve_eq ((hK _ _).trans hb.symm)

end Canon
