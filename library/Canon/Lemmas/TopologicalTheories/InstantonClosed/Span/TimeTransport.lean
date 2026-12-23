/-
Transports along a curve of a family of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.SeparatingTrace
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.Analysis.SmoothDivision

/-!
# Transports of a family of connections

The transports along a curve of two connections differ by the integral of the difference of the
two values on the velocity.  Thus along a smooth family of connections the transport is
differentiable, with the variation along the velocity of the family, and it tends to the transport
of a uniform limit.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_curveTransport_time`: the derivative in the time.
* `FarTopology.InstantonClosed.tendsto_curveTransport_uniform`: the limit.
* `FarTopology.InstantonClosed.exists_separating_loops`: finitely many loops separate a connection
  from the times away from its own and from the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)

include hc

/-- The transports of two connections differ by an integral of the difference of their values on
the velocity. -/
theorem star_mul_curveTransport_eq {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
    (τ : ℝ) :
    star (curveTransport e A c τ) * curveTransport e B c τ = 1 + ∫ σ in (0 : ℝ)..τ,
      star (curveTransport e A c σ) * (alongCurve e A c σ - alongCurve e B c σ) *
        curveTransport e B c σ := by
  obtain ⟨S, hS⟩ : ∃ S : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, S q = star q :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := star, map_add' := star_add, map_smul' := fun c q => by simp }, fun _ => rfl⟩
  have hd : ∀ σ, HasDerivAt (fun σ => star (curveTransport e A c σ) * curveTransport e B c σ)
      (star (curveTransport e A c σ) * (alongCurve e A c σ - alongCurve e B c σ) *
        curveTransport e B c σ) σ := fun σ => by
    have h := (S.hasFDerivAt.comp_hasDerivAt σ (hasDerivAt_curveTransport e hc hA σ)).fun_mul
      (hasDerivAt_curveTransport e hc hB σ)
    simp only [Function.comp_def, hS, StarMul.star_mul, star_neg,
      Quaternion.star_eq_neg.2 (re_alongCurve e hA c σ), neg_neg] at h
    refine h.congr_deriv ?_
    simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
    abel
  have hcont : Continuous fun σ => star (curveTransport e A c σ) *
      (alongCurve e A c σ - alongCurve e B c σ) * curveTransport e B c σ :=
    ((continuous_star.comp (continuous_curveTransport e hc hA)).mul
      ((contDiff_alongCurve e hc hA).continuous.sub
        (contDiff_alongCurve e hc hB).continuous)).mul (continuous_curveTransport e hc hB)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hd σ)
    (hcont.intervalIntegrable _ _), curveTransport_zero e hc hA, curveTransport_zero e hc hB,
    star_one, one_mul, add_sub_cancel]

/-- The distance of two transports is at most the integral of the distance of the values. -/
theorem norm_curveTransport_sub_form_le {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖curveTransport e B c τ - curveTransport e A c τ‖ ≤
      ∫ σ in (0 : ℝ)..τ, ‖alongCurve e A c σ - alongCurve e B c σ‖ := by
  have h : curveTransport e B c τ - curveTransport e A c τ = curveTransport e A c τ *
      (star (curveTransport e A c τ) * curveTransport e B c τ - 1) := by
    rw [mul_sub, mul_one, ← mul_assoc, (star_mul_curveTransport e hc hA τ).2, one_mul]
  rw [h, norm_mul, norm_curveTransport e hc hA, one_mul, star_mul_curveTransport_eq e hc hA hB,
    add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_integral_norm hτ).trans (le_of_eq ?_)
  exact intervalIntegral.integral_congr fun σ _ => by
    simp [norm_curveTransport e hc hA, norm_curveTransport e hc hB]

/-- The values on a curve are bounded by the size of the form. -/
theorem exists_norm_alongCurve_le :
    ∃ K, 0 ≤ K ∧ ∀ (b : Form M) (R : ℝ), (∀ a x, ‖b a x‖ ≤ R) →
      ∀ σ ∈ Icc (0 : ℝ) 1, ‖alongCurve e b c σ‖ ≤ K * R := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun σ => frameSpeed e c σ 1) (contDiff_frameSpeed e hc 1).continuous.continuousOn
  refine ⟨3 * max K 0, by positivity, fun b R hb σ hσ => ?_⟩
  rw [alongCurve_eq_frameSpeed]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ => max K 0 * R) fun a _ => ?_).trans
    (le_of_eq (by simp; ring)))
  rw [norm_smul]
  exact mul_le_mul (((norm_le_pi_norm _ a).trans (hK σ hσ)).trans (le_max_left _ _)) (hb a _)
    (norm_nonneg _) (le_max_right _ _)

/-- The variation of the transport is bounded by the size of the form. -/
theorem exists_norm_curveVariation_le :
    ∃ K, 0 ≤ K ∧ ∀ (A b : Form M) (R : ℝ), IsConnection A → (∀ a x, ‖b a x‖ ≤ R) →
      ‖curveVariation e A b c 1‖ ≤ K * R := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_alongCurve_le e hc
  refine ⟨K, hK0, fun A b R hA hb => ?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * R) fun σ hσ => ?_).trans
    (le_of_eq (by norm_num))
  rw [uIoc_of_le zero_le_one] at hσ
  simp only [norm_mul, norm_star, norm_curveTransport e hc hA, one_mul, mul_one]
  exact hK b R hb σ ⟨hσ.1.le, hσ.2⟩

/-- The variation is linear in the form. -/
theorem curveVariation_sub_smul {A u v : Form M} (hA : IsConnection A) (hu : IsConnection u)
    (hv : IsConnection v) (r τ : ℝ) :
    curveVariation e A (u - r • v) c τ =
      curveVariation e A u c τ - r • curveVariation e A v c τ := by
  have ha : ∀ σ, alongCurve e (u - r • v) c σ = alongCurve e u c σ - r • alongCurve e v c σ :=
    fun σ => by
      simp only [alongCurve, Pi.sub_apply, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib,
        Finset.smul_sum, smul_comm r]
  simp only [curveVariation, ha, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have h₁ := (continuous_variationIntegrand e hc hA hu).intervalIntegrable (μ := volume) 0 τ
  have h₂ := (continuous_variationIntegrand e hc hA hv).intervalIntegrable (μ := volume) 0 τ
  exact (intervalIntegral.integral_sub h₁ (h₂.smul r)).trans
    (congrArg (_ - ·) (intervalIntegral.integral_smul r _))

variable {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
  (hAs : ∀ a, IsSmoothFamily fun t => A t a)

include hA hAs

omit hA in
/-- The values of a smooth family on the velocity are smooth in both times. -/
theorem contDiff_alongCurve_time :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => alongCurve e (A p.2) c p.1 := by
  simp only [alongCurve_eq_frameSpeed]
  refine ContDiff.sum fun a _ => ContDiff.fun_smul ?_ ?_
  · exact contDiff_pi.1 ((contDiff_frameSpeed e hc 1).comp (f := fun p : ℝ × ℝ => p.1)
      contDiff_fst) a
  · exact contMDiff_iff_contDiff.1
      ((hAs a).comp (contDiff_snd.contMDiff.prodMk (hc.comp contDiff_fst.contMDiff)))

/-- The transports of a smooth family are smooth in both times. -/
theorem contDiff_curveTransport_time :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => curveTransport e (A p.2) c p.1 := by
  have hF := contDiff_alongCurve_time e hc hAs
  have hre : ∀ p : ℝ × ℝ, (alongCurve e (A p.2) c p.1).re = 0 := fun p =>
    re_alongCurve e (hA p.2) c p.1
  refine (show (fun p : ℝ × ℝ => curveTransport e (A p.2) c p.1) =
    LinearTransport.transport 0 fun p => alongCurve e (A p.2) c p.1 from funext fun p => ?_) ▸
    LinearTransport.contDiff_transport 0 hF
  have h := eq_curveTransport_mul e hc (hA p.2) convex_univ (mem_univ 0)
    (u := fun r => LinearTransport.transport 0 (fun z => alongCurve e (A z.2) c z.1) (r, p.2))
    (fun r _ => (LinearTransport.hasDerivAt_transport 0 hF r p.2).hasDerivWithinAt)
    (mem_univ p.1)
  rw [show LinearTransport.transport 0 (fun z => alongCurve e (A z.2) c z.1) (0, p.2) = 1 from
    LinearTransport.transport_zero 0 hF hre p.2, mul_one] at h
  exact h.symm

omit hA hc in
/-- The derivative in the time of the values on the velocity. -/
theorem hasDerivAt_alongCurve_time (σ t : ℝ) :
    HasDerivAt (fun r => alongCurve e (A r) c σ)
      (alongCurve e (fun a x => deriv (fun s => A s a x) t) c σ) t := by
  simp only [alongCurve_eq_frameSpeed]
  exact HasDerivAt.fun_sum fun a _ =>
    (((contDiff_time (hAs a) (c σ)).differentiable (by simp) t).hasDerivAt).fun_const_smul _

/-- **The derivative of the transport along a family** is the variation along its velocity. -/
theorem hasDerivAt_curveTransport_time (t : ℝ) :
    HasDerivAt (fun r => curveTransport e (A r) c 1)
      (-(curveTransport e (A t) c 1 *
        curveVariation e (A t) (fun a x => deriv (fun s => A s a x) t) c 1)) t := by
  set G : ℝ → ℝ → ℍ[ℝ] := fun r σ => star (curveTransport e (A t) c σ) *
    (alongCurve e (A t) c σ - alongCurve e (A r) c σ) * curveTransport e (A r) c σ
  have hT := contDiff_curveTransport_time e hc hA hAs
  have hF := contDiff_alongCurve_time e hc hAs
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2 :=
    ((LinearTransport.contDiff_quaternion_star.comp
      (hT.comp (f := fun p : ℝ × ℝ => (p.2, t)) (by fun_prop))).mul
      ((hF.comp (f := fun p : ℝ × ℝ => (p.2, t)) (by fun_prop)).sub
        (hF.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop)))).mul
      (hT.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop))
  have hd : ∀ r σ, HasDerivAt (fun r => G r σ) (deriv (fun r => G r σ) r) r := fun r σ =>
    ((hG.comp (f := fun r : ℝ => (r, σ)) (by fun_prop)).differentiable (by simp) r).hasDerivAt
  have hG' : ∀ σ, deriv (fun r => G r σ) t = -(star (curveTransport e (A t) c σ) *
      alongCurve e (fun a x => deriv (fun s => A s a x) t) c σ * curveTransport e (A t) c σ) :=
    fun σ => by
      have hTd := ((hT.comp (f := fun r : ℝ => (σ, r)) (by fun_prop)).differentiable
        (by simp) t).hasDerivAt
      have h := ((((hasDerivAt_alongCurve_time e (c := c) hAs σ t).const_sub
        (alongCurve e (A t) c σ)).const_mul (star (curveTransport e (A t) c σ))).fun_mul hTd).deriv
      refine h.trans ?_
      simp
  have hcG : ∀ r, Continuous (G r) := fun r =>
    (hG.comp (f := fun σ : ℝ => (r, σ)) (by fun_prop)).continuous
  have hcG' : Continuous (Function.uncurry fun r σ => deriv (fun r => G r σ) r) :=
    (LineJets.contDiff_deriv_slice hG).continuous
  have hI : HasDerivAt (fun r => ∫ σ in (0 : ℝ)..1, G r σ)
      (∫ σ in (0 : ℝ)..1, deriv (fun r => G r σ) t) t :=
    SmoothDivision.hasDerivAt_intervalIntegral_of_continuous (F := G)
      (F' := fun r σ => deriv (fun r => G r σ) r) hd hcG hcG' 0 1 t
  have h := (hI.const_add 1).const_mul (curveTransport e (A t) c 1)
  rw [show (∫ σ in (0 : ℝ)..1, deriv (fun r => G r σ) t) =
      -curveVariation e (A t) (fun a x => deriv (fun s => A s a x) t) c 1 from by
    simp only [hG', intervalIntegral.integral_neg, curveVariation], mul_neg] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [G]
  rw [← star_mul_curveTransport_eq e hc (hA t) (hA r), ← mul_assoc,
    (star_mul_curveTransport e hc (hA t) 1).2, one_mul]

/-- The variation along a second family is continuous in the time. -/
theorem continuous_curveVariation_time {w : ℝ → Form M} (hws : ∀ a, IsSmoothFamily fun t => w t a) :
    Continuous fun t => curveVariation e (A t) (w t) c 1 := by
  have hT := (contDiff_curveTransport_time e hc hA hAs).continuous.comp
    (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop)
  have hW := (contDiff_alongCurve_time e hc hws).continuous.comp
    (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t σ => star (curveTransport e (A t) c σ) * alongCurve e (w t) c σ *
      curveTransport e (A t) c σ) (((continuous_star.comp hT).mul hW).mul hT) 0 1

omit hAs in
/-- The transports tend to that of a uniform limit. -/
theorem tendsto_curveTransport_uniform {α : Form M} (hα : IsConnection α) {l : Filter ℝ}
    (h : ∀ a, TendstoUniformly (fun t => A t a) (α a) l) :
    Tendsto (fun t => curveTransport e (A t) c 1) l (𝓝 (curveTransport e α c 1)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_alongCurve_le e hc
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : 0 < ε / (K + 1) := by positivity
  filter_upwards [eventually_all.2 fun a => Metric.tendstoUniformly_iff.1 (h a) _ hδ] with t ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((norm_curveTransport_sub_form_le e hc hα (hA t) zero_le_one).trans
    ((Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K * (ε / (K + 1)))
      fun σ hσ => ?_))) ?_
  · rw [uIoc_of_le zero_le_one] at hσ
    rw [norm_norm, show alongCurve e α c σ - alongCurve e (A t) c σ =
      alongCurve e (α - A t) c σ by
        simp [alongCurve, smul_sub, Finset.sum_sub_distrib]]
    exact hK _ _ (fun a x => by simpa [dist_eq_norm] using (ht a x).le) σ ⟨hσ.1.le, hσ.2⟩
  · rw [sub_zero, abs_one, mul_one, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith

omit hc in
/-- **Finitely many loops separate** an irreducible connection of a family from the times away
from its own and from the two ends. -/
theorem exists_separating_loops [PreconnectedSpace M] {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) (hlα : ∀ a, TendstoUniformly (fun t => A t a) (α a) atBot)
    (hlβ : ∀ a, TendstoUniformly (fun t => A t a) (β a) atTop) {t₀ : ℝ}
    (hirr : IsIrreducible e (A t₀))
    (hne : ∀ t ≠ t₀, ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ A t)
    (hneα : ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ α)
    (hneβ : ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ β) (x₀ : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin n → ℝ → M), (∀ j, IsFlatPath x₀ x₀ (c j)) ∧ ∃ η > 0, ∀ t, δ ≤ |t - t₀| →
      η ≤ ∑ j, ((curveTransport e (A t) (c j) 1).re -
        (curveTransport e (A t₀) (c j) 1).re) ^ 2 := by
  set re₀ : (ℝ → M) → ℝ := fun c => (curveTransport e (A t₀) c 1).re
  have hloop : ∀ B, IsConnection B → (∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ B) →
      ∃ c, IsFlatPath x₀ x₀ c ∧ (curveTransport e B c 1).re ≠ re₀ c := fun B hB hne => by
    by_contra! h
    obtain ⟨g, hg, hgB⟩ := exists_gauge_of_re_transport_eq e (hA t₀) hirr hB x₀ h
    exact hne g hg hgB
  have hcont : ∀ c, IsFlatPath x₀ x₀ c → Continuous fun t => (curveTransport e (A t) c 1).re :=
    fun c hc => by
      have h : Continuous fun t => curveTransport e (A t) c 1 :=
        ((contDiff_curveTransport_time e hc.1 hA hAs).comp (f := fun t : ℝ => ((1 : ℝ), t))
          (by fun_prop)).continuous
      exact Quaternion.continuous_re.comp h
  -- the ends
  have hend : ∀ (B : Form M) (l : Filter ℝ), IsConnection B →
      (∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ B) →
      (∀ a, TendstoUniformly (fun t => A t a) (B a) l) →
      ∃ c, IsFlatPath x₀ x₀ c ∧ ∃ η > 0, ∀ᶠ t in l,
        η ≤ ((curveTransport e (A t) c 1).re - re₀ c) ^ 2 := fun B l hB hne hl => by
    obtain ⟨c, hc, hcne⟩ := hloop B hB hne
    have hg : 0 < ((curveTransport e B c 1).re - re₀ c) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.2 hcne)
    refine ⟨c, hc, _, half_pos hg, ?_⟩
    have ht : Tendsto (fun t => ((curveTransport e (A t) c 1).re - re₀ c) ^ 2) l
        (𝓝 (((curveTransport e B c 1).re - re₀ c) ^ 2)) :=
      ((((Quaternion.continuous_re.sub continuous_const).pow 2).tendsto _).comp
        (tendsto_curveTransport_uniform e hc.1 hA hB hl) :)
    exact ht.eventually (eventually_ge_nhds (half_lt_self hg))
  obtain ⟨cα, hcα, ηα, hηα, hevα⟩ := hend α atBot hα hneα hlα
  obtain ⟨cβ, hcβ, ηβ, hηβ, hevβ⟩ := hend β atTop hβ hneβ hlβ
  obtain ⟨Tα, hTα⟩ := eventually_atBot.1 hevα
  obtain ⟨Tβ, hTβ⟩ := eventually_atTop.1 hevβ
  set K := Icc Tα Tβ ∩ {t | δ ≤ |t - t₀|}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  -- the middle
  have hmid : ∀ t ∈ K, ∃ c, IsFlatPath x₀ x₀ c ∧ (curveTransport e (A t) c 1).re ≠ re₀ c :=
    fun t ht => hloop _ (hA t) (hne t fun h => by
      have : δ ≤ |t - t₀| := ht.2
      rw [h, sub_self, abs_zero] at this
      linarith)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun c : {c // IsFlatPath x₀ x₀ c} => {t | (curveTransport e (A t) c.1 1).re ≠ re₀ c.1})
    (fun c => isOpen_ne_fun (hcont c.1 c.2) continuous_const)
    (fun t ht => by
      obtain ⟨c, hc, hne⟩ := hmid t ht
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hne⟩)
  set e' := s.equivFin.symm
  refine ⟨s.card + 2, Fin.cons cα (Fin.cons cβ fun j => (e' j).1.1), ?_, ?_⟩
  · exact Fin.cases hcα (Fin.cases hcβ fun j => by simpa using (e' j).1.2)
  set f : ℝ → ℝ := fun t => ((curveTransport e (A t) cα 1).re - re₀ cα) ^ 2 +
    (((curveTransport e (A t) cβ 1).re - re₀ cβ) ^ 2 +
      ∑ j, ((curveTransport e (A t) (e' j).1.1 1).re - re₀ (e' j).1.1) ^ 2)
  have hf : Continuous f := (((hcont _ hcα).sub continuous_const).pow 2).add
    ((((hcont _ hcβ).sub continuous_const).pow 2).add (continuous_finsetSum _ fun j _ =>
      ((hcont _ (e' j).1.2).sub continuous_const).pow 2))
  have hpos : ∀ t ∈ K, 0 < f t := fun t ht => by
    obtain ⟨c, hc, hne⟩ := mem_iUnion₂.1 (hs ht)
    obtain ⟨j, hj⟩ := e'.surjective ⟨c, hc⟩
    have h₁ : 0 < ((curveTransport e (A t) (e' j).1.1 1).re - re₀ (e' j).1.1) ^ 2 := by
      rw [hj]
      exact sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    have h₂ := Finset.single_le_sum (f := fun j =>
      ((curveTransport e (A t) (e' j).1.1 1).re - re₀ (e' j).1.1) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (h₁.trans_le h₂))
  obtain ⟨η₀, hη₀, hη₀f⟩ := hK.exists_forall_le' hf.continuousOn hpos
  refine ⟨min η₀ (min ηα ηβ), lt_min hη₀ (lt_min hηα hηβ), fun t ht => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    sq_nonneg ((curveTransport e (A t) (e' j).1.1 1).re - re₀ (e' j).1.1)
  rcases le_or_gt t Tα with h | h
  · exact (min_le_of_right_le (min_le_left _ _)).trans ((hTα t h).trans
      (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) hsum)))
  rcases le_or_gt Tβ t with h' | h'
  · exact (min_le_of_right_le (min_le_right _ _)).trans ((hTβ t h').trans
      ((le_add_of_nonneg_right hsum).trans (le_add_of_nonneg_left (sq_nonneg _))))
  · exact min_le_of_left_le (hη₀f t ⟨⟨h.le, h'.le⟩, ht⟩)

end FarTopology.InstantonClosed
