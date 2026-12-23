/-
Minimal segments of a Riemannian manifold are geodesics.
-/
import Canon.Lemmas.Riemannian.Geodesic.NormalBall
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Germ.Basic

/-!
# Minimal segments

* `Riemannian.IsGeodesicAt g γ t`: near the time `t` the curve `γ` is a geodesic in some chart.
* `Riemannian.IsUnitGeodesicAt g γ t`: moreover its speed at `t` is one.
* `Riemannian.IsGeodesicAt.isGeodesicOn_chart`: then it is one in every chart.
* `Riemannian.exists_geodesic_of_isometric`: a curve that preserves distances on `[0, L]` is,
  there, a unit geodesic defined on a larger open interval.
* `Riemannian.exists_isometric_segment`: such a curve exists between two points at finite
  distance if closed balls are compact.
* `Riemannian.exists_minimal_geodesic`: minimal geodesics.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- Near the time `t` the curve `γ` is a geodesic of `g`, read in some chart of the atlas. -/
def IsGeodesicAt (γ : ℝ → M) (t : ℝ) : Prop :=
  ∃ e ∈ atlas E M, ∃ J : Set ℝ, t ∈ J ∧ MapsTo γ J e.source ∧
    IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J

/-- The curve `γ` is a geodesic near `t` and its speed at `t`, in every chart, is one. -/
def IsUnitGeodesicAt (γ : ℝ → M) (t : ℝ) : Prop :=
  IsGeodesicAt g γ t ∧ ∀ e ∈ atlas E M, γ t ∈ e.source →
    chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) = 1

variable {g} {γ γ' : ℝ → M} {t : ℝ}

/-- Being a geodesic at a time depends only on the germ. -/
theorem IsGeodesicAt.congr (h : IsGeodesicAt g γ t) (he : γ' =ᶠ[𝓝 t] γ) : IsGeodesicAt g γ' t := by
  obtain ⟨e, hea, J, htJ, hm, hJ⟩ := h
  obtain ⟨O, hO, hOo, htO⟩ := _root_.eventually_nhds_iff.1 he
  refine ⟨e, hea, J ∩ O, ⟨htJ, htO⟩, fun s hs => ?_, ?_⟩
  · rw [hO s hs.2]
    exact hm hs.1
  · exact (hJ.mono (hJ.isOpen.inter hOo) inter_subset_left).congr fun s hs =>
      congrArg e (hO s hs.2)

/-- Being a unit geodesic at a time depends only on the germ. -/
theorem IsUnitGeodesicAt.congr (h : IsUnitGeodesicAt g γ t) (he : γ' =ᶠ[𝓝 t] γ) :
    IsUnitGeodesicAt g γ' t := by
  refine ⟨h.1.congr he, fun e hea hs => ?_⟩
  rw [he.eq_of_nhds] at hs ⊢
  rw [(he.fun_comp e).deriv_eq]
  exact h.2 e hea hs

omit [FiniteDimensional ℝ E] in
/-- A geodesic is continuous. -/
theorem IsGeodesicAt.continuousAt (h : IsGeodesicAt g γ t) : ContinuousAt γ t := by
  obtain ⟨e, _, J, htJ, hm, hJ⟩ := h
  refine (ContinuousAt.comp (f := e ∘ γ) (e.continuousAt_symm (e.map_source (hm htJ)))
    (hJ.hasDerivAt t htJ).continuousAt).congr ?_
  filter_upwards [hJ.isOpen.mem_nhds htJ] with s hs using e.left_inv (hm hs)

/-- A geodesic read in another chart: the velocities correspond. -/
theorem IsGeodesicAt.exists_chart (h : IsGeodesicAt g γ t) {e' : OpenPartialHomeomorph M E}
    (he' : e' ∈ atlas E M) (ht : γ t ∈ e'.source) :
    ∃ e ∈ atlas E M, γ t ∈ e.source ∧
      deriv (e' ∘ γ) t = fderiv ℝ (e' ∘ e.symm) (e (γ t)) (deriv (e ∘ γ) t) ∧
      ∃ J : Set ℝ, t ∈ J ∧ MapsTo γ J e'.source ∧
        IsGeodesicOn (chartMetric g.inner e') e'.target (e' ∘ γ) J := by
  obtain ⟨e, hea, J, htJ, hm, hJ⟩ := h
  obtain ⟨O, hO, hOo, htO⟩ := _root_.eventually_nhds_iff.1
    ((IsGeodesicAt.continuousAt (g := g) ⟨e, hea, J, htJ, hm, hJ⟩).preimage_mem_nhds
      (e'.open_source.mem_nhds ht))
  have hJ' := hJ.mono (hJ.isOpen.inter hOo) inter_subset_left
  have hsrc : ∀ s ∈ J ∩ O, e.symm (e (γ s)) ∈ e'.source := fun s hs => by
    rw [e.left_inv (hm hs.1)]
    exact hO s hs.2
  have hτ := hJ'.comp (τ := e' ∘ e.symm) (isMetricOn_chartMetric g hea)
    (isMetricOn_chartMetric g he')
    (fun s hs => (contDiffAt_transition hea he' (hJ'.mem s hs) (hsrc s hs)).of_le
      (WithTop.coe_le_coe.2 le_top))
    (fun s hs => e'.map_source (hsrc s hs))
    fun s hs => pullsBackNear_chartMetric g hea he' (hJ'.mem s hs) (hsrc s hs)
  have heq : EqOn (e' ∘ γ) ((e' ∘ e.symm) ∘ (e ∘ γ)) (J ∩ O) := fun s hs => by
    simp [e.left_inv (hm hs.1)]
  refine ⟨e, hea, hm htJ, ?_, J ∩ O, ⟨htJ, htO⟩, fun s hs => hO s hs.2, hτ.1.congr heq⟩
  rw [(heq.eventuallyEq_of_mem (hJ'.isOpen.mem_nhds ⟨htJ, htO⟩)).deriv_eq]
  exact hτ.2 t ⟨htJ, htO⟩

/-- **A geodesic is a geodesic in every chart.** -/
theorem IsGeodesicAt.isGeodesicOn_chart {J : Set ℝ} (hJ : IsOpen J)
    (h : ∀ s ∈ J, IsGeodesicAt g γ s) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (hm : MapsTo γ J e.source) :
    IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J := by
  refine IsGeodesicOn.of_locally hJ fun s hs => ?_
  obtain ⟨-, -, -, -, J', hsJ', -, hJ'⟩ := (h s hs).exists_chart he (hm hs)
  exact ⟨_, J', hsJ', hJ', EventuallyEq.rfl⟩

/-- A unit speed geodesic in one chart is a unit geodesic. -/
theorem IsUnitGeodesicAt.of_chart {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {J : Set ℝ} (htJ : t ∈ J) (hm : MapsTo γ J e.source)
    (hJ : IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J)
    (hunit : chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) = 1) :
    IsUnitGeodesicAt g γ t := by
  have hat : IsGeodesicAt g γ t := ⟨e, he, J, htJ, hm, hJ⟩
  refine ⟨hat, fun e' he' ht' => ?_⟩
  obtain ⟨O, hO, hOo, htO⟩ := _root_.eventually_nhds_iff.1
    (hat.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds ht'))
  have hJ' := hJ.mono (hJ.isOpen.inter hOo) inter_subset_left
  have hy : e (γ t) ∈ e.target := hJ.mem t htJ
  have hs : e.symm (e (γ t)) ∈ e'.source := by rwa [e.left_inv (hm htJ)]
  have hd : HasDerivAt ((e' ∘ e.symm) ∘ (e ∘ γ))
      (fderiv ℝ (e' ∘ e.symm) (e (γ t)) (deriv (e ∘ γ) t)) t :=
    ((contDiffAt_transition he he' hy hs).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hJ.hasDerivAt t htJ)
  have heq : (e' ∘ γ) =ᶠ[𝓝 t] (e' ∘ e.symm) ∘ (e ∘ γ) := by
    filter_upwards [hJ'.isOpen.mem_nhds ⟨htJ, htO⟩] with s hs
    simp [e.left_inv (hm hs.1)]
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  have := chartMetric_apply_fderiv g he he' hy hs (deriv (e ∘ γ) t) (deriv (e ∘ γ) t)
  rw [e.left_inv (hm htJ)] at this
  exact this.trans hunit

variable (g) [T2Space M]

/-- A curve that preserves distances on `[0, L]` is, near each time, a unit geodesic in a normal
ball. -/
theorem exists_local_geodesic_of_isometric {σ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hσ : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.riemannianEDist 𝓘(ℝ, E) (σ s) (σ t) = ENNReal.ofReal (t - s))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 L) :
    ∃ (c : ℝ → M) (δ : ℝ), 0 < δ ∧ (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), IsUnitGeodesicAt g c t) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ) ∩ Icc 0 L, c t = σ t := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  obtain ⟨r, Ex, Lg, W, ρ, hρ0, hW, hX, hWs, hball⟩ := exists_normalBall g (σ t₀)
  set e := chartAt E (σ t₀)
  have he : e ∈ atlas E M := chart_mem_atlas E _
  have hG := isMetricOn_chartMetric g he
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ∀ s ∈ Icc 0 L, |s - t₀| ≤ ε → σ s ∈ W := by
    let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
    obtain ⟨d, hd, hdW⟩ := EMetric.mem_nhds_iff.1 hW
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
    refine ⟨q / 2, half_pos (by exact_mod_cast hq0), fun s hs hst => hdW ?_⟩
    have hlt : ENNReal.ofReal |s - t₀| < d := by
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hst.trans (half_le_self q.coe_nonneg))) ?_
      rwa [ENNReal.ofReal_coe_nnreal]
    rw [mem_eball]
    show Manifold.riemannianEDist 𝓘(ℝ, E) (σ s) (σ t₀) < d
    rcases le_total s t₀ with h | h
    · rw [hσ s t₀ hs.1 h ht₀.2]
      rwa [abs_of_nonpos (sub_nonpos.2 h), neg_sub] at hlt
    · rw [Manifold.riemannianEDist_comm, hσ t₀ s ht₀.1 h hs.2]
      rwa [abs_of_nonneg (sub_nonneg.2 h)] at hlt
  set δ := min ε (ρ / 3) with hδdef
  have hδ : 0 < δ := lt_min hε (by linarith)
  set s := max 0 (t₀ - δ)
  set u := min L (t₀ + δ)
  have hsu : s < u :=
    max_lt (lt_min hL (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hs0 : 0 ≤ s := le_max_left _ _
  have huL : u ≤ L := min_le_left _ _
  have hsuρ : u - s < ρ := by
    linarith [le_max_right 0 (t₀ - δ), min_le_right L (t₀ + δ), min_le_right ε (ρ / 3)]
  have hmemW : ∀ τ ∈ Icc s u, σ τ ∈ W := fun τ hτ => hεW τ
    ⟨hs0.trans hτ.1, hτ.2.trans huL⟩ (abs_le.2 ⟨by
      linarith [hτ.1, le_max_right 0 (t₀ - δ), min_le_left ε (ρ / 3)], by
      linarith [hτ.2, min_le_right L (t₀ + δ), min_le_left ε (ρ / 3)]⟩)
  have hd : ∀ a b, s ≤ a → a ≤ b → b ≤ u →
      Manifold.riemannianEDist 𝓘(ℝ, E) (σ a) (σ b) = ENNReal.ofReal (b - a) := fun a b h1 h2 h3 =>
    hσ a b (hs0.trans h1) h2 (h3.trans huL)
  -- the vectors to the points of the piece
  set p := e (σ s)
  obtain ⟨hp, hρball, hexp⟩ := hball (σ s) (hmemW s (left_mem_Icc.2 hsu.le))
  set B := chartMetric g.inner e p
  have hpU := hX.ball_subset hp
  have hsq : ∀ (a : ℝ) (v : E), 0 ≤ a → √(B (a • v) (a • v)) = a * √(B v v) := fun a v ha => by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show a * (a * B v v) = a ^ 2 * B v v by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hvec : ∀ τ ∈ Icc s u, ∃ v ∈ ball (0 : E) r, σ τ = e.symm (Ex (p, v)) ∧
      √(B v v) = τ - s := fun τ hτ => by
    obtain ⟨v, hv, hτv, hdv⟩ := hexp (σ τ) (by
      rw [hd s τ le_rfl hτ.1 hτ.2]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith [hτ.2]))
    rw [hd s τ le_rfl hτ.1 hτ.2] at hdv
    exact ⟨v, hv, hτv,
      ((ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 hτ.1) (Real.sqrt_nonneg _)).1 hdv).symm⟩
  obtain ⟨v, hv, huv, hvn⟩ := hvec u (right_mem_Icc.2 hsu.le)
  set N : E := (u - s)⁻¹ • v
  have hus : 0 < u - s := sub_pos.2 hsu
  have hvN : (u - s) • N = v := by simp [N, smul_smul, hus.ne']
  have hN : √(B N N) = 1 := by
    rw [show N = (u - s)⁻¹ • v from rfl, hsq _ _ (by positivity), hvn, inv_mul_cancel₀ hus.ne']
  have hNball : ∀ a : ℝ, |a| ≤ ρ → a • N ∈ ball (0 : E) r := fun a ha => by
    refine hρball _ ?_
    have : B (a • N) (a • N) = B (|a| • N) (|a| • N) := by
      simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, abs_mul_abs_self]
    rw [this, hsq _ _ (abs_nonneg a), hN, mul_one]
    exact ha
  -- the interior points lie on the radial geodesic
  have hline : ∀ τ ∈ Icc s u, σ τ = e.symm (Ex (p, (τ - s) • N)) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hsτ
    · rw [sub_self, zero_smul, hX.map_zero p hp, e.left_inv (hWs (hmemW _ hτ))]
    rcases eq_or_lt_of_le hτ.2 with rfl | hτu
    · rw [hvN]
      exact huv
    obtain ⟨v₁, hv₁, hτv, hv₁n⟩ := hvec τ hτ
    set a := τ - s with ha
    set b := u - τ with hb
    have ha0 : 0 < a := sub_pos.2 hsτ
    have hb0 : 0 < b := sub_pos.2 hτu
    obtain ⟨hz, hzball, hzexp⟩ := hball (σ τ) (hmemW τ hτ)
    set z := e (σ τ)
    have hz' : z = Ex (p, v₁) := by
      show e (σ τ) = _
      rw [hτv, e.right_inv (hX.mem hp hv₁)]
    obtain ⟨w, hw, huw, hdw⟩ := hzexp (σ u) (by
      rw [hd τ u hτ.1 hτ.2 le_rfl]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith))
    rw [hd τ u hτ.1 hτ.2 le_rfl, ENNReal.ofReal_eq_ofReal_iff hb0.le (Real.sqrt_nonneg _)] at hdw
    set M₁ : E := b⁻¹ • w
    set J₂ : Set ℝ := {x : ℝ | x • M₁ ∈ ball (0 : E) r}
    have hJ₂c : IsPreconnected J₂ :=
      ((convex_ball (0 : E) r).linear_preimage (LinearMap.toSpanSingleton ℝ E M₁)).isPreconnected
    have hJ₂0 : (0 : ℝ) ∈ J₂ := by simpa [J₂] using hX.pos
    have hJ₂b : b ∈ J₂ := by simpa [J₂, M₁, smul_smul, hb0.ne'] using hw
    have hgeo₂ := hX.geodesic z hz M₁
    set c₂ : ℝ → E := fun x => Ex (z, x • M₁) with hc₂
    have hMn : chartMetric g.inner e z M₁ M₁ = 1 := by
      have h2 : chartMetric g.inner e z w w = b ^ 2 := by
        rw [hdw, Real.sq_sqrt]
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        · exact (hG.pos z (hX.ball_subset hz) w hw0).le
      simp only [M₁, map_smul, smul_apply, smul_eq_mul, h2]
      field_simp
    -- the second geodesic stays in the normal ball of `p`
    set T := (fun z : E × E => (z.1, Ex z)) '' (ball (e (σ t₀)) r ×ˢ ball (0 : E) r)
    set O : Set ℝ := J₂ ∩ (fun x => (p, c₂ x)) ⁻¹' T
    have hc₂s : ContDiffOn ℝ 1 c₂ J₂ := (hgeo₂.contDiffOn hG).1.of_le (by simp)
    have hOo : IsOpen O := (continuousOn_const.prodMk hc₂s.continuousOn).isOpen_inter_preimage
      hgeo₂.isOpen hX.isOpen_image
    set U' : ℝ → E := fun x => Lg (p, c₂ x) with hU'
    have hU's : ContDiffOn ℝ 1 U' O := (hX.contDiffOn_log.of_le (by simp)).comp
      (contDiffOn_const.prodMk (hc₂s.mono inter_subset_left)) fun x hx => hx.2
    have hlift : ∀ x ∈ Icc 0 b, ∃ v' ∈ ball (0 : E) r, c₂ x = Ex (p, v') := by
      intro x hx
      have hxJ : x ∈ J₂ := hJ₂c.ordConnected.out hJ₂0 hJ₂b hx
      have h1 := hX.riemannianEDist_exp_le g he hz (v := x • M₁) hxJ
      rw [e.left_inv (hWs (hmemW τ hτ))] at h1
      have h2 : Manifold.riemannianEDist 𝓘(ℝ, E) (σ s) (e.symm (c₂ x)) < ENNReal.ofReal ρ := by
        refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle.trans (add_le_add le_rfl h1)) ?_
        rw [hd s τ le_rfl hτ.1 hτ.2, ← ENNReal.ofReal_add ha0.le (Real.sqrt_nonneg _)]
        refine (ENNReal.ofReal_lt_ofReal_iff hρ0).2 ?_
        simp only [map_smul, smul_apply, smul_eq_mul, hMn, mul_one]
        rw [Real.sqrt_mul_self hx.1]
        linarith [hx.2]
      obtain ⟨v', hv', he', -⟩ := hexp _ h2
      exact ⟨v', hv', e.symm.injOn (hgeo₂.mem x hxJ) (hX.mem hp hv') he'⟩
    have hOI : Icc 0 b ⊆ O := fun x hx => by
      obtain ⟨v', hv', he'⟩ := hlift x hx
      exact ⟨hJ₂c.ordConnected.out hJ₂0 hJ₂b hx, (p, v'), ⟨hp, hv'⟩, Prod.ext rfl he'.symm⟩
    have hlog : ∀ v' ∈ ball (0 : E) r, Lg (p, Ex (p, v')) = v' := fun v' hv' =>
      hX.log_exp (p, v') ⟨hp, hv'⟩
    have hUball : ∀ x ∈ Icc 0 b, U' x ∈ ball (0 : E) r ∧ Ex (p, U' x) = c₂ x := fun x hx => by
      obtain ⟨v', hv', he'⟩ := hlift x hx
      simp only [hU', he', hlog v' hv']
      exact ⟨hv', trivial⟩
    have hU0 : U' 0 = v₁ := by
      show Lg (p, Ex (z, (0 : ℝ) • M₁)) = v₁
      rw [zero_smul, hX.map_zero z hz, hz', hlog v₁ hv₁]
    have hUb : U' b = v := by
      have h0 : c₂ b = Ex (p, v) := e.symm.injOn (hgeo₂.mem b hJ₂b) (hX.mem hp hv) (by
        rw [← huv, huw]
        simp [hc₂, M₁, smul_smul, hb0.ne'])
      simp only [hU', h0, hlog v hv]
    have hderiv : ∀ x ∈ Icc 0 b, deriv (fun x => Ex (p, U' x)) x = deriv c₂ x := fun x hx => by
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [hOo.mem_nhds (hOI hx)] with y hy
      obtain ⟨⟨p', v'⟩, hpv, he'⟩ := hy.2
      obtain ⟨rfl, he'⟩ := Prod.mk.inj he'
      simp only [hU', ← he', hlog v' hpv.2]
    have hunit : ∀ x ∈ Icc 0 b, chartMetric g.inner e (c₂ x) (deriv c₂ x) (deriv c₂ x) = 1 :=
      fun x hx => by
        rw [hgeo₂.speed_eq hG hJ₂c (hJ₂c.ordConnected.out hJ₂0 hJ₂b hx) hJ₂0]
        simp [hX.deriv_zero z hz, hX.map_zero z hz, hMn, hc₂]
    have hv₁0 : v₁ ≠ 0 := fun h => by
      rw [h] at hv₁n
      simp at hv₁n
      linarith
    have hrad := hX.deriv_eq_of_sqrt_sub_eq hG hp (u := U') hb0 hOo hOI hU's
      (fun x hx => (hUball x hx).1)
      (fun x hx => by rw [(hUball x hx).2, hderiv x hx]; exact hunit x hx)
      (by rwa [hU0]) (by rw [hU0, hUb, hvn, hv₁n, ha, hb]; ring)
    rw [hderiv 0 (left_mem_Icc.2 hb0.le), hU0, hv₁n] at hrad
    -- the radial geodesic through `σ τ`
    set N₁ : E := a⁻¹ • v₁
    have hv₁N : a • N₁ = v₁ := by simp [N₁, smul_smul, ha0.ne']
    have hN₁ : √(B N₁ N₁) = 1 := by
      rw [show N₁ = a⁻¹ • v₁ from rfl, hsq _ _ (by positivity), hv₁n, inv_mul_cancel₀ ha0.ne']
    have hgeo₁ := (hX.geodesic p hp N₁).comp_add_const a
    set J₁ : Set ℝ := (fun x => x + a) ⁻¹' {x : ℝ | x • N₁ ∈ ball (0 : E) r}
    have hJ₁c : IsPreconnected J₁ := (((convex_ball (0 : E) r).linear_preimage
      (LinearMap.toSpanSingleton ℝ E N₁)).translate_preimage_left a).isPreconnected
    have hmem₁ : ∀ x ∈ Icc 0 b, x ∈ J₁ := fun x hx => hρball _ (by
      rw [hsq _ _ (by linarith [hx.1]), hN₁, mul_one]
      linarith [hx.2])
    have hOC : Icc 0 b ⊆ J₁ ∩ J₂ := fun x hx =>
      ⟨hmem₁ x hx, hJ₂c.ordConnected.out hJ₂0 hJ₂b hx⟩
    have hJc : IsPreconnected (J₁ ∩ J₂) :=
      (hJ₁c.ordConnected.inter hJ₂c.ordConnected).isPreconnected
    have h0m : (0 : ℝ) ∈ J₁ ∩ J₂ := hOC (left_mem_Icc.2 hb0.le)
    have hEq := (hgeo₁.mono (hgeo₁.isOpen.inter hgeo₂.isOpen) inter_subset_left).eqOn_of_eq
      (hgeo₂.mono (hgeo₁.isOpen.inter hgeo₂.isOpen) inter_subset_right) hG hJc h0m
      (by
        show Ex (p, (0 + a) • N₁) = Ex (z, (0 : ℝ) • M₁)
        rw [zero_add, hv₁N, zero_smul, hX.map_zero z hz, hz'])
      (by
        show deriv (fun x : ℝ => Ex (p, (x + a) • N₁)) 0 = deriv c₂ 0
        rw [deriv_comp_add_const (fun x : ℝ => Ex (p, x • N₁)) a 0, zero_add, hrad,
          hX.deriv_eq hp (by rwa [hv₁N]), hv₁N]
        simp [N₁])
      (hOC (right_mem_Icc.2 hb0.le))
    have hsum : b + a = u - s := by rw [ha, hb]; ring
    have hkey : Ex (p, (u - s) • N₁) = Ex (p, v) := by
      rw [← hsum]
      refine hEq.trans ?_
      show c₂ b = Ex (p, v)
      rw [← (hUball b (right_mem_Icc.2 hb0.le)).2, hUb]
    have hN₁v : (u - s) • N₁ = v := by
      have hm : (u - s) • N₁ ∈ ball (0 : E) r := hρball _ (by
        rw [hsq _ _ hus.le, hN₁, mul_one]; linarith)
      have h1 := hlog _ hm
      rw [hkey, hlog v hv] at h1
      exact h1.symm
    have hNN : N₁ = N := smul_right_injective E hus.ne' (hN₁v.trans hvN.symm)
    rw [hτv, ← hv₁N, hNN]
  -- the geodesic
  set c : ℝ → M := fun x => e.symm (Ex (p, (x - s) • N)) with hc
  refine ⟨c, δ, hδ, fun x hx => ?_, fun x hx => ?_⟩
  · set J : Set ℝ := (fun x => x + -s) ⁻¹' {x : ℝ | x • N ∈ ball (0 : E) r}
    have hgJ := (hX.geodesic p hp N).comp_add_const (-s)
    have hxJ : x ∈ J := hNball _ (abs_le.2 ⟨by
      linarith [hx.1, hsu, min_le_right L (t₀ + δ), min_le_right ε (ρ / 3)], by
      linarith [hx.2, le_max_right 0 (t₀ - δ), min_le_right ε (ρ / 3)]⟩)
    have hm : MapsTo c J e.source := fun y hy => e.map_target (by
      simpa [hc, sub_eq_add_neg] using hgJ.mem y hy)
    have hJgeo : IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ c) J :=
      hgJ.congr fun y hy => by
        simp [hc, sub_eq_add_neg, e.right_inv (hgJ.mem y hy)]
    refine IsUnitGeodesicAt.of_chart he hxJ hm hJgeo ?_
    have hJc : IsPreconnected J := (((convex_ball (0 : E) r).linear_preimage
      (LinearMap.toSpanSingleton ℝ E N)).translate_preimage_left (-s)).isPreconnected
    have hsJ : s ∈ J := by simpa [J] using hX.pos
    refine (hJgeo.speed_eq hG hJc (s := x) (t := s) hxJ hsJ).trans ?_
    have heq : (e ∘ c) =ᶠ[𝓝 s] fun y => Ex (p, (y + -s) • N) := by
      filter_upwards [hgJ.isOpen.mem_nhds hsJ] with y hy
      simp [hc, sub_eq_add_neg, e.right_inv (hgJ.mem y hy)]
    rw [heq.deriv_eq, heq.eq_of_nhds, deriv_comp_add_const (fun y : ℝ => Ex (p, y • N)) (-s) s,
      add_neg_cancel, hX.deriv_zero p hp, zero_smul, hX.map_zero p hp]
    have h2 := Real.sq_sqrt (show 0 ≤ B N N from by
      by_contra hneg
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hneg)] at hN
      exact one_ne_zero hN.symm)
    rw [hN, one_pow] at h2
    exact h2.symm
  · exact (hline x ⟨max_le hx.2.1 hx.1.1.le, le_min hx.2.2 hx.1.2.le⟩).symm

/-- **A curve that preserves distances is a geodesic.** -/
theorem exists_geodesic_of_isometric {σ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hσ : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.riemannianEDist 𝓘(ℝ, E) (σ s) (σ t) = ENNReal.ofReal (t - s)) :
    ∃ (γ : ℝ → M) (δ : ℝ), 0 < δ ∧ (∀ t ∈ Ioo (-δ) (L + δ), IsUnitGeodesicAt g γ t) ∧
      EqOn γ σ (Icc 0 L) := by
  classical
  obtain ⟨c₀, δ₀, hδ₀, hc₀, hc₀σ⟩ :=
    exists_local_geodesic_of_isometric g hL hσ (left_mem_Icc.2 hL.le)
  obtain ⟨c₁, δ₁, hδ₁, hc₁, hc₁σ⟩ :=
    exists_local_geodesic_of_isometric g hL hσ (right_mem_Icc.2 hL.le)
  refine ⟨fun t => if t < 0 then c₀ t else if L < t then c₁ t else σ t, min δ₀ δ₁, lt_min hδ₀ hδ₁,
    fun t ht => ?_, fun t ht => by simp [not_lt.2 ht.1, not_lt.2 ht.2]⟩
  have hle₀ := min_le_left δ₀ δ₁
  have hle₁ := min_le_right δ₀ δ₁
  obtain ⟨ht1, ht2⟩ := ht
  rcases lt_trichotomy t 0 with h | rfl | h
  · refine (hc₀ t ⟨by linarith, by linarith⟩).congr ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [mem_Iio.1 hy]
  · refine (hc₀ 0 ⟨by linarith, by linarith⟩).congr ?_
    filter_upwards [Ioo_mem_nhds (show (-δ₀ : ℝ) < 0 by linarith) (lt_min hδ₀ hL)] with y hy
    obtain ⟨hy1, hy2⟩ := hy
    rcases lt_or_ge y 0 with h' | h'
    · simp [h']
    · have hyL : y < L := lt_of_lt_of_le hy2 (min_le_right _ _)
      simp only [not_lt.2 h', if_false, not_lt.2 hyL.le]
      exact (hc₀σ y ⟨⟨by linarith, by linarith [min_le_left δ₀ L]⟩, h', hyL.le⟩).symm
  rcases lt_trichotomy t L with h' | rfl | h'
  · obtain ⟨c, δ, hδ, hc, hcσ⟩ := exists_local_geodesic_of_isometric g hL hσ ⟨h.le, h'.le⟩
    refine (hc t ⟨by linarith, by linarith⟩).congr ?_
    filter_upwards [Ioo_mem_nhds (show max 0 (t - δ) < t from max_lt h (by linarith))
      (lt_min h' (show t < t + δ by linarith))] with y hy
    have h1 : 0 < y := lt_of_le_of_lt (le_max_left _ _) hy.1
    have h2 : y < L := lt_of_lt_of_le hy.2 (min_le_left _ _)
    simp only [not_lt.2 h1.le, if_false, not_lt.2 h2.le]
    refine (hcσ y ⟨⟨?_, ?_⟩, h1.le, h2.le⟩).symm
    · linarith [hy.1, le_max_right 0 (t - δ)]
    · linarith [hy.2, min_le_right L (t + δ)]
  · refine (hc₁ t ⟨by linarith, by linarith⟩).congr ?_
    filter_upwards [Ioo_mem_nhds (show max 0 (t - δ₁) < t from max_lt h (by linarith))
      (show t < t + δ₁ by linarith)] with y hy
    have h1 : 0 < y := lt_of_le_of_lt (le_max_left _ _) hy.1
    rcases lt_or_ge t y with h2 | h2
    · simp [not_lt.2 h1.le, h2]
    · simp only [not_lt.2 h1.le, if_false, not_lt.2 h2]
      exact (hc₁σ y ⟨⟨by linarith [hy.1, le_max_right 0 (t - δ₁)], hy.2⟩, h1.le, h2⟩).symm
  · refine (hc₁ t ⟨by linarith, by linarith⟩).congr ?_
    filter_upwards [Ioi_mem_nhds h'] with y hy
    have h1 : L < y := hy
    simp [not_lt.2 (show (0 : ℝ) ≤ y by linarith), h1]

/-- **Minimal segments exist** when closed balls are compact. -/
theorem exists_isometric_segment {x y : M} {L : ℝ} (hL : 0 ≤ L)
    (hxy : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal L)
    (hK : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsCompact {z | Manifold.riemannianEDist 𝓘(ℝ, E) x z ≤ ENNReal.ofReal L}) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ σ : ℝ → M, σ 0 = x ∧ σ L = y ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
      Manifold.riemannianEDist 𝓘(ℝ, E) (σ s) (σ t) = ENNReal.ofReal (t - s) := by
  classical
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  change edist x y = ENNReal.ofReal L at hxy
  change IsCompact {z | edist x z ≤ ENNReal.ofReal L} at hK
  -- almost minimal paths and the first times of given distance
  have hpath : ∀ k : ℕ, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ ∧
      Manifold.pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal (L + 1 / (k + 1)) := fun k => by
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨γ, h0, h1, hs, hl, -, -⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
      (show Manifold.riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal (L + 1 / (k + 1)) from
        hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_add_of_pos_right L hk)))
      zero_lt_one
    exact ⟨γ, h0, h1, hs, hl⟩
  choose γ hγ0 hγ1 hγs hγl using hpath
  have hstep : ∀ k a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      edist (γ k a) (γ k b) ≤ Manifold.pathELength 𝓘(ℝ, E) (γ k) a b := fun k a b _ hab _ =>
    Manifold.riemannianEDist_le_pathELength (hγs k).contMDiffOn rfl rfl hab
  set A : ℕ → ℝ → Set ℝ := fun k t => {a ∈ Icc (0 : ℝ) 1 | ENNReal.ofReal t ≤ edist x (γ k a)}
  have hAc : ∀ k t, IsCompact (A k t) := fun k t =>
    isCompact_Icc.inter_right (isClosed_le continuous_const
      (continuous_const.edist (hγs k).continuous))
  have hAn : ∀ k t, t ≤ L → (A k t).Nonempty := fun k t ht =>
    ⟨1, right_mem_Icc.2 zero_le_one, by rw [hγ1, hxy]; exact ENNReal.ofReal_le_ofReal ht⟩
  set τ : ℕ → ℝ → ℝ := fun k t => sInf (A k t) with hτ
  have hτmem : ∀ k t, t ≤ L → τ k t ∈ A k t := fun k t ht => (hAc k t).sInf_mem (hAn k t ht)
  have hτeq : ∀ k t, 0 ≤ t → t ≤ L → edist x (γ k (τ k t)) = ENNReal.ofReal t := by
    intro k t ht0 ht
    refine le_antisymm ?_ (hτmem k t ht).2
    by_contra hlt
    have hc : Continuous fun a => edist x (γ k a) :=
      continuous_const.edist (hγs k).continuous
    obtain ⟨a, ha, hae⟩ := intermediate_value_Ico (hτmem k t ht).1.1 hc.continuousOn
      (show ENNReal.ofReal t ∈ Ico (edist x (γ k 0)) (edist x (γ k (τ k t))) from
        ⟨by rw [hγ0, edist_self]; exact zero_le, not_le.1 hlt⟩)
    have : τ k t ≤ a := csInf_le (hAc k t).bddBelow
      ⟨⟨ha.1, ha.2.le.trans (hτmem k t ht).1.2⟩, hae.ge⟩
    exact absurd ha.2 (not_lt.2 this)
  have hτmono : ∀ k s t, s ≤ t → t ≤ L → τ k s ≤ τ k t := fun k s t hst ht =>
    csInf_le (hAc k s).bddBelow ⟨(hτmem k t ht).1,
      (ENNReal.ofReal_le_ofReal hst).trans (hτmem k t ht).2⟩
  -- the distance between two of these points
  have hest : ∀ k s t, 0 ≤ s → s ≤ t → t ≤ L →
      edist (γ k (τ k s)) (γ k (τ k t)) ≤ ENNReal.ofReal (t - s + 1 / (k + 1)) := by
    intro k s t hs hst ht
    obtain ⟨⟨hs0, hs1⟩, -⟩ := hτmem k s (hst.trans ht)
    obtain ⟨⟨ht0, ht1⟩, -⟩ := hτmem k t ht
    have hle := hτmono k s t hst ht
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    have h1 : ENNReal.ofReal s ≤ Manifold.pathELength 𝓘(ℝ, E) (γ k) 0 (τ k s) := by
      rw [← hτeq k s hs (hst.trans ht)]
      conv_lhs => rw [← hγ0 k]
      exact hstep k _ _ le_rfl hs0 hs1
    have h2 : ENNReal.ofReal (L - t) ≤ Manifold.pathELength 𝓘(ℝ, E) (γ k) (τ k t) 1 := by
      refine le_trans ?_ (hstep k _ _ ht0 ht1 le_rfl)
      rw [hγ1]
      have := edist_triangle x (γ k (τ k t)) y
      rw [hxy, hτeq k t (hs.trans hst) ht] at this
      refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := t))).1 ?_
      rw [← ENNReal.ofReal_add (hs.trans hst) (sub_nonneg.2 ht), add_sub_cancel]
      exact this
    have hsum : ENNReal.ofReal s + edist (γ k (τ k s)) (γ k (τ k t)) + ENNReal.ofReal (L - t) ≤
        ENNReal.ofReal (L + 1 / (k + 1)) := by
      refine le_trans ?_ (hγl k).le
      refine le_trans (add_le_add (add_le_add h1 (hstep k _ _ hs0 hle ht1)) h2) ?_
      rw [Manifold.pathELength_add hs0 hle, Manifold.pathELength_add ht0 ht1]
    rw [show L + 1 / ((k : ℝ) + 1) = s + (t - s + 1 / (k + 1)) + (L - t) by ring,
      ENNReal.ofReal_add (by linarith) (sub_nonneg.2 ht),
      ENNReal.ofReal_add hs (by linarith)] at hsum
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1
      ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hsum)
  -- a limit along an ultrafilter
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim : ∀ t, 0 ≤ t → t ≤ L → ∃ p, Tendsto (fun k => γ k (τ k t)) F (𝓝 p) := fun t h0 h1 => by
    obtain ⟨p, -, hp⟩ := hK.ultrafilter_le_nhds (F.map fun k => γ k (τ k t))
      (le_principal_iff.2 (mem_map.2 (Filter.univ_mem' fun k => by
        show edist x (γ k (τ k t)) ≤ ENNReal.ofReal L
        rw [hτeq k t h0 h1]
        exact ENNReal.ofReal_le_ofReal h1)))
    exact ⟨p, hp⟩
  set σ : ℝ → M := fun t => if h : 0 ≤ t ∧ t ≤ L then (hlim t h.1 h.2).choose else x
  have hσ : ∀ t, 0 ≤ t → t ≤ L → Tendsto (fun k => γ k (τ k t)) F (𝓝 (σ t)) := fun t h0 h1 => by
    simp only [σ, dif_pos (And.intro h0 h1)]
    exact (hlim t h0 h1).choose_spec
  have hσd : ∀ t, 0 ≤ t → t ≤ L → edist x (σ t) = ENNReal.ofReal t := fun t h0 h1 => by
    refine tendsto_nhds_unique ((continuous_const.edist continuous_id).continuousAt.tendsto.comp
      (hσ t h0 h1)) ?_
    simp only [Function.comp_def, id, hτeq _ t h0 h1]
    exact tendsto_const_nhds
  have hle : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → edist (σ s) (σ t) ≤ ENNReal.ofReal (t - s) := by
    intro s t hs hst ht
    have hF : Tendsto (fun k : ℕ => ENNReal.ofReal (t - s + 1 / (k + 1))) F
        (𝓝 (ENNReal.ofReal (t - s))) := by
      refine (ENNReal.tendsto_ofReal ?_).mono_left (Ultrafilter.of_le atTop)
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (t - s)
    exact le_of_tendsto_of_tendsto ((hσ s hs (hst.trans ht)).edist (hσ t (hs.trans hst) ht)) hF
      (Eventually.of_forall fun k => hest k s t hs hst ht)
  have h0 : σ 0 = x := (edist_eq_zero.1 (by simpa using hσd 0 le_rfl hL)).symm
  have hLy : σ L = y := by
    refine edist_eq_zero.1 (le_antisymm ?_ zero_le)
    have hF : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / (k + 1))) F (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mono_left
        (Ultrafilter.of_le atTop)
    refine le_of_tendsto_of_tendsto ((hσ L hL le_rfl).edist (tendsto_const_nhds (x := y))) hF
      (Eventually.of_forall fun k => ?_)
    obtain ⟨⟨hτ0, hτ1⟩, -⟩ := hτmem k L le_rfl
    have h := hstep k _ _ hτ0 hτ1 le_rfl
    rw [hγ1] at h
    refine h.trans ?_
    have h1 : ENNReal.ofReal L ≤ Manifold.pathELength 𝓘(ℝ, E) (γ k) 0 (τ k L) := by
      rw [← hτeq k L hL le_rfl]
      conv_lhs => rw [← hγ0 k]
      exact hstep k _ _ le_rfl hτ0 hτ1
    refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := L))).1 ?_
    rw [← ENNReal.ofReal_add hL (by positivity)]
    refine le_trans (add_le_add h1 le_rfl) ?_
    rw [Manifold.pathELength_add hτ0 hτ1]
    exact (hγl k).le
  refine ⟨σ, h0, hLy, fun s t hs hst ht => le_antisymm (hle s t hs hst ht) ?_⟩
  have h1 := edist_triangle x (σ s) (σ t)
  rw [hσd t (hs.trans hst) ht, hσd s hs (hst.trans ht)] at h1
  refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := s))).1 ?_
  rw [← ENNReal.ofReal_add hs (sub_nonneg.2 hst), add_sub_cancel]
  exact h1

/-- **Minimal geodesics.** Two points at finite distance whose closed ball is compact are joined
by a unit geodesic, defined on a larger open interval, that realises the distance. -/
theorem exists_minimal_geodesic {x y : M} {L : ℝ} (hL : 0 < L)
    (hxy : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal L)
    (hK : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsCompact {z | Manifold.riemannianEDist 𝓘(ℝ, E) x z ≤ ENNReal.ofReal L}) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ (γ : ℝ → M) (δ : ℝ), 0 < δ ∧ γ 0 = x ∧ γ L = y ∧
      (∀ t ∈ Ioo (-δ) (L + δ), IsUnitGeodesicAt g γ t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.riemannianEDist 𝓘(ℝ, E) (γ s) (γ t) = ENNReal.ofReal (t - s) := by
  obtain ⟨σ, h0, h1, hσ⟩ := exists_isometric_segment g hL.le hxy hK
  obtain ⟨γ, δ, hδ, hγ, he⟩ := exists_geodesic_of_isometric g hL hσ
  refine ⟨γ, δ, hδ, by rw [he (left_mem_Icc.2 hL.le), h0], by rw [he (right_mem_Icc.2 hL.le), h1],
    hγ, fun s t hs hst ht => ?_⟩
  rw [he ⟨hs, hst.trans ht⟩, he ⟨hs.trans hst, ht⟩]
  exact hσ s t hs hst ht

end Riemannian
