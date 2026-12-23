import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelHit
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleModel

/-!
# Saddle charts reaching along the orbits

About a critical point of index two of a gradient-like field, coordinates in which the field is
linear extend along the orbits to a chart of a whole saddle domain, provided that the balanced
points of the domain lie well inside the coordinates and reach their heights: a point of the
domain is sent to the point of the same height on the orbit of its balanced point.

## Main definitions

* `Canon.SaddleData F V`: linear coordinates about a critical point of index two, in pairs of
  complex numbers;
* `Canon.SaddleData.chart`: the extended chart;
* `Canon.SaddleData.IsExtent`: the conditions under which it is one.

## Main results

* `Canon.SaddleData.eq_saddleFlow_of_flow_eq`: an orbit meets a small box once;
* `Canon.SaddleData.injOn_chart`, `Canon.SaddleData.isLocalDiffeomorphAt_chart`.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- A map which slides points along the linear orbits and keeps the height is an immersion off
the centre. -/
theorem eq_zero_of_fderiv_saddleFlow_eq_zero {q w : ℂ × ℂ} (h0 : q ≠ 0) {c : ℝ} {τ : ℂ × ℂ → ℝ}
    (hτ : DifferentiableAt ℝ τ q) (hw : fderiv ℝ (fun p => saddleFlow (τ p) p) q w = 0)
    (hh : fderiv ℝ (fun p : ℂ × ℂ => c - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) q w = 0) : w = 0 := by
  set l := fderiv ℝ τ q w
  have hd := hτ.hasFDerivAt
  have h1 := (hd.neg.exp).smul (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h2 := hd.exp.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hF : fderiv ℝ (fun p => saddleFlow (τ p) p) q = _ := (h1.prodMk h2).fderiv
  rw [hF] at hw
  have hu : exp (-τ q) • (w.1 - l • q.1) = 0 := by
    refine Eq.trans ?_ (congrArg Prod.fst hw)
    simp [l, smul_sub]
    ring
  have hv : exp (τ q) • (w.2 + l • q.2) = 0 := by
    refine Eq.trans ?_ (congrArg Prod.snd hw)
    simp [l, smul_add]
    ring
  have hu' : w.1 = l • q.1 :=
    sub_eq_zero.1 ((smul_eq_zero.1 hu).resolve_left (exp_pos _).ne')
  have hv' : w.2 = -(l • q.2) :=
    eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hv).resolve_left (exp_pos _).ne')
  have hder := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).norm_sq).const_sub c).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).norm_sq)
  rw [show (fun p : ℂ × ℂ => c - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
    (fun x : ℂ × ℂ => c - ‖x.1‖ ^ 2) + fun x => ‖x.2‖ ^ 2 from rfl, hder.fderiv] at hh
  simp [hu', hv', inner_neg_right] at hh
  have hl : l * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) = 0 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  have hpos : 0 < ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    rcases not_and_or.1 (fun hq : q.1 = 0 ∧ q.2 = 0 => h0 (Prod.ext hq.1 hq.2)) with h | h
    · have := norm_pos_iff.2 h; positivity
    · have := norm_pos_iff.2 h; positivity
  have hl0 : l = 0 := (mul_eq_zero.1 hl).resolve_right hpos.ne'
  exact Prod.ext (by simp [hu', hl0]) (by simp [hv', hl0])

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]

/-- Coordinates centred at a critical point in which the function is a saddle of index two in
pairs of complex numbers and the field is linear, with a box about the centre inside them. -/
structure SaddleData (F : X → ℝ) (V : X → EuclideanSpace ℝ (Fin 4)) where
  /-- The critical point. -/
  point : X
  /-- The coordinates. -/
  coords : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))
  /-- The reading of the coordinates in pairs of complex numbers. -/
  equiv : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)
  /-- The radius of the box. -/
  radius : ℝ
  radius_pos : 0 < radius
  isLinearChart : IsLinearChart V point 2 coords
  isCriticalPoint : IsCriticalPoint (𝓡 4) F point
  height_eq : ∀ x ∈ coords.source, F x = F point + ∑ l, morseSign 2 l * coords x l ^ 2
  linFlow_equiv : ∀ t q, linFlow 2 t (equiv q) = equiv (saddleFlow t q)
  form_equiv : ∀ q, ∑ l, morseSign 2 l * equiv q l ^ 2 = -‖q.1‖ ^ 2 + ‖q.2‖ ^ 2
  equiv_mem_coordBox : ∀ q, ‖q‖ ≤ radius → equiv q ∈ coordBox radius
  coordBox_subset : coordBox radius ⊆ coords.target

namespace SaddleData

variable {F : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} (S : SaddleData F V)

/-- The point of given coordinates. -/
def embed (q : ℂ × ℂ) : X := S.coords.symm (S.equiv q)

/-- The height of the saddle at given coordinates. -/
def height (q : ℂ × ℂ) : ℝ := F S.point - ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2

/-- Coordinates in the box are in the target. -/
theorem equiv_mem_target {q : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius) : S.equiv q ∈ S.coords.target :=
  S.coordBox_subset (S.equiv_mem_coordBox q hq)

/-- The centre. -/
theorem embed_zero : S.embed 0 = S.point := by
  rw [embed, map_zero, ← S.isLinearChart.map_center, S.coords.left_inv S.isLinearChart.mem_source]

/-- The coordinates of a point of given coordinates. -/
theorem coords_embed {q : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius) : S.coords (S.embed q) = S.equiv q :=
  S.coords.right_inv (S.equiv_mem_target hq)

/-- In the box the point determines the coordinates. -/
theorem injOn_embed : InjOn S.embed {q | ‖q‖ ≤ S.radius} := fun q hq q' hq' h =>
  S.equiv.injective (by rw [← S.coords_embed hq, h, S.coords_embed hq'])

/-- In the box the function is the height. -/
theorem apply_embed {q : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius) : F (S.embed q) = S.height q := by
  rw [embed, S.height_eq _ (S.coords.map_target (S.equiv_mem_target hq))]
  simp only [S.coords.right_inv (S.equiv_mem_target hq), S.form_equiv]
  rw [height]
  ring

variable [IsManifold (𝓡 4) ∞ X]

omit [IsManifold (𝓡 4) ∞ X] in
/-- Near the box the coordinates are smooth. -/
theorem contMDiffOn_embed :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ S.embed (S.equiv ⁻¹' S.coords.target) :=
  (contMDiffOn_symm_of_mem_maximalAtlas S.isLinearChart.mem_atlas).comp
    (S.equiv.contDiff.contMDiff.contMDiffOn) subset_rfl

variable [T2Space X]

section

variable (h : IsGradientLike F V) (hφ : IsFlowOf φ V)
include h hφ

/-- In the box the flow is linear. -/
theorem flow_embed {t : ℝ} {q : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius)
    (hq' : ‖saddleFlow t q‖ ≤ S.radius) : φ t (S.embed q) = S.embed (saddleFlow t q) := by
  rw [embed, S.isLinearChart.flow_symm hφ h.1 S.coordBox_subset (S.equiv_mem_coordBox q hq)
    (by rw [S.linFlow_equiv]; exact S.equiv_mem_coordBox _ hq'), S.linFlow_equiv]
  rfl

omit [T2Space X] hφ in
/-- The centre is the only critical point in the box. -/
theorem not_isCriticalPoint_embed {q : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius) (h0 : q ≠ 0) :
    ¬ IsCriticalPoint (𝓡 4) F (S.embed q) := fun hc => h0 <| by
  have hsrc : S.embed q ∈ S.coords.source := S.coords.map_target (S.equiv_mem_target hq)
  have hz : ∀ l, S.coords (S.embed q) l = 0 := fun l => by
    have := S.isLinearChart.differential_apply _ hsrc l
    rw [h.field_eq_zero hc, map_zero] at this
    rcases morseSign_eq_or 2 l with e | e <;> simpa [e] using this.symm
  refine S.equiv.injective ?_
  rw [map_zero, ← S.coords_embed hq]
  ext l
  exact hz l

variable (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
include hF

/-- An orbit leaving the box forwards from a smaller one is then too high to return. -/
theorem exists_lt_of_lt_norm_saddleFlow {t : ℝ} {q : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius / 3) (ht : 0 ≤ t)
    (hout : S.radius < ‖saddleFlow t q‖) :
    F S.point + S.radius ^ 2 / 9 < F (φ t (S.embed q)) := by
  have hr := S.radius_pos
  have hu : ‖q.1‖ ≤ S.radius / 3 := (norm_fst_le q).trans hq
  have hv : ‖q.2‖ ≤ S.radius / 3 := (norm_snd_le q).trans hq
  have hv' : S.radius < exp t * ‖q.2‖ := by
    rw [Prod.norm_def, lt_max_iff, norm_saddleFlow_fst, norm_saddleFlow_snd] at hout
    refine hout.resolve_left fun hlt => ?_
    nlinarith [exp_le_one_iff.2 (neg_nonpos.2 ht), norm_nonneg q.1]
  have hv0 : 0 < ‖q.2‖ := by nlinarith [exp_pos t]
  set u := log (S.radius / ‖q.2‖)
  have hexp : exp u = S.radius / ‖q.2‖ := exp_log (by positivity)
  have hu0 : 0 ≤ u := log_nonneg (by rw [le_div_iff₀ hv0]; linarith)
  have hut : u < t := by
    rw [← exp_lt_exp, hexp, div_lt_iff₀ hv0]
    exact hv'
  have h2 : ‖(saddleFlow u q).2‖ = S.radius := by
    rw [norm_saddleFlow_snd, hexp, div_mul_cancel₀ _ hv0.ne']
  have h1 : ‖(saddleFlow u q).1‖ ≤ S.radius / 3 := by
    rw [norm_saddleFlow_fst]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 hu0))).trans hu
  have hb : ‖saddleFlow u q‖ ≤ S.radius := by
    rw [Prod.norm_def]; exact max_le (by linarith) h2.le
  have hval := h.monotone_height hφ hF (S.embed q) hut.le
  simp only at hval
  rw [S.flow_embed h hφ (by linarith) hb, S.apply_embed hb, height, h2] at hval
  nlinarith [norm_nonneg (saddleFlow u q).1]

/-- An orbit meets a small box in one segment of an orbit of the linear flow, forwards. -/
theorem eq_saddleFlow_of_flow_eq_of_nonneg {t : ℝ} {q q' : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius / 3)
    (hq' : ‖q'‖ ≤ S.radius / 3) (ht : 0 ≤ t) (he : φ t (S.embed q) = S.embed q') :
    q' = saddleFlow t q := by
  have hr := S.radius_pos
  by_cases hin : ‖saddleFlow t q‖ ≤ S.radius
  · rw [S.flow_embed h hφ (by linarith) hin] at he
    exact (S.injOn_embed hin (show ‖q'‖ ≤ S.radius by linarith) he).symm
  · have := S.exists_lt_of_lt_norm_saddleFlow h hφ hF hq ht (not_le.1 hin)
    rw [he, S.apply_embed (by linarith), height] at this
    nlinarith [(norm_snd_le q').trans hq', norm_nonneg q'.2, norm_nonneg q'.1]

/-- An orbit meets a small box in one segment of an orbit of the linear flow. -/
theorem eq_saddleFlow_of_flow_eq {t : ℝ} {q q' : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius / 3)
    (hq' : ‖q'‖ ≤ S.radius / 3) (he : φ t (S.embed q) = S.embed q') :
    q' = saddleFlow t q := by
  rcases le_total 0 t with ht | ht
  · exact S.eq_saddleFlow_of_flow_eq_of_nonneg h hφ hF hq hq' ht he
  · have := S.eq_saddleFlow_of_flow_eq_of_nonneg h hφ hF hq' hq (neg_nonneg.2 ht)
      (by rw [← he, ← hφ.map_add, neg_add_cancel, hφ.map_zero])
    rw [this, ← saddleFlow_add, add_neg_cancel, saddleFlow_zero]

/-- Off the core no point of a small box flows into the centre. -/
theorem snd_eq_zero_of_tendsto {q : ℂ × ℂ} (hq : ‖q‖ ≤ S.radius / 3)
    (hlim : Tendsto (fun t => φ t (S.embed q)) atTop (𝓝 S.point)) : q.2 = 0 := by
  by_contra h0
  have hv : 0 < ‖q.2‖ := norm_pos_iff.2 h0
  set t := log ((S.radius + 1) / ‖q.2‖)
  have hr := S.radius_pos
  have ht : 0 ≤ t := log_nonneg (by
    rw [le_div_iff₀ hv]; linarith [(norm_snd_le q).trans hq])
  have hout : S.radius < ‖saddleFlow t q‖ := by
    refine lt_of_lt_of_le ?_ (norm_snd_le _)
    rw [norm_saddleFlow_snd, exp_log (by positivity), div_mul_cancel₀ _ hv.ne']
    linarith
  have hgt := S.exists_lt_of_lt_norm_saddleFlow h hφ hF hq ht hout
  have hle : F (φ t (S.embed q)) ≤ F S.point :=
    (h.monotone_height hφ hF _).ge_of_tendsto ((hF.continuous.tendsto _).comp hlim) t
  nlinarith

omit hF in
/-- The orbit of a point of the core flows into the centre. -/
theorem tendsto_embed {u : ℂ} (hu : ‖u‖ ≤ S.radius) :
    Tendsto (fun t => φ t (S.embed (u, 0))) atTop (𝓝 S.point) := by
  have hn : ‖((u, 0) : ℂ × ℂ)‖ ≤ S.radius := by simpa [Prod.norm_def] using hu
  refine (S.isLinearChart.tendsto_atTop_iff hφ h.1 S.radius_pos S.coordBox_subset).2 ⟨0, ?_⟩
  rw [hφ.map_zero]
  refine ⟨S.coords.map_target (S.equiv_mem_target hn), ?_, fun l hl => ?_⟩
  · rw [S.coords_embed hn]; exact S.equiv_mem_coordBox _ hn
  rw [S.coords_embed hn]
  have hform := S.form_equiv (u, 0)
  have hfl := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y l) (S.linFlow_equiv 1 (u, 0))
  simp only [linFlow_apply, hl, one_mul] at hfl
  have hs : saddleFlow 1 (u, 0) = exp (-1) • ((u, 0) : ℂ × ℂ) := by
    simp [saddleFlow]
  rw [hs, map_smul, PiLp.smul_apply, smul_eq_mul] at hfl
  have hne : exp 1 ≠ exp (-1) := fun e => by
    have := exp_injective e
    linarith
  exact (mul_eq_mul_right_iff.1 hfl).resolve_left hne

end

section Chart

variable (φ) in
/-- The chart extended along the orbits: the point of the height of the saddle on the orbit of
the balanced point. -/
def chart (e : ℝ) (q : ℂ × ℂ) : X :=
  if q = 0 then S.point
  else hitPoint F φ (S.embed (saddleFlow (saddleTime e q) q), S.height q)

variable (φ) in
/-- The balanced points of the domain lie well inside the box and reach their heights. -/
structure IsExtent (e δ lo hi : ℝ) : Prop where
  pos : 0 < e
  balanced : ∀ q ∈ saddleDomain δ lo hi (F S.point),
    ‖saddleFlow (saddleTime e q) q‖ < S.radius / 3
  reach : ∀ q ∈ saddleDomain δ lo hi (F S.point), q ≠ 0 →
    S.embed (saddleFlow (saddleTime e q) q) ∈ levelReach F φ (S.height q)

variable {e δ lo hi : ℝ} {q : ℂ × ℂ}
  (h : IsGradientLike F V) (hφ : IsFlowOf φ V) (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
  (hS : S.IsExtent φ e δ lo hi) (hq : q ∈ saddleDomain δ lo hi (F S.point))

include h hS hq in
omit [T2Space X] hφ hF in
/-- The balanced point with the height is a pair at which the hitting point is smooth. -/
theorem mem_hitDomain (h0 : q ≠ 0) :
    (S.embed (saddleFlow (saddleTime e q) q), S.height q) ∈ hitDomain 4 F φ :=
  ⟨S.not_isCriticalPoint_embed h (by linarith [hS.balanced q hq, S.radius_pos])
    (mt saddleFlow_eq_zero_iff.1 h0), hS.reach q hq h0⟩

include h hS hq in
omit [T2Space X] hφ hF in
/-- In the chart the function is the height of the saddle. -/
theorem apply_chart : F (S.chart φ e q) = S.height q := by
  by_cases h0 : q = 0
  · simp [chart, h0, height]
  · rw [chart, if_neg h0]
    exact apply_hitPoint (S.mem_hitDomain h hS hq h0)

include h hφ hF hS hq in
/-- In the small box the chart is the coordinates. -/
theorem chart_eq_embed (hn : ‖q‖ ≤ S.radius) : S.chart φ e q = S.embed q := by
  by_cases h0 : q = 0
  · simp [chart, h0, S.embed_zero]
  rw [chart, if_neg h0]
  have hb : ‖saddleFlow (saddleTime e q) q‖ ≤ S.radius := by
    linarith [hS.balanced q hq, S.radius_pos]
  have he : φ (-saddleTime e q) (S.embed (saddleFlow (saddleTime e q) q)) = S.embed q := by
    rw [S.flow_embed h hφ hb (by rwa [← saddleFlow_add, neg_add_cancel, saddleFlow_zero]),
      ← saddleFlow_add, neg_add_cancel, saddleFlow_zero]
  rw [h.hitPoint_eq hφ hF (S.not_isCriticalPoint_embed h hb (mt saddleFlow_eq_zero_iff.1 h0))
    (by rw [he, S.apply_embed hn]), he]

include h hφ hS hq in
omit hF in
/-- The chart sends only the centre to the critical point. -/
theorem chart_eq_point_iff : S.chart φ e q = S.point ↔ q = 0 := by
  refine ⟨fun he => by_contra fun h0 => ?_, fun h0 => by simp [chart, h0]⟩
  have hd := S.mem_hitDomain h hS hq h0
  have hnc := h.not_isCriticalPoint_flow hφ hd.1
    (levelTime F φ (S.height q) (S.embed (saddleFlow (saddleTime e q) q)))
  rw [chart, if_neg h0, hitPoint] at he
  rw [he] at hnc
  exact hnc S.isCriticalPoint

include h hφ hF hS in
/-- The chart is injective on the domain. -/
theorem injOn_chart : InjOn (S.chart φ e) (saddleDomain δ lo hi (F S.point)) := by
  intro q hq q' hq' he
  by_cases h0 : q = 0
  · rw [h0]
    refine ((S.chart_eq_point_iff h hφ hS hq').1 ?_).symm
    rw [← he]
    exact (S.chart_eq_point_iff h hφ hS hq).2 h0
  have h0' : q' ≠ 0 := fun h' => h0 ((S.chart_eq_point_iff h hφ hS hq).1
    (he.trans ((S.chart_eq_point_iff h hφ hS hq').2 h')))
  have hht : S.height q = S.height q' := by
    rw [← S.apply_chart h hS hq, ← S.apply_chart h hS hq', he]
  rw [chart, if_neg h0, chart, if_neg h0'] at he
  set t := levelTime F φ (S.height q) (S.embed (saddleFlow (saddleTime e q) q))
  set t' := levelTime F φ (S.height q') (S.embed (saddleFlow (saddleTime e q') q'))
  have hflow : φ (-t' + t) (S.embed (saddleFlow (saddleTime e q) q)) =
      S.embed (saddleFlow (saddleTime e q') q') := by
    rw [hφ.map_add]
    refine (congrArg (φ (-t')) he).trans ?_
    show φ (-t') (φ t' _) = _
    rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]
  have hg := S.eq_saddleFlow_of_flow_eq h hφ hF (hS.balanced q hq).le (hS.balanced q' hq').le hflow
  have hq'' : q' = saddleFlow (-saddleTime e q' + (-t' + t) + saddleTime e q) q := by
    rw [saddleFlow_add, saddleFlow_add, ← hg, ← saddleFlow_add, neg_add_cancel, saddleFlow_zero]
  set T := -saddleTime e q' + (-t' + t) + saddleTime e q
  have hT : T = 0 := (strictMono_saddleFlow h0).injective (by
    simp only [← hq'', saddleFlow_zero]
    simp only [height] at hht
    linarith)
  rw [hq'', hT, saddleFlow_zero]

include hS in
omit [IsManifold (𝓡 4) ∞ X] [T2Space X] h hφ hF in
/-- The balanced point stays in the box under small flows. -/
theorem eventually_norm_saddleFlow_le {q₀ : ℂ × ℂ} (hq₀ : q₀ ∈ saddleDomain δ lo hi (F S.point))
    {g : ℂ × ℂ → ℝ} (hg : ContinuousAt g q₀) (h0 : g q₀ = saddleTime e q₀) :
    ∀ᶠ q in 𝓝 q₀, ‖saddleFlow (g q) q‖ ≤ S.radius := by
  have hc : ContinuousAt (fun q => ‖saddleFlow (g q) q‖) q₀ :=
    (contDiff_saddleFlow.continuous.continuousAt.comp (hg.prodMk continuousAt_id)).norm
  refine hc.eventually (Iic_mem_nhds ?_)
  simp only [h0]
  linarith [hS.balanced q₀ hq₀, S.radius_pos]

include hq in
omit h hφ hF hS [IsManifold (𝓡 4) ∞ X] [T2Space X] in
/-- A point of the domain has neighbours in it. -/
theorem saddleDomain_mem_nhds : saddleDomain δ lo hi (F S.point) ∈ 𝓝 q :=
  (((isOpen_lt (f := fun p : ℂ × ℂ => ‖p.1‖ * ‖p.2‖) (by fun_prop) continuous_const).inter
    (isOpen_Ioo.preimage (f := fun p : ℂ × ℂ => F S.point - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
      (by fun_prop))) : IsOpen (saddleDomain δ lo hi (F S.point))).mem_nhds hq

include h hφ hF hS hq in
/-- The chart is smooth. -/
theorem contMDiffAt_chart : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (S.chart φ e) q := by
  have hmem : ∀ {p : ℂ × ℂ}, ‖p‖ ≤ S.radius →
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ S.embed p := fun {p} hp =>
    S.contMDiffOn_embed.contMDiffAt ((S.coords.open_target.preimage S.equiv.continuous).mem_nhds
      (S.equiv_mem_target hp))
  by_cases h0 : q = 0
  · subst h0
    refine (hmem (by simpa using S.radius_pos.le)).congr_of_eventuallyEq ?_
    filter_upwards [S.saddleDomain_mem_nhds hq, Metric.closedBall_mem_nhds (0 : ℂ × ℂ) S.radius_pos]
      with p hp hp'
    exact S.chart_eq_embed h hφ hF hS hp (mem_closedBall_zero_iff.1 hp')
  have hbal : ‖saddleFlow (saddleTime e q) q‖ ≤ S.radius := by
    linarith [hS.balanced q hq, S.radius_pos]
  have hy : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 4).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => (S.embed (saddleFlow (saddleTime e p) p), S.height p)) q := by
    have hin : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun p => saddleFlow (saddleTime e p) p) q :=
      (contDiff_saddleFlow.comp ((contDiff_saddleTime hS.pos).prodMk contDiff_id)
        ).contMDiff.contMDiffAt
    refine (ContMDiffAt.comp_of_eq (hmem hbal) hin rfl).prodMk ?_
    exact ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add
      (contDiff_snd.norm_sq ℝ)).contMDiff.contMDiffAt
  refine ((((h.contMDiffOn_hitPoint hφ hF).contMDiffAt ((h.isOpen_hitDomain hφ hF).mem_nhds
    (S.mem_hitDomain h hS hq h0))).comp q hy)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with p hp
  simp only [chart, if_neg hp, comp_apply]

include h hφ hF hS hq in
/-- The differential of the chart is injective. -/
theorem injective_mfderiv_chart : Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S.chart φ e) q) := by
  have hsm := (S.contMDiffAt_chart h hφ hF hS hq).mdifferentiableAt (n := ∞) (by simp)
  by_cases h0 : q = 0
  · subst h0
    have hz : ‖(0 : ℂ × ℂ)‖ ≤ S.radius := by simpa using S.radius_pos.le
    set R : X → ℂ × ℂ := fun x => S.equiv.symm (S.coords x)
    have hsrc : S.chart φ e 0 ∈ S.coords.source := by
      rw [(S.chart_eq_point_iff h hφ hS hq).2 rfl]; exact S.isLinearChart.mem_source
    have hR : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) R (S.chart φ e 0) :=
      (S.equiv.symm.contDiff.contMDiff.contMDiffAt.comp _
        (contMDiffAt_of_mem_maximalAtlas S.isLinearChart.mem_atlas hsrc)).mdifferentiableAt
          (n := ∞) (by simp)
    have he : R ∘ S.chart φ e =ᶠ[𝓝 (0 : ℂ × ℂ)] id := by
      filter_upwards [S.saddleDomain_mem_nhds hq, Metric.closedBall_mem_nhds
        (0 : ℂ × ℂ) S.radius_pos]
        with p hp hp'
      rw [comp_apply, S.chart_eq_embed h hφ hF hS hp (mem_closedBall_zero_iff.1 hp'),
        show R (S.embed p) = S.equiv.symm (S.coords (S.embed p)) from rfl,
        S.coords_embed (mem_closedBall_zero_iff.1 hp'), S.equiv.symm_apply_apply, id]
    have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))
    rw [mfderiv_comp _ hR hsm, mfderiv_id] at hd
    intro v w hvw
    have hv := DFunLike.congr_fun hd v
    have hw := DFunLike.congr_fun hd w
    exact hv.symm.trans ((congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℂ × ℂ) R (S.chart φ e 0)) hvw).trans hw)
  -- near a point off the centre the chart slides the linear coordinates along the orbits
  set σ₀ := saddleTime e q
  have hbal : ‖saddleFlow σ₀ q‖ ≤ S.radius := by linarith [hS.balanced q hq, S.radius_pos]
  set y₀ := S.embed (saddleFlow σ₀ q)
  have hy₀ : y₀ ∈ levelReach F φ (S.height q) := hS.reach q hq h0
  have hnc := S.not_isCriticalPoint_embed h hbal (mt saddleFlow_eq_zero_iff.1 h0)
  set t₀ := levelTime F φ (S.height q) y₀
  obtain ⟨T, hT0, hT, hTev⟩ := h.exists_time_nhds hφ hF (apply_levelTime hy₀)
    (h.not_isCriticalPoint_flow hφ hnc t₀)
  set τ : ℂ × ℂ → ℝ := fun p => T (S.embed (saddleFlow σ₀ p), S.height p) - t₀ + σ₀
  have hpair : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 4).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => (S.embed (saddleFlow σ₀ p), S.height p)) q := by
    refine ((S.contMDiffOn_embed.contMDiffAt ((S.coords.open_target.preimage
      S.equiv.continuous).mem_nhds (S.equiv_mem_target hbal))).comp q ?_).prodMk ?_
    · exact (contDiff_saddleFlow.comp (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffAt
    · exact ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add
        (contDiff_snd.norm_sq ℝ)).contMDiff.contMDiffAt
  have hτ : DifferentiableAt ℝ τ q :=
    (((hT.comp q hpair).contDiffAt.sub contDiffAt_const).add contDiffAt_const).differentiableAt
      (by simp)
  have hτ0 : τ q = σ₀ := by
    show T (y₀, S.height q) - t₀ + σ₀ = σ₀
    rw [hT0, sub_self, zero_add]
  set R : X → ℂ × ℂ := fun x => S.equiv.symm (S.coords (φ (-t₀) x))
  have hchart : S.chart φ e q = φ t₀ y₀ := by rw [chart, if_neg h0]; rfl
  have hback : φ (-t₀) (S.chart φ e q) = y₀ := by
    rw [hchart, ← hφ.map_add, neg_add_cancel, hφ.map_zero]
  have hR : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) R (S.chart φ e q) := by
    refine (S.equiv.symm.contDiff.contMDiff.contMDiffAt.comp _ ((contMDiffAt_of_mem_maximalAtlas
      S.isLinearChart.mem_atlas ?_).comp _ (hφ.contMDiff_time (-t₀)).contMDiffAt)).mdifferentiableAt
        (n := ∞) (by simp)
    rw [hback]
    exact S.coords.map_target (S.equiv_mem_target hbal)
  have he : R ∘ S.chart φ e =ᶠ[𝓝 q] fun p => saddleFlow (τ p) p := by
    filter_upwards [S.saddleDomain_mem_nhds hq, isOpen_ne.mem_nhds h0,
      hpair.continuousAt.eventually hTev,
      S.eventually_norm_saddleFlow_le hS hq
        (contDiff_saddleTime hS.pos).continuous.continuousAt rfl,
      S.eventually_norm_saddleFlow_le hS hq (g := fun _ => σ₀) continuousAt_const rfl,
      S.eventually_norm_saddleFlow_le hS hq hτ.continuousAt hτ0] with p hp hp0 hpT hb hb₀ hbτ
    have hy : φ (saddleTime e p - σ₀) (S.embed (saddleFlow σ₀ p)) =
        S.embed (saddleFlow (saddleTime e p) p) := by
      rw [S.flow_embed h hφ hb₀ (by rwa [← saddleFlow_add, sub_add_cancel]), ← saddleFlow_add,
        sub_add_cancel]
    have hncp := S.not_isCriticalPoint_embed h hb₀ (mt saddleFlow_eq_zero_iff.1 hp0)
    have hch : S.chart φ e p =
        φ (T (S.embed (saddleFlow σ₀ p), S.height p)) (S.embed (saddleFlow σ₀ p)) := by
      rw [chart, if_neg hp0, ← hy, h.hitPoint_flow hφ hF (x := S.embed (saddleFlow σ₀ p))
        (c := S.height p) ⟨hncp, ⟨_, hpT⟩⟩,
        h.hitPoint_eq hφ hF hncp hpT]
    show S.equiv.symm (S.coords (φ (-t₀) (S.chart φ e p))) = _
    rw [hch, ← hφ.map_add]
    have hrew : -t₀ + T (S.embed (saddleFlow σ₀ p), S.height p) = τ p - σ₀ := by
      simp only [τ]; ring
    rw [hrew, S.flow_embed h hφ hb₀ (by rwa [← saddleFlow_add, sub_add_cancel]),
      ← saddleFlow_add, sub_add_cancel, S.coords_embed hbτ, S.equiv.symm_apply_apply]
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))
  rw [mfderiv_comp _ hR hsm, mfderiv_eq_fderiv (f := fun p => saddleFlow (τ p) p)] at hd
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hw1 : fderiv ℝ (fun p => saddleFlow (τ p) p) q w = 0 := by
    have := DFunLike.congr_fun hd w
    exact this.symm.trans ((congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℂ × ℂ) R (S.chart φ e q)) hw).trans
      (map_zero _))
  have hw2 : fderiv ℝ (fun p => F (S.chart φ e p)) q w = 0 := by
    rw [← mfderiv_eq_fderiv, show (fun p => F (S.chart φ e p)) = F ∘ S.chart φ e from rfl,
      mfderiv_comp q (hF.mdifferentiableAt (by simp)) hsm]
    exact (congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) F (S.chart φ e q)) hw).trans (map_zero _)
  have hheight : (fun p => F (S.chart φ e p)) =ᶠ[𝓝 q] S.height := by
    filter_upwards [S.saddleDomain_mem_nhds hq] with p hp using S.apply_chart h hS hp
  rw [hheight.fderiv_eq] at hw2
  exact eq_zero_of_fderiv_saddleFlow_eq_zero h0 hτ hw1 hw2

include h hφ hF hS hq in
/-- The chart is a local diffeomorphism on the domain. -/
theorem isLocalDiffeomorphAt_chart :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (S.chart φ e) q := by
  refine isLocalDiffeomorphAt_of_injOn
    (((isOpen_lt (f := fun p : ℂ × ℂ => ‖p.1‖ * ‖p.2‖) (by fun_prop) continuous_const).inter
      (isOpen_Ioo.preimage (f := fun p : ℂ × ℂ => F S.point - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
        (by fun_prop))) : IsOpen (saddleDomain δ lo hi (F S.point)))
    (fun p hp => (S.contMDiffAt_chart h hφ hF hS hp).contMDiffWithinAt)
    (S.injOn_chart h hφ hF hS) (fun p hp => ?_) hq
  have hi := S.injective_mfderiv_chart h hφ hF hS hp
  let L : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S.chart φ e) p).toLinearMap
  exact ⟨hi, (L.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).1 hi⟩

end Chart

end SaddleData

end Canon

end
