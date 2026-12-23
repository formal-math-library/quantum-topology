/-
Metrics pulled back by approximate maps converge.
-/
import Canon.Lemmas.Gauge.Patching.GaugeLimit
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Canon.Lemmas.Riemannian.Geometrisation.ApproximateEmbedding
import Canon.Lemmas.Riemannian.Geometrisation.PinchedLimit

/-!
# Pulled-back metrics converge

Let maps `F i : H → M` approximate charts `e b` of `H` read in parametrisations `ψ i b`, and let
the coordinate expressions of metrics of manifolds `M i` in these parametrisations converge to that of `g`.

* `Riemannian.tendstoNear_chartMetric_comapForm`: in each chart of `H` the pulled-back forms
  converge to `g` with all derivatives.
* `Riemannian.eventually_quarter_le_comapForm`: on compact sets they are eventually at least a
  quarter of `g`.
-/

open Set Filter Bundle Function SmoothConvergence
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]

/-- A field of forms read in a differentiable chart gives back the form at the point. -/
theorem chartMetric_mfderiv_of_mdifferentiable [IsManifold 𝓘(ℝ, E) ∞ X]
    (G : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    {c : OpenPartialHomeomorph X E} (hc : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E)) {x : X}
    (hx : x ∈ c.source) (v w : TangentSpace 𝓘(ℝ, E) x) :
    chartMetric G c (c x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x w) =
      G x v w := by
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x)
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E := hc.symm_comp_deriv hx
  have key : ∀ a : E, A (B a) = a := fun a => congrArg (fun L : E →L[ℝ] E => L a) hAB
  have hG : ∀ x' : X, x' = x → ∀ a b : E, G x' a b = G x a b := by
    rintro _ rfl a b
    rfl
  calc chartMetric G c (c x) (B v) (B w) = G (c.symm (c x)) (A (B v)) (A (B w)) := rfl
    _ = G x (A (B v)) (A (B w)) := hG _ (c.left_inv hx) _ _
    _ = G x v w := by rw [key v, key w]

/-- The expression of a pulled-back form in charts is the pullback of the expression. -/
theorem chartMetric_eq_bilinearComp_of_pullback [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (G : (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (G' : (y : Y) → TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) {f : X → Y}
    {c : OpenPartialHomeomorph X E} (hc : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E))
    {P : OpenPartialHomeomorph Y E} (hP : P.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E))
    {z : E} (hz : z ∈ c.target) (hfz : f (c.symm z) ∈ P.source)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (c.symm z))
    (hG : ∀ v w, G (c.symm z) v w = G' (f (c.symm z))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (c.symm z) v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (c.symm z) w)) :
    chartMetric G c z = (chartMetric G' P (P (f (c.symm z)))).bilinearComp
      (fderiv ℝ (P ∘ f ∘ c.symm) z) (fderiv ℝ (P ∘ f ∘ c.symm) z) := by
  have hcs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z := hc.mdifferentiableAt_symm hz
  have hd : fderiv ℝ (P ∘ f ∘ c.symm) z = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) P (f (c.symm z))).comp
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (c.symm z)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z)) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hP.mdifferentiableAt hfz) (hf.comp z hcs),
      mfderiv_comp z hf hcs]
    rfl
  ext u v
  rw [hd]
  exact (hG _ _).trans (chartMetric_mfderiv_of_mdifferentiable G' hP hfz _ _).symm

end Forms

variable {ι κ : Type*} {l : Filter ι} {n : ℕ}
  {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [IsManifold (𝓡 n) ∞ H] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {ψ : ∀ i, κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (M i)}
  {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))} {F : ∀ i, H → M i} {b : κ} {x : H}
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x))
  (gM : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x))

/-- **Pulled-back metrics converge.** Near a point where `F` approximates the chart `e b`, the
forms that `F i` pulls back from `gM i` tend to `g` in every chart of the maximal atlas, with all
derivatives. -/
theorem tendstoNear_chartMetric_comapForm (h : IsChartApproxAt l ψ e F b x)
    (he : e b ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H) (hx : x ∈ (e b).source)
    (hψ : ∀ i, (ψ i b).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i))
    (hG : TendstoNear l (fun i => chartMetric (gM i).inner (ψ i b).symm)
      (chartMetric g.inner (e b)) (e b x))
    {c : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H) (hxc : x ∈ c.source) :
    TendstoNear l (fun i => chartMetric (comapForm (F i) (gM i)) c) (chartMetric g.inner c)
      (c x) := by
  have hu := h.2.comp_chart_symm hc hxc
  have hG' : TendstoNear l (fun i => chartMetric (gM i).inner (ψ i b).symm)
      (chartMetric g.inner (e b)) ((e b ∘ c.symm) (c x)) := by
    rwa [comp_apply, c.left_inv hxc]
  have hpair := ((hu.comp_family hG').prodMk hu.fderiv).comp isOpen_univ
    Manifold.contDiff_bilinearComp_self.contDiffOn (mem_univ _)
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h.1
  obtain ⟨O, hO, hxO, hOs, hev⟩ := h.exists_nhds_injOn he hx hψ
  have hW : c.target ∩ c.symm ⁻¹' ({y | pb y} ∩ O) ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source hxc))
      ((c.continuousAt_symm (c.map_source hxc)).preimage_mem_nhds ?_)
    rw [c.left_inv hxc]
    exact inter_mem hpb (hO.mem_nhds hxO)
  refine hpair.congr hW ?_ fun z hz => ?_
  · filter_upwards [hpa, hev] with i hi hi' z hz
    exact chartMetric_eq_bilinearComp_of_pullback _ _ (mdifferentiable_of_mem_maximalAtlas hc)
      (mdifferentiable_of_mem_maximalAtlas (hψ i)) hz.1 (hp hi hz.2.1)
      ((hi'.2 _ hz.2.2).1.mdifferentiableAt (by simp)) fun v w => rfl
  · refine chartMetric_eq_bilinearComp_of_pullback g.inner g.inner (f := id)
      (mdifferentiable_of_mem_maximalAtlas hc) (mdifferentiable_of_mem_maximalAtlas he) hz.1
      (hOs hz.2.2) mdifferentiableAt_id fun v w => ?_
    rw [mfderiv_id]
    rfl

/-- **Lower bound on compact sets.** The forms pulled back by approximate maps are eventually at
least a quarter of `g` on each compact set of approximation. -/
theorem eventually_quarter_le_comapForm
    (he : ∀ a, e a ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H)
    (hψ : ∀ i a, (ψ i a).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i))
    (hG : ∀ a, ∀ z ∈ (e a).target, TendstoNear l (fun i => chartMetric (gM i).inner (ψ i a).symm)
      (chartMetric g.inner (e a)) z)
    {K : Set H} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ∃ b, x ∈ (e b).source ∧ IsChartApproxAt l ψ e F b x) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ v : TangentSpace (𝓡 n) x,
      g.inner x v v / 4 ≤ comapForm (F i) (gM i) x v v := by
  refine hK.induction_on (p := fun S => ∀ᶠ i in l, ∀ x ∈ S, ∀ v : TangentSpace (𝓡 n) x,
      g.inner x v v / 4 ≤ comapForm (F i) (gM i) x v v)
    (Eventually.of_forall fun _ x hx => absurd hx (notMem_empty x))
    (fun s t hst ht => ht.mono fun i hi x hx => hi x (hst hx))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' x hx
      exact hx.elim (hi x) (hi' x)) fun x hxK => ?_
  obtain ⟨b, hx, h⟩ := hF x hxK
  set c := e b
  have hcd := mdifferentiable_of_mem_maximalAtlas (he b)
  have hT := tendstoNear_chartMetric_comapForm g gM h (he b) hx (fun i => hψ i b)
    (hG b _ ((e b).map_source hx)) (he b) hx
  obtain ⟨V, hV, hxV, -, hgV, hd⟩ := hT
  set B₀ := chartMetric g.inner c (c x)
  -- pairs of forms near `(B₀, B₀)` satisfy the bound on all vectors
  have hS : ∀ᶠ B in 𝓝 (B₀, B₀), ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      B.2 u u / 4 < B.1 u u := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun u hu => ?_
    have hpos : 0 < B₀ u u := by
      have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
      obtain ⟨v, hv⟩ := hcd.mfderiv_surjective hx u
      have h1 := chartMetric_mfderiv_of_mdifferentiable g.inner hcd hx v v
      rw [hv] at h1
      exact h1 ▸ g.pos x v fun h0 => hu0 (by rw [← hv, h0]; exact map_zero _)
    refine IsOpen.mem_nhds (isOpen_lt ?_ ?_) (show B₀ u u / 4 < B₀ u u by linarith)
    · exact (((continuous_snd.comp continuous_fst).clm_apply continuous_snd).clm_apply
        continuous_snd).div_const 4
    · exact ((continuous_fst.comp continuous_fst).clm_apply continuous_snd).clm_apply
        continuous_snd
  have hlim : Tendsto
      (fun p : ι × H => (chartMetric (comapForm (F p.1) (gM p.1)) c (c p.2),
        chartMetric g.inner c (c p.2))) (l ×ˢ 𝓝 x) (𝓝 (B₀, B₀)) := by
    have hcc : Tendsto (fun p : ι × H => c p.2) (l ×ˢ 𝓝 x) (𝓝 (c x)) :=
      (c.continuousAt hx).tendsto.comp tendsto_snd
    have h2 := ((hgV.continuousOn.continuousAt (hV.mem_nhds hxV)).tendsto.comp hcc)
    refine Tendsto.prodMk_nhds ?_ h2
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 h2 (ε / 2) (half_pos hε),
      hcc.eventually_mem (hV.mem_nhds hxV),
      tendsto_fst.eventually ((hd 0).eventually_norm_sub_lt (half_pos hε))] with p hp hpV hpi
    have h3 := hpi _ hpV
    rw [← dist_eq_norm] at h3
    simp only [comp_apply] at hp
    linarith [dist_triangle (chartMetric (comapForm (F p.1) (gM p.1)) c (c p.2))
      (chartMetric g.inner c (c p.2)) B₀]
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 (hlim.eventually hS)
  refine ⟨{y | pb y} ∩ c.source, mem_nhdsWithin_of_mem_nhds
    (inter_mem hpb (c.open_source.mem_nhds hx)), hpa.mono fun i hi y hy v => ?_⟩
  have hB := hp hi hy.1
  have e1 := chartMetric_mfderiv_of_mdifferentiable g.inner hcd hy.2 v v
  have e2 := chartMetric_mfderiv_of_mdifferentiable (comapForm (F i) (gM i)) hcd hy.2 v v
  set a : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) c y v
  rw [← e1, ← e2]
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha]
  · have hsc := hB (‖a‖⁻¹ • a) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)])
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hsc
    have hpos : 0 < ‖a‖⁻¹ * ‖a‖⁻¹ := by positivity
    nlinarith [hsc, hpos]

end Riemannian
