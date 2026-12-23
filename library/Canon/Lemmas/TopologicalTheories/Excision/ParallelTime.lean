/-
The time of a cylindrical end of a bifold is parallel, and smooth up to the boundary of the end.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CollarEmbedding
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Ends
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators
import Canon.Lemmas.TopologicalTheories.Excision.FlatExtension
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds

/-!
# The time of a cylindrical end

On a cylindrical end of a bifold the metric is a product, so that the differential of the time has
length one and is parallel.  Hence all derivatives of the time are bounded near the boundary of the
end.  So a function of the time which vanishes to all orders at the first time of the end extends by
zero to a smooth function on the bifold, whatever the end looks like at its boundary.

## Main results

* `FarTopology.Excision.CylindricalEnd.parallel_time`: the time is parallel.
* `FarTopology.Excision.CylindricalEnd.contDiffOn_of_time`: functions of the time are smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open InstantonFloer (christoffel partialDeriv)

noncomputable section

namespace FarTopology.Excision

open CovariantNorm
open EndOperators (inv_productGram)

namespace CylindricalEnd

variable {M W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S} {g : BifoldMetric A} {K : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
  {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ} (e : CylindricalEnd g g₃ collar T)
include e

/-- The metric of an end in its product charts. -/
theorem chartGram_index {i : A₃.Index} {z : InstantonFloer.Coord}
    (hz : z ∈ chartDomain A (e.index i)) : spacePart (WithLp.toLp 2 z) ∈ A₃.domain i ∧
      chartGram g (e.index i) z = productGram (g₃.gram i (spacePart (WithLp.toLp 2 z))) := by
  have hz' : WithLp.toLp 2 z ∈ A.domain (e.index i) := hz
  rw [e.domain_index] at hz'
  exact ⟨hz'.2, by rw [← e.gram_index i _ hz'.1 _ hz'.2, timeCons_spacePart, chartGram]⟩

/-- On an end the Christoffel symbols with an upper time index vanish. -/
theorem christoffel_zero {i : A₃.Index} {z : InstantonFloer.Coord}
    (hz : z ∈ chartDomain A (e.index i)) (μ ν : Fin 4) :
    christoffel (chartGram g (e.index i)) z μ ν 0 = 0 := by
  have hn := (isOpen_chartDomain (e.index i)).mem_nhds hz
  have h1 (μ ν : Fin 4) : partialDeriv μ (fun y => chartGram g (e.index i) y ν 0) z = 0 := by
    have h : (fun y => chartGram g (e.index i) y ν 0) =ᶠ[𝓝 z] fun _ => productGram 1 ν 0 := by
      filter_upwards [hn] with y hy
      rw [(e.chartGram_index hy).2]
      cases ν using Fin.cases <;> rfl
    rw [partialDeriv, h.fderiv_eq, fderiv_fun_const]
    rfl
  have h2 : partialDeriv 0 (fun y => chartGram g (e.index i) y μ ν) z = 0 := by
    have hd := ((contDiffOn_chartGram g (e.index i) μ ν).contDiffAt hn).differentiableAt (by simp)
    rw [partialDeriv, ← hd.lineDeriv_eq_fderiv, lineDeriv]
    have h : (fun t : ℝ => chartGram g (e.index i) (z + t • Pi.single 0 1) μ ν) =ᶠ[𝓝 0]
        fun _ => chartGram g (e.index i) z μ ν := by
      have hc : Continuous fun t : ℝ => z + t • (Pi.single 0 1 : InstantonFloer.Coord) := by
        fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hn)] with t ht
      rw [(e.chartGram_index ht).2, (e.chartGram_index hz).2]
      refine congrArg (fun x => productGram (g₃.gram i x) μ ν) (PiLp.ext fun k => ?_)
      simp [spacePart]
    rw [h.deriv_eq, deriv_const]
  have h3 (σ : Fin 4) : (chartGram g (e.index i) z)⁻¹ 0 σ = if σ = 0 then 1 else 0 := by
    rw [(e.chartGram_index hz).2,
      inv_productGram (g₃.posDef_gram i _ (e.chartGram_index hz).1).det_pos.ne']
    cases σ using Fin.cases <;> simp [productGram]
  simp [christoffel, h1, h2, h3]

/-- **The time of an end is parallel:** its differential has length at most one, and its second
derivatives are given by the Christoffel symbols. -/
theorem parallel_time {τ : W → ℝ} (hτ : ∀ t ∈ T, ∀ y, τ (collar (t, y)) = t) {i : A.Index}
    {z : InstantonFloer.Coord} (hz : z ∈ chartDomain A i)
    (hm : A.chart i (WithLp.toLp 2 z) ∈ collar '' (T ×ˢ univ)) :
    (∀ a, partialDeriv a (fun y => τ (A.chart i (WithLp.toLp 2 y))) z ^ 2 ≤ chartGram g i z a a) ∧
      ∀ μ ν, partialDeriv μ (partialDeriv ν fun y => τ (A.chart i (WithLp.toLp 2 y))) z =
        ∑ ρ, christoffel (chartGram g i) z μ ν ρ *
          partialDeriv ρ (fun y => τ (A.chart i (WithLp.toLp 2 y))) z := by
  obtain ⟨⟨t, y⟩, ⟨ht, -⟩, h⟩ := hm
  obtain ⟨j, x, hx, rfl⟩ := A₃.exists_chart y
  have hz' : timeCons t x ∈ A.domain (e.index j) := by
    rw [e.domain_index]
    exact ⟨ht, (spacePart_timeCons t x).symm ▸ hx⟩
  obtain ⟨U, ψ, hU, hzU, hUi, -, hψ, hs, hl⟩ := A.exists_lift i (e.index j) _ hz _ hz'
    (h.symm.trans (e.chart_index j t ht x hx).symm)
  have hlift : A.IsLift i (e.index j) U ψ := ⟨hU, hUi, hψ, hs, hl⟩
  let V : Set InstantonFloer.Coord := {r | WithLp.toLp 2 r ∈ U}
  let φ (r : InstantonFloer.Coord) : InstantonFloer.Coord := (ψ (WithLp.toLp 2 r)).ofLp
  have hV : IsOpen V := hU.preimage contDiff_toLp.continuous
  have hφ : ContDiffOn ℝ ∞ φ V := contDiff_ofLp.comp_contDiffOn (contDiffOn_toLp hs)
  have hj {r : InstantonFloer.Coord} (hr : r ∈ V) :
      InstantonFloer.jacobian φ r = jacobian ψ (WithLp.toLp 2 r) :=
    jacobian_ofLp ((hs.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp))
  have hg {r : InstantonFloer.Coord} (hr : r ∈ V) : (InstantonFloer.jacobian φ r).transpose *
      chartGram g (e.index j) (φ r) * InstantonFloer.jacobian φ r = chartGram g i r := by
    rw [hj hr]
    exact g.gram_lift i _ U ψ hlift _ hr
  have hp {r : InstantonFloer.Coord} (hr : r ∈ V) (a : Fin 4) :
      partialDeriv a (fun y => τ (A.chart i (WithLp.toLp 2 y))) r =
        InstantonFloer.jacobian φ r 0 a := by
    have hθ : (fun y => τ (A.chart i (WithLp.toLp 2 y))) =ᶠ[𝓝 r] fun y => φ y 0 := by
      filter_upwards [hV.mem_nhds hr] with r hr
      obtain ⟨h2, h3⟩ := e.chart_eq (hψ hr)
      rw [← hl _ hr, h3, hτ _ h2]
    have hd : DifferentiableAt ℝ φ r := (hφ.contDiffAt (hV.mem_nhds hr)).differentiableAt (by simp)
    rw [partialDeriv, hθ.fderiv_eq, (hasFDerivAt_pi'.1 hd.hasFDerivAt 0).fderiv]
    rfl
  have hφz : φ z ∈ chartDomain A (e.index j) := hψ hzU
  have hG := (e.chartGram_index hφz)
  have hpos := g₃.posDef_gram j _ hG.1
  refine ⟨fun a => ?_, fun μ ν => ?_⟩
  · rw [hp hzU, ← hg hzU, InstantonFloer.transpose_mul_mul_apply, hG.2]
    generalize InstantonFloer.jacobian φ z = J
    have h1 := hpos.posSemidef.dotProduct_mulVec_nonneg fun k => J k.succ a
    generalize g₃.gram j (spacePart (WithLp.toLp 2 (φ z))) = G at h1
    have h2 : ∑ σ, ∑ τ, J σ a * productGram G σ τ * J τ a =
        J 0 a ^ 2 + ∑ k : Fin 3, ∑ l : Fin 3, J k.succ a * G k l * J l.succ a := by
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
      · rw [Fin.sum_univ_succ]
        simp [productGram, sq]
      · rw [Fin.sum_univ_succ]
        simp [productGram]
    rw [h2]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, ← mul_assoc] at h1
    linarith
  · have hdet : (InstantonFloer.jacobian φ z).det ≠ 0 := fun h0 => by
      have h1 := congrArg Matrix.det (hg hzU)
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact (g.posDef_gram i _ hz).det_pos.ne h1
    have h1 := InstantonFloer.christoffel_pullback hV (isOpen_chartDomain (e.index j)) hφ
      (fun r hr => hψ hr) (contDiffOn_chartGram g (e.index j))
      (fun x hx => (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans
        (g.posDef_gram (e.index j) _ hx).isHermitian) (fun r hr => hg hr)
      hzU hdet (g.posDef_gram (e.index j) _ hφz).det_pos.ne' μ ν 0
    simp only [e.christoffel_zero hφz, mul_zero, Finset.sum_const_zero, add_zero] at h1
    have h2 : partialDeriv ν (fun y => τ (A.chart i (WithLp.toLp 2 y))) =ᶠ[𝓝 z]
        fun x => InstantonFloer.jacobian φ x 0 ν := by
      filter_upwards [hV.mem_nhds hzU] with r hr using hp hr ν
    rw [partialDeriv, h2.fderiv_eq]
    exact h1.symm.trans (Finset.sum_congr rfl fun ρ _ => by rw [hp hzU])

/-- **Functions of the time of an end are smooth.**  A smooth function of the time which vanishes
off the times of the end extends by `0` to a smooth function on the bifold. -/
theorem contDiffOn_of_time {f : W → ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h0 : ∀ t ∉ T, η t = 0)
    (hf : ∀ t ∈ T, ∀ y, f (collar (t, y)) = η t) (hf0 : ∀ m ∉ collar '' (T ×ˢ univ), f m = 0)
    (hT : ∀ t ∈ T, ∃ t' ∈ T, |t'| < |t|)
    (hc : ∀ t ∈ T, IsClosed (collar '' ({s ∈ T | |t| ≤ |s|} ×ˢ univ))) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun z => f (A.chart i z)) (A.domain i) := by
  classical
  let τ (m : W) : ℝ := if h : m ∈ collar '' (T ×ˢ univ) then h.choose.1 else 0
  have hτ : ∀ t ∈ T, ∀ y, τ (collar (t, y)) = t := fun t ht y => by
    have h : collar (t, y) ∈ collar '' (T ×ˢ univ) := ⟨(t, y), ⟨ht, trivial⟩, rfl⟩
    exact (dif_pos h).trans
      (congrArg Prod.fst (e.injOn h.choose_spec.1 ⟨ht, trivial⟩ h.choose_spec.2))
  let θ (z : InstantonFloer.Coord) : ℝ := τ (A.chart i (WithLp.toLp 2 z))
  let D := chartDomain A i
  have hD : IsOpen D := isOpen_chartDomain i
  let U : Set InstantonFloer.Coord :=
    {z ∈ D | A.chart i (WithLp.toLp 2 z) ∈ collar '' (T ×ˢ univ)}
  have hcont : ContinuousOn (fun z : InstantonFloer.Coord => A.chart i (WithLp.toLp 2 z)) D :=
    (A.continuousOn_chart i).comp contDiff_toLp.continuous.continuousOn fun z hz => hz
  have hU : IsOpen U := hcont.isOpen_inter_preimage hD (GaugeAnalysis.Excision.isOpen_end e)
  have hθ {z : InstantonFloer.Coord} (hz : z ∈ U) : ContDiffAt ℝ ∞ θ z :=
    (contDiffAt_of_time e contDiff_id hτ hz.1 hz.2).comp z
      contDiff_toLp.contDiffAt
  let N := ℝ × (Fin 4 → ℝ) × InstantonFloer.Coord
  let σ (z : InstantonFloer.Coord) : N := (θ z, fun ν => partialDeriv ν θ z, z)
  let Γ (n : N) (μ : Fin 4) : N :=
    (n.2.1 μ, fun ν => ∑ ρ, christoffel (chartGram g i) n.2.2 μ ν ρ * n.2.1 ρ, Pi.single μ 1)
  let Φ (n : N) : InstantonFloer.Coord →L[ℝ] N :=
    ∑ μ, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).smulRight (Γ n μ)
  let Ω : Set N := {n | n.2.2 ∈ D}
  have hΩ : IsOpen Ω := hD.preimage (continuous_snd.comp continuous_snd)
  have hΦ : ContDiffOn ℝ ∞ Φ Ω := ContDiffOn.sum fun μ _ => contDiffOn_const.smulRight
    (ContDiffOn.prodMk (by fun_prop) (ContDiffOn.prodMk (contDiffOn_pi.2 fun ν =>
      ContDiffOn.sum fun ρ _ => ContDiffOn.mul ((InstantonFloer.contDiffOn_christoffel hD
        (contDiffOn_chartGram g i) (fun _ hx => g.posDef_gram i _ hx) μ ν ρ).comp
          (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hn => hn) (by fun_prop))
      contDiffOn_const))
  have hσ : ∀ z ∈ U, σ z ∈ Ω ∧ HasFDerivAt σ (Φ (σ z)) z := fun z hz => by
    refine ⟨hz.1, ?_⟩
    have h1 (ν : Fin 4) : HasFDerivAt (partialDeriv ν θ) (fderiv ℝ (partialDeriv ν θ) z) z :=
      ((((hθ hz).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).differentiableAt
        (by simp)).hasFDerivAt
    refine (((hθ hz).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hasFDerivAt_pi.2 h1).prodMk (hasFDerivAt_id z))).congr_fderiv ?_
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun μ => LinearMap.ext_ring ?_)
    have h2 : Φ (σ z) (Pi.single μ 1) = Γ (σ z) μ := by
      rw [sum_apply, Finset.sum_eq_single μ]
      · simp
      · intro κ _ hκ
        simp [hκ]
      · simp
    refine Eq.trans ?_ h2.symm
    exact Prod.ext rfl (Prod.ext (funext fun ν => (e.parallel_time hτ hz.1 hz.2).2 μ ν) rfl)
  -- near a point off the end its time is late
  have hlate {z : InstantonFloer.Coord} (hz : z ∈ D \ U) {t : ℝ} (ht : t ∈ T) :
      ∀ᶠ y in 𝓝[U] z, |θ y| < |t| := by
    have h1 : A.chart i (WithLp.toLp 2 z) ∉ collar '' ({s ∈ T | |t| ≤ |s|} ×ˢ univ) := fun h =>
      hz.2 ⟨hz.1, image_mono (prod_mono_left fun _ hs => hs.1) h⟩
    filter_upwards [nhdsWithin_le_nhds ((hcont.continuousAt (hD.mem_nhds hz.1)).preimage_mem_nhds
      ((hc t ht).isOpen_compl.mem_nhds h1)), self_mem_nhdsWithin] with y hy hyU
    obtain ⟨⟨s, x⟩, ⟨hs, -⟩, h⟩ := hyU.2
    refine lt_of_not_ge fun h2 => hy ⟨(s, x), ⟨⟨hs, ?_⟩, trivial⟩, h⟩
    rwa [← hτ s hs x, h]
  have hne : T.Nonempty := by
    obtain ⟨r, rfl | rfl⟩ := e.isHalfLine
    exacts [nonempty_Iio, nonempty_Ioi]
  have hK : ∀ z ∈ D \ U, ∃ K ⊆ Ω, IsCompact K ∧ ∀ᶠ y in 𝓝[U] z, σ y ∈ K := fun z hz => by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hz.1)
    let C : ℝ := 1 + ∑ a, |chartGram g i z a a|
    have hC : ∀ᶠ y in 𝓝 z, ∀ a, chartGram g i y a a < C := eventually_all.2 fun a => by
      refine ((contDiffOn_chartGram g i a a).continuousOn.continuousAt
        (hD.mem_nhds hz.1)).eventually_lt_const ?_
      have h1 := Finset.single_le_sum (fun b _ => abs_nonneg (chartGram g i z b b))
        (Finset.mem_univ a)
      have h2 := le_abs_self (chartGram g i z a a)
      linarith
    have hC1 : 1 ≤ C := by
      have h1 := Finset.sum_nonneg (s := Finset.univ) fun b _ => abs_nonneg (chartGram g i z b b)
      linarith
    refine ⟨Metric.closedBall 0 |t| ×ˢ Metric.closedBall 0 C ×ˢ Metric.closedBall z r,
      fun n hn => hrD hn.2.2, (isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)), ?_⟩
    filter_upwards [hlate hz ht, nhdsWithin_le_nhds (hC.and (Metric.closedBall_mem_nhds z hr)),
      self_mem_nhdsWithin] with y hy hyC hyU
    refine ⟨by simpa using hy.le, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_), hyC.2⟩
    have h1 := (e.parallel_time hτ hyU.1 hyU.2).1 a
    exact abs_le_of_sq_le_sq (by nlinarith [hyC.1 a]) (by linarith)
  have hZ : ∀ z ∈ D \ U, ∀ n, MapClusterPt n (𝓝[U] z) σ → n ∈ {n : N | n.1 ∉ T} :=
    fun z hz n hn ht => by
      obtain ⟨t', ht', hlt⟩ := hT _ ht
      have h1 : {m : N | |t'| < |m.1|} ∈ 𝓝 n :=
        (isOpen_lt continuous_const continuous_fst.abs).mem_nhds hlt
      obtain ⟨y, hy, hy'⟩ := ((mapClusterPt_iff_frequently.1 hn _ h1).and_eventually
        (hlate hz ht')).exists
      exact lt_asymm hy hy'
  have hZc : Ω ∩ {n : N | n.1 ∉ T} ⊆ closure (interior {n : N | n.1 ∉ T}) := fun n hn => by
    have h1 : {n : N | n.1 ∉ T} = Prod.fst ⁻¹' Tᶜ := rfl
    have h2 : n.1 ∈ closure (interior Tᶜ) := by
      obtain ⟨r, rfl | rfl⟩ := e.isHalfLine
      · rw [compl_Iio, interior_Ici, closure_Ioi]
        exact mem_Ici.2 (not_lt.1 hn.2)
      · rw [compl_Ioi, interior_Iic, closure_Iio]
        exact mem_Iic.2 (not_lt.1 hn.2)
    rw [h1, ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
      ← isOpenMap_fst.preimage_closure_eq_closure_preimage continuous_fst]
    exact h2
  have h1 := contDiffOn_indicator hΩ hD hU hK hZ hΦ hσ hZc (G := fun n => η n.1)
    (hη.comp contDiff_fst).contDiffOn fun n hn => h0 _ hn.2
  refine (contDiffOn_ofLp h1).congr fun z hz => ?_
  by_cases hm : A.chart i z ∈ collar '' (T ×ˢ univ)
  · rw [indicator_of_mem (show z.ofLp ∈ U from ⟨hz, hm⟩)]
    obtain ⟨⟨t, y⟩, ⟨ht, -⟩, h⟩ := hm
    have h2 : θ z.ofLp = t := (congrArg τ h.symm).trans (hτ t ht y)
    rw [← h, hf t ht y]
    exact congrArg η h2.symm
  · rw [indicator_of_notMem fun h : z.ofLp ∈ U => hm h.2]
    exact hf0 _ hm

end CylindricalEnd

end FarTopology.Excision
