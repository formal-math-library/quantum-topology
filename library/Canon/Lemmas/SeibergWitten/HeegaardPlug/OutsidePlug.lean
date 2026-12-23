/-
The zeros outside the plug in the limits of solutions that leave a generator.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.SheetCurves.WholePages
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearTuple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PolynomialPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit

/-!
# No sheets outside the plug

Outside the plug the limit of solutions near a generator of the Floer complex of a Heegaard diagram
is a holomorphic curve in the product of a strip with a sphere. There are no points of this curve
far up, so it consists of whole pages.

## Main result

* `SeibergWitten.HeegaardPlug.HasPolynomials.eq_zero_or_eq_top`
-/

open Complex Filter FloerAnalysis Metric Set SymmetricProductSpace Topology
open Canon.Models.RiemannSphereOnePoint
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {D ε : ℝ} {P : PathSequence o} {B E : ℂ → ℂ → ℕ∞}
  {x : SymmetricProductSpace S g} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ}
  (hf : HasPolynomials F B E k δ η k₀ f) (hT : 6 < T) (hε : F.IsFine ε)
  (hx : ∀ p ∈ points x, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
  (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.IsSteadyAt D (F.backMap q).2 ∧
    P.IsBoxAt F.backMap q ∧ P.TendstoAt F.backMap B q)
  (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
    P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
  (hn : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P F ε x k n s)
include hf hT hε hx hB hE hn

/-- **Far up** there are no points of the limit outside the plug. -/
theorem HasPolynomials.eventually_eq_zero : ∀ᶠ s : ℝ in atTop, ∀ w, B (-1 + s * I) w = 0 := by
  obtain ⟨s₀, hs₀⟩ := hf.exists_forall_eventually_notMem hε (by linarith) hE hn
  have h1 : Tendsto (fun s : ℝ => Real.exp (2 * π * s / T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop Real.two_pi_pos).atTop_div_const
      (by linarith))
  filter_upwards [h1.eventually_ge_atTop s₀] with s hs w
  have hw : (w, (3 : ℝ)) ∈ F.back.source := by
    rw [F.back_source]
    exact ⟨⟨by norm_num, by linarith⟩, fun h => absurd h (by norm_num)⟩
  have hσ : (2 + I * (s + 3 * I) : ℂ) = -1 + s * I := by linear_combination 3 * I_mul_I
  have h2 : F.backMap (-1 + s * I, w) = (s - F.backHeight w, F.back (w, 3)) := by
    rw [← hσ, F.backMap_eq]
    simp
  have h3 : (w, 2 - (-1 + s * I : ℂ).re) ∈ F.back.source := by
    convert hw using 2
    simp
    norm_num
  obtain ⟨h4, h5, h6⟩ := hB (-1 + s * I, w) h3
  refine (h6.eq_zero_iff h4 h5.map_nhds).2 ?_
  rw [h2]
  refine hs₀ _ _ (hs.trans_eq ?_) ?_
  · rw [F.norm_winding_back hw, ← Real.exp_add]
    congr 1
    ring
  · rw [← F.back.map_nhds_eq hw, eventually_map]
    have h4 : Icc (11 / 4) (13 / 4) ∈ 𝓝 (3 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [F.back.open_source.mem_nhds hw, continuousAt_snd.eventually_mem h4]
      with q hq hq'
    refine ⟨.inl (.inr (mem_iUnion₂.2 ⟨q.2, hq', Real.exp (2 * π / T * F.backHeight q.1),
      (Real.exp_pos _).le, ?_⟩)), fun p hp p' hp' t ht he => ?_⟩
    · rw [F.winding_back q hq, mul_add, exp_add]
      push_cast
      rfl
    · have h5 := F.winding_page _ (F.mk_mem_source (fun h => hε.notMem_basepoint (hx p hp)
        (image_mono (ball_subset_ball (by linarith [hε.pos])) hp') ⟨0, by simp, h.symm⟩) ht)
      rw [← he, F.winding_back q hq] at h5
      have h6 := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [ht.2, hq'.1],
        by linarith [ht.1, hq'.2]⟩) h5
      exact absurd ht.2 (by linarith [hq'.1])

attribute [local instance] sphereChartedSpace

/-- **No sheets outside the plug**: there the limit has only whole pages. -/
theorem HasPolynomials.eq_zero_or_eq_top {ζ : ℂ} (hζ : 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2)) (w : ℂ) :
    B ζ w = 0 ∨ B ζ w = ⊤ := by
  have := sphere_isManifold
  have := sphere_riemannSurface
  have hT0 : 0 < T := by linarith
  let G (ζ q : ℂ) : ℂ := (f (exp (-(2 * π * (I * (2 - ζ)))) * η q)).eval
    (exp (2 * π * (I * (2 - ζ)) / T))
  let N' (ζ : ℂ) (p : OnePoint ℂ) : ℕ∞ := p.elim (analyticOrderAt (G ζ) 0) (B ζ)
  let Ω : Set ℂ := {ζ | 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2)}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage (by fun_prop)
  have hΩc : IsPreconnected Ω := by
    have h1 : Ω = re ⁻¹' Ioo (2 - (T + 1 / 2)) (2 - 5 / 2) := by
      ext ζ
      simp only [Ω, mem_ofPred_eq, mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [h1]
    exact ((convex_Ioo _ _).linear_preimage reLm).isPreconnected
  have hN (ζ : ℂ) (hζ : ζ ∈ Ω) (p : OnePoint ℂ) : IsSheetCurveAt N' (ζ, p) := by
    induction p using OnePoint.rec with
    | infty =>
      have h1 : (chartInfty.symm 0 : OnePoint ℂ) = OnePoint.infty := sphereInv_zero
      rw [← h1]
      refine (hf.meetsPlaneAt hT0.ne' (IsManifold.subset_maximalAtlas chartInfty_mem_atlas)
        (by rw [chartInfty_target]; trivial) ?_).isSheetCurveAt
      have h2 : ContinuousAt (fun x : ℂ × ℂ => exp (-(2 * π * (I * (2 - x.1)))) * η x.2) (ζ, 0) :=
        ContinuousAt.mul (by fun_prop) (ContinuousAt.comp_of_eq
          (hf.analyticOnNhd 0 (mem_ball_self hf.pos)).continuousAt continuousAt_snd rfl)
      have h3 : ball 0 1 ∈ 𝓝 (exp (-(2 * π * (I * (2 - ζ)))) * η 0) := by
        rw [hf.map_zero, mul_zero]
        exact ball_mem_nhds 0 one_pos
      filter_upwards [continuousAt_fst.eventually_mem (hΩ.mem_nhds hζ),
        continuousAt_snd.eventually_mem (ball_mem_nhds (0 : ℂ) hf.pos), h2.eventually_mem h3]
        with x hx hx' hxX
      obtain h4 | h4 := eq_or_ne x.2 0
      · rw [h4, h1]
        rfl
      · rw [chartInfty_symm_apply, sphereInv_coe_of_ne h4]
        have h5 := hf.back_eq (I * (2 - x.1)) x.2 (by
          simp
          constructor <;> linarith [hx.1, hx.2]) h4 (mem_ball_zero_iff.1 hx')
            (mem_ball_zero_iff.1 hxX)
        rw [← h5]
        change B x.1 x.2⁻¹ = _
        congr 1
        linear_combination (x.1 - 2) * I_mul_I
    | coe w =>
      have h1 : (w, 2 - ζ.re) ∈ F.back.source := by
        rw [F.back_source]
        exact ⟨⟨by linarith [hζ.1], hζ.2⟩, fun h => absurd hζ.1 h.not_gt⟩
      obtain ⟨W, f', hW, hwW, -, hf', hfN⟩ := (hB (ζ, w) h1).2.2.exists_tendstoZeros
        (κ := .refl ℂ) (IsManifold.chart_mem_maximalAtlas (0 : ℂ)) trivial
      refine ⟨chartZero, IsManifold.subset_maximalAtlas chartZero_mem_atlas,
        by rw [chartZero_source]; exact mem_range_self w, f', ?_⟩
      rw [chartZero_coe]
      exact ⟨hf'.analyticOnNhd _ hwW, hf'.frequently_ne _ hwW,
        eventually_of_mem (hW.mem_nhds hwW) hfN⟩
  obtain ⟨R, hR⟩ := hf.exists_forall_eval_ne_zero (isCompact_singleton (x := (0 : ℂ))) (by simp)
  have hexp : Tendsto (fun s : ℝ => Real.exp (2 * π * s / T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop Real.two_pi_pos).atTop_div_const hT0)
  obtain ⟨s, hs, hs'⟩ := ((hf.eventually_eq_zero hT hε hx hB hE hn).and
    (hexp.eventually_ge_atTop R)).exists
  have h0 (p : OnePoint ℂ) : N' (-1 + s * I) p = 0 := by
    induction p using OnePoint.rec with
    | infty =>
      refine analyticOrderAt_eq_zero.2 (.inr (hR _ ?_ _ ?_))
      · rw [hf.map_zero, mul_zero]
        rfl
      · refine hs'.trans_eq ?_
        rw [norm_exp]
        congr 1
        simp
    | coe w => exact hs w
  have hs3 : (-1 + s * I : ℂ) ∈ Ω := by
    have h1 : (-1 + s * I : ℂ).re = -1 := by simp
    change 2 - (-1 + s * I : ℂ).re ∈ Ioo (5 / 2) (T + 1 / 2)
    rw [h1]
    constructor <;> linarith
  obtain ⟨hfin, -, u, -, hu⟩ := exists_mdifferentiableOn_of_isSheetCurveAt (g := 0) hΩ hΩc hN hs3
    (fun p => by simp [h0]) (by simp [h0])
  refine or_iff_not_imp_right.2 fun hw => ?_
  have h1 := hu ζ hζ (hfin ζ hζ ⟨w, hw⟩) w
  rw [Multiset.card_eq_zero.1 (card_points (u ζ))] at h1
  exact h1.symm.trans (by simp)

end SeibergWitten.HeegaardPlug
