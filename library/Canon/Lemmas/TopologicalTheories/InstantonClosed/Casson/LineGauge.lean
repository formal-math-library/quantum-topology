/-
Forms without component along the lines of a collar.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerLinear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The gauge along the lines of a collar

A form without component along the lines of a collar below a height becomes one up to a given
height after adding a covariant derivative of a function which vanishes below the first height:
along each line this is a linear equation, solved by variation of constants.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_parallel_primitive`: the equation on a line.
* `FarTopology.InstantonClosed.Casson.exists_covDeriv_add_along_eq_zero`: the gauge.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter Function
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

/-- **The equation on a line**: `Φ' = -[a, Φ] - β` has a smooth imaginary solution vanishing at
the time `l`. -/
theorem exists_parallel_primitive {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {a β : ℝ × Y → ℍ[ℝ]} (ha : ContDiff ℝ ∞ a) (hβ : ContDiff ℝ ∞ β)
    (hra : ∀ z, (a z).re = 0) (hrb : ∀ z, (β z).re = 0) (l : ℝ) :
    ∃ Φ : ℝ × Y → ℍ[ℝ], ContDiff ℝ ∞ Φ ∧ (∀ z, (Φ z).re = 0) ∧ (∀ y, Φ (l, y) = 0) ∧
      ∀ σ y, HasDerivAt (fun r => Φ (r, y)) (-⁅a (σ, y), Φ (σ, y)⁆ - β (σ, y)) σ := by
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  set T := LinearTransport.transport 0 a
  have hT : ContDiff ℝ ∞ T := LinearTransport.contDiff_transport 0 ha
  have hu : ∀ z, star (T z) * T z = 1 ∧ T z * star (T z) = 1 := fun z =>
    LinearTransport.star_mul_self_of_norm_eq_one (LinearTransport.norm_transport 0 ha hra z)
  set f : ℝ × Y → ℍ[ℝ] := fun z => star (T z) * β z * T z
  have hf : ContDiff ℝ ∞ f :=
    ((LinearTransport.contDiff_quaternion_star.comp hT).mul hβ).mul hT
  set I : ℝ × Y → ℍ[ℝ] := fun z => ∫ r in l..z.1, f (r, z.2)
  have hI : ContDiff ℝ ∞ I := by
    have h1 : I = fun z => (z.1 - l) • ∫ s in (0 : ℝ)..1, f (l + s * (z.1 - l), z.2) :=
      funext fun z => by
        rw [show (fun s : ℝ => f (l + s * (z.1 - l), z.2)) = fun s => f ((z.1 - l) * s + l, z.2)
          from funext fun s => by rw [add_comm, mul_comm]]
        rw [intervalIntegral.smul_integral_comp_mul_add (fun r => f (r, z.2))]
        simp [I]
    rw [h1]
    exact (contDiff_fst.sub contDiff_const).smul
      (contDiff_intervalIntegral_of_contDiff (hf.comp (by fun_prop)))
  have hId : ∀ σ y, HasDerivAt (fun r => I (r, y)) (f (σ, y)) σ := fun σ y => by
    have hc : Continuous fun r => f (r, y) := hf.continuous.comp (by fun_prop)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let Q : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] - S)
  have hQ : ∀ q, imPart q = Q q := fun q => by simp [imPart, Q, hS]
  refine ⟨fun z => imPart (-(T z * I z * star (T z))),
    contDiff_imPart.comp ((hT.mul hI).mul (LinearTransport.contDiff_quaternion_star.comp hT)).neg,
    fun z => re_imPart _, fun y => by simp [I, imPart], fun σ y => ?_⟩
  have hTd : HasDerivAt (fun r => T (r, y)) (-a (σ, y) * T (σ, y)) σ :=
    LinearTransport.hasDerivAt_transport 0 ha σ y
  have hsT : HasDerivAt (fun r => star (T (r, y))) (star (T (σ, y)) * a (σ, y)) σ := by
    simp only [← hS]
    refine (S.hasFDerivAt.comp_hasDerivAt σ hTd).congr_deriv ?_
    rw [hS, hS, StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hra _), neg_neg]
  have h := ((hTd.mul (hId σ y)).mul hsT).neg
  simp only [hQ]
  refine (Q.hasFDerivAt.comp_hasDerivAt σ h).congr_deriv ?_
  simp only [← hQ, Pi.mul_apply, f]
  have hb : ∀ v, T (σ, y) * (star (T (σ, y)) * v * T (σ, y)) * star (T (σ, y)) = v := fun v => by
    rw [← mul_assoc, ← mul_assoc, (hu _).2, one_mul, mul_assoc, (hu _).2, mul_one]
  rw [add_mul (-a (σ, y) * T (σ, y) * I (σ, y)), hb]
  have hsa : star (a (σ, y)) = -a (σ, y) := Quaternion.star_eq_neg.2 (hra _)
  have hsb : star (β (σ, y)) = -β (σ, y) := Quaternion.star_eq_neg.2 (hrb _)
  simp only [imPart, Ring.lie_def, star_neg, star_add, StarMul.star_mul, star_star, hsa, hsb,
    neg_neg, neg_mul, mul_neg, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc]
  module

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {S : Type*} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {collar : S × ℝ → M} {A b : Form M}

omit [T2Space M] in
/-- The component of a covariant derivative along a curve. -/
theorem alongCurve_covDeriv {c : ℝ → M} {σ : ℝ} (hc : MDifferentiableAt 𝓘(ℝ) (𝓡 3) c σ)
    {γ : M → ℍ[ℝ]} (hγ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) γ (c σ)) :
    alongCurve e (covDeriv e A γ) c σ =
      deriv (γ ∘ c) σ + ⁅alongCurve e A c σ, γ (c σ)⁆ := by
  rw [← fderiv_apply_one_eq_deriv, Manifold.fderiv_comp_eq_sum_coeff e.isFrame hc hγ]
  simp only [alongCurve, covDeriv, OrientedFrame.deriv, smul_add, Finset.sum_add_distrib,
    Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]

/-- **The gauge along the lines of a collar.**  A form without component along the lines below the
height `l` has none below `h` after adding the covariant derivative of a function which vanishes
off the part of the collar above `l`. -/
theorem exists_covDeriv_add_along_eq_zero
    (hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar) (hinj : Injective collar)
    (hA : IsConnection A) (hb : IsConnection b) (l h : ℝ)
    (hb0 : ∀ p, ∀ σ ≤ l, alongCurve e b (fun σ => collar (p, σ)) σ = 0) :
    ∃ φ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ x, (φ x).re = 0) ∧
      (∀ x, φ x ≠ 0 → ∃ p σ, l < σ ∧ collar (p, σ) = x) ∧
      ∀ p, ∀ σ < h, alongCurve e (b + covDeriv e A φ) (fun σ => collar (p, σ)) σ = 0 := by
  have hline : ∀ p, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun σ => collar (p, σ) := fun p =>
    hloc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- the solution on one line, with a dummy parameter
  set q : S → ℝ × ℝ → M := fun p z => collar (p, z.1)
  have hq : ∀ p, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (q p) := fun p =>
    (hline p).comp contDiff_fst.contMDiff
  have hqd : ∀ (B : Form M) p σ, alongCurve e B (fun σ => collar (p, σ)) σ =
      layerPullback e (q p) B (σ, 0) (1, 0) := fun B p σ =>
    alongCurve_comp (c := fun σ => (σ, (0 : ℝ))) (hq p)
      ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ 0))
  choose Φ hΦ hΦre hΦ0 hΦd using fun p => exists_parallel_primitive
    (contDiff_layerPullback (e := e) (hq p) hA (1, 0))
    (contDiff_layerPullback (e := e) (hq p) hb (1, 0))
    (fun z => re_layerPullback hA _ _) (fun z => re_layerPullback hb _ _) l
  set F : S → ℝ → ℍ[ℝ] := fun p σ => Φ p (σ, 0)
  have hFd : ∀ p σ, HasDerivAt (F p) (-⁅alongCurve e A (fun σ => collar (p, σ)) σ, F p σ⁆ -
      alongCurve e b (fun σ => collar (p, σ)) σ) σ := fun p σ => by
    rw [hqd, hqd]
    exact hΦd p σ 0
  have hre : ∀ p σ, (alongCurve e A (fun σ => collar (p, σ)) σ).re = 0 := fun p σ => by
    rw [hqd]
    exact re_layerPullback hA _ _
  -- solutions on lines are unique
  have huniq : ∀ p (G : ℝ → ℍ[ℝ]) (I : Set ℝ) (u v : ℝ), Icc u v ⊆ I → l ∈ Icc u v → G l = 0 →
      (∀ σ ∈ I, HasDerivAt G (-⁅alongCurve e A (fun σ => collar (p, σ)) σ, G σ⁆ -
        alongCurve e b (fun σ => collar (p, σ)) σ) σ) → ∀ σ ∈ Icc u v, G σ = F p σ := by
    intro p G I u v huv hl hG hd σ hσ
    refine sub_eq_zero.1 (eq_zero_of_parallel (α := alongCurve e A fun σ => collar (p, σ))
      (β := fun r => G r - F p r) (hre p) (fun r hr => ?_) hl (by simp [hG, F, hΦ0]) hσ)
    refine (((hd r (huv hr)).sub (hFd p r)).congr_deriv ?_).hasDerivWithinAt
    simp only [Ring.lie_def, mul_sub, sub_mul]
    abel
  have hlow : ∀ p, ∀ σ ≤ l, F p σ = 0 := fun p σ hσ =>
    (huniq p (fun _ => 0) (Iic l) σ l Icc_subset_Iic_self ⟨hσ, le_rfl⟩ rfl
      (fun r hr => (hasDerivAt_const r 0).congr_deriv (by simp [Ring.lie_def, hb0 p r hr]))
      σ ⟨le_rfl, hσ⟩).symm
  -- the solution is smooth on the surface times the heights
  have hsm : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : S × ℝ => F z.1 z.2 := by
    rintro ⟨p₀, σ₀⟩
    set ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) := chartAt _ p₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ p₀)
      (ψ.map_source (mem_chart_source _ p₀))
    set χ := OpenPartialHomeomorph.univBall (ψ p₀) r
    have hχ : ∀ y, χ y ∈ ball (ψ p₀) r := fun y => by
      have := χ.map_source (x := y) (by simp [χ])
      rwa [OpenPartialHomeomorph.univBall_target (ψ p₀) hr] at this
    set κ : EuclideanSpace ℝ (Fin 2) → S := ψ.symm ∘ χ
    have hκ : ContMDiff (𝓡 2) (𝓡 2) ∞ κ := (contMDiffOn_chart_symm (x := p₀)).comp_contMDiff
      OpenPartialHomeomorph.contDiff_univBall.contMDiff fun y => hball (hχ y)
    set Q : ℝ × EuclideanSpace ℝ (Fin 2) → M := fun z => collar (κ z.2, z.1)
    have hQ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Q :=
      hloc.contMDiff.comp ((hκ.comp contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff)
    obtain ⟨G, hG, -, hG0, hGd⟩ := exists_parallel_primitive
      (contDiff_layerPullback (e := e) hQ hA (1, 0)) (contDiff_layerPullback (e := e) hQ hb (1, 0))
      (fun z => re_layerPullback hA _ _) (fun z => re_layerPullback hb _ _) l
    have hGF : ∀ y σ, G (σ, y) = F (κ y) σ := fun y σ => by
      have hB : ∀ (B : Form M) r, alongCurve e B (fun σ => collar (κ y, σ)) r =
          layerPullback e Q B (r, y) (1, 0) := fun B r =>
        alongCurve_comp (c := fun σ => (σ, y)) hQ
          ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))
      refine huniq (κ y) (fun r => G (r, y)) univ (min l σ) (max l σ) (subset_univ _)
        ⟨min_le_left _ _, le_max_left _ _⟩ (hG0 y) (fun r _ => ?_) σ
        ⟨min_le_right _ _, le_max_right _ _⟩
      rw [hB, hB]
      exact hGd r y
    have hU : ψ.source ∩ ψ ⁻¹' ball (ψ p₀) r ∈ 𝓝 p₀ :=
      (ψ.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source _ p₀, mem_ball_self hr⟩
    have hin : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
        (fun z : S × ℝ => (z.2, χ.symm (ψ z.1))) (p₀, σ₀) := by
      refine contMDiffAt_snd.prodMk_space ?_
      have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (χ.symm ∘ ψ) p₀ :=
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self hr))).contMDiffAt).comp p₀
          (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀)
            (mem_chart_source _ p₀))
      exact h1.comp (f := Prod.fst) (p₀, σ₀) contMDiffAt_fst
    refine ((hG.contMDiff.contMDiffAt).comp (p₀, σ₀) hin).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds hU] with z hz
    simp only [Function.comp_apply, hGF]
    refine congrArg (fun p => F p z.2) ?_
    simp only [κ, Function.comp_apply]
    rw [χ.right_inv (by rw [OpenPartialHomeomorph.univBall_target (ψ p₀) hr]; exact hz.2),
      ψ.left_inv hz.1]
  -- cut off above the height `h` and carried into the manifold
  set ρ : ℝ → ℝ := fun σ => 1 - Real.smoothTransition (σ - h)
  have hρ : ContDiff ℝ ∞ ρ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  set H : S × ℝ → ℍ[ℝ] := fun z => ρ z.2 • F z.1 z.2
  have hH : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℍ[ℝ]) ∞ H :=
    (hρ.contMDiff.comp contMDiff_snd).smul hsm
  have hHre : ∀ z, (H z).re = 0 := fun z => by simp [H, F, hΦre]
  have hH0 : ∀ z : S × ℝ, H z ≠ 0 → z.2 ∈ Icc l (h + 1) := fun z hz => by
    refine ⟨le_of_not_ge fun hl => hz ?_, le_of_not_gt fun hh => hz ?_⟩
    · simp [H, hlow _ _ hl]
    · simp [H, ρ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z.2 - h)]
  have hext : ∀ p σ, extend collar H (0 : M → ℍ[ℝ]) (collar (p, σ)) = H (p, σ) := fun p σ =>
    hinj.extend_apply H _ (p, σ)
  set φ := extend collar H (0 : M → ℍ[ℝ])
  have hzero : ∀ x, φ x ≠ 0 → ∃ z, H z ≠ 0 ∧ collar z = x := fun x hx => by
    by_cases hr : x ∈ range collar
    · obtain ⟨z, rfl⟩ := hr
      exact ⟨z, by rwa [← hext z.1 z.2], rfl⟩
    · exact absurd (extend_apply' H _ x hr) hx
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := by
    intro x
    by_cases hr : x ∈ range collar
    · obtain ⟨z, rfl⟩ := hr
      obtain ⟨d, hzd, hd⟩ := hloc z
      have hx : collar z ∈ d.target := (hd hzd) ▸ d.map_source hzd
      refine ((hH.contMDiffAt.comp (collar z) (d.contMDiffOn_invFun.contMDiffAt
        (d.open_target.mem_nhds hx))).congr_of_eventuallyEq ?_)
      filter_upwards [d.open_target.mem_nhds hx] with y hy
      have hy' : collar (d.symm y) = y := (hd (d.map_target hy)).trans (d.right_inv hy)
      exact (congrArg φ hy').symm.trans (hext _ _)
    · have hK : IsClosed (collar '' (univ ×ˢ Icc l (h + 1))) :=
        ((isCompact_univ.prod isCompact_Icc).image hloc.contMDiff.continuous).isClosed
      refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun hx => hr (image_subset_range _ _ hx)] with y hy
      by_contra hne
      obtain ⟨z, hz, rfl⟩ := hzero y hne
      exact hy ⟨z, ⟨trivial, hH0 z hz⟩, rfl⟩
  refine ⟨φ, hφ, fun x => ?_, fun x hx => ?_, fun p σ hσ => ?_⟩
  · by_cases hx : φ x = 0
    · simp [hx]
    · obtain ⟨z, -, rfl⟩ := hzero x hx
      rw [show φ (collar z) = H z from hext z.1 z.2]
      exact hHre z
  · obtain ⟨z, hz, rfl⟩ := hzero x hx
    refine ⟨z.1, z.2, lt_of_le_of_ne (hH0 z hz).1 fun hl => hz ?_, rfl⟩
    simp [H, hlow z.1 z.2 hl.ge]
  · have hloceq : (φ ∘ fun σ => collar (p, σ)) =ᶠ[𝓝 σ] F p := by
      filter_upwards [Iio_mem_nhds hσ] with r hr
      simp [hext, H, ρ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (mem_Iio.1 hr).le)]
    have hadd : alongCurve e (b + covDeriv e A φ) (fun σ => collar (p, σ)) σ =
        alongCurve e b (fun σ => collar (p, σ)) σ +
          alongCurve e (covDeriv e A φ) (fun σ => collar (p, σ)) σ := by
      simp [alongCurve, smul_add, Finset.sum_add_distrib]
    rw [hadd, alongCurve_covDeriv ((hline p σ).mdifferentiableAt (by simp))
      ((hφ _).mdifferentiableAt (by simp)), hloceq.deriv_eq, (hFd p σ).deriv]
    have hv : φ (collar (p, σ)) = F p σ := hloceq.self_of_nhds
    rw [hv]
    abel

end FarTopology.InstantonClosed.Casson

end
