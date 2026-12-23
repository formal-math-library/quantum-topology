/-
The time derivative of integrals against the volume of a Ricci flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.IntegralVariation
import Canon.Lemmas.Riemannian.Global.Integral
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# Integrals along a Ricci flow

* `Riemannian.Global.contMDiff_of_jointly_slice`, `contMDiff_timeDeriv`: slices and time
  derivatives of a function that is smooth in time and space in each chart.
* `Riemannian.Global.hasDerivWithinAt_integral`: `d/dt ∫ F = ∫ (∂F − R F)` along a Ricci flow.
* `Riemannian.Global.continuousOn_integral`, `hasDerivWithinAt_volume`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter MeasureTheory Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {I : Set ℝ} {F F' : ℝ → M → ℝ} {t : ℝ}

/-- A time slice of a function smooth in time and space is smooth. -/
theorem contMDiff_of_jointly_slice
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 (e.symm p.2)) (I ×ˢ e.target))
    (ht : t ∈ I) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F t) :=
  contMDiff_of_chart (fun e => F t ∘ e.symm)
    (fun e he => Coord.contDiffOn_slice (F := fun s y => F s (e.symm y)) (hF e he) ht)
    fun e _ x hx => by simp [e.left_inv hx]

/-- The time derivative of a function smooth in time and space is smooth in space. -/
theorem contMDiff_timeDeriv (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 (e.symm p.2)) (I ×ˢ e.target))
    (ht : t ∈ I) (hF' : ∀ x, HasDerivWithinAt (F · x) (F' t x) I t) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F' t) := by
  refine contMDiff_of_chart (fun e y => fderivWithin ℝ
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 (e.symm p.2)) (I ×ˢ e.target) (t, y) (1, 0))
    (fun e he => ?_) fun e he x hx => ?_
  · have hud := Coord.uniqueDiffOn_interval_prod (U := e.target) hI hI' e.open_target
    exact Coord.contDiffOn_slice (F := fun s y => fderivWithin ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 (e.symm p.2)) (I ×ˢ e.target) (s, y) (1, 0))
      (((hF e he).fderivWithin hud (by simp)).clm_apply contDiffOn_const) ht
  · have hy := e.map_source hx
    have h1 := (((hF e he).differentiableOn (by simp)) (t, e x) ⟨ht, hy⟩).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun r => (r, e x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) I t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ _)
    have h3 := h1.comp_hasDerivWithinAt t h2 fun q hq => mk_mem_prod hq hy
    have hud : UniqueDiffWithinAt ℝ I t := by
      obtain ⟨a, ha, b, hb, hab⟩ := hI'.exists_lt
      exact uniqueDiffOn_convex hI.convex ((nonempty_Ioo.2 hab).mono (interior_maximal
        (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo)) t ht
    refine hud.eq_deriv _ (hF' x) (h3.congr (fun r _ => ?_) ?_) <;>
      simp [e.left_inv hx]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **The derivative of an integral along a Ricci flow**: `d/dt ∫ F = ∫ (∂F − R F)`, at every
time of the interval, its ends included. -/
theorem hasDerivWithinAt_integral (hG : IsRicciFlowOn G I)
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 (e.symm p.2)) (I ×ˢ e.target))
    (ht : t ∈ I) (hF' : ∀ x, HasDerivWithinAt (F · x) (F' t x) I t) :
    HasDerivWithinAt (fun s => ∫ x, F s x ∂(Riemannian.volumeMeasure (G s)))
      (∫ x, (F' t x - scal (G t) x * F t x) ∂(Riemannian.volumeMeasure (G t))) I t := by
  obtain ⟨T, χ, hχ, hsum⟩ := exists_chartCutoffs (n := n) (M := M)
  have hFc : ∀ s ∈ I, Continuous (F s) := fun s hs =>
    (contMDiff_of_jointly_slice hF hs).continuous
  have hF'c : Continuous fun x => F' t x - scal (G t) x * F t x :=
    (contMDiff_timeDeriv hG.ordConnected hG.nontrivial hF ht hF').continuous.sub
      ((contMDiff_scal (G t)).continuous.mul (hFc t ht))
  -- the integral of a continuous function, chart by chart
  have hsplit : ∀ (s : ℝ) (f : M → ℝ), Continuous f →
      ∫ x, f x ∂(Riemannian.volumeMeasure (G s)) = ∑ c ∈ T,
        ∫ y in (chartAt (EuclideanSpace ℝ (Fin n)) c).target,
          Coord.volDensity (chartMetric (G s).inner (chartAt (EuclideanSpace ℝ (Fin n)) c)) y *
            (χ c ((chartAt (EuclideanSpace ℝ (Fin n)) c).symm y) *
              f ((chartAt (EuclideanSpace ℝ (Fin n)) c).symm y)) := by
    intro s f hf
    have hc : ∀ c ∈ T, Continuous fun x => χ c x * f x := fun c hc =>
      (hχ c hc).1.continuous.mul hf
    calc ∫ x, f x ∂(Riemannian.volumeMeasure (G s))
        = ∫ x, ∑ c ∈ T, χ c x * f x ∂(Riemannian.volumeMeasure (G s)) :=
          integral_congr_ae (ae_of_all _ fun x => by
            show f x = ∑ c ∈ T, χ c x * f x
            rw [← Finset.sum_mul, hsum x, one_mul])
      _ = ∑ c ∈ T, ∫ x, χ c x * f x ∂(Riemannian.volumeMeasure (G s)) :=
          integral_finsetSum _ fun c hc' => integrable_of_continuous (G s) (hc c hc')
      _ = _ := Finset.sum_congr rfl fun c hc' =>
          integral_eq_setIntegral_chart (G s) (chart_mem_atlas _ c) (hc c hc') fun x hx =>
            (hχ c hc').2.2 (subset_tsupport _ fun h => hx (by simp [h]))
  rw [hsplit t _ hF'c]
  refine (HasDerivWithinAt.fun_sum fun c hc => ?_).congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin fun s hs => hsplit s (F s) (hFc s hs))
    (hsplit t (F t) (hFc t ht))
  set e := chartAt (EuclideanSpace ℝ (Fin n)) c
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ c
  have hfam := hG.isFlowOn_chart he
  have hK : IsCompact (e '' tsupport (χ c)) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn (e.continuousOn.mono (hχ c hc).2.2)
  refine Coord.hasDerivWithinAt_setIntegral hG.ordConnected hG.nontrivial e.open_target hK
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source ((hχ c hc).2.2 hx))
    ((hfam.isMetricFamilyOn hG.ordConnected hG.nontrivial).contDiffOn_volDensity.mul
      (((contDiffOn_comp_symm he (hχ c hc).1).comp contDiffOn_snd fun p hp => hp.2).mul
        (hF e he))) (fun s _ y hy hyK => ?_) ht fun y hy => ?_
  · rw [image_eq_zero_of_notMem_tsupport (f := χ c) fun h => hyK ⟨_, h, e.right_inv hy⟩]
    simp
  · have h1 := hfam.hasDerivWithinAt_volDensity hG.ordConnected hG.nontrivial ht hy
    have h2 := (hF' (e.symm y)).const_mul (χ c (e.symm y))
    refine (h1.fun_mul h2).congr_deriv ?_
    rw [scal_eq (G t) he (e.map_target hy), e.right_inv hy]
    ring

/-- Integrals of functions smooth in time and space are continuous along a Ricci flow. -/
theorem continuousOn_integral (hG : IsRicciFlowOn G I)
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 (e.symm p.2)) (I ×ˢ e.target)) :
    ContinuousOn (fun s => ∫ x, F s x ∂(Riemannian.volumeMeasure (G s))) I := fun t ht => by
  refine (hasDerivWithinAt_integral (F' := fun t x => derivWithin (F · x) I t) hG hF ht
    fun x => ?_).continuousWithinAt
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy := e.map_source (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)
  have h := Coord.differentiableWithinAt_time (F := fun s y => F s (e.symm y))
    (hF e (chart_mem_atlas _ x)) ht hy
  simp only [e.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)] at h
  exact h.hasDerivWithinAt

/-- Along a Ricci flow on a closed manifold the volume changes by `V' = -∫ R`. -/
theorem hasDerivWithinAt_volume (hG : IsRicciFlowOn G I) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => (Riemannian.volumeMeasure (G s)).real univ)
      (-∫ x, scal (G t) x ∂(Riemannian.volumeMeasure (G t))) I t := by
  have h := hasDerivWithinAt_integral (F := fun _ _ => (1 : ℝ)) (F' := fun _ _ => 0) hG
    (fun _ _ => contDiffOn_const) ht fun _ => hasDerivWithinAt_const t I 1
  simpa [integral_neg] using h

end Global

end Riemannian
