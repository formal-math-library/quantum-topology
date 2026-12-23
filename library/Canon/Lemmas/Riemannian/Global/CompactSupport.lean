/-
Integrals of compactly supported functions against the volume of a metric.
-/
import Canon.Lemmas.Riemannian.Global.LapIntegral
import Canon.Lemmas.Riemannian.Global.Variation

/-!
# Compactly supported functions

The formulas of `LapIntegral` and `Variation` on a manifold that need not be compact.

* `Riemannian.Global.integrable_of_hasCompactSupport`.
* `Riemannian.Global.exists_chartCutoffs_on`: finitely many cutoffs in chart domains with sum one
  on a given compact set.
* `Riemannian.Global.integral_mul_lap_of_hasCompactSupport`: Green's formula when one of the two
  functions has compact support.
* `Riemannian.Global.hasDerivWithinAt_integral_of_isCompact`: `d/dt ∫ F = ∫ (∂F - R F)` for `F`
  supported in a fixed compact set.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter MeasureTheory Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Continuous functions with compact support are integrable for the volume. -/
theorem integrable_of_hasCompactSupport
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable f (Riemannian.volumeMeasure g) :=
  haveI : IsFiniteMeasureOnCompacts (Riemannian.volumeMeasure g) :=
    ⟨fun _ hK => volumeMeasure_compact_lt_top g hK⟩
  hf.integrable_of_hasCompactSupport hc

variable [SigmaCompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Finitely many smooth functions, each with compact support in the domain of a preferred chart,
with sum one on a given compact set. -/
theorem exists_chartCutoffs_on {K : Set M} (hK : IsCompact K) :
    ∃ (t : Finset M) (χ : M → M → ℝ),
      (∀ c ∈ t, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ c) ∧ IsCompact (tsupport (χ c)) ∧
        tsupport (χ c) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) c).source) ∧
      ∀ x ∈ K, ∑ c ∈ t, χ c x = 1 := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose L hL hLs hLc using fun x : M => local_compact_nhds
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x))
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => interior (L x)) fun x _ =>
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hL x))
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 n) hK.isClosed
    (fun c : t => interior (L c)) (fun _ => isOpen_interior) fun x hx => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hxc⟩
  refine ⟨t, fun c x => if h : c ∈ t then f ⟨c, h⟩ x else 0, fun c hc => ?_, fun x hx => ?_⟩
  · have e : (fun x => if h : c ∈ t then f ⟨c, h⟩ x else 0) = f ⟨c, hc⟩ :=
      funext fun x => dif_pos hc
    beta_reduce
    rw [e]
    exact ⟨(f ⟨c, hc⟩).contMDiff, (hLc c).of_isClosed_subset (isClosed_tsupport _)
      ((hf ⟨c, hc⟩).trans interior_subset), (hf ⟨c, hc⟩).trans (interior_subset.trans (hLs c))⟩
  · rw [← f.sum_eq_one hx, finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => dif_pos c.2

/-- **Green's formula** for a function `f` with compact support: `∫ f Δh = -∫ ⟨∇f, ∇h⟩`. -/
theorem integral_mul_lap_of_hasCompactSupport
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {f h : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, f x * lap g h x ∂(Riemannian.volumeMeasure g) =
      -∫ x, gradInner g f h x ∂(Riemannian.volumeMeasure g) := by
  obtain ⟨t, χ, hχ, hone⟩ := exists_chartCutoffs_on (n := n) hfc.isCompact
  set F : M → M → ℝ := fun c z => χ c z * f z
  have hF : ∀ c ∈ t, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F c) := fun c hc => (hχ c hc).1.smul hf
  set P : M → M → ℝ := fun c z => F c z * lap g h z + gradInner g (F c) h z
  have hP0 : ∀ c, ∀ z ∉ tsupport (F c), P c z = 0 := fun c z hz => by
    simp [P, image_eq_zero_of_notMem_tsupport hz, gradInner_eq_zero_of_notMem_tsupport g h hz]
  have hFt : ∀ c, tsupport (F c) ⊆ tsupport (χ c) := fun c => tsupport_mul_subset_left
  have hPc : ∀ c ∈ t, Continuous (P c) := fun c hc =>
    ((hF c hc).continuous.mul (contMDiff_lap g hh).continuous).add
      (contMDiff_gradInner g (hF c hc) hh).continuous
  have hPs : ∀ c ∈ t, HasCompactSupport (P c) := fun c hc =>
    HasCompactSupport.intro (hχ c hc).2.1 fun z hz => hP0 c z fun h' => hz (hFt c h')
  have hfeq : f = fun z => ∑ c ∈ t, F c z := funext fun z => by
    by_cases hz : z ∈ tsupport f
    · simp only [F, ← Finset.sum_mul, hone z hz, one_mul]
    · simp [F, image_eq_zero_of_notMem_tsupport hz]
  have hlocal : ∀ c ∈ t, ∫ z, P c z ∂(Riemannian.volumeMeasure g) = 0 := by
    intro c hc
    set e := chartAt (EuclideanSpace ℝ (Fin n)) c
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) c
    have hsupp : tsupport (F c) ⊆ e.source := (hFt c).trans (hχ c hc).2.2
    rw [integral_eq_setIntegral_chart g he (hPc c hc) fun z hz => ?_]
    · rw [setIntegral_congr_fun e.open_target.measurableSet
        (g := fun y => Coord.volDensity (chartMetric g.inner e) y *
          ((F c ∘ e.symm) y * Coord.lap (chartMetric g.inner e) (h ∘ e.symm) y +
            Coord.gradInner (chartMetric g.inner e) (F c ∘ e.symm) (h ∘ e.symm) y))
        fun y hy => ?_]
      · refine Coord.setIntegral_volDensity_mul_green (isMetricOn_chartMetric g he)
          (contDiffOn_comp_symm he (hF c hc)) (contDiffOn_comp_symm he hh)
          (((hχ c hc).2.1.of_isClosed_subset (isClosed_tsupport (F c)) (hFt c)).image_of_continuousOn
            (e.continuousOn.mono hsupp))
          (by rintro _ ⟨z, hz, rfl⟩; exact e.map_source (hsupp hz)) fun y hy hyK => ?_
        by_contra hne
        exact hyK ⟨e.symm y, subset_tsupport _ hne, e.right_inv hy⟩
      · have hx := e.map_target hy
        simp only [P, Function.comp_apply]
        rw [lap_eq g he hx ((hh _).of_le (WithTop.coe_le_coe.2 le_top)),
          gradInner_eq g he hx (((hF c hc) _).of_le (WithTop.coe_le_coe.2 le_top))
            ((hh _).of_le (WithTop.coe_le_coe.2 le_top)), e.right_inv hy]
    · by_contra hzs
      exact hz (hP0 c z fun h' => hzs (hsupp h'))
  have hsum : ∀ z, f z * lap g h z + gradInner g f h z = ∑ c ∈ t, P c z := fun z => by
    conv_lhs => rw [hfeq]
    rw [gradInner_finsetSum_left g t hF, Finset.sum_mul, ← Finset.sum_add_distrib]
  have h0 : ∫ z, (f z * lap g h z + gradInner g f h z) ∂(Riemannian.volumeMeasure g) = 0 := by
    simp only [hsum]
    rw [integral_finsetSum _ fun c hc => integrable_of_hasCompactSupport g (hPc c hc) (hPs c hc)]
    exact Finset.sum_eq_zero hlocal
  have hgc : HasCompactSupport fun z => gradInner g f h z :=
    HasCompactSupport.intro hfc.isCompact fun z hz => gradInner_eq_zero_of_notMem_tsupport g h hz
  rw [integral_add (f := fun z => f z * lap g h z) (g := fun z => gradInner g f h z)
    (integrable_of_hasCompactSupport g (hf.continuous.mul (contMDiff_lap g hh).continuous)
      hfc.mul_right)
    (integrable_of_hasCompactSupport g (contMDiff_gradInner g hf hh).continuous hgc)] at h0
  linarith

variable {I : Set ℝ} {F F' : ℝ → M → ℝ} {t : ℝ}
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **The derivative of an integral along a Ricci flow**, for a function that vanishes outside a
fixed compact set: `d/dt ∫ F = ∫ (∂F − R F)`, the ends of the interval included. -/
theorem hasDerivWithinAt_integral_of_isCompact (hG : IsRicciFlowOn G I)
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 (e.symm p.2)) (I ×ˢ e.target))
    {K : Set M} (hK : IsCompact K) (hF0 : ∀ s ∈ I, ∀ x ∉ K, F s x = 0)
    (ht : t ∈ I) (hF' : ∀ x, HasDerivWithinAt (F · x) (F' t x) I t) :
    HasDerivWithinAt (fun s => ∫ x, F s x ∂(Riemannian.volumeMeasure (G s)))
      (∫ x, (F' t x - scal (G t) x * F t x) ∂(Riemannian.volumeMeasure (G t))) I t := by
  obtain ⟨T, χ, hχ, hsum⟩ := exists_chartCutoffs_on (n := n) hK
  have hFc : ∀ s ∈ I, Continuous (F s) := fun s hs =>
    (contMDiff_of_jointly_slice hF hs).continuous
  have hI : UniqueDiffWithinAt ℝ I t := by
    obtain ⟨a, ha, b, hb, hab⟩ := hG.nontrivial.exists_lt
    exact uniqueDiffOn_convex hG.ordConnected.convex ((nonempty_Ioo.2 hab).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hG.ordConnected.out ha hb)) isOpen_Ioo)) t ht
  have hF'0 : ∀ x ∉ K, F' t x - scal (G t) x * F t x = 0 := fun x hx => by
    rw [hI.eq_deriv _ (hF' x) ((hasDerivWithinAt_const t I (0 : ℝ)).congr
      (fun s hs => hF0 s hs x hx) (hF0 t ht x hx)), hF0 t ht x hx, mul_zero, sub_zero]
  have hF'c : Continuous fun x => F' t x - scal (G t) x * F t x :=
    (contMDiff_timeDeriv hG.ordConnected hG.nontrivial hF ht hF').continuous.sub
      ((contMDiff_scal (G t)).continuous.mul (hFc t ht))
  -- the integral of a continuous function vanishing off `K`, chart by chart
  have hsplit : ∀ (s : ℝ) (f : M → ℝ), Continuous f → (∀ x ∉ K, f x = 0) →
      ∫ x, f x ∂(Riemannian.volumeMeasure (G s)) = ∑ c ∈ T,
        ∫ y in (chartAt (EuclideanSpace ℝ (Fin n)) c).target,
          Coord.volDensity (chartMetric (G s).inner (chartAt (EuclideanSpace ℝ (Fin n)) c)) y *
            (χ c ((chartAt (EuclideanSpace ℝ (Fin n)) c).symm y) *
              f ((chartAt (EuclideanSpace ℝ (Fin n)) c).symm y)) := by
    intro s f hf hf0
    have hc : ∀ c ∈ T, Continuous fun x => χ c x * f x := fun c hc =>
      (hχ c hc).1.continuous.mul hf
    have heq : f = fun x => ∑ c ∈ T, χ c x * f x := funext fun x => by
      by_cases hx : x ∈ K
      · rw [← Finset.sum_mul, hsum x hx, one_mul]
      · simp [hf0 x hx]
    calc ∫ x, f x ∂(Riemannian.volumeMeasure (G s))
        = ∫ x, ∑ c ∈ T, χ c x * f x ∂(Riemannian.volumeMeasure (G s)) := by rw [← heq]
      _ = ∑ c ∈ T, ∫ x, χ c x * f x ∂(Riemannian.volumeMeasure (G s)) :=
          integral_finsetSum _ fun c hc' => integrable_of_hasCompactSupport (G s) (hc c hc')
            (HasCompactSupport.intro hK fun x hx => by simp [hf0 x hx])
      _ = _ := Finset.sum_congr rfl fun c hc' =>
          integral_eq_setIntegral_chart (G s) (chart_mem_atlas _ c) (hc c hc') fun x hx =>
            (hχ c hc').2.2 (subset_tsupport _ fun h => hx (by simp [h]))
  rw [hsplit t _ hF'c hF'0]
  refine (HasDerivWithinAt.fun_sum fun c hc => ?_).congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin fun s hs => hsplit s (F s) (hFc s hs) (hF0 s hs))
    (hsplit t (F t) (hFc t ht) (hF0 t ht))
  set e := chartAt (EuclideanSpace ℝ (Fin n)) c
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ c
  have hfam := hG.isFlowOn_chart he
  have hK' : IsCompact (e '' tsupport (χ c)) :=
    (hχ c hc).2.1.image_of_continuousOn (e.continuousOn.mono (hχ c hc).2.2)
  refine Coord.hasDerivWithinAt_setIntegral hG.ordConnected hG.nontrivial e.open_target hK'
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

end Global

end Riemannian
