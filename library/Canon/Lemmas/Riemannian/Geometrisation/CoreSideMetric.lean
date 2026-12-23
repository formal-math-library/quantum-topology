/-
The metric of a manifold in which the core side of a cusp torus is replaced by a bent tube.
-/
import Canon.Lemmas.Riemannian.Geometrisation.BentCuspMap
import Canon.Lemmas.Riemannian.Geometrisation.BentCuspTube
import Canon.Lemmas.Riemannian.Geometrisation.CoreSurgeryVolume

/-!
# Replacing the core side of a cusp torus

Let `F` map an open set `W` of a hyperbolic manifold isometrically into `(M, g)`, and let the torus
of height `2` of a cusp go to the frontier of a closed set of `M` that contains the images of the
slightly higher tori.  Where this set is filled by a solid torus along the slope of the cusp
chart, the space so made carries a metric that is `g` on the set and a bent tube on the solid
torus: its scalar curvature is bounded as that of `g`, and the tube costs at most a quarter of the
area of the torus of height `1`.

* `Hyperbolic.CompleteStructure.CuspChart.exists_metric_of_side`: that metric.
-/

open Bundle Metric Set Topology MeasureTheory Riemannian Hyperbolic
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic.CompleteStructure.CuspChart

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} (C : S.CuspChart)
variable {M : Type*} [TopologicalSpace M] {N : Type*}

/-- The torus of height `2` of a cusp. -/
def midTorus : Set X :=
  C.E '' {q | (q.2.2 : ℝ) = 2}

/-- At the radius `R` the coordinates on the end are the polar coordinates of the boundary of the
solid torus. -/
theorem endParam_seam {R s : ℝ} (hR : R ≠ 0) {z : E3} (hz : z 0 = R) :
    ∃ u : Circle × Circle, C.endParam R s z = C.E (u.1, u.2, rayTwo) ∧
      Manifold3.torusToSolidTorus u = Tube.polar R C.scale C.shear (s * C.width) z := by
  obtain ⟨h, e⟩ := C.endParam_eq_apply (R := R) (s := s) (z := z)
    (by linarith [Real.log_pos one_lt_two])
  refine ⟨(_, _), e.trans (congrArg C.E (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))), ?_⟩
  · show 2 * Real.exp (z 0 - R) = 2
    rw [hz, sub_self, Real.exp_zero, mul_one]
  · refine Prod.ext (Subtype.ext ?_) rfl
    show ((_ : Circle) : ℂ) = ((Tube.discPoint _ _ : closedBall (0 : ℂ) 1) : ℂ)
    rw [Tube.coe_discPoint, hz, div_self hR, Set.projIcc_right]
    simp

/-- Beyond the radius `R`, up to `R + log 2`, the coordinates on the end have heights between `2`
and `4`, above `2` beyond `R`. -/
theorem exists_endParam_eq_apply_height {R s : ℝ} {z : E3} (h0 : R ≤ z 0)
    (h1 : z 0 < R + Real.log 2) :
    ∃ q : Circle × Circle × Ici (1 : ℝ), C.endParam R s z = C.E q ∧
      (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4 ∧ (R < z 0 → 2 < (q.2.2 : ℝ)) := by
  obtain ⟨h, e⟩ := C.endParam_eq_apply (R := R) (s := s) (z := z)
    (by linarith [Real.log_pos one_lt_two])
  refine ⟨_, e, ⟨?_, ?_⟩, fun hlt => ?_⟩
  · show (2 : ℝ) ≤ 2 * Real.exp (z 0 - R)
    linarith [Real.one_le_exp (sub_nonneg.2 h0)]
  · show 2 * Real.exp (z 0 - R) ≤ 4
    have h2 : Real.exp (z 0 - R) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_log two_pos] at h2
    linarith
  · show (2 : ℝ) < 2 * Real.exp (z 0 - R)
    linarith [Real.one_lt_exp_iff.2 (sub_pos.2 hlt)]

variable [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace N] [ChartedSpace E3 N] [T2Space N]
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x)}
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}

/-- **The core side of a cusp torus gives way to a bent tube.** -/
theorem exists_metric_of_side [CompactSpace M]
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    {F : X → M} {W : Set X} (hW : IsOpen W) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F W)
    (hFi : InjOn F W)
    (hiso : ∀ a ∈ W, ∀ u v, g.inner (F a) (mfderiv (𝓡 3) (𝓡 3) F a u)
      (mfderiv (𝓡 3) (𝓡 3) F a v) = gH.inner a u v)
    (hband : C.E '' {q | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4} ⊆ W)
    {V : Set M} (hfr : frontier V ⊆ F '' C.midTorus)
    (hside : ∀ q : Circle × Circle × Ici (1 : ℝ),
      (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4 → F (C.E q) ∈ V)
    {k : M → N} (hk : ContinuousOn k V) (hki : InjOn k V)
    {solid : closedBall (0 : ℂ) 1 × Circle → N} (hsc : Continuous solid)
    (hsi : Function.Injective solid)
    (hseam : ∀ u : Circle × Circle,
      k (F (C.E (u.1, u.2, rayTwo))) = solid (Manifold3.torusToSolidTorus u))
    (hint : ∀ x ∈ V, k x ∈ range solid → x ∈ F '' C.midTorus)
    (hcov : ∀ p, p ∈ k '' V ∪ range solid)
    {s : ℝ} (hs : s ≤ -6) (hscal : ∀ x ∈ V, s ≤ Global.scal g x) :
    ∃ (_ : ChartedSpace E3 N) (_ : IsManifold (𝓡 3) ∞ N)
      (G : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)),
      (∀ p, s ≤ Global.scal G p) ∧ Riemannian.volume G ≤
        Riemannian.volumeMeasure g V + ENNReal.ofReal (‖C.w‖ * |C.width| / 4) := by
  classical
  have hc := C.scale_pos
  obtain ⟨r₀, R, f, h, hr₀, hr₀R, hf, hh, hnear, hfar, hfR, hfp, hhp, hric, hint'⟩ :=
    exists_bent_cusp_filling (A := 1 / (2 * C.scale)) (by positivity)
  have hR : 0 < R := hr₀.trans_le hr₀R
  have hhR := hhp R
  set σ : ℝ := f R / h R with hσdef
  have hσ : 0 < σ := div_pos (hfp R hR) hhR
  have hσw : σ * C.width ≠ 0 := mul_ne_zero hσ.ne' C.width_ne_zero
  have hcw : 2 * Real.pi / C.scale = ‖C.w‖ := by
    have := C.norm_w_pos.ne'
    rw [scale]
    field_simp
  have hreach : ∀ z : E3, R ≤ z 0 → R - Real.log 2 ≤ z 0 := fun z hz => by
    linarith [Real.log_pos one_lt_two]
  have hmap : ∀ z : E3, R ≤ z 0 → z 0 < R + Real.log 2 →
      C.endParam R σ z ∈ W ∧ F (C.endParam R σ z) ∈ V := fun z h0 h1 => by
    obtain ⟨q, e, hq, -⟩ := C.exists_endParam_eq_apply_height (s := σ) h0 h1
    exact e ▸ ⟨hband ⟨q, hq, rfl⟩, hside q hq⟩
  have hend := C.contMDiff_endParam hp R σ
  let T : TubeGluing N :=
    { core := r₀
      R := R
      reach := R + Real.log 2
      c := C.scale
      shear := C.shear
      height := σ * C.width
      inside := solid
      outside := fun z => k (F (C.endParam R σ z))
      core_pos := hr₀
      core_le := hr₀R
      lt_reach := lt_add_of_pos_right R (Real.log_pos one_lt_two)
      c_pos := hc
      height_ne := hσw
      continuous_inside := hsc
      injective_inside := hsi
      continuousOn_outside := hk.comp ((hF.continuousOn).comp hend.continuous.continuousOn
        fun z hz => (hmap z hz.1 hz.2).1) fun z hz => (hmap z hz.1 hz.2).2
      glue := fun z hz => by
        obtain ⟨u, eu, epolar⟩ := C.endParam_seam (s := σ) hR.ne' hz
        rw [eu, hseam u, epolar]
      outside_eq := fun z z' h0 h1 h0' h1' he => by
        have h := hFi (hmap z h0 h1).1 (hmap z' h0' h1').1
          (hki (hmap z h0 h1).2 (hmap z' h0' h1').2 he)
        rw [hcw]
        exact (C.endParam_eq_iff hσ.ne' (hreach z h0) (hreach z' h0')).1 h
      outside_add := fun m n z h0 h1 => by
        have h0' : (z + !₂[0, m * (2 * Real.pi / C.scale) + n * C.shear,
            n * (σ * C.width)] : E3) 0 = z 0 := by simp
        refine congrArg (fun x => k (F x)) ((C.endParam_eq_iff hσ.ne' (hreach z h0)
          ((hreach z h0).trans h0'.ge)).2 ⟨h0', m, n, ?_, ?_⟩).symm
        · simp [hcw, add_assoc]
        · simp
      outside_notMem := fun z h0 h1 hmem => by
        obtain ⟨q, e, hq, hlt⟩ := C.exists_endParam_eq_apply_height (s := σ) h0.le h1
        obtain ⟨_, ⟨q', hq', rfl⟩, hqe⟩ := hint _ (hmap z h0.le h1).2 hmem
        have h2 : (q'.2.2 : ℝ) = 2 := hq'
        have := hFi (hband ⟨q', (show (q'.2.2 : ℝ) ∈ Icc (2 : ℝ) 4 by rw [h2]; norm_num), rfl⟩)
          (hband ⟨q, hq, rfl⟩) (e ▸ hqe)
        rw [C.isClosedEmbedding.injective this] at h2
        exact (hlt h0).ne' h2 }
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt E3 x).source) (fun x => (chartAt E3 x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source E3 x⟩
  let b := t.equivFin.symm
  have hmid : IsCompact C.midTorus := by
    have hrange : {q : Circle × Circle × Ici (1 : ℝ) | (q.2.2 : ℝ) = 2} =
        range fun u : Circle × Circle => (u.1, u.2, rayTwo) := by
      ext q
      exact ⟨fun hq => ⟨(q.1, q.2.1), Prod.ext rfl (Prod.ext rfl (Subtype.ext hq.symm))⟩,
        fun ⟨u, hu⟩ => hu ▸ rfl⟩
    exact (hrange ▸ isCompact_range (by fun_prop)).image C.isClosedEmbedding.continuous
  have hmidW : C.midTorus ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    refine hband ⟨q, ?_, rfl⟩
    show (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4
    rw [show (q.2.2 : ℝ) = 2 from hq]
    norm_num
  have hpartV : interior V \ F '' C.midTorus ⊆ V := sdiff_subset.trans interior_subset
  have hVpart : ∀ x ∈ V, x ∉ F '' C.midTorus → x ∈ interior V \ F '' C.midTorus :=
    fun x hx hxn => ⟨by_contra fun hi => hxn (hfr ⟨subset_closure hx, hi⟩), hxn⟩
  let P : CoreSurgery g N :=
    { tube := T
      part := interior V \ F '' C.midTorus
      idx := Fin t.card
      chart := fun a => chartAt E3 (b a : M)
      incl := k
      f := f
      h := h
      collar := fun z => F (C.endParam R σ z)
      isOpen_part := isOpen_interior.sdiff
        (hmid.image_of_continuousOn (hF.continuousOn.mono hmidW)).isClosed
      mem_atlas := fun a => chart_mem_atlas E3 _
      exists_mem_source := fun x _ => by
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
        exact ⟨t.equivFin ⟨i, hi⟩, by simpa [b] using hx⟩
      continuousOn_incl := hk.mono hpartV
      injOn_incl := hki.mono hpartV
      contDiff_f := hf
      contDiff_h := hh
      eq_hyperbolic := hnear
      f_pos := hfp
      h_pos := hhp
      contMDiffOn_collar :=
        hF.comp hend.contMDiffOn fun z hz => (hmap z (le_of_lt hz.1) hz.2).1
      mapsTo_collar := fun z hz => hVpart _ (hmap z (le_of_lt hz.1) hz.2).2 fun hz' => by
        obtain ⟨q, e, hq, hlt⟩ := C.exists_endParam_eq_apply_height (s := σ) (le_of_lt hz.1) hz.2
        obtain ⟨_, ⟨q', hq', rfl⟩, hqe⟩ := hz'
        have h2 : (q'.2.2 : ℝ) = 2 := hq'
        have := hFi (hband ⟨q', (show (q'.2.2 : ℝ) ∈ Icc (2 : ℝ) 4 by rw [h2]; norm_num), rfl⟩)
          (hband ⟨q, hq, rfl⟩) (e ▸ hqe)
        rw [C.isClosedEmbedding.injective this] at h2
        exact (hlt hz.1).ne' h2
      incl_collar := fun z _ => rfl
      inner_collar := fun z hz u v => by
        have hW' := (hmap z (le_of_lt hz.1) hz.2).1
        have hd : mfderiv (𝓡 3) (𝓡 3) (fun z => F (C.endParam R σ z)) z =
            (mfderiv (𝓡 3) (𝓡 3) F (C.endParam R σ z)).comp
              (mfderiv (𝓡 3) (𝓡 3) (C.endParam R σ) z) :=
          mfderiv_comp z ((hF.contMDiffAt (hW.mem_nhds hW')).mdifferentiableAt (by simp))
            ((hend z).mdifferentiableAt (by simp))
        rw [hd]
        refine (hiso _ hW' _ _).trans ((C.inner_mfderiv_endParam hp hg R σ z u v).trans ?_)
        obtain ⟨e1, e2⟩ := hfar (z 0) (le_of_lt hz.1)
        show warpedMetric _ _ z u v = warpedMetric _ _ z u v
        rw [PinchedFilling.warpedMetric_congr (f := fun r => Real.exp (R - r) / 2)
          (f' := fun r => C.scale * f r) (h := fun r => Real.exp (R - r) / (2 * σ))
          (h' := fun r => C.scale * h r) ?_ ?_]
        · show Real.exp (R - z 0) / 2 = C.scale * f (z 0)
          rw [e1]
          field_simp
        · show Real.exp (R - z 0) / (2 * σ) = C.scale * h (z 0)
          rw [e2, hσdef, hfR]
          field_simp
      incl_notMem := fun x hx hm => hx.2 (hint x (hpartV hx) hm)
      cover := fun p => by
        rcases hcov p with ⟨x, hx, rfl⟩ | hp'
        · by_cases hxt : x ∈ F '' C.midTorus
          · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hxt
            have hq' : q = (q.1, q.2.1, rayTwo) := Prod.ext rfl (Prod.ext rfl (Subtype.ext hq))
            rw [hq']
            exact .inr ⟨_, (hseam (q.1, q.2.1)).symm⟩
          · exact .inl ⟨x, hVpart x hx hxt, rfl⟩
        · exact .inr hp' }
  have : Countable P.idx := inferInstanceAs (Countable (Fin t.card))
  obtain ⟨cs, hm, G, hGs, hGv⟩ := P.exists_metric hs (fun x hx => hscal x (hpartV hx)) hric
  refine ⟨cs, hm, G, hGs,
    hGv.trans (add_le_add (measure_mono hpartV) (ENNReal.ofReal_le_ofReal ?_))⟩
  show C.scale * (2 * Real.pi * |σ * C.width|) * ∫ r in (0 : ℝ)..R, f r * h r ≤ _
  calc C.scale * (2 * Real.pi * |σ * C.width|) * ∫ r in (0 : ℝ)..R, f r * h r
      ≤ C.scale * (2 * Real.pi * |σ * C.width|) * (f R * h R) :=
        mul_le_mul_of_nonneg_left hint' (by positivity)
    _ = ‖C.w‖ * |C.width| / 4 := by
        rw [abs_mul, abs_of_pos hσ, ← hcw, hσdef, hfR]
        field_simp
        ring

end Hyperbolic.CompleteStructure.CuspChart
