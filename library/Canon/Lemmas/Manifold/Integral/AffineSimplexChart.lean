/-
Integration over a small affine simplex of a chart.
-/
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial

/-!
# The local simplex of an orientation and the integral

Near every interior point of a compact oriented manifold a signed affine simplex of the preferred
chart represents the orientation on a neighbourhood, and the integral over the manifold of a form
of top degree with support near the point is the integral over this signed simplex.

## Main results

* `Manifold.exists_smoothSimplex_integral_eq`.
-/

open Module MeasureTheory AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The inverse of the coordinate isomorphism sends a coordinate vector to the basis vector. -/
theorem equivFunL_symm_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (w : Basis (Fin k) ℝ E) (i : Fin k) :
    w.equivFunL.symm (Pi.single i 1) = w i :=
  (w.equivFun_symm_apply _).trans (by simp [Pi.single_apply])

/-- The Haar measure of a basis is the image of Lebesgue measure by the coordinate isomorphism
followed by a translation. -/
theorem measurePreserving_add_equivFunL_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    (w : Basis (Fin k) ℝ E) (p : E) :
    MeasurePreserving (fun u => p + w.equivFunL.symm u) volume w.addHaar := by
  have h : MeasurePreserving (⇑w.equivFunL.symm) volume w.addHaar := by
    refine ⟨w.equivFunL.symm.continuous.measurable, ?_⟩
    have hv : (Pi.basisFun ℝ (Fin k)).addHaar = volume := by
      rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
    rw [← hv, Basis.map_addHaar _ w.equivFunL.symm]
    exact congrArg Basis.addHaar (Basis.eq_of_apply_eq fun i => by
      simp [equivFunL_symm_single])
  exact (measurePreserving_add_left w.addHaar p).comp h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **The local simplex of an orientation.**  Near an interior point `x` a signed smooth simplex
represents the orientation on a compact neighbourhood `L'`, and computes the integral of the
forms of top degree that vanish off a smaller one `N`. -/
theorem exists_smoothSimplex_integral_eq (o : Orientation I M) {k : ℕ} (hk : k = finrank ℝ E)
    {x : M} (hx : I.IsInteriorPoint x) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ (σ : SmoothSimplex I M k) (c : ℤ) (L' N : Set M),
      IsCompact L' ∧ N ∈ 𝓝 x ∧ IsCompact N ∧ N ⊆ interior L' ∧ L' ⊆ W ∧
      (∀ y ∈ L', I.IsInteriorPoint y) ∧ (∀ t, I.IsInteriorPoint (σ.1 t)) ∧
      singularChainBoundary M k (Finsupp.single σ.toSingular c) ∈
        singularChainsIn M L'ᶜ (k - 1) ∧
      (∀ y ∈ L', IsLocalCycleAt o (Finsupp.single σ.toSingular c) y) ∧
      ∀ α : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ, ContinuousInCharts I α →
        (∀ y ∉ N, α y = 0) → integral I o α = c * σ.integral I α := by
  classical
  subst hk
  set φ := extChartAt I x with hφ
  have hTo : IsOpen (interior φ.target) := isOpen_interior
  have hTt : interior φ.target ⊆ φ.target := interior_subset
  have hpT : φ x ∈ interior φ.target := I.isInteriorPoint_iff.1 hx
  have hgT : ContinuousOn φ.symm (interior φ.target) := (continuousOn_extChartAt_symm x).mono hTt
  have hgx : φ.symm (φ x) = x := extChartAt_to_inv x
  have hopen : ∀ V ⊆ interior φ.target, IsOpen V → IsOpen (φ.symm '' V) := fun V hV hVo => by
    rw [φ.symm_image_eq_source_inter_preimage (hV.trans hTt)]
    exact isOpen_extChartAt_preimage' x hVo
  have hcarried := (hgT.continuousAt (hTo.mem_nhds hpT)).eventually
    (by rw [hgx]; exact o.locally_const x)
  obtain ⟨D, hDsub, hDo, hpD⟩ := mem_nhds_iff.1 ((hTo.eventually_mem hpT).and hcarried)
  have hDT : D ⊆ interior φ.target := fun q hq => (hDsub hq).1
  have hg : ContinuousOn φ.symm D := hgT.mono hDT
  have hinj : Set.InjOn φ.symm D := φ.symm.injOn.mono (hDT.trans hTt)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hDo _ hpD
  obtain ⟨w, hw⟩ := exists_basis_sum_norm_lt E hr₀
  set a := frameSimplex w (φ x) with ha_def
  have ha : ∀ t, SingularSimplex.affine a t ∈ D := fun t =>
    hball (mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le w _ t).trans_lt hw))
  obtain ⟨c, hc⟩ : ∃ c : ℤ, w.orientation = o.toFun x ∧ c = 1 ∨
      w.orientation = -o.toFun x ∧ c = -1 := by
    rcases w.orientation_eq_or_eq_neg (o.toFun x) with h | h
    · exact ⟨1, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨h ▸ (neg_neg w.orientation).symm, rfl⟩⟩
  -- the simplex
  let f : (Fin (finrank ℝ E + 1) → ℝ) → E := fun s => ∑ i, s i • a i
  have hf : ContDiff ℝ ∞ f :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm D :=
    (contMDiffOn_extChartAt_symm x).mono (hDT.trans hTt)
  let σ : SmoothSimplex I M (finrank ℝ E) :=
    ⟨fun t => φ.symm (SingularSimplex.affine a t), f ⁻¹' D, φ.symm ∘ f,
      hDo.preimage hf.continuous, fun s hs => by
        have h := ha ⟨s, hs⟩
        rwa [SingularSimplex.affine_apply] at h,
      hsymm.comp hf.contMDiff.contMDiffOn fun _ h => h,
      fun t => congrArg φ.symm (SingularSimplex.affine_apply a t).symm⟩
  have hσ : σ.toSingular = affineSimplexOn hg a ha :=
    SingularSimplex.ext_toMap fun t => SmoothSimplex.toSingular_apply σ t
  -- two balls
  have h1 := eventually_abs_repr_sub_lt w (φ x)
    (c := (((finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) (by positivity)
  have h2 : ∀ᶠ q in 𝓝 (φ x), φ.symm q ∈ W :=
    (hgT.continuousAt (hTo.mem_nhds hpT)).eventually (by rw [hgx]; exact hW)
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hDo.eventually_mem hpD).and (h1.and h2))
  have hKD : Metric.closedBall (φ x) r ⊆ D := fun q hq => (hK hq).1
  have hr2 : Metric.closedBall (φ x) (r / 2) ⊆ Metric.ball (φ x) r :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨σ, c, φ.symm '' Metric.closedBall (φ x) r, φ.symm '' Metric.closedBall (φ x) (r / 2),
    (isCompact_closedBall _ _).image_of_continuousOn (hg.mono hKD), ?_,
    (isCompact_closedBall _ _).image_of_continuousOn
      (hg.mono ((hr2.trans Metric.ball_subset_closedBall).trans hKD)), ?_, ?_, ?_,
    fun t => isInteriorPoint_extChartAt_symm (hDT (ha t)), ?_, ?_, fun α hα hαN => ?_⟩
  · exact Filter.mem_of_superset ((hopen _ ((Metric.ball_subset_closedBall.trans
      (hr2.trans Metric.ball_subset_closedBall)).trans (hKD.trans hDT))
        Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self (half_pos hr), hgx⟩)
      (Set.image_mono Metric.ball_subset_closedBall)
  · exact (Set.image_mono hr2).trans (interior_maximal (Set.image_mono Metric.ball_subset_closedBall)
      (hopen _ (Metric.ball_subset_closedBall.trans (hKD.trans hDT)) Metric.isOpen_ball))
  · rintro _ ⟨q, hq, rfl⟩
    exact (hK hq).2.2
  · rintro _ ⟨q, hq, rfl⟩
    exact isInteriorPoint_extChartAt_symm (hDT (hKD hq))
  · rw [hσ]
    refine singularChainBoundary_single_affineSimplexOn_mem hg _ ha c fun t ⟨j, hj⟩ => ?_
    rintro ⟨q, hq, hqt⟩
    exact (pos_of_affine_frameSimplex_eq w (hK hq).2.1 (hinj (hKD hq) (ha t) hqt).symm j).ne' hj
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq w (hK hq).2.1
    rw [hσ]
    exact isLocalCycleAt_single_affineSimplexOn_extChartAt_symm o hDo hDT hg w _
      (frameSimplex_succ_sub_zero w _) ha c hc t₀ ht₀ h₀ (hDsub (hKD hq)).2
  -- the integral
  let A : (Fin (finrank ℝ E) → ℝ) → E := fun u => a 0 + w.equivFunL.symm u
  have hA : ∀ (u) (hu : u ∈ affineSimplex (finrank ℝ E)),
      SingularSimplex.affine a (affineSimplex.toStdSimplex ⟨u, hu⟩) = A u := fun u hu => by
    have hs : ∀ i : Fin (finrank ℝ E), a i.succ = a 0 + w i := fun i => by
      rw [← frameSimplex_succ_sub_zero w (φ x) i, ← ha_def, add_sub_cancel]
    rw [SingularSimplex.affine_apply, Fin.sum_univ_succ]
    show (Fin.cons (1 - ∑ j, u j) u : _ → ℝ) 0 • a 0 +
      ∑ i : Fin (finrank ℝ E), (Fin.cons (1 - ∑ j, u j) u : _ → ℝ) i.succ • a i.succ = _
    simp only [Fin.cons_zero, Fin.cons_succ, hs, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, A]
    rw [show (w.equivFunL.symm u : E) = ∑ i, u i • w i from Basis.equivFun_symm_apply w u]
    module
  have hAD : ∀ u ∈ affineSimplex (finrank ℝ E), A u ∈ D := fun u hu => hA u hu ▸ ha _
  have hAc : Continuous A := continuous_const.add w.equivFunL.symm.continuous
  have hAd : ∀ u, HasFDerivAt A (w.equivFunL.symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E) u :=
    fun u => (w.equivFunL.symm.hasFDerivAt).const_add _
  have hsign : ∀ q ∈ D, frameSign (o.toFun (φ.symm q))
      (fun i => mfderiv 𝓘(ℝ, E) I φ.symm q (w i)) = c := by
    intro q hq
    obtain ⟨B, hB, hBo⟩ := (hDsub hq).2
    have hys : φ.symm q ∈ (extChartAt I x).source := φ.map_target (hTt (hDT hq))
    have hd : mfderiv 𝓘(ℝ, E) I φ.symm q =
        tangentCoordChange I x (φ.symm q) (φ.symm q) := by
      have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) (x₀ := x)
        (x := φ.symm q) (by rwa [← extChartAt_source (I := I)])
      rw [mfderivWithin_of_mem_nhds (Filter.mem_of_superset
        (mem_interior_iff_mem_nhds.1 (by rw [φ.right_inv (hTt (hDT hq))]; exact hDT hq))
        (extChartAt_target_subset_range x)), φ.right_inv (hTt (hDT hq))] at h
      exact h
    rw [← frameSign_map B, hBo]
    have hfr : ⇑B ∘ (fun i => mfderiv 𝓘(ℝ, E) I φ.symm q (w i)) =
        (fun i => (w i : TangentSpace I x)) := by
      funext i
      rw [Function.comp_apply, hB, hd]
      exact (tangentCoordChange_comp ⟨⟨hys, mem_extChartAt_source _⟩, hys⟩).trans
        (tangentCoordChange_self hys)
    rw [hfr]
    rcases hc with ⟨hw', rfl⟩ | ⟨hw', rfl⟩
    · rw [Int.cast_one]
      exact frameSign_basis_of_eq hw'
    · rw [Int.cast_neg, Int.cast_one]
      exact frameSign_basis_of_ne fun h => Module.Ray.ne_neg_self _ (h.symm.trans hw')
  have hUm : MeasurableSet (A '' affineSimplex (finrank ℝ E)) :=
    ((AffineSimplex.isCompact _).image hAc).isClosed.measurableSet
  have hUD : A '' affineSimplex (finrank ℝ E) ⊆ D := Set.image_subset_iff.2 hAD
  rw [integral_eq_setIntegral_of_null I o hα rfl w hUm
    (g := φ.symm) (fun z hz => ((hsymm z (hUD hz)).contMDiffAt
      (hDo.mem_nhds (hUD hz))).mdifferentiableAt (by simp)) (hinj.mono hUD) fun y => ?_]
  · rw [(measurePreserving_add_equivFunL_symm w (a 0)).setIntegral_image_emb
        ((w.equivFunL.symm.toHomeomorph.trans (Homeomorph.addLeft (a 0))).measurableEmbedding),
      SmoothSimplex.integral, ← integral_const_mul]
    refine setIntegral_congr_fun (AffineSimplex.isClosed _).measurableSet fun u hu => ?_
    rw [σ.integrand_eq α (V := A ⁻¹' D) (f := φ.symm ∘ A) (hDo.preimage hAc)
      (fun v hv => hAD v hv)
      (hsymm.comp ((contDiff_const.add w.equivFunL.symm.contDiff).contMDiff.contMDiffOn)
        fun _ h => h)
      (fun v hv => by rw [SmoothSimplex.affine_of_mem σ hv]; exact congrArg φ.symm (hA v hv)) hu]
    show frameSign _ _ • _ = _
    rw [hsign _ (hAD u hu), smul_eq_mul]
    refine congrArg ((c : ℝ) * ·) ?_
    refine congrArg (α (φ.symm (A u))) (funext fun j => ?_)
    have hm := mfderiv_comp u ((((hsymm _ (hAD u hu)).contMDiffAt
      (hDo.mem_nhds (hAD u hu)))).mdifferentiableAt (by simp))
      (hAd u).hasMFDerivAt.mdifferentiableAt
    rw [(hAd u).hasMFDerivAt.mfderiv] at hm
    refine Eq.trans ?_ (congrArg (fun T : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E => T (Pi.single j 1))
      hm).symm
    exact congrArg (fun v : E => mfderiv 𝓘(ℝ, E) I φ.symm (A u) v)
      (equivFunL_symm_single w j).symm
  · convert measure_empty (μ := w.addHaar)
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => hq.2.2 ?_
    obtain ⟨q', hq', hqq⟩ : (extChartAt I y).symm q ∈ φ.symm '' Metric.closedBall (φ x) (r / 2) :=
      by_contra fun h => hq.2.1 (hαN _ h)
    rw [← hqq]
    refine ⟨q', ?_, rfl⟩
    obtain ⟨t₀, -, ht₀⟩ := exists_pos_affine_frameSimplex_eq w
      (hK ((hr2.trans Metric.ball_subset_closedBall) hq')).2.1
    have hu : (fun i => t₀.1 i.succ) ∈ affineSimplex (finrank ℝ E) := by
      refine ⟨fun i => t₀.2.1 _, ?_⟩
      show ∑ i : Fin (finrank ℝ E), t₀.1 i.succ ≤ 1
      have h : t₀.1 0 + ∑ i : Fin (finrank ℝ E), t₀.1 i.succ = 1 := by
        rw [← Fin.sum_univ_succ]
        exact t₀.2.2
      linarith [t₀.2.1 0]
    refine ⟨_, hu, ?_⟩
    rw [← hA _ hu, ← ht₀]
    refine congrArg _ (Subtype.ext (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · show (1 : ℝ) - ∑ j : Fin (finrank ℝ E), t₀.1 j.succ = t₀.1 0
      have h : t₀.1 0 + ∑ j : Fin (finrank ℝ E), t₀.1 j.succ = 1 := by
        rw [← Fin.sum_univ_succ]
        exact t₀.2.2
      linarith
    · rfl

end Manifold
