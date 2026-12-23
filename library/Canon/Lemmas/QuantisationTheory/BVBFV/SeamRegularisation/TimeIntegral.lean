/-
The homotopy formula of forms which need not be closed, at the interior points of a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.CylinderHomotopy
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TimeIntegral

/-!
# The homotopy formula at interior points

Over an open set of interior points of a manifold with boundary or corners, on whose lines a form
`σ` on the cylinder is smooth, the integral over a time interval of `σ` is smooth, and its
differential plus the integral of `dσ` is the difference of the slices at the two times.  No
assumption of closedness is made.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isSmoothFormOn_timeIntegral`
* `QuantisationTheory.BVBFV.SeamRegularisation.extDeriv_timeIntegral_add`: the formula.
-/

open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}

/-- The formula in a normed space: the differential of the integral over the time of a form with
the time inserted, plus the integral of its differential, is the difference of the end slices. -/
theorem extDeriv_integral_timeInsertion_add [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O)
    {w : E × ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ} (hsm : ContDiffOn ℝ ∞ w (O ×ˢ univ)) {z : E}
    (hz : z ∈ O) (a b : ℝ) (v : Fin (q + 1) → E) :
    _root_.extDeriv (fun z => ∫ t in a..b, timeInsertion E q (w (z, t))) z v +
        ∫ t in a..b, timeInsertion E (q + 1) (_root_.extDeriv w (z, t)) v =
      w (z, b) (fun i => (v i, 0)) - w (z, a) (fun i => (v i, 0)) := by
  set v' : Fin (q + 1) → E × ℝ := fun i => (v i, 0) with hv'
  have hopen : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
  have hwd : ∀ t : ℝ, DifferentiableAt ℝ w (z, t) := fun t =>
    (hsm.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hz, mem_univ t⟩)
  set g : E × ℝ → E [⋀^Fin q]→L[ℝ] ℝ := fun y => timeInsertion E q (w y) with hg
  have hgs : ContDiffOn ℝ ∞ g (O ×ˢ univ) := (timeInsertion E q).contDiff.comp_contDiffOn hsm
  set F : E → E [⋀^Fin q]→L[ℝ] ℝ := fun z => ∫ t in a..b, g (z, t) with hF
  have hFd := ParametricInterval.hasFDerivAt_integral (a := a) (b := b) hO
    (hgs.of_le (by simp)) hz
  have hdc : Continuous fun t : ℝ =>
      (fderiv ℝ g (z, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    (((hgs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hopen
      le_rfl).clm_comp continuousOn_const).comp_continuous (by fun_prop)
        fun t => ⟨hz, mem_univ t⟩
  have hterm : ∀ (u : Fin q → E) (e : E), fderiv ℝ (F · u) z e =
      ∫ t in a..b, fderiv ℝ (w · (Fin.cons (0, 1) fun i => (u i, 0))) (z, t) (e, 0) := by
    intro u e
    set Λ : (E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.apply ℝ E ℝ u).comp (ContinuousLinearMap.apply ℝ _ e)
    have h1 : fderiv ℝ (F · u) z e = Λ (fderiv ℝ F z) := by
      have h := (ContinuousAlternatingMap.apply ℝ E ℝ u).hasFDerivAt.comp z
        hFd.differentiableAt.hasFDerivAt
      rw [show (fun z => F z u) = ⇑(ContinuousAlternatingMap.apply ℝ E ℝ u) ∘ F from rfl,
        h.fderiv]
      rfl
    rw [h1, hFd.fderiv, ← Λ.intervalIntegral_comp_comm (hdc.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hgw : fderiv ℝ g (z, t) = (timeInsertion E q).comp (fderiv ℝ w (z, t)) :=
      ((timeInsertion E q).hasFDerivAt.comp _ (hwd t).hasFDerivAt).fderiv
    set A := ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ
      (Fin.cons (0, 1) fun i => (u i, 0) : Fin (q + 1) → E × ℝ)
    rw [show (fun y => w y (Fin.cons (0, 1) fun i => (u i, 0))) = ⇑A ∘ w from rfl,
      (A.hasFDerivAt.comp _ (hwd t).hasFDerivAt).fderiv, hgw]
    rfl
  have hfc : ∀ (u : Fin (q + 1) → E × ℝ) (e : E × ℝ),
      Continuous fun t : ℝ => fderiv ℝ (w · u) (z, t) e := by
    intro u e
    have hs : ContDiffOn ℝ ∞ (fun y => w y u) (O ×ˢ univ) :=
      (ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ u).contDiff.comp_contDiffOn hsm
    exact ((hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hopen
      le_rfl).comp_continuous (by fun_prop) (fun t => ⟨hz, mem_univ t⟩) |>.clm_apply
        continuous_const
  set S : ℝ → ℝ := fun t => ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
    fderiv ℝ (w · (Fin.cons (0, 1) (i.removeNth v'))) (z, t) (v' i) with hS
  have hSc : Continuous S := continuous_finsetSum _ fun i _ =>
    (hfc _ (v' i)).fun_const_smul ((-1 : ℤ) ^ (i : ℕ))
  have hins : ∀ t : ℝ, timeInsertion E (q + 1) (_root_.extDeriv w (z, t)) v =
      fderiv ℝ (w · v') (z, t) (0, 1) - S t := fun t =>
    (timeInsertion_apply _ v).trans (extDeriv_apply_cons_time (hwd t) v' (0, 1))
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => w (z, s) v')
      (fderiv ℝ (w · v') (z, t) (0, 1)) t := fun t =>
    (((ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ v').hasFDerivAt.comp _
      (hwd t).hasFDerivAt).differentiableAt.hasFDerivAt).comp_hasDerivAt
      t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  have hsum : _root_.extDeriv F z v = ∫ t in a..b, S t := by
    rw [_root_.extDeriv_apply hFd.differentiableAt, hS, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [zsmul_eq_mul]
      rw [intervalIntegral.integral_const_mul, hterm]
      rfl
    · exact fun i _ => ((hfc _ (v' i)).fun_const_smul
        ((-1 : ℤ) ^ (i : ℕ))).intervalIntegrable a b
  calc _ = (∫ t in a..b, S t) + ∫ t in a..b, (fderiv ℝ (w · v') (z, t) (0, 1) - S t) :=
        congrArg₂ (· + ·) hsum (intervalIntegral.integral_congr fun t _ => hins t)
    _ = ∫ t in a..b, fderiv ℝ (w · v') (z, t) (0, 1) := by
        rw [intervalIntegral.integral_sub ((hfc v' _).intervalIntegrable a b)
          (hSc.intervalIntegrable a b), add_sub_cancel]
    _ = w (z, b) v' - w (z, a) v' :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ t)
          ((hfc v' _).intervalIntegrable a b)

variable {σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ} {a b : ℝ}
  {U : Set M}

omit [IsManifold I ∞ M] in
/-- The interior coordinates of an open set are open. -/
theorem isOpen_interiorCoordinates (hU : IsOpen U) (x₀ : M) :
    IsOpen (interior (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) :=
  ((continuousOn_extChartAt_symm x₀).mono interior_subset).isOpen_inter_preimage isOpen_interior hU

/-- Read in a product chart, a form smooth on the lines over an open set is smooth over the
interior coordinates of that set. -/
theorem contDiffOn_formInChartB_cylinder
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) (x₀ : M) :
    ContDiffOn ℝ ∞ (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ)
      ((interior (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) ×ˢ univ) := by
  rintro ⟨z, t⟩ ⟨⟨hz, hzU⟩, -⟩
  have htar : ((z, t) : E × ℝ) ∈ (extChartAt (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ))).target := by
    rw [extChartAt_cylinder_target]
    exact ⟨interior_subset hz, mem_univ t⟩
  have hsymm : (extChartAt (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ))).symm (z, t) =
      ((extChartAt I x₀).symm z, t) := by
    rw [extChartAt_cylinder]
    rfl
  refine (contDiffWithinAt_formInChart (x₀, (0 : ℝ)) htar ?_).mono ?_
  · rw [hsymm]
    exact h ((extChartAt I x₀).symm z, t) ⟨hzU, mem_univ t⟩
  · rintro ⟨z', t'⟩ hp
    rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
    exact ⟨extChartAt_target_subset_range x₀ (interior_subset hp.1.1), mem_univ _⟩

/-- The inserted form is continuous along the line over an interior point. -/
theorem continuous_timeInsertion (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ)
    {x : M} (hx : x ∈ U) (hi : I.IsInteriorPoint x) :
    Continuous fun t : ℝ =>
      timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from σ (x, t)) := by
  have hmem : extChartAt I x x ∈ interior (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' U :=
    ⟨ModelWithCorners.isInteriorPoint_iff.1 hi, by rwa [mem_preimage, extChartAt_to_inv]⟩
  refine ((timeInsertion E q).continuous.comp
    ((contDiffOn_formInChartB_cylinder h x).continuousOn.comp_continuous
      (f := fun t : ℝ => ((extChartAt I x x, t) : E × ℝ)) (by fun_prop)
      fun t => ⟨hmem, mem_univ t⟩)).congr fun t => ?_
  show timeInsertion E q _ = timeInsertion E q _
  congr 1
  ext w
  refine (formInChartB_cylinder_corners σ x (mem_extChartAt_target x) t w).trans ?_
  rw [extChartAt_to_inv]
  congr 1
  funext i
  rw [tangentCoordChange_self (mem_extChartAt_source x)]

/-- The value of the integral on tangent vectors. -/
theorem timeIntegral_apply (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) {x : M}
    (hx : x ∈ U) (hi : I.IsInteriorPoint x) (v : Fin q → E) :
    timeIntegral σ a b x v =
      ∫ t in a..b, σ (x, t) (Fin.cons (0, 1) fun i => ((v i, 0) : E × ℝ)) :=
  ((ContinuousAlternatingMap.apply ℝ E ℝ v).intervalIntegral_comp_comm
    ((continuous_timeInsertion h hx hi).intervalIntegrable a b)).symm

/-- The integrals over adjacent intervals add up. -/
theorem timeIntegral_add_adjacent (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ)
    {x : M} (hx : x ∈ U) (hi : I.IsInteriorPoint x) (a b c : ℝ) :
    timeIntegral σ a b x + timeIntegral σ b c x = timeIntegral σ a c x :=
  intervalIntegral.integral_add_adjacent_intervals (E := E [⋀^Fin q]→L[ℝ] ℝ)
    ((continuous_timeInsertion h hx hi).intervalIntegrable a b)
    ((continuous_timeInsertion h hx hi).intervalIntegrable b c)

omit [IsManifold I ∞ M] in
/-- The integral vanishes where the inserted form does. -/
theorem timeIntegral_eq_zero_of_insertion {x : M} (h : ∀ t ∈ uIcc a b,
    timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from σ (x, t)) = 0) :
    timeIntegral σ a b x = 0 :=
  (intervalIntegral.integral_congr (E := E [⋀^Fin q]→L[ℝ] ℝ) (g := fun _ => 0) h).trans
    intervalIntegral.integral_zero

omit [IsManifold I ∞ M] in
/-- The integral of the negative is the negative of the integral. -/
theorem timeIntegral_neg (σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (a b : ℝ) (x : M) : timeIntegral (fun p => -σ p) a b x = -timeIntegral σ a b x :=
  (intervalIntegral.integral_congr (E := E [⋀^Fin q]→L[ℝ] ℝ) fun _ _ =>
    map_neg (timeInsertion E q) _).trans intervalIntegral.integral_neg

/-- The integral read in a chart is the integral of the form read in the product chart. -/
theorem formInChartB_timeIntegral (hUi : ∀ x ∈ U, I.IsInteriorPoint x)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) (x₀ : M) {z : E}
    (hz : z ∈ interior (extChartAt I x₀).target) (hzU : (extChartAt I x₀).symm z ∈ U) :
    formInChartB I x₀ (timeIntegral σ a b) z =
      ∫ t in a..b, timeInsertion E q (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ (z, t)) := by
  ext v
  have hc := (timeInsertion E q).continuous.comp
    ((contDiffOn_formInChartB_cylinder h x₀).continuousOn.comp_continuous
      (f := fun t : ℝ => ((z, t) : E × ℝ)) (by fun_prop) fun t => ⟨⟨hz, hzU⟩, mem_univ t⟩)
  refine (timeIntegral_apply h hzU (hUi _ hzU) fun i =>
    tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) (v i)).trans ?_
  refine Eq.trans ?_ ((ContinuousAlternatingMap.apply ℝ E ℝ v).intervalIntegral_comp_comm
    (hc.intervalIntegrable a b))
  refine intervalIntegral.integral_congr fun t _ => ?_
  show _ = timeInsertion E q (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ (z, t)) v
  rw [timeInsertion_apply, formInChartB_cylinder_corners σ x₀ (interior_subset hz) t]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rw [map_zero]
    rfl
  · simp only [Fin.cons_succ]
    rfl

/-- **Smoothness.**  Over an open set of interior points the integral of a form smooth on the
lines is smooth. -/
theorem isSmoothFormOn_timeIntegral [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hUi : ∀ x ∈ U, I.IsInteriorPoint x)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) (a b : ℝ) :
    IsSmoothFormOn I U (timeIntegral σ a b) := by
  intro x hx
  have hmem : extChartAt I x x ∈ interior (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' U :=
    ⟨ModelWithCorners.isInteriorPoint_iff.1 (hUi x hx),
      by rwa [mem_preimage, extChartAt_to_inv]⟩
  have h1 := (ParametricInterval.contDiffOn_integral (a := a) (b := b)
    (isOpen_interiorCoordinates hU x)
    ((timeInsertion E q).contDiff.comp_contDiffOn (contDiffOn_formInChartB_cylinder h x))).congr
      fun z hz => formInChartB_timeIntegral hUi h x hz.1 hz.2
  exact (h1.contDiffAt ((isOpen_interiorCoordinates hU x).mem_nhds hmem)).contDiffWithinAt

/-- **The homotopy formula.**  The differential of the integral plus the integral of the
differential is the difference of the slices. -/
theorem extDeriv_timeIntegral_add [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hUi : ∀ x ∈ U, I.IsInteriorPoint x)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) {x : M} (hx : x ∈ U) :
    extDeriv I (timeIntegral σ a b) x + timeIntegral (extDeriv (I.prod 𝓘(ℝ)) σ) a b x =
      pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, b)) σ x -
        pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, a)) σ x := by
  ext v
  revert v
  show ∀ v : Fin (q + 1) → E, _
  intro v
  set z₀ : E := extChartAt I x x with hz₀
  set O : Set E := interior (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U with hO
  have hz : z₀ ∈ O :=
    ⟨ModelWithCorners.isInteriorPoint_iff.1 (hUi x hx),
      by rwa [mem_preimage, hz₀, extChartAt_to_inv]⟩
  have hOo : IsOpen O := isOpen_interiorCoordinates hU x
  set w : E × ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
    formInChartB (I.prod 𝓘(ℝ)) (x, 0) σ with hw
  have hsm : ContDiffOn ℝ ∞ w (O ×ˢ univ) := contDiffOn_formInChartB_cylinder h x
  have hrange : ∀ t : ℝ, range (I.prod 𝓘(ℝ)) ∈ 𝓝 ((z₀, t) : E × ℝ) := fun t => by
    rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
    exact prod_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hz.1)
      (interior_subset.trans (extChartAt_target_subset_range x))) univ_mem
  have hlhs : extDeriv I (timeIntegral σ a b) x v = _root_.extDeriv
      (fun z => ∫ t in a..b, timeInsertion E q (w (z, t))) z₀ v := by
    have h1 : formInChartB I x (timeIntegral σ a b) =ᶠ[𝓝 z₀]
        fun z => ∫ t in a..b, timeInsertion E q (w (z, t)) :=
      eventually_of_mem (hOo.mem_nhds hz) fun z hz =>
        formInChartB_timeIntegral hUi h x hz.1 hz.2
    show extDerivWithin (formInChartB I x (timeIntegral σ a b)) (range I) z₀ v = _
    rw [extDerivWithin, fderivWithin_of_mem_nhds (mem_of_superset (hOo.mem_nhds hz)
      fun z hz => extChartAt_target_subset_range x (interior_subset hz.1)), ← _root_.extDeriv,
      h1.extDeriv_eq]
  have hder : ∀ t : ℝ, (show (E × ℝ) [⋀^Fin (q + 2)]→L[ℝ] ℝ from
      extDeriv (I.prod 𝓘(ℝ)) σ (x, t)) = _root_.extDeriv w (z₀, t) := fun t => by
    have hch : extChartAt (I.prod 𝓘(ℝ)) (x, t) (x, t) = ((z₀, t) : E × ℝ) := by
      rw [extChartAt_cylinder]
      rfl
    have hev : formInChartB (I.prod 𝓘(ℝ)) (x, t) σ =ᶠ[𝓝 ((z₀, t) : E × ℝ)] w := by
      filter_upwards [(hOo.prod isOpen_univ).mem_nhds
        (show ((z₀, t) : E × ℝ) ∈ O ×ˢ (univ : Set ℝ) from ⟨hz, mem_univ t⟩)] with y _
      rfl
    show extDerivWithin (formInChartB (I.prod 𝓘(ℝ)) (x, t) σ) (range (I.prod 𝓘(ℝ)))
        (extChartAt (I.prod 𝓘(ℝ)) (x, t) (x, t)) = _
    rw [hch, extDerivWithin, fderivWithin_of_mem_nhds (hrange t), ← _root_.extDeriv,
      hev.extDeriv_eq]
  have hsmd : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) (extDeriv (I.prod 𝓘(ℝ)) σ) :=
    h.extDeriv (hU.prod isOpen_univ)
  have hint : timeIntegral (extDeriv (I.prod 𝓘(ℝ)) σ) a b x v =
      ∫ t in a..b, timeInsertion E (q + 1) (_root_.extDeriv w (z₀, t)) v := by
    refine (timeIntegral_apply hsmd hx (hUi x hx) v).trans
      (intervalIntegral.integral_congr fun t _ => ?_)
    rw [timeInsertion_apply]
    exact congrArg (fun η : (E × ℝ) [⋀^Fin (q + 2)]→L[ℝ] ℝ =>
      η (Fin.cons (0, 1) fun i => (v i, 0))) (hder t)
  have hval : ∀ t : ℝ, w (z₀, t) (fun i => ((v i, 0) : E × ℝ)) =
      pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, t)) σ x v := fun t => by
    refine Eq.trans ?_ (pullback_slice_apply σ t x v).symm
    refine (formInChartB_cylinder_corners σ x (mem_extChartAt_target x) t _).trans ?_
    rw [extChartAt_to_inv]
    congr 1
    funext i
    exact Prod.ext (tangentCoordChange_self (mem_extChartAt_source x)) rfl
  refine (congrArg₂ (· + ·) hlhs hint).trans
    ((extDeriv_integral_timeInsertion_add hOo hsm hz a b v).trans ?_)
  rw [hval, hval]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation
