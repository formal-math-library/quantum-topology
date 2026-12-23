/-
The integral over a time interval of a form on the cylinder over a manifold.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Integrals of forms over a time interval

For a form `σ` of degree `q + 1` on `M × ℝ` the form `∫ₐᵇ ι σ` of degree `q` on `M` is the
integral over `a ≤ t ≤ b` of `σ` with the time direction inserted first and restricted to the
horizontal directions.  It is smooth where `σ` is smooth on the lines, commutes with the pull-back
along maps of `M`, and if `σ` is closed on the lines its exterior derivative is the difference of
the slices at the two times.

## Main definitions and results

* `Manifold.timeIntegral σ a b`: the integral.
* `Manifold.IsSmoothFormOn.timeIntegral`: smoothness.
* `Manifold.extDeriv_timeIntegral`: the derivative of the integral of a closed form.
* `Manifold.pullback_timeIntegral`: naturality.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}

variable (E q) in
/-- Insertion of the time direction followed by restriction to the horizontal directions. -/
def timeInsertion : ((E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)).comp
    ((ContinuousLinearMap.apply ℝ _ ((0, 1) : E × ℝ)).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × ℝ) (F := ℝ)
        (n := q)).toContinuousLinearMap)

theorem timeInsertion_apply (w : (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) (v : Fin q → E) :
    timeInsertion E q w v = w (Fin.cons (0, 1) fun i => (v i, 0)) := rfl

/-- The integral over `a ≤ t ≤ b` of the form `σ` on the cylinder, the time direction inserted
first. -/
def timeIntegral (σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (a b : ℝ) : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin q]→L[ℝ] ℝ from
    ∫ t in a..b, timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from σ (x, t))

variable {σ σ' : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ} {a b : ℝ}
  {U : Set M}

omit [IsManifold I ∞ M] in
/-- The integral depends only on the values of the form on the line of the point. -/
theorem timeIntegral_congr {x : M} (h : ∀ t ∈ uIcc a b, σ (x, t) = σ' (x, t)) :
    timeIntegral σ a b x = timeIntegral σ' a b x :=
  intervalIntegral.integral_congr (E := E [⋀^Fin q]→L[ℝ] ℝ) fun t ht => by
    show timeInsertion E q _ = timeInsertion E q _
    rw [h t ht]

omit [IsManifold I ∞ M] in
/-- The integral vanishes where the form vanishes on the segment. -/
theorem timeIntegral_eq_zero {x : M} (h : ∀ t ∈ uIcc a b, σ (x, t) = 0) :
    timeIntegral σ a b x = 0 := by
  rw [timeIntegral_congr (σ' := 0) h]
  show (∫ t in a..b, timeInsertion E q 0) = 0
  simp

section Chart

variable [I.Boundaryless] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A form smooth on the lines over an open set, read in a product chart, is smooth over the
coordinates of that set. -/
theorem contDiffOn_formInChartB_cylinder
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) (x₀ : M) :
    ContDiffOn ℝ ∞ (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ)
      (((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) ×ˢ univ) := by
  rintro ⟨z, t⟩ ⟨⟨hz, hzU⟩, -⟩
  have htar : ((z, t) : E × ℝ) ∈ (extChartAt (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ))).target := by
    rw [extChartAt_cylinder_target]
    exact ⟨hz, mem_univ t⟩
  have hsymm : (extChartAt (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ))).symm (z, t) =
      ((extChartAt I x₀).symm z, t) := by
    rw [extChartAt_cylinder]
    rfl
  refine (contDiffWithinAt_formInChart (x₀, (0 : ℝ)) htar ?_).mono ?_
  · rw [hsymm]
    exact h ((extChartAt I x₀).symm z, t) ⟨hzU, mem_univ t⟩
  · rw [ModelWithCorners.Boundaryless.range_eq_univ]
    exact subset_univ _

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The coordinates of an open set are open. -/
theorem isOpen_chartCoordinates (hU : IsOpen U) (x₀ : M) :
    IsOpen ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU

omit [FiniteDimensional ℝ E] in
/-- The inserted form is continuous along each line. -/
theorem continuous_timeInsertion
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) {x : M} (hx : x ∈ U) :
    Continuous fun t : ℝ =>
      timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from σ (x, t)) := by
  have hc := (timeInsertion E q).continuous.comp
    ((contDiffOn_formInChartB_cylinder h x).continuousOn.comp_continuous
      (f := fun t : ℝ => ((extChartAt I x x, t) : E × ℝ)) (by fun_prop)
      fun t => ⟨⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩, mem_univ t⟩)
  refine hc.congr fun t => ?_
  show timeInsertion E q (formInChartB (I.prod 𝓘(ℝ)) (x, 0) σ (extChartAt I x x, t)) = _
  rw [formInChartB_cylinder_self σ x 0 t]

omit [FiniteDimensional ℝ E] in
/-- The value of the integral on tangent vectors. -/
theorem timeIntegral_apply
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) {x : M} (hx : x ∈ U)
    (v : Fin q → E) :
    timeIntegral σ a b x v = ∫ t in a..b, σ (x, t) (Fin.cons (0, 1) fun i => ((v i, 0) : E × ℝ)) :=
  ((ContinuousAlternatingMap.apply ℝ E ℝ v).intervalIntegral_comp_comm
    ((continuous_timeInsertion h hx).intervalIntegrable a b)).symm

omit [FiniteDimensional ℝ E] in
/-- The integral read in a chart is the integral of the form read in the product chart. -/
theorem formInChartB_timeIntegral
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) (hzU : (extChartAt I x₀).symm z ∈ U) :
    formInChartB I x₀ (timeIntegral σ a b) z =
      ∫ t in a..b, timeInsertion E q (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ (z, t)) := by
  set p : M := (extChartAt I x₀).symm z
  ext v
  set T : E →L[ℝ] E := tangentCoordChange I x₀ p p
  have hc := (timeInsertion E q).continuous.comp
    ((contDiffOn_formInChartB_cylinder h x₀).continuousOn.comp_continuous
      (f := fun t : ℝ => ((z, t) : E × ℝ)) (by fun_prop) fun t => ⟨⟨hz, hzU⟩, mem_univ t⟩)
  refine (timeIntegral_apply h hzU (fun i => T (v i))).trans ?_
  refine Eq.trans ?_ ((ContinuousAlternatingMap.apply ℝ E ℝ v).intervalIntegral_comp_comm
    (hc.intervalIntegrable a b))
  refine intervalIntegral.integral_congr fun t _ => ?_
  show _ = timeInsertion E q (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ (z, t)) v
  rw [timeInsertion_apply, formInChartB_cylinder σ x₀ hz 0 t]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rw [map_zero]
    rfl
  · simp only [Fin.cons_succ]
    rfl

/-- The integral of a form smooth on the lines over an open set is smooth there. -/
theorem IsSmoothFormOn.timeIntegral (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ) (a b : ℝ) :
    IsSmoothFormOn I U (Manifold.timeIntegral σ a b) := by
  intro x hx
  have hmem : extChartAt I x x ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U :=
    ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩
  have h1 := (ParametricInterval.contDiffOn_integral (a := a) (b := b)
    (isOpen_chartCoordinates hU x)
    ((timeInsertion E q).contDiff.comp_contDiffOn (contDiffOn_formInChartB_cylinder h x))).congr
      fun z hz => formInChartB_timeIntegral h x hz.1 hz.2
  exact (h1.contDiffAt ((isOpen_chartCoordinates hU x).mem_nhds hmem)).contDiffWithinAt

/-- **The homotopy formula.**  Over an open set on whose lines the form is smooth and closed the
derivative of its integral is the difference of its slices. -/
theorem extDeriv_timeIntegral (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ)
    (hd : ∀ p ∈ U ×ˢ (univ : Set ℝ), extDeriv (I.prod 𝓘(ℝ)) σ p = 0) {x : M} (hx : x ∈ U) :
    extDeriv I (Manifold.timeIntegral σ a b) x =
      pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, b)) σ x -
        pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, a)) σ x := by
  ext v
  revert v
  show ∀ v : Fin (q + 1) → E, _
  intro v
  set z₀ : E := extChartAt I x x with hz₀
  set O : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U with hO
  have hOo : IsOpen O := isOpen_chartCoordinates hU x
  have hz : z₀ ∈ O := ⟨mem_extChartAt_target x, by rwa [mem_preimage, hz₀, extChartAt_to_inv]⟩
  set w : E × ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
    formInChartB (I.prod 𝓘(ℝ)) (x, 0) σ with hw
  have hsm : ContDiffOn ℝ ∞ w (O ×ˢ univ) := contDiffOn_formInChartB_cylinder h x
  have hopen : IsOpen (O ×ˢ (univ : Set ℝ)) := hOo.prod isOpen_univ
  have hwd : ∀ t : ℝ, DifferentiableAt ℝ w (z₀, t) := fun t =>
    (hsm.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hz, mem_univ t⟩)
  set g : E × ℝ → E [⋀^Fin q]→L[ℝ] ℝ := fun y => timeInsertion E q (w y) with hg
  have hgs : ContDiffOn ℝ ∞ g (O ×ˢ univ) := (timeInsertion E q).contDiff.comp_contDiffOn hsm
  set F : E → E [⋀^Fin q]→L[ℝ] ℝ := fun z => ∫ t in a..b, g (z, t) with hF
  have hFd := ParametricInterval.hasFDerivAt_integral (a := a) (b := b) hOo
    (hgs.of_le (by simp)) hz
  have hlhs : extDeriv I (Manifold.timeIntegral σ a b) x v = _root_.extDeriv F z₀ v := by
    have h1 : formInChartB I x (Manifold.timeIntegral σ a b) =ᶠ[𝓝 z₀] F :=
      Filter.eventually_of_mem (hOo.mem_nhds hz) fun z hz =>
        formInChartB_timeIntegral h x hz.1 hz.2
    show extDerivWithin (formInChartB I x (Manifold.timeIntegral σ a b)) (range I) z₀ v = _
    rw [ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ, h1.extDeriv_eq]
  have hdc : ContinuousOn (fun y => (fderiv ℝ g y).comp (ContinuousLinearMap.inl ℝ E ℝ))
      (O ×ˢ univ) :=
    ((hgs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hopen
      le_rfl).clm_comp continuousOn_const
  have hdc' : Continuous fun t : ℝ =>
      (fderiv ℝ g (z₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    hdc.comp_continuous (by fun_prop) fun t => ⟨hz, mem_univ t⟩
  have hterm : ∀ (u : Fin q → E) (e : E), fderiv ℝ (F · u) z₀ e =
      ∫ t in a..b, fderiv ℝ (w · (Fin.cons (0, 1) fun i => (u i, 0))) (z₀, t) (e, 0) := by
    intro u e
    set Λ : (E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.apply ℝ E ℝ u).comp (ContinuousLinearMap.apply ℝ _ e)
    have h1 : fderiv ℝ (F · u) z₀ e = Λ (fderiv ℝ F z₀) := by
      have h := (ContinuousAlternatingMap.apply ℝ E ℝ u).hasFDerivAt.comp z₀
        hFd.differentiableAt.hasFDerivAt
      rw [show (fun z => F z u) = ⇑(ContinuousAlternatingMap.apply ℝ E ℝ u) ∘ F from rfl,
        h.fderiv]
      rfl
    rw [h1, hFd.fderiv, ← Λ.intervalIntegral_comp_comm (hdc'.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hgw : fderiv ℝ g (z₀, t) = (timeInsertion E q).comp (fderiv ℝ w (z₀, t)) :=
      ((timeInsertion E q).hasFDerivAt.comp _ (hwd t).hasFDerivAt).fderiv
    set A := ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ
      (Fin.cons (0, 1) fun i => (u i, 0) : Fin (q + 1) → E × ℝ)
    rw [show (fun y => w y (Fin.cons (0, 1) fun i => (u i, 0))) = ⇑A ∘ w from rfl,
      (A.hasFDerivAt.comp _ (hwd t).hasFDerivAt).fderiv, hgw]
    rfl
  set v' : Fin (q + 1) → E × ℝ := fun i => (v i, 0) with hv'
  have hclosed : ∀ t : ℝ, fderiv ℝ (w · v') (z₀, t) (0, 1) =
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
        fderiv ℝ (w · (Fin.cons (0, 1) (i.removeNth v'))) (z₀, t) (v' i) := by
    intro t
    have h0 : _root_.extDeriv w (z₀, t) = 0 := by
      have h := hd (x, t) ⟨hx, mem_univ t⟩
      have heq : extDeriv (I.prod 𝓘(ℝ)) σ (x, t) =
          (show (E × ℝ) [⋀^Fin (q + 2)]→L[ℝ] ℝ from
            extDerivWithin (formInChartB (I.prod 𝓘(ℝ)) (x, t) σ) (range (I.prod 𝓘(ℝ)))
              (extChartAt (I.prod 𝓘(ℝ)) (x, t) (x, t))) := rfl
      have hch : extChartAt (I.prod 𝓘(ℝ)) (x, t) (x, t) = ((z₀, t) : E × ℝ) := by
        rw [extChartAt_cylinder]
        rfl
      have hev : formInChartB (I.prod 𝓘(ℝ)) (x, t) σ =ᶠ[𝓝 ((z₀, t) : E × ℝ)] w := by
        filter_upwards [hopen.mem_nhds (show ((z₀, t) : E × ℝ) ∈ O ×ˢ (univ : Set ℝ) from
          ⟨hz, mem_univ t⟩)] with y hy
        ext u
        rw [hw, ← Prod.mk.eta (p := y), formInChartB_cylinder σ x hy.1.1,
          formInChartB_cylinder σ x hy.1.1]
      rw [heq, hch, ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ,
        hev.extDeriv_eq] at h
      exact h
    have h' := extDeriv_apply_cons_time (hwd t) v' (0, 1)
    rw [h0] at h'
    exact sub_eq_zero.1 h'.symm
  set Aeval := ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ v' with hAeval
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => w (z₀, s) v')
      (fderiv ℝ (w · v') (z₀, t) (0, 1)) t := fun t =>
    ((Aeval.hasFDerivAt.comp _ (hwd t).hasFDerivAt).differentiableAt.hasFDerivAt).comp_hasDerivAt
      t ((hasDerivAt_const t z₀).prodMk (hasDerivAt_id t))
  have hfc : ∀ (u : Fin (q + 1) → E × ℝ) (e : E × ℝ),
      Continuous fun t : ℝ => fderiv ℝ (w · u) (z₀, t) e := by
    intro u e
    have hs : ContDiffOn ℝ ∞ (fun y => w y u) (O ×ˢ univ) :=
      (ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ u).contDiff.comp_contDiffOn hsm
    exact ((hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hopen
      le_rfl).comp_continuous (by fun_prop) (fun t => ⟨hz, mem_univ t⟩) |>.clm_apply
        continuous_const
  have key : _root_.extDeriv F z₀ (v : Fin (q + 1) → E) = w (z₀, b) v' - w (z₀, a) v' := by
    rw [_root_.extDeriv_apply hFd.differentiableAt]
    calc ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (F · (i.removeNth v)) z₀ (v i)
        = ∑ i : Fin (q + 1), ∫ t in a..b, (-1 : ℤ) ^ (i : ℕ) •
            fderiv ℝ (w · (Fin.cons (0, 1) (i.removeNth v'))) (z₀, t) (v' i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [zsmul_eq_mul]
          rw [intervalIntegral.integral_const_mul, hterm]
          rfl
      _ = ∫ t in a..b, fderiv ℝ (w · v') (z₀, t) (0, 1) := by
          rw [← intervalIntegral.integral_finsetSum]
          · exact intervalIntegral.integral_congr fun t _ => (hclosed t).symm
          · exact fun i _ => (((hfc (Fin.cons (0, 1) (i.removeNth v')) (v' i))).fun_const_smul
              ((-1 : ℤ) ^ (i : ℕ))).intervalIntegrable a b
      _ = w (z₀, b) v' - w (z₀, a) v' :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ t)
            ((hfc v' (0, 1)).intervalIntegrable a b)
  refine hlhs.trans (key.trans ?_)
  rw [hw, hz₀, formInChartB_cylinder_self σ x 0 b, formInChartB_cylinder_self σ x 0 a]
  refine Eq.trans ?_ (ContinuousAlternatingMap.sub_apply _ _ _).symm
  exact congrArg₂ (· - ·) (pullback_slice_apply σ b x v).symm (pullback_slice_apply σ a x v).symm

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The integral commutes with the pull-back along a map of the base. -/
theorem pullback_timeIntegral {f : N → M} {V : Set N} (hV : IsOpen V)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ)
    (hf : ∀ y ∈ V, ContMDiffAt I' I ∞ f y) (hVU : MapsTo f V U) {y : N} (hy : y ∈ V) :
    Manifold.pullback I' I f (Manifold.timeIntegral σ a b) y =
      Manifold.timeIntegral (Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (fun p : N × ℝ => (f p.1, p.2)) σ) a b y := by
  ext v
  revert v
  show ∀ v : Fin q → E', _
  intro v
  set τ := Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun p : N × ℝ => (f p.1, p.2)) σ
  have hF : ∀ p ∈ V ×ˢ (univ : Set ℝ),
      ContMDiffAt (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (fun p : N × ℝ => (f p.1, p.2)) p :=
    fun p hp => ((hf p.1 hp.1).comp p contMDiffAt_fst).prodMk contMDiffAt_snd
  have hτ : IsSmoothFormOn (I'.prod 𝓘(ℝ)) (V ×ˢ (univ : Set ℝ)) τ :=
    h.pullback (hV.prod isOpen_univ) hF fun p hp => ⟨hVU hp.1, mem_univ _⟩
  refine (timeIntegral_apply h (hVU hy) _).trans ?_
  refine Eq.trans ?_ (timeIntegral_apply hτ hy v).symm
  refine intervalIntegral.integral_congr fun t _ => ?_
  show _ = σ (f y, t) fun i => mfderiv (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
    (fun p : N × ℝ => (f p.1, p.2)) (y, t)
      ((Fin.cons (0, 1) fun i => (v i, 0) : Fin (q + 1) → E' × ℝ) i)
  congr 1
  funext i
  have hd : mfderiv (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun p : N × ℝ => (f p.1, p.2)) (y, t) =
      (show E' × ℝ →L[ℝ] E × ℝ from ((show E' →L[ℝ] E from mfderiv I' I f y).comp
        (ContinuousLinearMap.fst ℝ E' ℝ)).prod (ContinuousLinearMap.snd ℝ E' ℝ)) := by
    refine HasMFDerivAt.mfderiv ?_
    exact (((hf y hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp (y, t)
      (hasMFDerivAt_fst (y, t))).prodMk (hasMFDerivAt_snd (y, t))
  rw [hd]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    show ((0 : E), (1 : ℝ)) = ((show E' →L[ℝ] E from mfderiv I' I f y) 0, (1 : ℝ))
    rw [map_zero]
  · simp only [Fin.cons_succ]
    rfl

end Chart

end Manifold
