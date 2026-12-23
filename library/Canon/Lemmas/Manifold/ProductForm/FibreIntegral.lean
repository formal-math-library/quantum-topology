/-
Integration of forms on a product along the second factor.
-/
import Canon.Lemmas.Manifold.ProductForm.Slice
import Canon.Lemmas.Manifold.ProductForm.WedgeInsert
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Integration along a compact factor

A smooth form `Θ` of degree `q + dim N` on `M × N`, with `N` compact and oriented, has a fibre
integral, a smooth form of degree `q` on `M` whose value on vectors `u` is the integral over `N` of
the slice of `Θ` with `u` put first.  Against the pull-back of forms from `M` it represents the
integral over the product.

## Main results

* `Manifold.fibreIntegral_apply`, `Manifold.isSmoothForm_fibreIntegral`.
* `Manifold.integral_fst_wedge_eq_fibreIntegral`: `∫_{M × N} π₁*β ∧ Θ = ∫_M β ∧ γ` for the fibre
  integral `γ` of `Θ`.
* `Manifold.exists_integral_fst_wedge_eq`: there is such a smooth `γ`.
-/

open Module Set Function MeasureTheory Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology Convolution

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open WedgeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] {m q : ℕ}

open Classical in
/-- The integrand of the fibre integral in the chart at `c` of the second factor. -/
def fibreTerm (o : Orientation J N) (Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ)
    (h : q + finrank ℝ F = m) (c : N) (x : M) (z : F) : E [⋀^Fin q]→L[ℝ] ℝ :=
  if z ∈ (extChartAt J c).target then
    ((chartPartition J N).1 c ((extChartAt J c).symm z) *
        frameSign (o.toFun ((extChartAt J c).symm z))
          (chartFrame J c ((extChartAt J c).symm z))) •
      (show E [⋀^Fin q]→L[ℝ] ℝ from
        sliceLeft Θ h ((extChartAt J c).symm z) (chartFrame J c ((extChartAt J c).symm z)) x)
  else 0

/-- The integral along the second factor of a form on a product. -/
def fibreIntegral (o : Orientation J N)
    (Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ) (h : q + finrank ℝ F = m) :
    (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin q]→L[ℝ] ℝ from
    ∑ c ∈ (finite_partition_ne_zero (chartPartition J N).1.toPartitionOfUnity).toFinset,
      ∫ z, fibreTerm o Θ h c x z ∂(finBasis ℝ F).addHaar

open Classical in
/-- The integrand read in a chart of the first factor. -/
def fibreTermInChart (o : Orientation J N)
    (Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ) (h : q + finrank ℝ F = m)
    (x₀ : M) (c : N) (ζ : E) (z : F) : E [⋀^Fin q]→L[ℝ] ℝ :=
  if z ∈ (extChartAt J c).target then
    ((chartPartition J N).1 c ((extChartAt J c).symm z) *
        frameSign (o.toFun ((extChartAt J c).symm z))
          (chartFrame J c ((extChartAt J c).symm z))) •
      insertSlots (ContinuousLinearMap.inl ℝ E F) (appendSlots h)
        (ContinuousLinearMap.inr ℝ E F ∘ finBasis ℝ F)
        (formInChartB (I.prod J) (x₀, c) Θ (ζ, z))
  else 0

variable {Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace F] [BorelSpace F]
  [J.Boundaryless] in
/-- The integrand in a chart is that of the fibre integral with the vectors moved. -/
theorem fibreTermInChart_eq (o : Orientation J N) (h : q + finrank ℝ F = m) (x₀ : M) (c : N)
    {ζ : E} (hζ : ζ ∈ (extChartAt I x₀).target) (z : F) :
    fibreTermInChart o Θ h x₀ c ζ z =
      (fibreTerm o Θ h c ((extChartAt I x₀).symm ζ) z).compContinuousLinearMap
        (tangentCoordChange I x₀ ((extChartAt I x₀).symm ζ) ((extChartAt I x₀).symm ζ)) := by
  by_cases hz : z ∈ (extChartAt J c).target
  · rw [fibreTermInChart, fibreTerm, if_pos hz, if_pos hz]
    have hy := (extChartAt J c).map_target hz
    have hs := formInChartB_sliceLeft (Θ := Θ) (c := x₀) h (fun b => finBasis ℝ F b) hζ hy
    rw [(extChartAt J c).right_inv hz] at hs
    ext u
    simp only [ContinuousAlternatingMap.smul_apply, compContinuousLinearMap_apply]
    exact congrArg _ (congrArg (fun T : E [⋀^Fin q]→L[ℝ] ℝ => T u) hs).symm
  · rw [fibreTermInChart, fibreTerm, if_neg hz, if_neg hz]
    ext u
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F] in
/-- **The integrand in a chart is a smooth family of compact support.** -/
theorem contDiffOn_fibreTermInChart (hΘ : IsSmoothForm (I.prod J) Θ) (o : Orientation J N)
    (h : q + finrank ℝ F = m) (x₀ : M) (c : N) :
    IsCompact ((extChartAt J c) '' tsupport ((chartPartition J N).1 c)) ∧
      (∀ ζ z, z ∉ (extChartAt J c) '' tsupport ((chartPartition J N).1 c) →
        fibreTermInChart o Θ h x₀ c ζ z = 0) ∧
      ContDiffOn ℝ ∞ (fun p : E × F => fibreTermInChart o Θ h x₀ c p.1 p.2)
        ((extChartAt I x₀).target ×ˢ univ) := by
  set e := extChartAt J c
  set ρ := (chartPartition J N).1
  have hsub : tsupport (ρ c) ⊆ e.source := chartPartition_isSubordinate J c
  have hK : IsCompact (e '' tsupport (ρ c)) := ((isClosed_tsupport _).isCompact).image_of_continuousOn
    ((continuousOn_extChartAt c).mono hsub)
  have hzero : ∀ ζ z, z ∉ e '' tsupport (ρ c) → fibreTermInChart o Θ h x₀ c ζ z = 0 := by
    intro ζ z hz
    by_cases ht : z ∈ e.target
    · rw [fibreTermInChart, if_pos ht, image_eq_zero_of_notMem_tsupport
        (f := ρ c) fun hy => hz ⟨_, hy, e.right_inv ht⟩, zero_mul, zero_smul]
    · rw [fibreTermInChart, if_neg ht]
  refine ⟨hK, hzero, fun p hp => ?_⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hz : p.2 ∈ e.target
  swap
  · have hout : p.2 ∉ e '' tsupport (ρ c) := by
      rintro ⟨y, hy, he⟩
      exact hz (he ▸ e.map_source (hsub hy))
    refine (contDiffAt_const (c := (0 : E [⋀^Fin q]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds hout)] with r hr
    exact hzero r.1 r.2 hr
  have hto : IsOpen e.target := isOpen_extChartAt_target c
  have hcs : ContinuousAt e.symm p.2 := (continuousOn_extChartAt_symm c).continuousAt (hto.mem_nhds hz)
  have hsign : ∀ᶠ r : E × F in 𝓝 p,
      frameSign (o.toFun (e.symm r.2)) (chartFrame J c (e.symm r.2)) =
        frameSign (o.toFun (e.symm p.2)) (chartFrame J c (e.symm p.2)) :=
    continuous_snd.continuousAt.eventually
      (hcs.eventually (frameSign_chartFrame_eventuallyEq J o (e.map_target hz)))
  have hρ : ContDiffOn ℝ ∞ (fun z => ρ c (e.symm z)) e.target :=
    contMDiffOn_iff_contDiffOn.1
      ((ρ c).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  have hprod : ContDiffOn ℝ ∞ (formInChartB (I.prod J) (x₀, c) Θ)
      ((extChartAt I x₀).target ×ˢ e.target) := by
    have h := hΘ (x₀, c)
    rwa [extChartAt_prod, PartialEquiv.prod_target] at h
  have hnhds : (extChartAt I x₀).target ×ˢ e.target ∈ 𝓝 p :=
    ((isOpen_extChartAt_target x₀).prod hto).mem_nhds ⟨hp.1, hz⟩
  have hmain : ContDiffAt ℝ ∞ (fun r : E × F =>
      (ρ c (e.symm r.2) * frameSign (o.toFun (e.symm p.2)) (chartFrame J c (e.symm p.2))) •
        insertSlots (ContinuousLinearMap.inl ℝ E F) (appendSlots h)
          (ContinuousLinearMap.inr ℝ E F ∘ finBasis ℝ F)
          (formInChartB (I.prod J) (x₀, c) Θ r)) p :=
    ((((hρ.contDiffAt (hto.mem_nhds hz)).comp p contDiffAt_snd).mul contDiffAt_const)).smul
      ((ContinuousLinearMap.contDiff _).contDiffAt.comp p (hprod.contDiffAt hnhds))
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hsign, hnhds] with r hr hrt
  rw [fibreTermInChart, if_pos hrt.2, hr]

/-- The integrand of the fibre integral is integrable. -/
theorem integrable_fibreTerm (hΘ : IsSmoothForm (I.prod J) Θ) (o : Orientation J N)
    (h : q + finrank ℝ F = m) (c : N) (x : M) :
    Integrable (fibreTerm o Θ h c x) (finBasis ℝ F).addHaar := by
  obtain ⟨hK, hzero, hsm⟩ := contDiffOn_fibreTermInChart hΘ o h x c
  set ζ := extChartAt I x x
  have hζ : ζ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have heq : fibreTerm o Θ h c x = fibreTermInChart o Θ h x c ζ := by
    funext z
    rw [fibreTermInChart_eq o h x c hζ, (extChartAt I x).left_inv (mem_extChartAt_source x)]
    ext u
    rw [compContinuousLinearMap_apply]
    exact congrArg _ (funext fun i =>
      (tangentCoordChange_self (I := I) (v := u i) (mem_extChartAt_source x)).symm)
  rw [heq]
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK (hzero ζ))
  exact hsm.continuousOn.comp_continuous (Continuous.prodMk_right ζ) fun z => ⟨hζ, mem_univ z⟩

/-- **The values of the fibre integral.** -/
theorem fibreIntegral_apply (hΘ : IsSmoothForm (I.prod J) Θ) (o : Orientation J N)
    (h : q + finrank ℝ F = m) (x : M) (u : Fin q → TangentSpace I x) :
    fibreIntegral o Θ h x u = integral J o (sliceRight Θ h x u) := by
  rw [integral_eq_sum_chartTerm]
  show (∑ c ∈ _, ∫ z, fibreTerm o Θ h c x z ∂_ : E [⋀^Fin q]→L[ℝ] ℝ) (show Fin q → E from u) = _
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ContinuousAlternatingMap.apply_apply, ← (ContinuousAlternatingMap.apply ℝ E ℝ
    (show Fin q → E from u)).integral_comp_comm (integrable_fibreTerm hΘ o h c x),
    ← integral_indicator (measurableSet_extChartAt_target J c)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (extChartAt J c).target
  · simp only [fibreTerm, if_pos hz, indicator_of_mem hz]
    exact congrArg (fun t : ℝ => _ * t)
      ((sliceLeft_apply h x _ u _).trans (sliceRight_apply h x _ u _).symm)
  · simp only [fibreTerm, if_neg hz, indicator_of_notMem hz]
    rfl

/-- **The fibre integral is smooth.** -/
theorem isSmoothForm_fibreIntegral (hΘ : IsSmoothForm (I.prod J) Θ) (o : Orientation J N)
    (h : q + finrank ℝ F = m) : IsSmoothForm I (fibreIntegral o Θ h) := by
  intro x₀
  have hc : ∀ c, ContDiffOn ℝ ∞ (fun ζ => ∫ z, fibreTermInChart o Θ h x₀ c ζ z
      ∂(finBasis ℝ F).addHaar) (extChartAt I x₀).target := by
    intro c
    obtain ⟨hK, hzero, hsm⟩ := contDiffOn_fibreTermInChart hΘ o h x₀ c
    have hneg : ContDiffOn ℝ ∞ (↿fun ζ z => fibreTermInChart o Θ h x₀ c ζ (-z))
        ((extChartAt I x₀).target ×ˢ univ) :=
      hsm.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun r hr => ⟨hr.1, mem_univ _⟩
    have hconv := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (n := ⊤)
      (μ := (finBasis ℝ F).addHaar) (f := fun _ : F => (1 : ℝ))
      (ContinuousLinearMap.lsmul ℝ ℝ) (isOpen_extChartAt_target x₀) (hK.neg)
      (fun ζ z _ hz => hzero ζ (-z) fun h => hz (by simpa using h))
      (locallyIntegrable_const (1 : ℝ)) hneg
    refine (hconv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun ζ hζ => ⟨hζ, mem_univ (0 : F)⟩).congr fun ζ _ => ?_
    simp [convolution_def]
  refine (ContDiffOn.sum (s := (finite_partition_ne_zero
    (chartPartition J N).1.toPartitionOfUnity).toFinset) fun c _ => hc c).congr fun ζ hζ => ?_
  set p := (extChartAt I x₀).symm ζ
  set T : (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (tangentCoordChange I x₀ p p)
  show T (∑ c ∈ _, ∫ z, fibreTerm o Θ h c p z ∂_) = _
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← T.integral_comp_comm (integrable_fibreTerm hΘ o h c p)]
  exact integral_congr_ae (Eventually.of_forall fun z => (fibreTermInChart_eq o h x₀ c hζ z).symm)

omit [J.Boundaryless] in
/-- The integral of a linear combination of smooth forms of top degree. -/
theorem integral_sum_smul {ι : Type*} (o : Orientation J N) (s : Finset ι) (a : ι → ℝ)
    (β : ι → (y : N) → TangentSpace J y [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ)
    (hβ : ∀ i, IsSmoothForm J (β i)) :
    IsSmoothForm J (fun y => ∑ i ∈ s, a i • β i y) ∧
      integral J o (fun y => ∑ i ∈ s, a i • β i y) = ∑ i ∈ s, a i * integral J o (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨isSmoothForm_zero, ?_⟩
    rw [integral_eq_sum_chartTerm]
    exact Finset.sum_eq_zero fun c _ => setIntegral_eq_zero_of_forall_eq_zero fun z _ =>
      (congrArg (_ • ·) (rfl : _ = (0 : ℝ))).trans (smul_zero _)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : IsSmoothForm J (a i • β i) := (hβ i).const_smul (a i)
    refine ⟨h1.add ih.1, ?_⟩
    refine (integral_add_of_continuousInCharts J o (h1.continuousInCharts J)
      (ih.1.continuousInCharts J) rfl).trans ?_
    rw [ih.2]
    exact congrArg (· + _) (integral_smul_top o rfl (a i) (β i))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [J.Boundaryless] in
/-- The fibre integral vanishes over a point over which the form does. -/
theorem fibreIntegral_eq_zero (o : Orientation J N) (h : q + finrank ℝ F = m) {x : M}
    (h0 : ∀ y, Θ (x, y) = 0) : fibreIntegral o Θ h x = 0 := by
  show (∑ c ∈ _, ∫ z, fibreTerm o Θ h c x z ∂_ : E [⋀^Fin q]→L[ℝ] ℝ) = 0
  refine Finset.sum_eq_zero fun c _ => integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  rw [fibreTerm]
  split_ifs with hz
  · refine smul_eq_zero_of_right _ ?_
    show insertSlots _ _ _ (show (E × F) [⋀^Fin m]→L[ℝ] ℝ from Θ (x, _)) = 0
    rw [h0]
    exact _root_.map_zero _
  · rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- **The fibre integral commutes with pull-backs along maps of the base.** -/
theorem fibreIntegral_pullback_prodMap {f : M' → M} (hf : ContMDiff I' I ∞ f)
    (hΘ : IsSmoothForm (I.prod J) Θ) (o : Orientation J N) (h : q + finrank ℝ F = m) :
    fibreIntegral o (pullback (I'.prod J) (I.prod J) (Prod.map f id) Θ) h =
      pullback I' I f (fibreIntegral o Θ h) := by
  funext x
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [pullback_apply, fibreIntegral_apply hΘ o h,
    fibreIntegral_apply (hΘ.pullback (hf.prodMap contMDiff_id)) o h]
  refine congrArg (integral J o) (funext fun y => ContinuousAlternatingMap.ext fun w => ?_)
  rw [sliceRight_apply, sliceRight_apply, pullback_apply]
  refine congrArg (Θ (f x, y)) (funext fun i => ?_)
  rw [mfderiv_prodMap (hf.mdifferentiable (by simp) x) mdifferentiableAt_id, mfderiv_id]
  simp only [elimVectors]
  rcases (appendSlots h).symm i with b | b
  · exact Prod.ext rfl rfl
  · exact Prod.ext ((mfderiv I' I f x).map_zero) rfl

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]

/-- **Integration along the second factor**: against a pull-back from the first factor the integral
over the product is that of the fibre integral. -/
theorem integral_fst_wedge_eq_fibreIntegral (oM : Orientation I M) (oN : Orientation J N) {p : ℕ}
    (hp : p + q = finrank ℝ E) (h : q + finrank ℝ F = m) (hΘ : IsSmoothForm (I.prod J) Θ)
    {β : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm I β) :
    integral (I.prod J) (oM.prod oN) (wedgeForms (pullback (I.prod J) I Prod.fst β) Θ) =
      integral I oM (wedgeForms β (fibreIntegral oN Θ h)) := by
  subst h
  have hmdim : p + (q + finrank ℝ F) = finrank ℝ (E × F) := by rw [finrank_prod, ← hp]; omega
  set cf : ∀ x : M, (Fin (p + q) → TangentSpace I x) → Equiv.Perm (Fin (p + q)) → ℝ :=
    fun x v σ => ((p.factorial : ℝ) * q.factorial)⁻¹ *
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * β x ((v ∘ ⇑σ) ∘ Fin.castAdd q)
  refine integral_prod_eq_integral_integral oM oN hp rfl hmdim
    ((isSmoothForm_wedgeForms (hβ.pullback contMDiff_fst) hΘ).continuousInCharts (I.prod J))
    (β := fun x v y => ∑ σ : Equiv.Perm (Fin (p + q)),
      cf x (fun i => v (Fin.cast hp i)) σ •
        sliceRight Θ rfl x (((fun i => v (Fin.cast hp i)) ∘ ⇑σ) ∘ Fin.natAdd p) y)
    (fun x y v w => ?_) fun x v => ?_
  · set v' : Fin (p + q) → TangentSpace I x := fun i => v (Fin.cast hp i)
    rw [concatFrame_eq_elimVectors v w (Nat.add_assoc p q (finrank ℝ F)) hp rfl hmdim]
    set a : (E × F) [⋀^Fin p]→L[ℝ] ℝ :=
      (show E [⋀^Fin p]→L[ℝ] ℝ from β x).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F)
    set b : (E × F) [⋀^Fin (q + finrank ℝ F)]→L[ℝ] ℝ := Θ (x, y)
    set vv : Fin (p + q) → E := v'
    set ww : Fin (finrank ℝ F) → F := fun i => w (Fin.cast rfl i)
    have hfst : (show (E × F) [⋀^Fin p]→L[ℝ] ℝ from
        pullback (I.prod J) I Prod.fst β (x, y)) = a := by
      ext u
      refine (pullback_apply (I := I.prod J) (I' := I) Prod.fst β (x, y) u).trans ?_
      rw [mfderiv_fst]
      rfl
    show wedgeAt (show (E × F) [⋀^Fin p]→L[ℝ] ℝ from
        pullback (I.prod J) I Prod.fst β (x, y)) b
      (Sum.elim (fun i => ((vv i, 0) : E × F)) (fun i => ((0, ww i) : E × F)) ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_assoc p q _))).symm) = _
    rw [hfst]
    refine (wedgeAt_append_of_kills a b _ (fun u i j hu => (β x).toAlternatingMap.map_coord_zero i
      (show (u i).1 = 0 by rw [hu])) _).trans ?_
    have hnat := congrArg (fun T : E [⋀^Fin (p + q)]→L[ℝ] ℝ => T vv)
      (wedgeAt_compContinuousLinearMap a
        (insertSlots (ContinuousLinearMap.id ℝ (E × F)) (appendSlots rfl)
          (fun i => ((0, ww i) : E × F)) b) (ContinuousLinearMap.inl ℝ E F))
    simp only [compContinuousLinearMap_apply] at hnat
    refine Eq.trans ?_
      (show wedgeAt (show E [⋀^Fin p]→L[ℝ] ℝ from β x)
        (show E [⋀^Fin q]→L[ℝ] ℝ from sliceLeft Θ rfl y (fun i => w (Fin.cast rfl i)) x) vv = _
        from ?_)
    · exact hnat.symm
    · rw [wedgeAt_apply, smul_eq_mul, ContinuousAlternatingMap.sum_apply, altSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      erw [sliceLeft_apply, sliceRight_apply]
      simp only [cf]
      ring_nf
      rfl
  · set v' : Fin (p + q) → TangentSpace I x := fun i => v (Fin.cast hp i)
    rw [(integral_sum_smul oN Finset.univ (cf x v') _
      fun σ => isSmoothForm_sliceRight hΘ rfl x _).2]
    show wedgeAt (show E [⋀^Fin p]→L[ℝ] ℝ from β x)
      (show E [⋀^Fin q]→L[ℝ] ℝ from fibreIntegral oN Θ rfl x) (show Fin (p + q) → E from v') = _
    rw [wedgeAt_apply, smul_eq_mul, altSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← fibreIntegral_apply hΘ oN rfl x]
    simp only [cf]
    ring_nf
    rfl

/-- **Integration along the second factor represents the integral against pull-backs from the
first.** -/
theorem exists_integral_fst_wedge_eq (oM : Orientation I M) (oN : Orientation J N) {p : ℕ}
    (hp : p + q = finrank ℝ E) (h : q + finrank ℝ F = m) (hΘ : IsSmoothForm (I.prod J) Θ) :
    ∃ γ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I γ ∧
      ∀ β : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ, IsSmoothForm I β →
        integral (I.prod J) (oM.prod oN)
            (wedgeForms (pullback (I.prod J) I Prod.fst β) Θ) =
          integral I oM (wedgeForms β γ) :=
  ⟨fibreIntegral oN Θ h, isSmoothForm_fibreIntegral hΘ oN h,
    fun _ hβ => integral_fst_wedge_eq_fibreIntegral oM oN hp h hΘ hβ⟩

end Manifold
