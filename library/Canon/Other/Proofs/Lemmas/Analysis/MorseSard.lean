import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The theorem of Morse and Sard for smooth functions

The critical values of a smooth real function on an open subset of a finite-dimensional space form
a null set. Near a point at which the derivatives up to the dimension vanish the function is Hölder
continuous of exponent above the dimension on such points, so their image has Hausdorff dimension
below one; the other critical points lie on hypersurfaces, on which one argues by induction on
the dimension.

## Main result

* `volume_image_critical_eq_zero`: the theorem of Morse and Sard for real functions.
-/

open Set Filter MeasureTheory Metric Module
open scoped Topology NNReal ContDiff

namespace Canon

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor's estimate at a point where the first `m` derivatives vanish: the increment is bounded by
a bound for the derivative of order `m + 1` times the distance to the power `m + 1`. -/
theorem norm_sub_le_of_iteratedFDeriv_eq_zero {f : E → ℝ} {s : Set E} (hs : Convex ℝ s) {m : ℕ}
    (hf : ∀ z ∈ s, ContDiffAt ℝ ∞ f z) {C : ℝ}
    (hC : ∀ z ∈ s, ‖iteratedFDeriv ℝ (m + 1) f z‖ ≤ C) {x : E} (hx : x ∈ s)
    (h0 : ∀ i, 1 ≤ i → i ≤ m → iteratedFDeriv ℝ i f x = 0) {y : E} (hy : y ∈ s) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (m + 1) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
  have key : ∀ d j, j + d = m + 1 → 1 ≤ j → ∀ z ∈ s,
      ‖iteratedFDeriv ℝ j f z‖ ≤ C * ‖z - x‖ ^ d := by
    intro d
    induction d with
    | zero =>
      intro j hj _ z hz
      obtain rfl : j = m + 1 := by omega
      simpa using hC z hz
    | succ d ih =>
      intro j hj h1 z hz
      have hsub : ∀ w ∈ segment ℝ x z, ‖w - x‖ ≤ ‖z - x‖ := fun w hw =>
        norm_sub_le_of_mem_segment hw
      have hseg : segment ℝ x z ⊆ s := hs.segment_subset hx hz
      have hlt : ((j : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j)
      have := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
        (f := iteratedFDeriv ℝ j f) (C := C * ‖z - x‖ ^ d)
        (fun w hw => (hf w (hseg hw)).differentiableAt_iteratedFDeriv (by exact_mod_cast hlt))
        (fun w hw => by
          rw [norm_fderiv_iteratedFDeriv]
          exact (ih (j + 1) (by omega) (by omega) w (hseg hw)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hsub w hw) d) hC0))
        (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
      rw [h0 j h1 (by omega), sub_zero] at this
      rw [pow_succ, ← mul_assoc]
      exact this
  have hsub : ∀ w ∈ segment ℝ x y, ‖w - x‖ ≤ ‖y - x‖ := fun w hw => norm_sub_le_of_mem_segment hw
  have hseg : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (f := f)
    (C := C * ‖y - x‖ ^ m) (fun w hw => (hf w (hseg hw)).differentiableAt (by simp))
    (fun w hw => by
      rw [← norm_iteratedFDeriv_one]
      exact (key m 1 (by omega) le_rfl w (hseg hw)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hsub w hw) m) hC0))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [pow_succ, ← mul_assoc]
  exact this

/-- A set has null image if each of its points has a neighbourhood whose part of the set has. -/
theorem measure_image_eq_zero_of_locally {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] {μ : Measure Y} (f : X → Y) {s : Set X}
    (h : ∀ x ∈ s, ∃ V ∈ 𝓝 x, μ (f '' (s ∩ V)) = 0) : μ (f '' s) = 0 := by
  choose! V hV h0 using h
  obtain ⟨t, hts, htc, hst⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => s ∩ V x) fun x hx => inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hV x hx))
  refine measure_mono_null (image_mono hst) ?_
  rw [image_iUnion₂]
  exact (measure_biUnion_null_iff htc).2 fun x hx => h0 x (hts hx)

variable [FiniteDimensional ℝ E]

/-- The points at which all derivatives up to the dimension vanish have null image. -/
theorem volume_image_flat_eq_zero {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x ∈ U | ∀ i, 1 ≤ i → i ≤ finrank ℝ E → iteratedFDeriv ℝ i f x = 0}) = 0 := by
  refine measure_image_eq_zero_of_locally f fun x hx => ?_
  set n := finrank ℝ E
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx.1)
  refine ⟨closedBall x r, closedBall_mem_nhds x hr, ?_⟩
  have hat : ∀ z ∈ closedBall x r, ContDiffAt ℝ ∞ f z := fun z hz =>
    hf.contDiffAt (hU.mem_nhds (hrU hz))
  have hcont : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (n + 1) f z‖) (closedBall x r) :=
    fun z hz => ((hat z hz).continuousAt_iteratedFDeriv
      (WithTop.coe_le_coe.2 le_top)).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).bddAbove_image hcont
  set S := {x ∈ U | ∀ i, 1 ≤ i → i ≤ n → iteratedFDeriv ℝ i f x = 0} ∩ closedBall x r
  have hH : HolderOnWith C.toNNReal (n + 1) f S := by
    intro a ha b hb
    have h := norm_sub_le_of_iteratedFDeriv_eq_zero (convex_closedBall x r) hat
      (fun z hz => (hC (mem_image_of_mem _ hz)).trans (Real.le_coe_toNNReal C)) ha.2 ha.1.2 hb.2
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_comm a b, dist_comm (f a) (f b), dist_eq_norm, dist_eq_norm]
    push_cast
    rwa [← Nat.cast_add_one, Real.rpow_natCast]
  have hdim : dimH (f '' S) < (1 : ℝ≥0) := by
    refine lt_of_le_of_lt (hH.dimH_image_le (by positivity)) ?_
    refine lt_of_le_of_lt (ENNReal.div_le_div_right
      ((dimH_mono (subset_univ S)).trans (Real.dimH_univ_eq_finrank E).le) _) ?_
    rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp))]
    simpa using ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero
  simpa [← hausdorffMeasure_real] using hausdorffMeasure_of_dimH_lt hdim

/-- The kernel of a non-zero functional together with a vector on which it is one gives coordinates
whose first is the functional. -/
theorem exists_coordinates_of_ne_zero {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ A : E ≃L[ℝ] ℝ × (LinearMap.ker (L : E →ₗ[ℝ] ℝ)),
      (∀ v, (A v).1 = L v) ∧ finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] ℝ)) + 1 = finrank ℝ E := by
  obtain ⟨u, hu⟩ : ∃ u, L u = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! h
      exact hL (ContinuousLinearMap.ext h)
    exact ⟨(L v)⁻¹ • v, by simp [hv]⟩
  let A : E ≃ₗ[ℝ] ℝ × (LinearMap.ker (L : E →ₗ[ℝ] ℝ)) :=
    { toFun := fun v => (L v, ⟨v - L v • u, by simp [LinearMap.mem_ker, hu]⟩)
      invFun := fun p => p.1 • u + p.2
      map_add' := fun v w => by ext <;> simp [add_smul]; abel
      map_smul' := fun a v => by ext <;> simp [smul_sub, mul_smul]
      left_inv := fun v => by simp
      right_inv := fun p => by
        have : L p.2 = 0 := p.2.2
        ext <;> simp [hu, this] }
  refine ⟨A.toContinuousLinearEquiv, fun v => rfl, ?_⟩
  rw [A.finrank_eq, finrank_prod, finrank_self, add_comm]

/-- A point near which a set of critical points lies on a regular hypersurface has a neighbourhood
in which that set has null image, if the theorem holds in one dimension less. -/
theorem exists_nhds_image_null_of_hypersurface {f g : E → ℝ} {U S : Set E} {x : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U)
    (hgx : fderiv ℝ g x ≠ 0) (hS : ∀ y ∈ S, g y = 0 ∧ fderiv ℝ f y = 0)
    (ih : ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      finrank ℝ F + 1 = finrank ℝ E → ∀ {h : F → ℝ} {W : Set F}, IsOpen W → ContDiffOn ℝ ∞ h W →
        volume (h '' {w ∈ W | fderiv ℝ h w = 0}) = 0) :
    ∃ V ∈ 𝓝 x, volume (f '' (S ∩ V)) = 0 := by
  obtain ⟨A, hA1, hrank⟩ := exists_coordinates_of_ne_zero hgx
  let K := LinearMap.ker (fderiv ℝ g x : E →ₗ[ℝ] ℝ)
  let π : E →L[ℝ] K := (ContinuousLinearMap.snd ℝ ℝ K).comp (A : E →L[ℝ] ℝ × K)
  let Φ : E → ℝ × K := fun y => (g y, π y)
  have hgat : ∀ y ∈ U, ContDiffAt ℝ ∞ g y := fun y hy => hg.contDiffAt (hU.mem_nhds hy)
  have hΦat : ∀ y ∈ U, ContDiffAt ℝ ∞ Φ y := fun y hy =>
    (hgat y hy).prodMk π.contDiff.contDiffAt
  have hder : ∀ y ∈ U, HasFDerivAt Φ ((fderiv ℝ g y).prod π) y := fun y hy =>
    ((hgat y hy).differentiableAt (by simp)).hasFDerivAt.prodMk π.hasFDerivAt
  have hA : HasFDerivAt Φ (A : E →L[ℝ] ℝ × K) x := by
    refine (hder x hx).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact Prod.ext (by simpa using (hA1 v).symm) rfl
  let e := (hΦat x hx).toOpenPartialHomeomorph Φ hA (by simp)
  have hxe : x ∈ e.source := (hΦat x hx).mem_toOpenPartialHomeomorph_source hA (by simp)
  have hcd : ContinuousOn (fderiv ℝ Φ) U := fun y hy =>
    ((hΦat y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hO : IsOpen (U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] ℝ × K) → E →L[ℝ] ℝ × K)) :=
    hcd.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  set O := U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] ℝ × K) → E →L[ℝ] ℝ × K)
  refine ⟨e.source ∩ O, (e.open_source.inter hO).mem_nhds ⟨hxe, hx, A, hA.fderiv.symm⟩, ?_⟩
  let W : Set K := {w | ((0 : ℝ), w) ∈ e.target ∧ e.symm (0, w) ∈ O}
  have hW : IsOpen W :=
    (e.isOpen_inter_preimage_symm hO).preimage (continuous_const.prodMk continuous_id)
  let ψ : K → E := fun w => e.symm (0, w)
  have hψ : ∀ w ∈ W, ContDiffAt ℝ ∞ ψ w := fun w hw => by
    obtain ⟨B, hB⟩ := hw.2.2
    have h1 : HasFDerivAt e (B : E →L[ℝ] ℝ × K) (e.symm (0, w)) :=
      hB ▸ ((hΦat _ hw.2.1).differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hw.1 h1 (hΦat _ hw.2.1)).comp w
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have hfψ : ContDiffOn ℝ ∞ (f ∘ ψ) W := fun w hw =>
    ((hf.contDiffAt (hU.mem_nhds hw.2.1)).comp w (hψ w hw)).contDiffWithinAt
  refine measure_mono_null ?_ (ih K hrank hW hfψ)
  rintro _ ⟨y, ⟨hyS, hys, hyO⟩, rfl⟩
  have h0 : e y = (0, π y) := Prod.ext (hS y hyS).1 rfl
  have hψy : ψ (π y) = y := by
    show e.symm (0, π y) = y
    rw [← h0, e.left_inv hys]
  have hyW : π y ∈ W := ⟨h0 ▸ e.map_source hys, by rwa [← h0, e.left_inv hys]⟩
  refine ⟨π y, ⟨hyW, ?_⟩, congrArg f hψy⟩
  have hfd : DifferentiableAt ℝ f (ψ (π y)) := by
    rw [hψy]
    exact (hf.contDiffAt (hU.mem_nhds hyO.1)).differentiableAt (by simp)
  rw [fderiv_comp _ hfd ((hψ _ hyW).differentiableAt (by simp)), hψy, (hS y hyS).2,
    ContinuousLinearMap.zero_comp]

/-- Morse–Sard: the critical values of a smooth real function on an open subset of a
finite-dimensional space form a null set. -/
theorem volume_image_critical_eq_zero {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : volume (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 := by
  induction hn : finrank ℝ E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst hn
    set n := finrank ℝ E
    have hsub : {x ∈ U | fderiv ℝ f x = 0} ⊆
        {x ∈ U | ∀ i, 1 ≤ i → i ≤ n → iteratedFDeriv ℝ i f x = 0} ∪
        ⋃ k ∈ Finset.range n, {x ∈ U | fderiv ℝ f x = 0 ∧
          iteratedFDeriv ℝ k f x = 0 ∧ iteratedFDeriv ℝ (k + 1) f x ≠ 0} := by
      classical
      rintro x ⟨hxU, hx⟩
      by_cases h : ∀ i, 1 ≤ i → i ≤ n → iteratedFDeriv ℝ i f x = 0
      · exact Or.inl ⟨hxU, h⟩
      · push Not at h
        obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
        have hk1 : Nat.find h ≠ 1 := fun he => by
          rw [he, ← norm_ne_zero_iff, norm_iteratedFDeriv_one, hx, norm_zero] at h3
          exact h3 rfl
        refine Or.inr (mem_iUnion₂.2 ⟨Nat.find h - 1, Finset.mem_range.2 (by omega), hxU, hx, ?_,
          by rwa [Nat.sub_add_cancel h1]⟩)
        by_contra h0
        exact Nat.find_min h (m := Nat.find h - 1) (by omega) ⟨by omega, by omega, h0⟩
    refine measure_mono_null (image_mono hsub) ?_
    rw [image_union, measure_union_null_iff, image_iUnion₂]
    simp_rw [measure_iUnion_null_iff]
    refine ⟨volume_image_flat_eq_zero hU hf, fun k _ =>
      measure_image_eq_zero_of_locally f fun x hx => ?_⟩
    obtain ⟨hxU, -, -, hk⟩ := hx
    obtain ⟨v, hv⟩ : ∃ v, iteratedFDeriv ℝ (k + 1) f x v ≠ 0 := by
      by_contra! h
      exact hk (ContinuousMultilinearMap.ext h)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail v)
    have hlt : ((k : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)
    refine exists_nhds_image_null_of_hypersurface hU hf
      (g := fun z => ev (iteratedFDeriv ℝ k f z))
      (fun z hz => (ev.contDiff.contDiffAt.comp z
        ((hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right (m := ∞)
          (by exact_mod_cast le_top))).contDiffWithinAt)
      hxU ?_ (fun y hy => ⟨by simp [hy.2.2.1], hy.2.1⟩)
      fun F _ _ _ hF _ _ hW hh => ih _ (by omega) hW hh rfl
    intro h0
    have hd := (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt_iteratedFDeriv
      (m := k) (by exact_mod_cast hlt)
    have := DFunLike.congr_fun h0 (v 0)
    rw [show fderiv ℝ (fun z => ev (iteratedFDeriv ℝ k f z)) x = _ from
      (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv] at this
    exact hv (by simpa [ev, iteratedFDeriv_succ_apply_left] using this)

end Canon
