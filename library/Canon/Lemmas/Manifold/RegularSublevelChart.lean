/-
Charts of a domain of a vector space at points near which it is cut out by a regular inequality.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.DomainChart
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Domains cut out by regular inequalities

A subset of an `n`-dimensional vector space that near each of its points is the whole space or
the set `0 ≤ F` of a smooth function with nonzero differential is a smooth domain modelled on the
half-space of `ℝⁿ`.

## Main results

* `Manifold.DomainChart.exists_of_regular`, `Manifold.DomainChart.exists_of_mem_interior`: the
  charts.
* `Manifold.DomainChart.contMDiffWithinAt_of_comp_val`: smoothness within a set of maps into such
  a domain.
* `Manifold.DomainChart.bijective_mfderiv_val`: the inclusion has bijective differential.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.DomainChart

variable {n : ℕ} [NeZero n] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {K : Set V}

/-- A chart at a point near which `K` is the set `0 ≤ F` of a function with nonzero
differential there, of value `0`. -/
theorem exists_of_regular (hV : finrank ℝ V = n) {x : V} {O : Set V} (hO : IsOpen O)
    (hxO : x ∈ O) {F : V → ℝ} (hF : ContDiffOn ℝ ∞ F O)
    (hdF : fderiv ℝ F x ≠ 0) (hK : ∀ y ∈ O, y ∈ K ↔ 0 ≤ F y) :
    ∃ c : DomainChart (𝓡∂ n) K, x ∈ c.source := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let L₀ : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (hV.trans finrank_euclideanSpace_fin.symm)
  set D := fderiv ℝ F x with hD
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra h
    push Not at h
    exact hdF (ContinuousLinearMap.ext h)
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with he₀
  -- coordinates in which `v` is the first basis vector
  obtain ⟨L, hL⟩ : ∃ L : V ≃L[ℝ] EuclideanSpace ℝ (Fin n), L v = e₀ := by
    have h1 : L₀ v ≠ 0 := fun h => hv (by rw [L₀.map_eq_zero_iff.1 h, map_zero])
    have h2 : e₀ ≠ 0 := fun h => by
      simpa [he₀] using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z 0) h
    obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) h1 h2
    exact ⟨L₀.trans A, hA⟩
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  -- replace the first coordinate by `F`
  set G : V → EuclideanSpace ℝ (Fin n) := fun y => L (y - x) + (F y - P (L (y - x))) • e₀
  set A₀ : V →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (L : V →L[ℝ] EuclideanSpace ℝ (Fin n)) +
      (D - P.comp (L : V →L[ℝ] EuclideanSpace ℝ (Fin n))).smulRight e₀ with hA₀
  have hGd : HasFDerivAt G A₀ x := by
    have h1 : HasFDerivAt (fun y => L (y - x)) (L : V →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
      exact L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    have h2 : HasFDerivAt F D x :=
      ((hF.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y => P (L (y - x)))
        (P.comp (L : V →L[ℝ] EuclideanSpace ℝ (Fin n))) x := P.hasFDerivAt.comp x h1
    exact h1.add ((h2.sub h3).smul_const e₀)
  have hP : P e₀ = 1 := by simp [P, e₀]
  have hA₀i : Function.Injective A₀ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : L y + (D y - P (L y)) • e₀ = 0 := hy
    have h2 := congrArg P h1
    rw [map_add, map_smul, hP, smul_eq_mul, mul_one, map_zero, add_sub_cancel] at h2
    -- so `L y` is a multiple of `e₀`, and `y` one of `v`
    have h3 : L y = (P (L y)) • L v := by
      rw [h2, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
      rw [hL]
      exact h1
    rw [← map_smul] at h3
    have h4 := L.injective h3
    have h5 : P (L y) = 0 := by
      have h6 := h2
      rw [h4, map_smul, smul_eq_mul, mul_eq_zero] at h6
      exact h6.resolve_right hv
    rw [h4, h5, zero_smul]
  let A : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (A₀ : V →ₗ[ℝ] _) hA₀i
      (hV.trans finrank_euclideanSpace_fin.symm)).toContinuousLinearEquiv
  have hA : (A : V →L[ℝ] EuclideanSpace ℝ (Fin n)) = A₀ := by
    ext y
    rfl
  have hG : ContDiffOn ℝ ∞ G O := by
    have h1 : ContDiff ℝ ∞ fun y => L (y - x) := L.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.contDiffOn.add ((hF.sub (P.contDiff.comp h1).contDiffOn).smul contDiffOn_const)
  obtain ⟨Γ, hxΓ, hΓO, hΓG, hΓ, hΓs⟩ :=
    exists_openPartialHomeomorph_contDiffOn hO hxO hG (A := A) (hA ▸ hGd)
  have hG0 : ∀ y, G y 0 = F y := fun y => by
    have h : P (G y) = F y := by
      simp only [G, map_add, map_smul, hP, smul_eq_mul, mul_one, add_sub_cancel]
    exact h
  refine ⟨⟨Γ.source, Γ.target, Γ, Γ.symm, Γ.open_source, Γ.open_target, hΓ, hΓs,
    fun y hy => ⟨Γ.map_source hy.2, ?_⟩, fun z hz => ⟨?_, Γ.map_target hz.1⟩,
    fun y hy => Γ.left_inv hy.2, fun z hz => Γ.right_inv hz.1⟩, hxΓ⟩
  · rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, hΓG, hG0]
    exact (hK y (hΓO hy.2)).1 hy.1
  · have h1 : 0 ≤ (Γ (Γ.symm z)) 0 := by
      rw [Γ.right_inv hz.1]
      have := hz.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    rw [hΓG, hG0] at h1
    exact (hK _ (hΓO (Γ.map_target hz.1))).2 h1

/-- A chart at an interior point. -/
theorem exists_of_mem_interior (hV : finrank ℝ V = n) {x : V} (hx : x ∈ interior K) :
    ∃ c : DomainChart (𝓡∂ n) K, x ∈ c.source := by
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (hV.trans finrank_euclideanSpace_fin.symm)
  set b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 - L x with hb
  set U : Set V := interior K ∩ {y | 0 < (L y + b) 0}
  have hc : Continuous fun y => (L y + b) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.comp
      (L.continuous.add continuous_const)
  have hU : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hc)
  refine ⟨⟨U, (fun z => L.symm (z - b)) ⁻¹' U, fun y => L y + b, fun z => L.symm (z - b), hU,
    hU.preimage (L.symm.continuous.comp (continuous_id.sub continuous_const)),
    (L.contDiff.add contDiff_const).contDiffOn,
    (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn,
    fun y hy => ⟨?_, ?_⟩, fun z hz => ⟨interior_subset hz.1.1, hz.1⟩,
    fun y _ => ?_, fun z _ => ?_⟩, hx, ?_⟩
  · show L.symm (L y + b - b) ∈ U
    rw [add_sub_cancel_right, L.symm_apply_apply]
    exact hy.2
  · rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (show 0 < (L y + b) 0 from hy.2.2)
  · rw [add_sub_cancel_right, L.symm_apply_apply]
  · rw [L.apply_symm_apply, sub_add_cancel]
  · show 0 < (L x + b) 0
    simp [hb]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} (h : ∀ x : K, ∃ c : DomainChart I K, (x : V) ∈ c.source)

omit [FiniteDimensional ℝ V] in
/-- A map into `K` is smooth within a set at a point as soon as it is so as a map into the
space. -/
theorem contMDiffWithinAt_of_comp_val {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {X : Type}
    [TopologicalSpace X] [ChartedSpace H' X] (f : X → K) (s : Set X) (x : X)
    (hf : ContMDiffWithinAt J 𝓘(ℝ, V) ∞ ((Subtype.val : K → V) ∘ f) s x) :
    letI := chartedSpace h
    ContMDiffWithinAt J I ∞ f s x := by
  let _ := chartedSpace h
  rw [contMDiffWithinAt_iff_target]
  have hc : ContinuousWithinAt f s x :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hf.continuousWithinAt
  refine ⟨hc, ?_⟩
  set c := (h (f x)).choose
  have hxs : (f x : V) ∈ c.source := (h (f x)).choose_spec
  have hs : ∀ᶠ y in 𝓝[s] x, (f y : V) ∈ c.source :=
    hf.continuousWithinAt.eventually (c.isOpen_source.mem_nhds hxs)
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ c.coord (f x : V) :=
    (c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hxs)).contMDiffAt
  refine (h2.comp_contMDiffWithinAt x hf).congr_of_eventuallyEq ?_ (c.chart_apply (f x) hxs)
  filter_upwards [hs] with y hy
  exact c.chart_apply (f x) hy

/-- The inclusion of a domain of full dimension has bijective differential. -/
theorem bijective_mfderiv_val [FiniteDimensional ℝ E] (hE : finrank ℝ E = finrank ℝ V) (x : K) :
    letI := chartedSpace h
    Function.Bijective (mfderiv I 𝓘(ℝ, V) (Subtype.val : K → V) x) := by
  let _ := chartedSpace h
  have hi := injective_mfderiv_val h x
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv I 𝓘(ℝ, V) (Subtype.val : K → V) x).toLinearMap) hE).1 hi⟩

end Manifold.DomainChart

end
