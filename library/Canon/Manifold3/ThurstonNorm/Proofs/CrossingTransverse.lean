/-
A value at which two forward maps to the circle are transverse, boundary included.
-/
import Canon.Lemmas.CircleFibration.PeriodicLift
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.RegularCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A transverse pair of levels

By the theorem of Morse and Sard on a level, and on the level in the boundary, almost every value
of one map to the circle is regular for its restriction to a regular level of another, so that
the two levels cross transversally, boundary included.

## Main results

* `Canon.volume_image_critical_boundaryLevel_eq_zero`
* `Circle.exists_transverse_value`
-/

open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {U V : Set M} {b q : M → ℝ}

/-- The values at the boundary points of a level, regular on the boundary, at which the
differential of a function vanishes along the level in the boundary form a null set. -/
theorem volume_image_critical_boundaryLevel_eq_zero [SecondCountableTopology M] (hU : IsOpen U)
    (hq : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ q U) (hV : IsOpen V)
    (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V) :
    volume (q '' {x | x ∈ U ∧ x ∈ V ∧ b x = 0 ∧ x ∈ (𝓡∂ 3).boundary M ∧
      (∃ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x w ≠ (0 : ℝ)) ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x v = (0 : ℝ) →
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) q x v = (0 : ℝ)}) = 0 := by
  refine measure_image_eq_zero_of_locally q fun z hz => ?_
  obtain ⟨hzU, hzV, hbz, hzb, ⟨w, hw0, hw⟩, -⟩ := hz
  obtain ⟨e, he, hze, hsub, heq⟩ := exists_levelChart hV hb hzV ⟨w, fun _ => hw0, hw⟩
  refine ⟨e.source, e.open_source.mem_nhds hze, ?_⟩
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[0, u 0, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }
  have hP : ∀ u, P u ∈ upperHalf := fun u => by simp [P, upperHalf]
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' U)
  have hW : IsOpen W := (e.isOpen_inter_preimage_symm hU).preimage (𝓡∂ 3).continuous_symm
  let φ : EuclideanSpace ℝ (Fin 2) → M := (e.symm ∘ (𝓡∂ 3).symm) ∘ P
  set O := P ⁻¹' W
  have hO : IsOpen O := hW.preimage P.continuous
  have hφ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) ∞ φ O :=
    (contMDiffOn_chart_symm_model he).comp P.contDiff.contMDiff.contMDiffOn
      fun u hu => ⟨hu.1, hP u⟩
  have hg : ContDiffOn ℝ ∞ (q ∘ φ) O := (hq.comp hφ fun u hu => hu.2).contDiffOn
  refine measure_mono_null ?_ (volume_image_critical_eq_zero hO hg)
  rintro _ ⟨x, ⟨⟨hxU, hxV, hbx, hxb, -, hx0⟩, hxe⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), P u = (e x).val := ⟨!₂[(e x).val 1, 0], by
    ext i
    fin_cases i
    · simpa [P] using ((mem_boundary_iff_chart_zero e hxe).1 hxb).symm
    · simp [P]
    · simpa [P] using ((heq x hxe).trans hbx).symm⟩
  have hval : (𝓡∂ 3).symm (e x).val = e x := (𝓡∂ 3).left_inv _
  have hφu : φ u = x := by
    show e.symm ((𝓡∂ 3).symm (P u)) = x
    rw [hu, hval, e.left_inv hxe]
  have huO : u ∈ O := by
    show P u ∈ W
    rw [hu]
    show (𝓡∂ 3).symm (e x).val ∈ e.target ∩ e.symm ⁻¹' U
    rw [hval]
    exact ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  subst hφu
  refine ⟨u, ⟨huO, ?_⟩, rfl⟩
  have hφm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) φ u :=
    (hφ.contMDiffAt (hO.mem_nhds huO)).mdifferentiableAt (by simp)
  have hbd := ((hb.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    u hφm.hasMFDerivAt
  have hqd := ((hq.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    u hφm.hasMFDerivAt
  have hback : ∀ u' ∈ O, (e (φ u')).val = P u' := fun u' hu' =>
    chart_symm_model_symm (hP u') hu'.1
  have hb0 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) (b ∘ φ) u 0 := by
    refine (hasMFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds huO] with u' hu'
    show b (φ u') = 0
    rw [← heq _ (show φ u' ∈ e.source from e.map_target hu'.1), hback u' hu']
    simp [P]
  have hmem : ∀ᶠ u' in 𝓝 u, φ u' ∈ (𝓡∂ 3).boundary M := by
    filter_upwards [hO.mem_nhds huO] with u' hu'
    rw [mem_boundary_iff_chart_zero e (show φ u' ∈ e.source from e.map_target hu'.1),
      hback u' hu']
    simp [P]
  rw [← mfderiv_eq_fderiv, hqd.mfderiv]
  exact ContinuousLinearMap.ext fun v => hx0 _
    (mfderiv_apply_zero_of_eventually_mem_boundary hφm hmem v)
    (DFunLike.congr_fun (hasMFDerivAt_unique hbd hb0) v)

end Canon

namespace Circle

/-- The imaginary part moves at the real part times the angular speed. -/
theorem realDifferential_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {g : M → Circle} (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ)) (x : M)
    (X : E) :
    realDifferential I (fun y => (g y : ℂ).im) x X = (g x : ℂ).re * angularSpeed I g x X := by
  have h := realDifferential_periodic_arg Real.sin_periodic Real.differentiable_sin hg x X
  simpa [Complex.sin_arg, Complex.cos_arg (coe_ne_zero _), Real.deriv_sin, norm_coe] using h

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

omit [T2Space N] in
/-- Some value of the first map is regular on the level `1` of the second, boundary included. -/
theorem exists_transverse_value {a b : N → Circle}
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (a y : ℂ))
    (hb : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (b y : ℂ))
    (hbreg : ∀ x, b x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) b x X ≠ 0) :
    ∃ c : Circle, ∀ x, a x = c → b x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) b x X = 0 ∧
        angularSpeed (𝓡∂ 3) a x X ≠ 0 := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  set U : Set N := {x | 0 < (a x : ℂ).re}
  set V : Set N := {x | 0 < (b x : ℂ).re}
  have hU : IsOpen U := isOpen_lt continuous_const (contMDiff_re ha).continuous
  have hV : IsOpen V := isOpen_lt continuous_const (contMDiff_re hb).continuous
  have hq := (contMDiff_im ha).contMDiffOn (s := U)
  have hr := (contMDiff_im hb).contMDiffOn (s := V)
  obtain ⟨t, ht, ht0⟩ := not_subset.1 fun hsub => by
    have := measure_mono_null (show Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ _ from hsub) (measure_union_null
      (Canon.volume_image_critical_onLevel_eq_zero hU hq hV hr)
      (Canon.volume_image_critical_boundaryLevel_eq_zero hU hq hV hr))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  rw [mem_union, not_or] at ht0
  refine ⟨Circle.exp (Real.arcsin t), fun x hxa hxb => ?_⟩
  have him : (a x : ℂ).im = t := by
    rw [hxa, coe_exp, Complex.exp_ofReal_mul_I_im,
      Real.sin_arcsin (by linarith [ht.1]) (by linarith [ht.2])]
  have hre : 0 < (a x : ℂ).re := by
    rw [hxa, coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])
  have hxV : x ∈ V := by simp [V, hxb]
  have hb0 : (b x : ℂ).im = 0 := by simp [hxb]
  have hdb : ∀ X : EuclideanSpace ℝ (Fin 3),
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (b y : ℂ).im) x X) =
        angularSpeed (𝓡∂ 3) b x X := fun X =>
    (realDifferential_im (hb.of_le (by simp)) x X).trans (by simp [hxb])
  have hda : ∀ X : EuclideanSpace ℝ (Fin 3), angularSpeed (𝓡∂ 3) a x X = 0 →
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (a y : ℂ).im) x X) = 0 := fun X h =>
    (realDifferential_im (ha.of_le (by simp)) x X).trans (by rw [h, mul_zero])
  obtain ⟨W, hW0, hW⟩ := hbreg x hxb
  have hW' : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (b y : ℂ).im) x W) ≠ 0 :=
    hdb W ▸ hW
  by_contra! hall
  by_cases hx : x ∈ (𝓡∂ 3).boundary N
  · exact ht0.2 ⟨x, ⟨hre, hxV, hb0, hx, ⟨W, hW0 hx, hW'⟩, fun v hv hv' =>
      hda v (hall v (fun _ => hv) ((hdb v).symm.trans hv'))⟩, him⟩
  · exact ht0.1 ⟨x, ⟨hre, hxV, hb0, hx, ⟨W, hW'⟩, fun v hv' =>
      hda v (hall v (fun h => absurd h hx) ((hdb v).symm.trans hv'))⟩, him⟩

end Circle
