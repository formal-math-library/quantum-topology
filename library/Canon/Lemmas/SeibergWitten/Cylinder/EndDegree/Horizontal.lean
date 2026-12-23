/-
The pairing of a closed one-form with the area form pulled back by maps horizontal on the ends.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.FrameVolumeSupport
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.GaugeKernel
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.SeibergWitten.TuraevClass

/-!
# The degree on a manifold with ends

On a framed three-manifold which need not be compact, let the direction of a field be horizontal
outside a compact set: its last component vanishes there.  The pull-back of the area form of the
sphere vanishes there, so the degree of the field with a map to the circle is an integral of a
function of compact support.  Stokes' formula then holds with no condition at infinity.

## Main results

* `SeibergWitten.Cylinder.areaComponent_eq_zero_of_horizontal`: the pull-back vanishes.
* `SeibergWitten.Cylinder.integral_sum_mul_frameCurl_eq_zero`: Stokes' formula.
* `SeibergWitten.Cylinder.degree_eq_integral_of_hasCompactSupport`,
  `SeibergWitten.Cylinder.degree_eq_integral_of_horizontal`: the degree as an integral.
* `SeibergWitten.Cylinder.integral_sum_mul_areaComponent_eq_of_ne_antipodal`: two maps to the
  sphere which are nowhere antipodal and horizontal on the ends pair equally.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

/-- The triple product of three horizontal vectors vanishes. -/
theorem dotProduct_cross_eq_zero_of_horizontal {a b c : Fin 3 → ℝ} (ha : a 2 = 0) (hb : b 2 = 0)
    (hc : c 2 = 0) : a ⬝ᵥ (b ⨯₃ c) = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply, ha, hb, hc]

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Where a component of a map vanishes near a point, so does that component of its derivative. -/
theorem frameDeriv_apply_eq_zero {N : M → Fin 3 → ℝ} {x : M}
    (hN : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) N x) {c : Fin 3} (h : ∀ᶠ y in 𝓝 x, N y c = 0)
    (i : Fin 3) : frameDeriv e i N x c = 0 := by
  have h' := frameDeriv_clm_apply e i
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c) hN
  simp only [ContinuousLinearMap.proj_apply] at h'
  rw [← h']
  unfold frameDeriv
  rw [Filter.EventuallyEq.mfderiv_eq (h : (fun y => N y c) =ᶠ[𝓝 x] fun _ => (0 : ℝ)),
    mfderiv_const]
  rfl

/-- The pull-back of the area form by a map which is horizontal near a point vanishes there. -/
theorem areaComponent_eq_zero_of_horizontal {N : M → Fin 3 → ℝ} {x : M}
    (hN : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) N x) (h2 : ∀ᶠ y in 𝓝 x, N y 2 = 0) (i j : Fin 3) :
    areaComponent e N i j x = 0 :=
  dotProduct_cross_eq_zero_of_horizontal h2.self_of_nhds
    (frameDeriv_apply_eq_zero hN h2 i) (frameDeriv_apply_eq_zero hN h2 j)

/-- The primitive of two maps which are horizontal near a point vanishes there. -/
theorem areaPrimitive_eq_zero_of_horizontal {N N' : M → Fin 3 → ℝ} {x : M}
    (hN : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) N x)
    (hN' : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) N' x) (h2 : ∀ᶠ y in 𝓝 x, N y 2 = 0)
    (h2' : ∀ᶠ y in 𝓝 x, N' y 2 = 0) (l : Fin 3) : areaPrimitive e N N' l x = 0 := by
  have h : frameDeriv e l N x 2 + frameDeriv e l N' x 2 = 0 := by
    rw [frameDeriv_apply_eq_zero hN h2, frameDeriv_apply_eq_zero hN' h2', add_zero]
  unfold areaPrimitive
  rw [dotProduct_comm, dotProduct_cross_eq_zero_of_horizontal h h2'.self_of_nhds h2.self_of_nhds,
    zero_div]

/-- A property which holds outside a compact set holds near every point outside it. -/
theorem eventually_of_notMem_isCompact [T2Space M] {K : Set M} (hK : IsCompact K) {p : M → Prop}
    (h : ∀ y ∉ K, p y) {x : M} (hx : x ∉ K) : ∀ᶠ y in 𝓝 x, p y :=
  eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) h

end Pointwise

section Integral

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [IsManifold I ∞ M] in
/-- The pairing of a smooth one-form with the area form pulled back by a map horizontal outside
a compact set has compact support. -/
theorem hasCompactSupport_sum_mul_areaComponent {η : Fin 3 → M → ℝ} {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {K : Set M} (hK : IsCompact K)
    (hn2 : ∀ x ∉ K, n x 2 = 0) :
    HasCompactSupport fun x => ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x :=
  HasCompactSupport.intro hK fun x hx => Finset.sum_eq_zero fun k _ => by
    rw [areaComponent_eq_zero_of_horizontal ((hn x).mdifferentiableAt (by simp))
      (eventually_of_notMem_isCompact hK hn2 hx), mul_zero]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The pairing is integrable. -/
theorem integrable_sum_mul_areaComponent
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {η : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {K : Set M} (hK : IsCompact K)
    (hn2 : ∀ x ∉ K, n x 2 = 0) :
    Integrable (fun x => ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (continuous_finsetSum _ fun k _ => (hη k).continuous.mul
    (contMDiff_areaComponent he hn _ _).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_sum_mul_areaComponent hn hK hn2)

/-- **Stokes' formula without compactness.**  A closed one-form pairs to zero with the exterior
derivative of a one-form of compact support. -/
theorem integral_sum_mul_frameCurl_eq_zero
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {η μ : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) (hμ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ l))
    (hcl : ∀ k x, frameCurl he η k x = 0) {K : Set M} (hK : IsCompact K)
    (hμ0 : ∀ x ∉ K, ∀ l, μ l x = 0) :
    ∫ x, ∑ k, η k x * frameCurl he μ k x ∂frameVolume e = 0 := by
  have hs : HasCompactSupport fun x l => μ l x :=
    HasCompactSupport.intro hK fun x hx => funext (hμ0 x hx)
  have h := integral_sum_mul_frameCurl_of_hasCompactSupport he
    (b := fun x l => η l x) (c := fun x l => μ l x) (contMDiff_pi_space.2 hη)
    (contMDiff_pi_space.2 hμ) hs
  refine h.trans ?_
  simp [hcl]

/-- The degree with the direction read in the frame `e'`, evaluated on the frame `e`, where
the pairing has compact support. -/
theorem degree_eq_integral_of_hasCompactSupport {e' : Fin 3 → (x : M) → TangentSpace I x}
    (o : Manifold.Orientation I M) (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hsupp : HasCompactSupport fun x => ∑ k : Fin 3, angularForm I θ x (fun _ => e k x) *
      areaComponent e (direction he' u) (k + 1) (k + 2) x) :
    IsTuraevClass.degree o he' θ u = (4 * π)⁻¹ * ∫ x, ∑ k : Fin 3,
      angularForm I θ x (fun _ => e k x) * areaComponent e (direction he' u) (k + 1) (k + 2) x
        ∂frameVolume e := by
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u) := contMDiff_direction he' u hu hu0
  have hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he' u) x :=
    fun x => (hn x).mdifferentiableAt (by simp)
  set G : M → ℝ := fun x => (4 * π)⁻¹ * ∑ k : Fin 3, angularForm I θ x (fun _ => e k x)
    * areaComponent e (direction he' u) (k + 1) (k + 2) x with hG
  have hval : ∀ x, wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ)
      (IsHalfChernClass.halfChernForm he' u) x ![e 0 x, e 1 x, e 2 x] = G x := by
    intro x
    have h1 : ∀ v : TangentSpace I x, (![v] : Fin 1 → TangentSpace I x) = fun _ => v :=
      fun v => by
        funext i
        fin_cases i
        rfl
    simp only [hG]
    rw [wedgeOne_apply_two, halfChernForm_apply_frame_eq he' u x (hd x) e,
      halfChernForm_apply_frame_eq he' u x (hd x) e, halfChernForm_apply_frame_eq he' u x (hd x) e,
      Fin.sum_univ_three, h1, h1, h1, areaComponent_swap (direction he' u) 0 2 x]
    simp only [ContinuousLinearMap.mul_apply']
    have e01 : (0 : Fin 3) + 1 = 1 := rfl
    have e02 : (0 : Fin 3) + 2 = 2 := rfl
    have e11 : (1 : Fin 3) + 1 = 2 := rfl
    have e12 : (1 : Fin 3) + 2 = 0 := rfl
    have e21 : (2 : Fin 3) + 1 = 0 := rfl
    have e22 : (2 : Fin 3) + 2 = 1 := rfl
    rw [e01, e02, e11, e12, e21, e22]
    ring
  have hcont : ContinuousInCharts I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ)
      (IsHalfChernClass.halfChernForm he' u)) := by
    refine continuousInCharts_of_frame I (fun x => he.toBasisAt (mem_univ x)) (fun i => ?_) ?_
    · have h2 : (fun x : M => (⟨x, he.toBasisAt (mem_univ x) i⟩ : TangentBundle I M)) =
          fun x => ⟨x, e i x⟩ := by
        funext x
        rw [he.toBasisAt_coe]
      rw [h2]
      exact (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
    · have h2 : (fun x => wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ)
          (IsHalfChernClass.halfChernForm he' u) x (he.toBasisAt (mem_univ x))) = G := by
        funext x
        rw [← hval x]
        congr 1
        funext i
        rw [he.toBasisAt_coe]
        fin_cases i <;> rfl
      rw [h2]
      exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
        (contMDiff_angularForm_frame he hθ k).continuous.mul
          (contMDiff_areaComponent he hn _ _).continuous)
  have hs : HasCompactSupport G := hsupp.mul_left
  unfold IsTuraevClass.degree
  rw [integral_eq_integral_frameVolume_three_of_hasCompactSupport I o he ho hcont
    (by simpa only [hval] using hs)]
  simp only [hval]
  exact integral_const_mul _ _

/-- The degree with the direction read in the frame `e'`, evaluated on the frame `e`: an
integral of a function of compact support. -/
theorem degree_eq_integral_of_horizontal {e' : Fin 3 → (x : M) → TangentSpace I x}
    (o : Manifold.Orientation I M) (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he' u x 2 = 0) :
    IsTuraevClass.degree o he' θ u = (4 * π)⁻¹ * ∫ x, ∑ k : Fin 3,
      angularForm I θ x (fun _ => e k x) * areaComponent e (direction he' u) (k + 1) (k + 2) x
        ∂frameVolume e :=
  degree_eq_integral_of_hasCompactSupport o he ho he' hθ hu hu0
    (hasCompactSupport_sum_mul_areaComponent (η := fun k x => angularForm I θ x (fun _ => e k x))
      (contMDiff_direction he' u hu hu0) hK hu2)

/-- **Two maps nowhere antipodal.**  Smooth maps to the sphere which are nowhere antipodal and
horizontal outside a compact set pair equally with a closed one-form. -/
theorem integral_sum_mul_areaComponent_eq_of_ne_antipodal
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {η : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) (hcl : ∀ k x, frameCurl he η k x = 0)
    {n n' : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n') (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1) (hne : ∀ x, 1 + n x ⬝ᵥ n' x ≠ 0) {K : Set M} (hK : IsCompact K)
    (h2 : ∀ x ∉ K, n x 2 = 0) (h2' : ∀ x ∉ K, n' x 2 = 0) :
    ∫ x, ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x ∂frameVolume e =
      ∫ x, ∑ k, η k x * areaComponent e n' (k + 1) (k + 2) x ∂frameVolume e := by
  have hμ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (areaPrimitive e n n' l) := fun l x =>
    contMDiffAt_areaPrimitive he hn hn' (hne x) l
  have h0 := integral_sum_mul_frameCurl_eq_zero he hη hμ hcl hK fun x hx l =>
    areaPrimitive_eq_zero_of_horizontal ((hn x).mdifferentiableAt (by simp))
      ((hn' x).mdifferentiableAt (by simp)) (eventually_of_notMem_isCompact hK h2 hx)
      (eventually_of_notMem_isCompact hK h2' hx) l
  rw [← sub_eq_zero, ← integral_sub (integrable_sum_mul_areaComponent he hη hn hK h2)
    (integrable_sum_mul_areaComponent he hη hn' hK h2'), ← h0]
  congr 1
  funext x
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, areaComponent_sub_of_contMDiff he hn hn' (Eventually.of_forall hn1)
    (Eventually.of_forall hn'1) (hne x)]
  rfl

end Integral

end SeibergWitten.Cylinder

end
