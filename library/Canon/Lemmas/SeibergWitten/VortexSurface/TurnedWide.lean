/-
Turned curves have functions on the same wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCurves

/-!
# Turned curves are wide

The functions on the wide strip of a curve are normal fields also in other frames, with the same
constants.  Only the potential changes.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.turned`: **the conditions** for a turned curve.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation Manifold MeasureTheory Set
open SeibergWitten.DiscSurface
open scoped BoundedContinuousFunction ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Functions

variable {g : ℕ} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {W : Fin g → Set ℂ}
  {a : ℂ → EuclideanSpace ℂ (Fin g)}

/-- The function `a` in other frames. -/
private def turn (l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (a : ℂ → EuclideanSpace ℂ (Fin g))
    (z : ℂ) : EuclideanSpace ℂ (Fin g) :=
  onHermitian (l z.re) (a z)

private theorem turn_eq_zero {z : ℂ} (h : a z = 0) : turn l a z = 0 :=
  (congrArg _ h).trans (map_zero _)

private theorem support_turn_subset : Function.support (turn l a) ⊆ Function.support a :=
  fun _ hz h => hz (turn_eq_zero h)

variable (hl : IsUnitaryFrame l)
include hl

private theorem integral_turn (a : ℂ → EuclideanSpace ℂ (Fin g)) :
    ∫ z, ‖turn l a z‖ ^ 2 = ∫ z, ‖a z‖ ^ 2 :=
  integral_congr_ae (.of_forall fun z => congrArg (· ^ 2) ((hl.norm_eq z.re _).trans
    (congrArg norm ((hermitian g).apply_symm_apply (a z)))))

private theorem continuous_turn (ha : Continuous a) : Continuous (turn l a) :=
  (onHermitian.continuous.comp (hl.contDiff.continuous.comp continuous_re)).clm_apply ha

/-- The supports of the components. -/
private theorem tsupport_turn_apply_subset
    (hW : ∀ i j, ∀ z ∈ W i, z.re ∈ Icc (0 : ℝ) 1 → z ∈ W j)
    (ha : ∀ i, tsupport (fun z => a z i) ⊆ W i) (j : Fin g) :
    tsupport (fun z => turn l a z j) ⊆ W j := by
  have h1 : tsupport (fun z => turn l a z j) ⊆
      tsupport (fun z => a z j) ∪ ⋃ i, tsupport (fun z => a z i) ∩ re ⁻¹' Icc 0 1 := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport _).union
      (isClosed_iUnion_of_finite fun i =>
        (isClosed_tsupport _).inter (isClosed_Icc.preimage continuous_re)))
    by_cases h : z.re ∈ Icc (0 : ℝ) 1
    · by_contra h2
      exact hz (congrArg (· j) (turn_eq_zero (l := l) (PiLp.ext fun i =>
        image_eq_zero_of_notMem_tsupport (f := fun z => a z i) fun h3 =>
          h2 (.inr (mem_iUnion.2 ⟨i, h3, h⟩)))))
    · refine .inl (subset_tsupport _ fun h2 => hz ?_)
      change onHermitian (l z.re) (a z) j = 0
      rw [hl.eq_one h, onHermitian_one]
      exact h2
  exact h1.trans (union_subset (ha j) (iUnion_subset fun i z hz => hW i j z (ha i hz.1) hz.2))

private theorem isPlaneTest_turn (hW : ∀ i j, ∀ z ∈ W i, z.re ∈ Icc (0 : ℝ) 1 → z ∈ W j)
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) (j : Fin g) :
    IsPlaneTest (W j) fun z => turn l a z j := by
  have h1 := isPlaneTest_of_components ha
  refine ⟨(contDiff_piLp 2).1
    ((onHermitian.contDiff.comp (hl.contDiff.comp reCLM.contDiff)).clm_apply h1.contDiff) j, ?_,
    tsupport_turn_apply_subset hl hW (fun i => (ha i).tsupport_subset) j⟩
  exact h1.hasCompactSupport.mono fun z hz h => hz (congrArg (· j) (turn_eq_zero (l := l) h))

/-- The operators in other frames. -/
private theorem planeOperator_turn
    (A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) (ha : ContDiff ℝ ∞ a)
    (z : ℂ) : planeOperator (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) A C (turn l a) z =
      onHermitian (l z.re) (planeOperator (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g))))
        (fun z => onHermitian (Ring.inverse (l z.re)) ∘L A z ∘L onHermitian (l z.re))
        (fun z => onHermitian (Ring.inverse (l z.re)) ∘L
          (C z ∘L onHermitian (l z.re) - I • onHermitian (deriv l z.re))) a z) := by
  have h1 := (onHermitian.hasFDerivAt.comp_hasDerivAt z.re
    (hl.contDiff.differentiable (by simp) z.re).hasDerivAt).hasFDerivAt.comp z reCLM.hasFDerivAt
  have h2 : fderiv ℝ (turn l a) z = _ := (HasFDerivAt.clm_apply
    (c := fun z : ℂ => onHermitian (l z.re)) h1
    (ha.differentiable (by simp) z).hasFDerivAt).fderiv
  have h3 (b : EuclideanSpace ℂ (Fin g)) : onHermitian (l z.re) (I • b) =
      I • onHermitian (l z.re) b :=
    congrArg (hermitian g) (DFunLike.congr_fun (hl.commute z.re) ((hermitian g).symm b))
  have h4 (b : EuclideanSpace ℂ (Fin g)) :
      onHermitian (l z.re) (onHermitian (Ring.inverse (l z.re)) b) = b := by
    have h5 := DFunLike.congr_fun (onHermitian_mul (l z.re) (Ring.inverse (l z.re))) b
    rw [Ring.mul_inverse_cancel _ (hl.isUnit z.re), onHermitian_one] at h5
    exact h5.symm
  rw [planeOperator, planeOperator, h2]
  simp only [map_add, ContinuousLinearMap.comp_apply, h4]
  simp [h3, turn]
  abel

end Functions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
  {K κ A A' r ℓ α β h : ℝ} {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- The functions on the strip of a turned curve. -/
private theorem isStripLift_turned (hl : IsUnitaryFrame l) {W : Fin g → Set ℂ}
    (hW : ∀ i j, ∀ z ∈ W i, z.re ∈ Icc (0 : ℝ) 1 → z ∈ W j)
    (h : IsStripLift he u X.v X.Ω X.σ X.P X.B X.d X.foot K W X.π X.L X.L'
      (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) X.A X.C) :
    IsStripLift he u X.v X.Ω X.σ X.P X.B X.d X.foot K W X.π (X.turned l).L (X.turned l).L'
      (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) (X.turned l).A (X.turned l).C where
  mem_interior := h.mem_interior
  exists_field a ha := by
    obtain ⟨η, w, h1, h2, h3, h4, h5⟩ := h.exists_field _ (isPlaneTest_turn hl hW ha)
    refine ⟨η, w, h1, h2, h3, fun t y h0 => ?_, fun Ω' h6 => h5 Ω' fun p hp hp' =>
      h6 p hp (closure_mono support_turn_subset hp')⟩
    obtain ⟨h6, h7, h8⟩ := h4 t y h0
    rw [planeOperator_turn hl _ _ (isPlaneTest_of_components ha).contDiff] at h7
    exact ⟨h6, h7, h8⟩
  exists_conormal a ha := by
    obtain ⟨w, h1, h2, h3, h4⟩ := h.exists_conormal _ (isPlaneTest_turn hl hW ha)
    exact ⟨w, h1, h2, h3, fun Ω' h6 => h4 Ω' fun p hp hp' =>
      h6 p hp (closure_mono support_turn_subset hp')⟩
  curveIntegral_le φ hφ a ha h1 := by
    have h2 := h.curveIntegral_le φ hφ _ (isPlaneTest_turn hl hW ha) h1
    rwa [integral_turn hl] at h2

/-- **Turned curves** are wide. -/
theorem WideCurve.IsWide.turned (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hl : IsUnitaryFrame l) (hA : ‖(X.turned l).S‖ ≤ A') :
    (X.turned l).IsWide he u K κ A' r ℓ α β h p q q' where
  __ := hX
  norm_le := hA
  isWideLift := by
    have hW (i j : Fin g) (z : ℂ) (hz : z ∈ stripPart r X.Z q' i) (h : z.re ∈ Icc (0 : ℝ) 1) :
        z ∈ stripPart r X.Z q' j := by
      obtain ⟨-, h1, h2, h3⟩ := hX.hasBarriers.left j
      obtain ⟨h4, h5, h6, -⟩ := hX.hasBarriers.right j
      exact ⟨hz.1, by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
    have hS := isFramePotential_turned hl X
    have h1 (z : ℂ) (T : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) :
        onHermitian (Ring.inverse (l z.re)) ∘L (onHermitian (l z.re) ∘L T) = T := by
      rw [← ContinuousLinearMap.comp_assoc, ← onHermitian_mul,
        Ring.inverse_mul_cancel _ (hl.isUnit z.re), onHermitian_one, ContinuousLinearMap.id_comp]
    have h2 (z : ℂ) : (X.turned l).A z = X.A z ∧
        (X.turned l).C z = X.C z + ((X.turned l).S (z.re, z.im) - X.S (z.re, z.im)) := by
      have h3 : X.C z ∘L onHermitian (l z.re) - I • onHermitian (deriv l z.re) =
          (X.C z - X.S (z.re, z.im)) ∘L onHermitian (l z.re) +
            onHermitian (l z.re) ∘L (X.turned l).S (z.re, z.im) := by
        rw [hS z.re z.im, ContinuousLinearMap.sub_comp, sub_add_sub_cancel]
      change onHermitian (Ring.inverse (l z.re)) ∘L (X.A z ∘L onHermitian (l z.re)) = _ ∧
        onHermitian (Ring.inverse (l z.re)) ∘L
          (X.C z ∘L onHermitian (l z.re) - I • onHermitian (deriv l z.re)) = _
      rw [h3, ContinuousLinearMap.comp_add, h1]
      by_cases hz : z.re ∈ Icc (0 : ℝ) 1
      · have h4 : X.A z = .id ℝ _ :=
          ContinuousLinearMap.ext fun b => (hX.isWideLift.eq_page hz b).1
        have h5 : X.C z = X.S (z.re, z.im) :=
          ContinuousLinearMap.ext fun b => (hX.isWideLift.eq_page hz b).2
        rw [h4, h5, sub_self, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
          zero_add, add_sub_cancel]
        exact ⟨h1 z (.id ℝ _), rfl⟩
      · rw [hl.eq_one hz, Ring.inverse_one, onHermitian_one, add_sub_left_comm, add_comm]
        exact ⟨rfl, rfl⟩
    exact {
      exists_isStripLift := ⟨K', isStripLift_turned hl hW hL⟩
      integral_le {a} ha hac h := by
        have h3 := hX.isWideLift.integral_le (continuous_turn hl ha) (hac.mono support_turn_subset)
          (tsupport_turn_apply_subset hl hW h)
        rwa [integral_turn hl] at h3
      curveIntegral_value_le {a} ha hac h := by
        have h3 := hX.isWideLift.curveIntegral_value_le (continuous_turn hl ha)
          (hac.mono support_turn_subset) (tsupport_turn_apply_subset hl hW h)
        rwa [integral_turn hl] at h3
      curveIntegral_edge_le {a} ha hac h h0 := by
        have h3 := hX.isWideLift.curveIntegral_edge_le (continuous_turn hl ha)
          (hac.mono support_turn_subset) (tsupport_turn_apply_subset hl hW h)
          fun z hz => turn_eq_zero (h0 z hz)
        rwa [integral_turn hl] at h3
      continuousOn b j := by
        obtain ⟨h3, h4⟩ := hX.isWideLift.continuousOn b j
        have h5 (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) :
            Continuous fun z : ℂ => S (z.re, z.im) :=
          S.continuous.comp (continuous_re.prodMk continuous_im)
        simp only [(h2 _).1, (h2 _).2]
        exact ⟨h3, h4.add ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp
          (((h5 _).sub (h5 _)).clm_apply continuous_const)).continuousOn⟩
      eq_page {z} hz b := by
        obtain ⟨h3, h4⟩ := hX.isWideLift.eq_page hz b
        rw [(h2 z).1, (h2 z).2, add_apply, h4, sub_apply, add_sub_cancel]
        exact ⟨h3, rfl⟩
      norm_layer_le {z} hz j b := by
        have h3 : l =ᶠ[nhds z.re] fun _ => 1 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with x hx
          exact hl.eq_one hx
        have h4 := hS z.re z.im
        rw [h3.deriv_eq, deriv_const, hl.eq_one hz, onHermitian_one, map_zero, smul_zero, sub_zero,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h4
        rw [(h2 z).1, (h2 z).2, sub_eq_zero.2 h4, add_zero]
        exact hX.isWideLift.norm_layer_le hz j b
      exists_eq {t y} h0 {i} hi h := by
        obtain ⟨j, hj, h3⟩ := hX.isWideLift.exists_eq h0 hi h
        refine ⟨j, hj, fun a b hab => ?_⟩
        have h4 : l (X.π (t, y)).re = 1 := hl.eq_one h
        change X.L (t, y) (onHermitian (l (X.π (t, y)).re) a) =
          X.L (t, y) (onHermitian (l (X.π (t, y)).re) b) ∧
            X.L' (t, y) (onHermitian (l (X.π (t, y)).re) a) =
              X.L' (t, y) (onHermitian (l (X.π (t, y)).re) b)
        rw [h4, onHermitian_one]
        exact h3 a b hab }

end SeibergWitten.VortexSurface
