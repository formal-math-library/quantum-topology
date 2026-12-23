/-
Solutions of the Seiberg-Witten equations near approximate trajectories decay.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.FiniteEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.MeanDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.RoughSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseEnds

/-!
# Solutions near approximate trajectories decay

Let a connection and a spinor on the product of the line with a closed three-manifold converge to
monopoles that are not degenerate. A smooth variation to a solution of the Seiberg-Witten equations
decays exponentially with all derivatives if it is square integrable together with its first
derivatives: it decays in mean square, and this bounds its derivatives.

## Main definition

* `SeibergWitten.VortexSurface.potentialMap`: the terms without derivatives in the linearised
  equations.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_pathDerivs_le_exp`: the decay.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine SeibergWitten.LargeField
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open scoped ContDiff ENNReal Manifold NNReal Quaternion Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

section Norms

include he

variable {W : Type} [NormedAddCommGroup W]

section Derivatives

variable [NormedSpace ℝ W] {f : ℝ → Y → W}
  (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)

include hf

/-- The derivatives at a time are bounded by the uniform norms near it. -/
theorem enorm_pathDerivs_le (s : ℝ) (y : Y) (l : List (Fin 4)) : ‖pathDerivs e f l s y‖ₑ ≤
    supSize (cylinderFrame e) (slab Y 0) l.length (shift s fun p => f p.1 p.2) := by
  have h1 (l : List (Fin 4)) : shift s (fun p : ℝ × Y => pathDerivs e f l p.1 p.2) =
      l.foldr (frameDeriv (cylinderFrame e)) (shift s fun p => f p.1 p.2) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, ← ih, frameDeriv_shift s (contMDiff_pathDerivs he hf l)]
      exact congrArg (shift s) (funext fun p => pathDeriv_unit_eq_frameDeriv
        ((contMDiff_pathDerivs he hf l).mdifferentiableAt (by simp)) i)
  have h2 := enorm_le_supSize (e := cylinderFrame e) (k := 0) (K := slab Y 0)
    (f := shift s fun p : ℝ × Y => pathDerivs e f l p.1 p.2) (x := (0, y)) (by simp [slab])
  rw [shift, zero_add, h1] at h2
  exact h2.trans ((supSize_foldr_le 0 l _).trans_eq (by rw [zero_add]))

/-- Bounds for all derivatives give bounds for the uniform norms. -/
theorem HasPathBound.exists_supSize_le {w : ℝ → ℝ} (h : HasPathBound e w f univ)
    (hw : ∀ t, 0 ≤ w t) (k : ℕ) : ∃ C : ℝ≥0, ∀ K : Set (ℝ × Y), ∀ c : ℝ, (∀ p ∈ K, w p.1 ≤ c) →
      supSize (cylinderFrame e) K k (fun p => f p.1 p.2) ≤ C * ENNReal.ofReal c := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := h []
    refine ⟨‖C‖₊, fun K c hc => iSup₂_le fun p hp => ?_⟩
    rw [← enorm_eq_nnnorm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hC p trivial).trans (mul_le_mul (le_abs_self C) (hc p hp)
      (hw _) (norm_nonneg _)))
  | succ k ih =>
    choose C hC using fun i => ih (f := fun t y => VortexSurface.pathDeriv e f t y (unit i))
      (contMDiff_pathDeriv he hf (unit i)) (h.pathDeriv i)
    obtain ⟨D, hD⟩ := ih hf h
    refine ⟨D + ∑ i, C i, fun K c hc => ?_⟩
    rw [supSize_succ]
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add (hD K c hc) (Finset.sum_le_sum fun i _ => ?_)
    have h1 : frameDeriv (cylinderFrame e) i (fun p : ℝ × Y => f p.1 p.2) =
        fun p => VortexSurface.pathDeriv e f p.1 p.2 (unit i) :=
      funext fun p => (pathDeriv_unit_eq_frameDeriv (hf.mdifferentiableAt (by simp)) i).symm
    rw [h1]
    exact hC i K c hc

end Derivatives

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [InnerProductSpace ℝ W]
  {V : ℝ → Y → W} (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => V p.1 p.2)
  (h : MemLp (fun p : ℝ × Y => V p.1 p.2) 2 (volume.prod (frameVolume e)))

include h

/-- The mean square over the product in terms of the slices. -/
theorem integrable_norm_sq_pathFields : Integrable (fun t => ‖pathFields he hV t‖ ^ 2) ∧
    ∀ I : Set ℝ, ∫ p in I ×ˢ univ, ‖V p.1 p.2‖ ^ 2 ∂volume.prod (frameVolume e) =
      ∫ t in I, ‖pathFields he hV t‖ ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 (t : ℝ) : ‖pathFields he hV t‖ ^ 2 = ∫ y, ‖V t y‖ ^ 2 ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  have h2 := h.integrable_norm_pow two_ne_zero
  refine ⟨by simpa only [h1] using h2.integral_prod_left, fun I => ?_⟩
  simp only [h1]
  rw [setIntegral_prod _ h2.integrableOn, Measure.restrict_univ]

/-- The mean square near a time in terms of the slices. -/
theorem sobolevSize_shift_eq (L s : ℝ) :
    sobolevSize (cylinderFrame e) (slab Y L) 0 (shift s fun p => V p.1 p.2) =
      ENNReal.ofReal √(∫ t in Icc (s - L) (s + L), ‖pathFields he hV t‖ ^ 2) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 := sobolevSize_comp_add he s ((measurableSet_Icc (a := s - L) (b := s + L)).prod
    (MeasurableSet.univ (α := Y))) 0 hV
  have h2 : (fun p : ℝ × Y => (p.1 + s, p.2)) ⁻¹' Icc (s - L) (s + L) ×ˢ univ = slab Y L := by
    ext p
    simp only [slab, mem_preimage, mem_prod, mem_univ, and_true, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h2] at h1
  refine h1.trans ?_
  rw [sobolevSize_zero, frameVolume_cylinderFrame he, (h.restrict _).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top, ← (integrable_norm_sq_pathFields he hV h).2]
  simp [Real.sqrt_eq_rpow]

include hV in
/-- Functions that are bounded by their mean square are small for large times. -/
private theorem eventually_norm_le [T2Space Y] [FiniteDimensional ℝ W] {δ : ℝ} (hδ : 0 < δ)
    (hb : ∃ (C : ℝ≥0) (L : ℝ), ∀ s y, ‖V s y‖ₑ ≤
      C * (sobolevSize (cylinderFrame e) (slab Y L) 0 (shift s fun p => V p.1 p.2) +
        ENNReal.ofReal (Real.exp (-(δ * |s|))))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in cocompact ℝ, ∀ y, ‖V s y‖ ≤ η := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨C, L, hC⟩ := hb
  have h1 : sobolevSize (cylinderFrame e) univ 0 (fun p : ℝ × Y => V p.1 p.2) < ⊤ := by
    rw [sobolevSize_zero, Measure.restrict_univ, frameVolume_cylinderFrame he]
    exact h.2
  have h2 : Tendsto (fun s : ℝ => Real.exp (-(δ * |s|))) (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop hδ)
  have h3 := ENNReal.Tendsto.const_mul ((tendsto_sobolevSize_shift he hV h1 L).add
    (ENNReal.tendsto_ofReal h2)) (.inr (ENNReal.coe_ne_top (r := C)))
  rw [ENNReal.ofReal_zero, add_zero, mul_zero] at h3
  filter_upwards [h3.eventually_le_const (ENNReal.ofReal_pos.2 hη)] with s hs y
  have h4 := (hC s y).trans hs
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hη.le] at h4

end Norms

section Ends

variable {σ : ℝ → Y → ℍ[ℝ]} {a a' : Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Sections with an end are near their limit for large times. -/
private theorem HasEnd.eventually_norm_sub_le (h : HasEnd e a σ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, ∀ y, ‖σ t y - a y‖ ≤ η := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨C, hC⟩ := h []
  have h1 : Tendsto (fun t => C * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C
  filter_upwards [h1.eventually_le_const hη, eventually_ge_atTop 0] with t ht ht' y
  exact (hC t ht' y).trans ht

include he in
/-- Sections with two ends have bounded derivatives. -/
theorem hasBoundedDerivs_of_hasEnd [CompactSpace Y]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a) (ha' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a')
    (h1 : HasEnd e a fun t => σ (-t)) (h2 : HasEnd e a' σ) : HasBoundedDerivs e σ := by
  refine ⟨hσ, fun l => ?_⟩
  obtain ⟨C, hC⟩ := HasEnd.exists_norm_pathDerivs_le (σ := fun t => σ (-t))
    (IsSmoothFunctionFamily.comp_left hσ contDiff_neg) ha he h1 l
  obtain ⟨D, hD⟩ := h2.exists_norm_pathDerivs_le hσ ha' he l
  refine ⟨max C D, fun t y => ?_⟩
  rcases le_total 0 t with ht | ht
  · exact (hD t ht y).trans (le_max_right _ _)
  · have h3 := hC (-t) (neg_nonneg.2 ht) y
    rw [norm_pathDerivs_neg_time he hσ, neg_neg] at h3
    exact h3.trans (le_max_left _ _)

end Ends

variable (u : (y : Y) → TangentSpace (𝓡 3) y) in
/-- The terms without derivatives in the linearised equations. -/
def potentialMap (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : SpinorPair →L[ℝ] SpinorPair :=
  sliceTerm u 0 he y +
    (fieldMap 1 (direction he u y) (A t y) (φ t y)).toContinuousLinearMap

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) [CompactSpace Y]

include hu hu0

/-- The terms without derivatives have bounded derivatives. -/
theorem hasBoundedDerivs_potentialMap {A φ : ℝ → Y → ℍ[ℝ]} (hA : HasBoundedDerivs e A)
    (hφ : HasBoundedDerivs e φ) : HasBoundedDerivs e (potentialMap he u A φ) := by
  have h1 : HasBoundedDerivs e fun _ => direction he u :=
    hasBoundedDerivs_const he (contMDiff_direction he u hu hu0)
  have h2 : HasBoundedDerivs e fun _ => sliceTerm u 0 he :=
    hasBoundedDerivs_const he (contMDiff_sliceTerm hu hu0 ⟨contMDiff_const, contMDiff_const⟩)
  have h3 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] =>
      (fieldMap 1 p.1 p.2.1 p.2.2).toContinuousLinearMap :=
    contDiff_clm_apply_iff.2 fun V => (contDiff_fieldTerm 1).fun_comp
      (f := fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] => (p.1, p.2.1, p.2.2, V)) (by fun_prop)
  exact (h2.prodMk he ((h1.prodMk he (hA.prodMk he hφ)).comp he h3)).comp he
    (contDiff_fst.add contDiff_snd)

variable {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
  (hV0 : MemLp (fun p : ℝ × Y => V p.1 p.2) 2 (volume.prod (frameVolume e)))
  (hV1 : ∀ k, MemLp (fun p : ℝ × Y => pathDeriv e V p.1 p.2 (unit k)) 2
    (volume.prod (frameVolume e)))

include hV hV0 hV1

/-- **The derivatives of a solution** are bounded by its mean square and by the right side. -/
private theorem exists_enorm_pathDerivs_le (hA : HasBoundedDerivs e A) (hφ : HasBoundedDerivs e φ)
    {E : ℝ → Y → SpinorPair}
    (hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => E p.1 p.2) {δ : ℝ}
    (hδ : 0 < δ) (hEδ : HasPathBound e (fun t => Real.exp (-(δ * |t|))) E univ)
    (h : ∀ t p, pathHessian he u 1 A φ V t p + pathQuadratic (direction he u p) (V t p) (V t p) =
      E t p) (l : List (Fin 4)) : ∃ (C : ℝ≥0) (L : ℝ), ∀ s y, ‖pathDerivs e V l s y‖ₑ ≤
        C * (sobolevSize (cylinderFrame e) (slab Y L) 0 (shift s fun p => V p.1 p.2) +
          ENNReal.ofReal (Real.exp (-(δ * |s|)))) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hP := hasBoundedDerivs_potentialMap (he := he) hu hu0 hA hφ
  have hPb (k : ℕ) : supSize (cylinderFrame e) univ k
      (fun p : ℝ × Y => potentialMap he u A φ p.1 p.2) < ⊤ := by
    have h1 : HasPathBound e (fun _ => 1) (potentialMap he u A φ) univ := fun l =>
      (hP.exists_norm_le l).imp fun C hC p _ => (hC p.1 p.2).trans_eq (mul_one C).symm
    obtain ⟨C, hC⟩ := h1.exists_supSize_le he hP.contMDiff (fun _ => zero_le_one) k
    exact (hC univ 1 fun _ _ => le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hw0 (t : ℝ) : 0 ≤ Real.exp (-(δ * |t|)) := (Real.exp_pos _).le
  have hEb (k : ℕ) : supSize (cylinderFrame e) univ k (fun p : ℝ × Y => E p.1 p.2) < ⊤ := by
    obtain ⟨C, hC⟩ := hEδ.exists_supSize_le he hE hw0 k
    exact (hC univ 1 fun p _ => Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg hδ.le (abs_nonneg _)))).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hd (i : Fin 4) : frameDeriv (cylinderFrame e) i (fun p : ℝ × Y => V p.1 p.2) =
      fun p => pathDeriv e V p.1 p.2 (unit i) :=
    funext fun p => (pathDeriv_unit_eq_frameDeriv (hV.mdifferentiableAt (by simp)) i).symm
  have h1 : sobolevSize (cylinderFrame e) univ 1 (fun p : ℝ × Y => V p.1 p.2) < ⊤ := by
    rw [sobolevSize_succ, ENNReal.add_lt_top, ENNReal.sum_lt_top]
    simp only [hd, sobolevSize_zero, Measure.restrict_univ, frameVolume_cylinderFrame he]
    exact ⟨hV0.2, fun i _ => (hV1 i).2⟩
  obtain ⟨C, L, hC⟩ := exists_supSize_shift_le he isDiracSymbol_symbolBilin hP.contMDiff hPb
    (contMDiff_quadraticBilin (contMDiff_direction he u hu hu0)) hV hE (fun p => by
      simp only [hd, ← h, pathHessian, potentialMap, add_apply, add_assoc]
      rfl) hEb h1 l.length
  obtain ⟨D, hD⟩ := hEδ.exists_supSize_le he hE hw0 (l.length + 4)
  refine ⟨C * (1 + D * (Real.exp (δ * |L|)).toNNReal), L, fun s y => ?_⟩
  have h2 := (supSize_shift_le s hE he (K := slab Y L) (L := {p | |p.1 - s| ≤ |L|})
    (fun p hp => ?_) _).trans (hD _ (Real.exp (δ * |L|) * Real.exp (-(δ * |s|))) fun p hp => ?_)
  · refine (enorm_pathDerivs_le he hV s y l).trans ((hC s).trans ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
    push_cast
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((add_le_add le_rfl h2).trans ?_)
    rw [add_mul, one_mul, mul_add, ← mul_assoc]
    exact add_le_add le_self_add le_add_self
  · change |p.1 + s - s| ≤ _
    rw [add_sub_cancel_right]
    exact (abs_le.2 hp.1).trans (le_abs_self L)
  · rw [← Real.exp_add, Real.exp_le_exp]
    have h3 := abs_sub_abs_le_abs_sub s p.1
    rw [abs_sub_comm] at h3
    nlinarith [show |p.1 - s| ≤ |L| from hp]

variable [PreconnectedSpace Y] {w : ℝ → Y → Fin 3 → ℝ} {r r' S : ℝ} {v₀ v₁ b b' : Y → Fin 3 → ℝ}
  {x y : MonopoleFloer.Field Y}

/-- **Solutions near approximate trajectories decay** exponentially with all derivatives, if the
limits are monopoles that are not degenerate. -/
theorem exists_norm_pathDerivs_le_exp
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (hw0 : ∀ t p, t ≤ -S → w t p = r • v₀ p - b p) (hw1 : ∀ t p, S ≤ t → w t p = r' • v₁ p - b' p)
    (hq : IsTame he u (perturbation v₀ b r)) (hq' : IsTame he u (perturbation v₁ b' r'))
    (hx : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v₀ b r) x)
    (hy : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v₁ b' r') y)
    (hxN : MonopoleFloer.IsNondegenerate he u (perturbation v₀ b r) (blowUp e x))
    (hyN : MonopoleFloer.IsNondegenerate he u (perturbation v₁ b' r') (blowUp e y))
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hAx : HasEnd e (fun p => imQ (x.1 p)) fun t => A (-t)) (hφx : HasEnd e x.2 fun t => φ (-t))
    (hAy : HasEnd e (fun p => imQ (y.1 p)) A) (hφy : HasEnd e y.2 φ)
    (h : ∀ t p, pathError he u w A φ t p + pathHessian he u 1 A φ V t p +
      pathQuadratic (direction he u p) (V t p) (V t p) = 0) :
    ∃ δ > 0, ∀ l, ∃ B, ∀ t y, ‖pathDerivs e V l t y‖ ≤ B * Real.exp (-(δ * |t|)) := by
  have h0 (t : ℝ) (p : Y) : pathHessian he u 1 A φ V t p +
      pathQuadratic (direction he u p) (V t p) (V t p) = -pathError he u w A φ t p := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← add_assoc]
    exact h t p
  have hE := contMDiff_pathError (he := he) hu hu0 hA hφ hw
  obtain ⟨δ, hδ, hEδ⟩ := exists_norm_pathDerivs_pathError_le (he := he) hu hu0 hA hφ hw hw0 hw1
    hx.toIsStationary hy.toIsStationary hAx hφx hAy hφy
  have hQδ : HasPathBound e (fun t => Real.exp (-(δ * |t|))) (fun t p => -pathError he u w A φ t p)
      univ := .clm he hE (-ContinuousLinearMap.id ℝ SpinorPair) (fun t => (Real.exp_pos _).le)
    fun l => (hEδ l).imp fun C hC p _ => hC p.1 p.2
  have hl := exists_enorm_pathDerivs_le hu hu0 hV hV0 hV1
    (hasBoundedDerivs_of_hasEnd he hA (imQCLM.contMDiff.comp hx.smooth.1)
      (imQCLM.contMDiff.comp hy.smooth.1) hAx hAy)
    (hasBoundedDerivs_of_hasEnd he hφ hx.smooth.2 hy.smooth.2 hφx hφy) hE.neg hδ hQδ h0
  obtain ⟨K, hK⟩ := hEδ []
  obtain ⟨hi, -⟩ := integrable_norm_sq_pathFields he hV hV0
  -- the decay in mean square at one end
  have key {σ : ℝ} (hσ : |σ| = 1) {r : ℝ} {v b : Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y}
      (hq : IsTame he u (perturbation v b r))
      (hx : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b r) x)
      (hxN : MonopoleFloer.IsNondegenerate he u (perturbation v b r) (blowUp e x))
      (hAx : HasEnd e (fun p => imQ (x.1 p)) fun t => A (σ * t))
      (hφx : HasEnd e x.2 fun t => φ (σ * t)) := by
    have hσt {t : ℝ} (ht : 0 ≤ t) : |σ * t| = t := by rw [abs_mul, hσ, one_mul, abs_of_nonneg ht]
    have hlim : Tendsto (fun t => σ * t) atTop (cocompact ℝ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_id.congr' ((eventually_ge_atTop 0).mono fun t ht => (hσt ht).symm)
    refine exists_integral_pathFields_le hV hu hu0 hq hx hxN hi hδ (abs_nonneg K) hσ (A := A)
      (φ := φ) ?_ fun η hη => ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht y
      have h1 := hK (σ * t) y
      rw [hσt ht] at h1
      rw [h0, norm_neg]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
    · filter_upwards [hAx.eventually_norm_sub_le hη, hφx.eventually_norm_sub_le hη,
        hlim.eventually (eventually_norm_le he hV hV0 hδ (hl []) hη)]
        with t h1 h2 h3 y using ⟨h1 y, h2 y, h3 y⟩
  obtain ⟨δ₁, hδ₁, hl₁⟩ := key (σ := -1) (by simp) hq hx hxN (by simpa only [neg_one_mul] using hAx)
    (by simpa only [neg_one_mul] using hφx)
  obtain ⟨δ₂, hδ₂, hl₂⟩ := key (σ := 1) (by simp) hq' hy hyN (by simpa only [one_mul] using hAy)
    (by simpa only [one_mul] using hφy)
  obtain ⟨δ', hδ', k0, k1, k2⟩ : ∃ δ' > 0, δ' ≤ δ ∧ 2 * δ' ≤ δ₁ ∧ 2 * δ' ≤ δ₂ :=
    ⟨min δ (min (δ₁ / 2) (δ₂ / 2)), by positivity, min_le_left _ _, by
      linarith [(min_le_right δ _).trans (min_le_left (δ₁ / 2) (δ₂ / 2))], by
      linarith [(min_le_right δ _).trans (min_le_right (δ₁ / 2) (δ₂ / 2))]⟩
  refine ⟨δ', hδ', fun l => ?_⟩
  obtain ⟨C, L, hC⟩ := hl l
  obtain ⟨C₁, R₁, h1⟩ := hl₁ L
  obtain ⟨C₂, R₂, h2⟩ := hl₂ L
  set R := max R₁ R₂
  obtain ⟨B, hB⟩ := (isCompact_slab (Y := Y) R).exists_bound_of_continuousOn
    (contMDiff_pathDerivs he hV l).continuous.continuousOn
  have h3 (s : ℝ) (hs : R < |s|) : ∫ t in Icc (s - L) (s + L), ‖pathFields he hV t‖ ^ 2 ≤
      (|C₁| + |C₂|) * Real.exp (-(δ' * |s|)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    rcases le_total 0 s with h3 | h3
    · rw [abs_of_nonneg h3] at hs ⊢
      have h4 := h2 s ((le_max_right _ _).trans hs.le)
      rw [one_mul] at h4
      exact h4.trans (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
        (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity))
    · rw [abs_of_nonpos h3] at hs ⊢
      have h4 := h1 (-s) ((le_max_left _ _).trans hs.le)
      rw [neg_one_mul, neg_neg] at h4
      exact h4.trans (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity))
  refine ⟨max (|B| * Real.exp (δ' * R)) (C * (√(|C₁| + |C₂|) + 1)), fun s y => ?_⟩
  rcases le_or_gt |s| R with hs | hs
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    exact ((hB (s, y) ⟨abs_le.1 hs, trivial⟩).trans (le_abs_self B)).trans
      (le_mul_of_one_le_right (abs_nonneg B) (Real.one_le_exp (by nlinarith)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have h4 := hC s y
  rw [sobolevSize_shift_eq he hV hV0, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.exp_pos _).le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  refine h4.trans ?_
  rw [mul_assoc, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Real.exp_le_exp.2 ?_)) C.coe_nonneg
  · refine (Real.sqrt_le_sqrt (h3 s hs)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  · exact neg_le_neg (mul_le_mul_of_nonneg_right k0 (abs_nonneg s))

end SeibergWitten.VortexSurface
