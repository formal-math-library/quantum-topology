/-
Inverses of the linearised Seiberg-Witten equations at nearby pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.AffineTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.NearPairs
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Inverses at nearby pairs

Variations that move narrow vortices by less than their width change the linearised Seiberg-Witten
equations much, but the equations stay onto. Thus on square integrable paths the equations are
invertible at all pairs near an explicit pair if they are so at one of them.

## Main results

* `SeibergWitten.VortexSurface.IsUniformlyOnto.add`: estimates at nearby pairs.
* `SeibergWitten.VortexSurface.exists_isInvertible_of_isSlowlySmall`: **inverses at nearby pairs.**
* `SeibergWitten.VortexSurface.exists_forall_isInvertible`: the same for static pairs.
-/

open FloerAnalysis (fibreMul)
open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 40000

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

section Estimates

variable {v m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  {V : ℝ → Y → SpinorPair}

include hu hu0

/-- The uniform estimates at nearby fields, with given numbers. -/
theorem IsUniformlyOnto.add (h : IsUniformlyOnto he u v m τ ρ χ A φ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hB : ∃ B, ∀ t y, ‖A t y‖ ≤ B ∧ ‖φ t y‖ ≤ B) (hVs : IsSlowlySmall he u v m τ ρ χ V)
    (hρ1 : 1 ≤ ρ) (hρ : 400 ≤ ρ ^ τ) (hτ : 64 * τ ≤ 1) :
    IsUniformlyOnto he u v m (8 * τ) ρ χ (fun t y => A t y - 2 * star (V t y).fst)
      fun t y => φ t y + (V t y).snd := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hn := contMDiff_direction he u hu hu0
  have hA' := contMDiff_sub_two_mul_star_fst hA hV
  have hφ' := contMDiff_add_snd hφ hV
  have h1 := h.isSlowlyOnto hv h.continuous_plane h.continuous_cutoff hn.continuous hu hu0 hA hφ hρ0
    hB
  set L := hessianMap he A φ hu hu0 hA hφ
  set L' := hessianMap he (fun t y => A t y - 2 * star (V t y).fst)
    (fun t y => φ t y + (V t y).snd) hu hu0 hA' hφ'
  have hP (W : testFields Y) (t : ℝ) (y : Y) :
      ((L' - L) W).1 t y = shiftTerm (direction he u y) (V t y) (W.1 t y) :=
    hessianMap_sub_apply hu hu0 hA hφ hA' hφ' W t y
  have hz4 : ρ ^ (τ - 1 / 2) = ρ ^ τ / (ρ ^ (1 / 8 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
    norm_num
  have hz8 : ρ ^ (τ - 1) = ρ ^ τ / (ρ ^ (1 / 8 : ℝ)) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
    norm_num
  have h3 (W : testFields Y) := h.pathMean_shiftTerm_le hu hu0 hv hv1 hV.continuous hVs W
  simp only [← hP, hz4, hz8] at h3
  have h2 := h1.add (P := L' - L) (C := 4) (by norm_num) (by linarith) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by push_cast; linarith))
    (fun W => (h.pathMean_slowValue_le hu0 hv1 (isTestField_coe W).isCompactPath).trans
      (le_mul_of_one_le_left (pathMean_nonneg _) (by norm_num)))
    (fun W => (h3 W).1.trans_eq (by rw [← mul_div_assoc]; rfl))
    fun W => (h3 W).2.trans_eq (by
      change _ = 4 * ρ ^ τ * (pathFour e (fastVariation he u v m χ W.1) / (ρ ^ (1 / 8 : ℝ)) ^ 4 +
        pathFour e W.1 / (ρ ^ (1 / 8 : ℝ)) ^ 8)
      ring)
  rw [show L + (L' - L) = L' from LinearMap.ext fun W => add_sub_cancel _ _] at h2
  refine isUniformlyOnto_of_isSlowlyOnto hv h.continuous_plane h.continuous_cutoff
    hn.continuous hu hu0 hA' hφ' h2 hρ0 ?_ h.cutoff_mem h.dotProduct_plane_le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, mul_comm]
  exact le_rfl

end Estimates

section Inverses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
    ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))

omit [T2Space Y] in
include he hι in
/-- Maps that keep products are linear on test fields. -/
private theorem apply_smul_add_smul {V V' : ℝ → Y → SpinorPair} (hV : IsTestField univ V)
    (hV' : IsTestField univ V') (c c' : ℝ) :
    ι (fun t y => c • V t y + c' • V' t y) = c • ι V + c' • ι V' := by
  have hW : IsTestField univ fun t y => c • V t y + c' • V' t y :=
    (c • (⟨V, hV⟩ : testFields Y) + c' • (⟨V', hV'⟩ : testFields Y)).2
  have h1 {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
      ⟪ι (fun t y => c • V t y + c' • V' t y) - (c • ι V + c' • ι V'), ι U⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hι _ _ hW hU,
      hι _ _ hV hU, hι _ _ hV' hU, ← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hV.isCompactPath.integrable_inner he hU.isCompactPath).const_mul c)
        ((hV'.isCompactPath.integrable_inner he hU.isCompactPath).const_mul c')]
    simp only [inner_add_left, real_inner_smul_left, sub_self]
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  conv_lhs => rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [h1 hW, h1 hV, h1 hV']
  simp

variable [CompleteSpace H] {R : SquarePaths H →L[ℝ] SquarePaths H} {b b' : ℝ →ᵇ H →L[ℝ] H}
  {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
include hι hu hu0

omit [T2Space Y] [CompactSpace Y] in
/-- Estimates for the formal adjoint on test fields are estimates for all paths. -/
private theorem IsPairOperator.norm_adjoint_apply_le (h : IsPairOperator he u ι R b A φ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) {C : ℝ}
    (hC : ∀ V, IsTestField univ V → pathMean e V ≤ C * pathMean e (pathHessian he u (-1) A φ V))
    (f : SquarePaths H) :
    ‖adjoint R f‖ ≤ C * ‖greenOperator (adjoint R) (adjointTerm b) f‖ := by
  refine h.dense_adjoint.induction (P := fun f => ‖adjoint R f‖ ≤
    C * ‖greenOperator (adjoint R) (adjointTerm b) f‖) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) f
  rintro f ⟨V, hV, hf⟩
  rw [h.adjoint_apply_eq hV hf, hf, norm_eq_pathMean_of_inner hι hV,
    norm_eq_pathMean_of_inner hι (hV.pathHessian (he := he) hu hu0 hA hφ (-1))]
  exact hC V hV

end Inverses

include hu hu0

/-- **Inverses at nearby pairs**: if the linearised equations are invertible at one pair near the
explicit pair `(A, φ)`, they are so at all others. -/
theorem exists_isInvertible_of_isSlowlySmall {τ : ℝ} (hτ : 0 < τ) (hτ' : 64 * τ ≤ 1) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
      {V V' : ℝ → Y → SpinorPair} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {R : SquarePaths H →L[ℝ] SquarePaths H} {b b' : ℝ →ᵇ H →L[ℝ] H}, ρ₀ ≤ ρ →
      (Continuous fun p : ℝ × Y => v p.1 p.2) → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∃ B, ∀ t y, ‖A t y‖ ≤ B ∧ ‖φ t y‖ ≤ B) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V' p.1 p.2) →
      IsUniformlyOnto he u v m τ ρ χ A φ → IsSlowlySmall he u v m τ ρ χ V →
      IsSlowlySmall he u v m τ ρ χ V' →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (fun t y => A t y - 2 * star (V t y).fst)
        (fun t y => φ t y + (V t y).snd) →
      IsPairOperator he u ι R b' (fun t y => A t y - 2 * star (V' t y).fst)
        (fun t y => φ t y + (V' t y).snd) →
      (greenOperator R b).IsInvertible → (greenOperator R b').IsInvertible := by
  refine ⟨max 1 (400 ^ (1 / τ)), ?_⟩
  intro ρ v m χ A φ V V' H _ _ _ ι R b b' hρ hv hv1 hA hφ hB hV hV' h hVs hVs' hι hb hb' hi
  obtain ⟨hρ1, hρ⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  replace hρ : 400 ≤ ρ ^ τ := by
    have h1 := Real.rpow_le_rpow (by positivity) hρ hτ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ.ne', Real.rpow_one] at h1
  -- the segment between both pairs
  have h1 (z : ℝ) := hb.add_smul_sub hb' hu hu0 (contMDiff_sub_two_mul_star_fst hA hV)
    (contMDiff_add_snd hφ hV) (contMDiff_sub_two_mul_star_fst hA hV') (contMDiff_add_snd hφ hV')
    (fun V V' hV hV' => by simpa using apply_smul_add_smul (he := he) hι hV hV' 1 1)
    (fun c V hV => by simpa using apply_smul_add_smul (he := he) hι hV hV c 0) z
  have h2 (z : unitInterval) (f : SquarePaths H) : ‖adjoint R f‖ ≤
      ρ ^ (8 * τ) * (1 + ρ ^ (-1 / 4 : ℝ)) *
        ‖greenOperator (adjoint R) (adjointTerm (b + (z : ℝ) • (b' - b))) f‖ := by
    let U (t : ℝ) (y : Y) := (1 - (z : ℝ)) • V t y + (z : ℝ) • V' t y
    have hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2 :=
      ((contDiff_const_smul (1 - (z : ℝ))).contMDiff.comp hV).add
        ((contDiff_const_smul (z : ℝ)).contMDiff.comp hV')
    have h3 := h.add hu hu0 hv hv1 hA hφ hU hB (hVs.segment hVs'
      (contMDiff_direction he u hu hu0).continuous hv h.continuous_plane h.continuous_cutoff
        hV.continuous hV'.continuous (sub_nonneg.2 z.2.2) z.2.1 (sub_add_cancel _ _)) hρ1 hρ hτ'
    have h4 : IsPairOperator he u ι R (b + (z : ℝ) • (b' - b))
        (fun t y => A t y - 2 * star (U t y).fst) fun t y => φ t y + (U t y).snd := by
      convert h1 z using 3 with t y t y
      · change A t y - 2 * star ((1 - (z : ℝ)) • (V t y).fst + (z : ℝ) • (V' t y).fst) = _
        rw [star_add, Quaternion.star_smul, Quaternion.star_smul, mul_add, mul_smul_comm,
          mul_smul_comm]
        module
      · change φ t y + ((1 - (z : ℝ)) • (V t y).snd + (z : ℝ) • (V' t y).snd) = _
        module
    exact h4.norm_adjoint_apply_le hu hu0 hι (contMDiff_sub_two_mul_star_fst hA hU)
      (contMDiff_add_snd hφ hU) (fun W hW => h3.pathMean_le hu0 hv1 hρ0 hW) f
  have h3 := isInvertible_of_isBelow (Z := unitInterval)
    (T := fun z => greenOperator (adjoint R) (adjointTerm (b + (z : ℝ) • (b' - b)))) (by
      simp only [greenOperator, ← adjoint_fibreMul]
      fun_prop)
    (fun z => isBelow_id_add_comp dense_univ fun f _ => h2 z f) (z₀ := 0)
    (by simpa using isInvertible_greenOperator_adjoint hi) 1
  have h4 := isInvertible_greenOperator_adjoint h3
  simp only [greenOperator, ← adjoint_fibreMul, ContinuousLinearMap.adjoint_adjoint] at h4 ⊢
  simpa using h4

/-- **Inverses at static pairs** near an explicit pair. -/
theorem exists_forall_isInvertible {τ : ℝ} (hτ : 0 < τ) (hτ' : 64 * τ ≤ 1) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v m : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]} {x x' : MonopoleFloer.Field Y} {H : Type*}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : SquarePaths H →L[ℝ] SquarePaths H}
      {β γ : H →L[ℝ] H}, ρ₀ ≤ ρ → Continuous v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) (fun _ => A) (fun _ => φ) →
      IsSlowlyNear he u v m τ ρ A φ x → IsSlowlyNear he u v m τ ρ A φ x' →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ y => imQ (x.1 y)) (fun _ => x.2) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ (x'.1 y)) (fun _ => x'.2) →
      (greenOperator R (.const ℝ β)).IsInvertible →
        (greenOperator R (.const ℝ γ)).IsInvertible := by
  obtain ⟨ρ₀, h⟩ := exists_isInvertible_of_isSlowlySmall (he := he) hu hu0 hτ hτ'
  refine ⟨ρ₀, ?_⟩
  intro ρ v m A φ x x' H _ _ _ ι R β γ hρ hv hv1 hA hφ hU ⟨V, hx, hV⟩ ⟨V', hx', hV'⟩ hι hβ hγ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
  refine h hρ (hv.comp continuous_snd) (fun _ => hv1) (hA.comp contMDiff_snd)
    (hφ.comp contMDiff_snd) ⟨max B B', fun _ y => ⟨(hB y trivial).trans (le_max_left _ _),
      (hB' y trivial).trans (le_max_right _ _)⟩⟩ (hx.contMDiff.comp contMDiff_snd)
    (hx'.contMDiff.comp contMDiff_snd) hU hV hV' hι ?_ ?_
  · simpa only [hx.form_eq, hx.spinor_eq] using hβ
  · simpa only [hx'.form_eq, hx'.spinor_eq] using hγ

end SeibergWitten.VortexSurface
