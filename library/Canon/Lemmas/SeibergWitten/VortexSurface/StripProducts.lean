/-
Products with variations of the second type as functions on a strip.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.AdjointBound
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr
import Canon.Lemmas.SeibergWitten.VortexSurface.StripModes

/-!
# Products with variations of the second type

The products of a field over a cylinder with the variations of the second type for functions on a
strip are the products of these functions with one square integrable function.

## Main result

* `SeibergWitten.VortexSurface.exists_memLp_integral_stripComode_eq`: **this function.**
-/

open Manifold MeasureTheory SeibergWitten.DiscSurface Set SeibergWitten.LargeField
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {d κ ρ C : ℝ} {foot : ℝ × Y → ℝ × Y}
  {f : ℂ → ℝ} {g : ℕ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
  {L : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {V : ℝ → Y → SpinorPair}

/-- Smooth functions on a strip whose components have supports in the sets `W i`. -/
private def componentTests (W : Fin g → Set ℂ) : Submodule ℝ (ℂ → EuclideanSpace ℂ (Fin g)) where
  carrier := {b | ∀ i, IsPlaneTest (W i) fun z => b z i}
  add_mem' ha hb i := ⟨(ha i).1.add (hb i).1, (ha i).2.add (hb i).2,
    (tsupport_add _ _).trans (union_subset (ha i).3 (hb i).3)⟩
  zero_mem' _ := ⟨contDiff_const, .zero, by simp⟩
  smul_mem' c b hb i := ⟨(hb i).1.const_smul c, (hb i).2.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c _)).trans (hb i).3⟩

private theorem memLp_of_mem {b : ℂ → EuclideanSpace ℂ (Fin g)} (hb : b ∈ componentTests W) :
    MemLp b 2 :=
  (isPlaneTest_of_components hb).1.continuous.memLp_of_hasCompactSupport
    (isPlaneTest_of_components hb).2

/-- The norm of a square integrable function. -/
private theorem norm_eq_sqrt {v : Lp (EuclideanSpace ℂ (Fin g)) 2 (volume : Measure ℂ)}
    {w : ℂ → EuclideanSpace ℂ (Fin g)} (h : v =ᵐ[volume] w) : ‖v‖ = √(∫ z, ‖w z‖ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, L2.inner_def]
  congr 1
  refine integral_congr_ae (h.mono fun z hz => ?_)
  simp only [hz, real_inner_self_eq_norm_sq]

/-- **The products with the variations of the second type** are given by a function on the plane. -/
theorem exists_memLp_integral_stripComode_eq (hC : 0 ≤ C) (h : ∀ b : ℂ → EuclideanSpace ℂ (Fin g),
      (∀ i, IsPlaneTest (W i) fun z => b z i) →
        IsTestField univ (stripComode he u κ f σ d foot π L ρ b) ∧
          pathMean e (stripComode he u κ f σ d foot π L ρ b) ≤ C * √(∫ z, ‖b z‖ ^ 2))
    (hV : IsTestField univ V) : ∃ v : ℂ → EuclideanSpace ℂ (Fin g), MemLp v 2 ∧
      √(∫ z, ‖v z‖ ^ 2) ≤ C * pathMean e V ∧ ∀ b : ℂ → EuclideanSpace ℂ (Fin g),
        (∀ i, IsPlaneTest (W i) fun z => b z i) →
          ∫ p : ℝ × Y, ⟪V p.1 p.2, stripComode he u κ f σ d foot π L ρ b p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) = ∫ z, ⟪v z, b z⟫ := by
  let l : componentTests W →ₗ[ℝ] ℝ :=
    { toFun b := ∫ p : ℝ × Y, ⟪V p.1 p.2, stripComode he u κ f σ d foot π L ρ b.1 p.1 p.2⟫
        ∂(volume.prod (frameVolume e))
      map_add' a b := by
        rw [← integral_add (hV.isCompactPath.integrable_inner he (h a.1 a.2).1.isCompactPath)
          (hV.isCompactPath.integrable_inner he (h b.1 b.2).1.isCompactPath)]
        refine integral_congr_ae (.of_forall fun p => ?_)
        beta_reduce
        rw [← inner_add_right]
        congr 1
        simp only [stripComode, unitComode, comode, spread, Submodule.coe_add, Pi.add_apply,
          map_add, smul_add, mul_add, add_mul, Finset.sum_add_distrib, Quaternion.im_add,
          modeValue_add]
      map_smul' c b := by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        beta_reduce
        rw [← real_inner_smul_right]
        congr 1
        simp only [stripComode, unitComode, comode, spread, Submodule.coe_smul, Pi.smul_apply,
          map_smul, smul_comm _ c, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum,
          Quaternion.im_smul, modeValue_smul] }
  let T : componentTests W →ₗ[ℝ] Lp (EuclideanSpace ℂ (Fin g)) 2 (volume : Measure ℂ) :=
    { toFun b := (memLp_of_mem b.2).toLp b.1
      map_add' a b := rfl
      map_smul' c b := rfl }
  have hT (b : componentTests W) : ‖T b‖ = √(∫ z, ‖b.1 z‖ ^ 2) :=
    norm_eq_sqrt (memLp_of_mem b.2).coeFn_toLp
  have h1 (b : componentTests W) : |l b| ≤ C * pathMean e V * ‖T b‖ := by
    rw [hT]
    refine (hV.isCompactPath.abs_integral_inner_le he (h b.1 b.2).1.isCompactPath).trans ?_
    refine (mul_le_mul_of_nonneg_left (h b.1 b.2).2 (pathMean_nonneg _)).trans_eq (by ring)
  obtain ⟨v, hv, h2⟩ : ∃ v : Lp (EuclideanSpace ℂ (Fin g)) 2 (volume : Measure ℂ),
      ‖v‖ ≤ C * pathMean e V ∧ ∀ b, ⟪v, T b⟫ = l b := by
    have hCV : 0 ≤ C * pathMean e V := mul_nonneg hC (pathMean_nonneg _)
    rcases subsingleton_or_nontrivial (Lp (EuclideanSpace ℂ (Fin g)) 2 (volume : Measure ℂ)) with
      h2 | h2
    · refine ⟨0, norm_zero.trans_le hCV, fun b => ?_⟩
      have h3 := h1 b
      rw [Subsingleton.elim (T b) 0, norm_zero, mul_zero] at h3
      rw [inner_zero_left, abs_nonpos_iff.1 h3]
    obtain ⟨w, hw⟩ := exists_norm_eq (Lp (EuclideanSpace ℂ (Fin g)) 2 (volume : Measure ℂ))
      zero_le_one
    have h3 (b : componentTests W) : ‖(LinearMap.toSpanSingleton ℝ _ w ∘ₗ l) b‖ ≤
        C * pathMean e V * ‖T b‖ := by
      refine le_of_eq_of_le ?_ (h1 b)
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, norm_smul, hw, mul_one,
        Real.norm_eq_abs]
    obtain ⟨x, hx⟩ := LinearMap.exists_inner_eq_of_norm_le h3 w
    obtain ⟨v, y, rfl, hv, hy, -⟩ := LinearMap.exists_add_eq_of_norm_le hCV h3 hx
    refine ⟨v, by rwa [hw, mul_one] at hv, fun b => ?_⟩
    have h4 := hx b
    rw [inner_add_left, hy, add_zero, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h4
    exact h4
  refine ⟨v, Lp.memLp v, (norm_eq_sqrt (.refl _ _)).symm.trans_le hv, fun b hb => ?_⟩
  · refine (h2 ⟨b, hb⟩).symm.trans ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_of_mem hb).coeFn_toLp] with z hz
    exact congrArg (inner ℝ (v z)) hz

end SeibergWitten.VortexSurface
