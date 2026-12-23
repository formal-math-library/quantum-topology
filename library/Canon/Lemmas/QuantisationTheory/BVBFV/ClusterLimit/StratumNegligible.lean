/-
Products of factors carry no mass near the kernel of a projection of configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ClusterFactors
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# No mass near the kernel of a projection

Let `R` be a projection of configurations onto relative coordinates.  At radius `r` the kernel is
kept and the image of `R` is scaled by `r`, in velocities and in the width as well.  If each factor
of a product, read at radius `r`, is bounded on velocities which respect the scales and tends
uniformly to a homogeneous flat factor, and the product of the flat factors integrates to zero
over the image of `R`, then the product carries no mass near the kernel.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.radiusScale`: configurations seen at a radius.
* `QuantisationTheory.BVBFV.ClusterLimit.factorValue`: the value of a product on a frame.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_negligible_of_projection`: no mass near the kernel
  of a projection, factor by factor.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Metric Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Projection

variable {n : ℕ} {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}

/-- Configurations with the image of the projection `R` scaled by `r`. -/
def radiusScale (R : Z →L[ℝ] Z) (r : ℝ) : Z →L[ℝ] Z :=
  ContinuousLinearMap.id ℝ Z - R + r • R

/-- Velocities of configuration and width at radius `r`. -/
def scaleVelocity (R : Z →L[ℝ] Z) (r : ℝ) : Z × ℝ →L[ℝ] Z × ℝ :=
  (radiusScale R r).prodMap (r • ContinuousLinearMap.id ℝ ℝ)

/-- The value at width `h` of a product of forms in configuration and width on a frame. -/
def factorValue {ι : Type} (L : List ι) (q : ι → ℕ)
    (η : ∀ i, ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) (b : Fin N → Z) (h : ℝ) (w : Z) : ℝ :=
  wedgeValue (L.map fun i => (⟨q i, η i h w⟩ : HomForm (Z × ℝ))) fun k => (b k, 0)

theorem radiusScale_apply (R : Z →L[ℝ] Z) (r : ℝ) (w : Z) :
    radiusScale R r w = w - R w + r • R w :=
  rfl

/-- A velocity tame with one constant is so with every larger one. -/
theorem IsSeamTame.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : J → X →L[ℝ] ℝ} {D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {C C' : ℝ} {z : X}
    {σ : ℝ} {v : X × ℝ} (h : IsSeamTame H D C z σ v) (hσ : 0 ≤ σ) (hC : C ≤ C') :
    IsSeamTame H D C' z σ v := by
  obtain ⟨h1, h2, t, lam, hlam, ht, hsq, hlow, hhigh, hH, hD⟩ := h
  refine ⟨h1.trans hC, h2.trans hC, t, lam, hlam, ht.trans hC, hsq.trans hC, hlow, fun hs => ?_,
    fun j => ?_, fun a => ?_⟩
  · exact ⟨(hhigh hs).1.trans (mul_le_mul_of_nonneg_right hC hσ),
      (hhigh hs).2.trans (mul_le_mul_of_nonneg_right hC hσ)⟩
  · exact ⟨(hH j).1, fun hs => ⟨((hH j).2 hs).1.trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _)),
      ((hH j).2 hs).2.trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))⟩⟩
  · exact ⟨(hD a).1, fun hs => ⟨((hD a).2 hs).1.trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
      ((hD a).2 hs).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩⟩

variable [FiniteDimensional ℝ Z] {R : Z →L[ℝ] Z}

/-- The kernel of a projection times its image. -/
def splitEquiv (hR : ∀ w, R (R w) = R w) :
    (LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) ≃L[ℝ] Z :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1 : Z) + p.2
      map_add' := fun p p' => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c p => by simp [smul_add]
      invFun := fun w => (⟨w - R w, by simp [hR]⟩, ⟨R w, ⟨w, rfl⟩⟩)
      left_inv := fun p => by
        obtain ⟨⟨x, hx⟩, ⟨_, w, rfl⟩⟩ := p
        have hx' : R x = 0 := hx
        have h : R (x + R w) = R w := by rw [map_add, hx', hR, zero_add]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show x + R w - R (x + R w) = x
          rw [h, add_sub_cancel_right]
        · exact h
      right_inv := fun w => sub_add_cancel w (R w) }

theorem splitEquiv_apply (hR : ∀ w, R (R w) = R w)
    (p : LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) :
    splitEquiv hR p = (p.1 : Z) + p.2 :=
  rfl

/-- The projection in split coordinates. -/
theorem apply_splitEquiv (hR : ∀ w, R (R w) = R w)
    (p : LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) :
    R (splitEquiv hR p) = p.2 := by
  obtain ⟨⟨x, hx⟩, ⟨_, w, rfl⟩⟩ := p
  rw [splitEquiv_apply, map_add, show R x = 0 from hx]
  exact (zero_add _).trans (hR w)

theorem radiusScale_splitEquiv (hR : ∀ w, R (R w) = R w) (r : ℝ)
    (p : LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) :
    radiusScale R r (splitEquiv hR p) = splitEquiv hR (p.1, r • p.2) := by
  rw [radiusScale_apply, apply_splitEquiv, splitEquiv_apply, splitEquiv_apply]
  simp

theorem det_radiusScale (hR : ∀ w, R (R w) = R w) (r : ℝ) :
    LinearMap.det (radiusScale R r).toLinearMap =
      r ^ finrank ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z)) := by
  have h : (radiusScale R r).toLinearMap =
      (splitEquiv hR).toLinearEquiv.toLinearMap ∘ₗ
        (LinearMap.id.prodMap (r • LinearMap.id)) ∘ₗ
          (splitEquiv hR).toLinearEquiv.symm.toLinearMap := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨p, rfl⟩ := (splitEquiv hR).surjective w
    simp [radiusScale_splitEquiv]
  rw [h, LinearMap.det_conj, LinearMap.det_prodMap]
  simp

/-- A product at radius `r` on a frame of configurations. -/
theorem wedgeValue_scaleVelocity (hR : ∀ w, R (R w) = R w) (r : ℝ) (b : Basis (Fin N) ℝ Z)
    (l : List (HomForm (Z × ℝ))) :
    wedgeValue (l.map (·.comp (scaleVelocity R r))) (fun k => (b k, (0 : ℝ))) =
      r ^ finrank ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z)) *
        wedgeValue l fun k => (b k, (0 : ℝ)) := by
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l N
  rw [wedgeValue_map_comp, ← hΩ, ← hΩ]
  set Ψ := Ω.compLinearMap (LinearMap.inl ℝ Z ℝ)
  have h : ∀ v : Fin N → Z, Ω (fun k => (v k, (0 : ℝ))) = Ψ v := fun v => rfl
  rw [show (⇑(scaleVelocity R r) ∘ fun k => (b k, (0 : ℝ))) =
      fun k => (((radiusScale R r).toLinearMap ∘ ⇑b) k, (0 : ℝ)) from funext fun k => by
    simp [scaleVelocity], h, h, Ψ.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  rw [Basis.det_comp, det_radiusScale hR]
  ring

variable [MeasurableSpace Z] [BorelSpace Z] [Fintype J] [Fintype K]
  {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

/-- **No mass near the kernel of a projection, factor by factor.** -/
theorem exists_negligible_of_projection (hR : ∀ w, R (R w) = R w) (μ : Measure Z)
    [μ.IsAddHaarMeasure] (μ₁ : Measure (LinearMap.ker (R : Z →ₗ[ℝ] Z))) [μ₁.IsAddHaarMeasure]
    (ν : Measure (LinearMap.range (R : Z →ₗ[ℝ] Z))) [ν.IsAddHaarMeasure] (b : Basis (Fin N) ℝ Z)
    (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0) :
    ∃ C, ∀ (S : Set Z), IsCompact S → ∀ (r₀ : ℝ), 0 < r₀ →
      ∀ {ι : Type} (L : List ι) (q : ι → ℕ)
        (η flat : ∀ i, ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) (R₀ : ℝ), 0 ≤ R₀ →
      ∀ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) →
        (∀ w, w - R w ∈ S → ‖R w‖ ≤ 1 → ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ i ∈ L,
          ∀ u : Fin (q i) → Z × ℝ, (∀ k, IsSeamTame H D C w σ (u k)) →
            |flat i σ w u| ≤ R₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀,
              |(η i (r * σ) (radiusScale R r w)).compContinuousLinearMap (scaleVelocity R r) u -
                flat i σ w u| ≤ κ r) →
        (∀ i ∈ L, ∀ c : ℝ, 0 < c → ∀ w, w - R w ∈ S → ∀ σ, 0 < σ →
          (flat i (c * σ) (radiusScale R c w)).compContinuousLinearMap (scaleVelocity R c) =
            flat i σ w) →
        AEStronglyMeasurable (factorValue L q flat b 1) μ →
        (∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (factorValue L q η b h) μ) →
        (∀ᵐ x ∂μ₁, x.1 ∈ S → ∫ y, factorValue L q flat b 1 (x.1 + y.1) ∂ν = 0) →
        ∀ χ : Z → ℝ, Continuous χ → HasCompactSupport χ → (∀ w, w - R w ∉ S → χ w = 0) →
        ∀ θ : Z → ℝ, Continuous θ → (∀ y, |θ y| ≤ 1) → (∀ y, 1 < ‖y‖ → θ y = 0) →
        ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
          |∫ w, χ w * θ (r⁻¹ • R w) * factorValue L q η b h w ∂μ| ≤ ε := by
  set P := splitEquiv hR
  set P' : (LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) →L[ℝ] Z :=
    P.toContinuousLinearMap
  have hne : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Z →L[ℝ] F), g ≠ 0 →
      g.comp P' ≠ 0 := fun {F} _ _ g hg h => hg (ContinuousLinearMap.ext fun w => by
    simpa [P'] using DFunLike.congr_fun h (P.symm w))
  obtain ⟨C, hC⟩ := exists_negligible_of_factors (H := fun j => (H j).comp P')
    (D := fun a => (D a).comp P') μ₁ ν (b.map P.symm.toLinearEquiv) (fun j => hne _ (hH j))
    (fun a => hne _ (hD a))
  refine ⟨max C (‖P'‖ * C), fun S hS r₀ hr₀ ι L q η flat R₀ hR₀ κ hκ hfac hhom hΦm hfm hzero
    χ hχ hχc hχS θ hθ hθ1 hθ0 ε hε => ?_⟩
  set d := finrank ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z))
  set S₁ : Set (LinearMap.ker (R : Z →ₗ[ℝ] Z)) := Subtype.val ⁻¹' S
  have hS₁ : IsCompact S₁ :=
    (Submodule.closed_of_finiteDimensional _).isClosedEmbedding_subtypeVal.isCompact_preimage hS
  have hfst : ∀ p, P p - R (P p) = (p.1 : Z) := fun p => by
    rw [apply_splitEquiv, splitEquiv_apply, add_sub_cancel_right]
  -- the factors in split coordinates
  set P₂ := P'.prodMap (ContinuousLinearMap.id ℝ ℝ)
  set a : ℝ → (LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) × ℝ → ∀ i,
      ((LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) × ℝ)
        [⋀^Fin (q i)]→L[ℝ] ℝ := fun r p i =>
    (if r = 0 then flat i p.2 (P p.1) else
      (η i (r * p.2) (radiusScale R r (P p.1))).compContinuousLinearMap
        (scaleVelocity R r)).compContinuousLinearMap P₂
  have hframe : ∀ l : List (HomForm (Z × ℝ)),
      wedgeValue (l.map (·.comp P₂)) (fun k => ((b.map P.symm.toLinearEquiv) k, (0 : ℝ))) =
        wedgeValue l fun k => (b k, (0 : ℝ)) := fun l => by
    rw [wedgeValue_map_comp]
    exact congrArg (wedgeValue l) (funext fun k => by simp [P₂, P'])
  -- the measures
  have : ((μ₁.prod ν).map P).IsAddHaarMeasure :=
    P.isAddHaarMeasure_map _
  have hμ' : ∀ {g : Z → ℝ}, AEStronglyMeasurable g μ →
      AEStronglyMeasurable (fun p => g (P p)) ((μ₁.restrict S₁).prod ν) := fun hg => by
    rw [Measure.restrict_prod_eq_prod_univ S₁]
    exact ((hg.mono_ac (Measure.absolutelyContinuous_isAddHaarMeasure _ μ)).comp_measurable
      P.continuous.measurable).restrict
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ g : Z → ℝ, ∫ w, g w ∂μ = c * ∫ p, g (P p) ∂μ₁.prod ν := by
    refine ⟨(μ.addHaarScalarFactor ((μ₁.prod ν).map P) : ℝ), fun g => ?_⟩
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ ((μ₁.prod ν).map P)]
    rw [integral_smul_nnreal_measure, show ∫ x, g x ∂(μ₁.prod ν).map P =
      ∫ p, g (P p) ∂μ₁.prod ν from P.toHomeomorph.measurableEmbedding.integral_map g]
    rfl
  have hε' : 0 < ε / (|c| + 1) := by positivity
  have key := hC S₁ hS₁ r₀ hr₀ L q a R₀ hR₀ κ hκ (fun h p => factorValue L q η b h (P p))
    (fun p => factorValue L q flat b 1 (P p))
    (fun x hx y hy σ hσ i hi u hu => ?_) (fun x hx y hy σ hσ => ?_) (hμ' hΦm)
    (hfm.mono fun h hh => hμ' hh)
    ((ae_restrict_iff' hS₁.measurableSet).2 (hzero.mono fun x hx hmem => hx hmem))
    (fun p => χ (P p)) (hχ.comp P.continuous) (hχc.comp_homeomorph P.toHomeomorph)
    (fun x hx y => hχS _ (by rw [hfst]; exact hx))
    (fun y => θ (y : Z)) (hθ.comp continuous_subtype_val) (fun y => hθ1 _)
    (fun y hy => hθ0 _ hy) (ε / (|c| + 1)) hε'
  · filter_upwards [key, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    filter_upwards [hr] with h hh
    rw [hc, abs_mul]
    have heq : ∀ p, θ (r⁻¹ • R (P p)) = θ ((r⁻¹ • p.2 : LinearMap.range (R : Z →ₗ[ℝ] Z)) : Z) :=
      fun p => by rw [apply_splitEquiv, Submodule.coe_smul]
    simp only [heq]
    refine (mul_le_mul_of_nonneg_left hh (abs_nonneg c)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hε.le]
  · have hw : P (x, y) - R (P (x, y)) ∈ S := by rw [hfst]; exact hx
    have hy' : ‖R (P (x, y))‖ ≤ 1 := by
      rw [apply_splitEquiv]
      exact mem_closedBall_zero_iff.1 hy
    have hv : ∀ k, IsSeamTame H D (max C (‖P'‖ * C)) (P (x, y)) σ (P₂ (u k)) := fun k => by
      obtain ⟨h1, h2, h3⟩ := (hu k).mono hσ.1.le (le_max_left C (‖P'‖ * C))
      refine ⟨?_, h2, h3⟩
      exact (P'.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hu k).1 (norm_nonneg _)).trans
        (le_max_right _ _))
    obtain ⟨h0, h1⟩ := hfac _ hw hy' σ hσ i hi _ hv
    refine ⟨?_, fun r hr => ?_⟩
    · simpa [a, Function.comp_def] using h0
    · simpa [a, hr.1.ne', Function.comp_def] using h1 r hr
  · have hmap : ∀ r, L.map (fun i => (⟨q i, a r ((x, y), σ) i⟩ : HomForm
        ((LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (R : Z →ₗ[ℝ] Z)) × ℝ))) =
        (L.map fun i => (⟨q i, if r = 0 then flat i σ (P (x, y)) else
          (η i (r * σ) (radiusScale R r (P (x, y)))).compContinuousLinearMap
            (scaleVelocity R r)⟩ : HomForm (Z × ℝ))).map (fun m : HomForm (Z × ℝ) => m.comp P₂) :=
          fun r => by
      rw [List.map_map]
      rfl
    refine ⟨?_, fun r hr => ?_⟩
    · rw [hmap, hframe]
      simp only [if_pos]
      have hl : (L.map fun i => (⟨q i, flat i σ (P (x, y))⟩ : HomForm (Z × ℝ))) =
          (L.map fun i => (⟨q i, flat i 1 (radiusScale R σ⁻¹ (P (x, y)))⟩ :
            HomForm (Z × ℝ))).map (fun m : HomForm (Z × ℝ) => m.comp (scaleVelocity R σ⁻¹)) := by
        rw [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        have h := hhom i hi σ⁻¹ (inv_pos.2 hσ.1) (P (x, y)) (by rw [hfst]; exact hx) σ hσ.1
        rw [inv_mul_cancel₀ hσ.1.ne'] at h
        simp only [Function.comp_apply]
        rw [← h]
        rfl
      rw [hl, wedgeValue_scaleVelocity hR, inv_pow, radiusScale_splitEquiv]
      rfl
    · rw [hmap, hframe]
      simp only [hr.1.ne', if_false]
      have hl : (L.map fun i => (⟨q i, (η i (r * σ)
          (radiusScale R r (P (x, y)))).compContinuousLinearMap (scaleVelocity R r)⟩ :
            HomForm (Z × ℝ))) =
          (L.map fun i => (⟨q i, η i (r * σ) (radiusScale R r (P (x, y)))⟩ :
            HomForm (Z × ℝ))).map (fun m : HomForm (Z × ℝ) => m.comp (scaleVelocity R r)) := by
        rw [List.map_map]
        rfl
      rw [hl, wedgeValue_scaleVelocity hR, radiusScale_splitEquiv]
      rfl

end Projection

end QuantisationTheory.BVBFV.ClusterLimit

end
