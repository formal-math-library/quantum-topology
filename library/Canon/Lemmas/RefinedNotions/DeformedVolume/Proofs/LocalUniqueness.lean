/-
Holonomies near that of a complete structure are determined by the turns of the meridians.
-/
import Canon.Bridge.Proofs.Hyperbolic.AnalyticSurgery
import Canon.Bridge.Proofs.Hyperbolic.Truncation

/-!
# Local uniqueness of the deformed holonomies

Near the inclusion of the group of a complete hyperbolic structure a representation in which the
meridians of the cusps turn through given small angles is unique up to conjugation.

## Main results

* `RefinedNotions.exists_isHolonomyConj_of_turn`
-/

noncomputable section

open Hyperbolic Set Topology
open Canon.UpperHalfSpace3 (toIsometryEquiv)
open scoped MatrixGroups Real

namespace RefinedNotions

/-- The isometry `f` turns by the angle `φ` about a geodesic. -/
def IsTurnBy (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (φ : ℝ) : Prop :=
  ∃ g : SL(2, ℂ), ∀ p, f (g • p) = g • UpperHalfSpace.axial (φ * Complex.I) p

/-- The matrix of a turn has the trace of the turn up to a sign. -/
theorem IsTurnBy.trace_eq {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} {φ : ℝ} (h : IsTurnBy f φ)
    {A : SL(2, ℂ)} (hA : f = moebius A) :
    A.1.trace = 2 * Real.cos (φ / 2) ∨ A.1.trace = -(2 * Real.cos (φ / 2)) := by
  obtain ⟨g, hg⟩ := h
  have h1 : (g * affineMatrix (φ * Complex.I) 0 * g⁻¹).1.trace = 2 * Real.cos (φ / 2) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, Matrix.trace_fin_two]
    have h2 := affineMatrix_apply (φ * Complex.I) 0
    rw [h2.1, h2.2.2.2]
    push_cast
    rw [Complex.two_cos]
    congr 2 <;> ring
  have h2 : ∀ p, A • p = (g * affineMatrix (φ * Complex.I) 0 * g⁻¹) • p := fun p => by
    have h3 := hg (g⁻¹ • p)
    rw [smul_inv_smul, hA] at h3
    rw [mul_smul, mul_smul]
    refine h3.trans (congrArg (g • ·) (UpperHalfSpace.ext ?_ ?_))
    · rw [affineMatrix_smul_z, add_zero]
      rfl
    · rw [affineMatrix_smul_t]
      rfl
  rcases eq_or_eq_neg_of_forall_smul_eq _ _ h2 with h | h
  · exact Or.inl ((congrArg Matrix.trace h).trans h1)
  · exact Or.inr ((congrArg Matrix.trace h).trans ((Matrix.trace_neg _).trans (congrArg _ h1)))

/-- **Local uniqueness.** Near the inclusion, the turns of the meridians determine a representation
up to conjugation. -/
theorem exists_isHolonomyConj_of_turn {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {k : ℕ} (c : S.CuspBasis k) :
    ∃ (F : Finset (S.Γ × UpperHalfSpace)) (δ : ℝ), 0 < δ ∧
      ∀ (φ : Fin k → ℝ) (ρ ρ' : S.Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)), (∀ i, |φ i| < δ) →
        (∀ y ∈ F, dist (ρ y.1 y.2) (y.1.1 y.2) < δ) →
        (∀ y ∈ F, dist (ρ' y.1 y.2) (y.1.1 y.2) < δ) →
        (∀ i, IsTurnBy (ρ (c.meridian i)) (φ i)) → (∀ i, IsTurnBy (ρ' (c.meridian i)) (φ i)) →
          IsHolonomyConj ρ ρ' := by
  classical
  obtain ⟨g, a, b, M₀, e, H, -, hm, hl, -⟩ := c.exists_isHoroballTruncationBy
  have hD := H.isCuspData (h' := fun i => 2 / ‖b i‖)
    fun i => (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  obtain ⟨K, ρ₀, U₀, -, -, -, -, -, -, -, -, -, hρ, htr, -, -, -, -, -, -, s, hs⟩ :=
    hD.exists_deformedStructures H.isUniformizingGroup (𝕜 := ℝ) Canon.CoreCover.actsLinearly_real
  obtain ⟨δ, hδ, hs⟩ := hs _ (Metric.ball_mem_nhds 0 one_pos)
  -- the member of the family conjugate to a representation near the inclusion
  have key : ∀ (φ : Fin _ → ℝ) (ρ : S.Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)), (∀ i, |φ i| < 1) →
      (∀ y ∈ s, dist (ρ ((otherGroupEquiv S.Γ).symm y.1) (UpperHalfSpace.toOther.symm y.2))
        (((otherGroupEquiv S.Γ).symm y.1).1 (UpperHalfSpace.toOther.symm y.2)) < δ) →
      (∀ i, IsTurnBy (ρ (c.meridian i)) (φ i)) →
      ∃ C : SL(2, ℂ), ∀ γ, isometryGroupEquiv (ρ γ) = toIsometryEquiv C *
        ρ₀ (fun i => 2 * Real.cos (φ i / 2) - 2) (otherGroupEquiv S.Γ γ) *
          (toIsometryEquiv C)⁻¹ := by
    intro φ ρ hφ hy ht
    obtain ⟨z, hz, hzU, C, hC⟩ := hs ((isometryGroupEquiv.toMonoidHom.comp ρ).comp
      (otherGroupEquiv S.Γ).symm.toMonoidHom) fun y hys => by
        obtain ⟨γ, hγ⟩ := (otherGroupEquiv S.Γ).surjective y.1
        obtain ⟨p, hp⟩ := UpperHalfSpace.toOther.surjective y.2
        have h1 := hy y hys
        rw [← hγ, ← hp, MulEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply] at h1
        rw [← hγ, ← hp]
        show dist (isometryGroupEquiv (ρ ((otherGroupEquiv S.Γ).symm (otherGroupEquiv S.Γ γ)))
          (UpperHalfSpace.toOther p)) _ < δ
        rw [MulEquiv.symm_apply_apply, isometryGroupEquiv_apply,
          show (otherGroupEquiv S.Γ γ).1 (UpperHalfSpace.toOther p) =
            UpperHalfSpace.toOther (γ.1 p) from otherGroupEquiv_smul γ p, IsometryEquiv.dist_eq]
        exact h1
    have hCγ : ∀ γ, isometryGroupEquiv (ρ γ) = toIsometryEquiv C * ρ₀ z (otherGroupEquiv S.Γ γ) *
        (toIsometryEquiv C)⁻¹ := fun γ => IsometryEquiv.ext fun p => by
      have h1 := hC (otherGroupEquiv S.Γ γ) (C⁻¹ • p)
      rw [smul_inv_smul] at h1
      refine Eq.trans ?_ (h1.trans ?_)
      · show _ = isometryGroupEquiv (ρ ((otherGroupEquiv S.Γ).symm (otherGroupEquiv S.Γ γ))) p
        rw [MulEquiv.symm_apply_apply]
      · rw [← map_inv]
        rfl
    have hzφ : z = fun i => 2 * (Real.cos (φ i / 2) : ℂ) - 2 := funext fun i => by
      set M := K z (H.translation i 0 1) *
        (H.meridianFrame i * Canon.UpperHalfSpace3.translationMatrix 1 * (H.meridianFrame i)⁻¹)
      have hM : ρ (c.meridian i) = moebius (C * M * C⁻¹) := by
        refine isometryGroupEquiv.injective ((hCγ _).trans ?_)
        rw [isometryGroupEquiv_moebius, map_mul, map_mul, map_inv, hm i]
        congr 2
        refine IsometryEquiv.ext fun q => (hρ z hzU _ q).trans ?_
        rw [Canon.UpperHalfSpace3.toIsometryEquiv_apply, mul_smul]
        exact congrArg (K z (H.translation i 0 1) • ·)
          (DFunLike.congr_fun (hD.meridian_eq_toIsometryEquiv i) q)
      have h1 : (C * M * C⁻¹).1.trace = 2 + z i := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
        exact htr z hzU i
      rcases (ht i).trace_eq hM with h | h
      · rw [← h, h1]
        ring
      · exfalso
        have h2 := congrArg Complex.re (h1.symm.trans h)
        have h3 : |(z i).re| < 1 := (Complex.abs_re_le_norm _).trans_lt
          ((norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.1 hz))
        have h4 : 0 < Real.cos (φ i / 2) := Real.cos_pos_of_mem_Ioo (by
          have := abs_lt.1 (hφ i)
          have := Real.two_le_pi
          constructor <;> linarith)
        have h5 : (-(2 * (Real.cos (φ i / 2) : ℂ))).re = -(2 * Real.cos (φ i / 2)) := by
          rw [Complex.neg_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [h5, Complex.add_re, Complex.re_ofNat] at h2
        linarith [(abs_lt.1 h3).1]
    exact ⟨C, fun γ => (hCγ γ).trans (by rw [hzφ])⟩
  refine ⟨s.image fun y => ((otherGroupEquiv S.Γ).symm y.1, UpperHalfSpace.toOther.symm y.2),
    min δ 1, lt_min hδ one_pos, fun φ ρ ρ' hφ h h' ht ht' => ?_⟩
  have hF : ∀ {ρ : S.Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)},
      (∀ y ∈ s.image fun y => ((otherGroupEquiv S.Γ).symm y.1, UpperHalfSpace.toOther.symm y.2),
        dist (ρ y.1 y.2) (y.1.1 y.2) < min δ 1) → ∀ y ∈ s,
      dist (ρ ((otherGroupEquiv S.Γ).symm y.1) (UpperHalfSpace.toOther.symm y.2))
        (((otherGroupEquiv S.Γ).symm y.1).1 (UpperHalfSpace.toOther.symm y.2)) < δ :=
    fun h y hy => (h _ (Finset.mem_image_of_mem _ hy)).trans_le (min_le_left _ _)
  obtain ⟨C, hC⟩ := key φ ρ (fun i => (hφ i).trans_le (min_le_right _ _)) (hF h) ht
  obtain ⟨C', hC'⟩ := key φ ρ' (fun i => (hφ i).trans_le (min_le_right _ _)) (hF h') ht'
  refine ⟨C' * C⁻¹, fun γ => isometryGroupEquiv.injective ?_⟩
  rw [map_mul, map_mul, map_inv, isometryGroupEquiv_moebius, hC, hC', map_mul, map_inv]
  group

end RefinedNotions
