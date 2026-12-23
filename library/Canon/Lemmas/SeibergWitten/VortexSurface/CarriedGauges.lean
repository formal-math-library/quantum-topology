/-
Gauge transforms in the frames to which an isometry carries them.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives

/-!
# Carried gauge transforms

An isometry carries pairs of a one-form and a spinor from one frame of a three-manifold to another
one. Gauge transforms of a pair are carried to gauge transforms. If the spinors are turned with
another phase, then the carried pair changes by a gauge transformation, too.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_gaugeField_eq`
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y}

/-- The derivatives of a carried function. -/
private theorem frameDeriv_comp (hT : T.Carries he u he' u') {γ : Y → ℂ}
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ γ) (y : Y) (k : Fin 3) :
    frameDeriv e' k (fun y => γ (T.map y)) y =
      ∑ l, T.matrix y k l • frameDeriv e l γ (T.map y) := by
  have h1 := mfderiv_comp y (hγ.mdifferentiableAt (by simp) (x := T.map y))
    (T.map.contMDiff.mdifferentiableAt (by simp) (x := y))
  change mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (γ ∘ T.map) y (e' k y) = _
  rw [h1]
  change mfderiv (𝓡 3) 𝓘(ℝ, ℂ) γ (T.map y) (mfderiv (𝓡 3) (𝓡 3) T.map y (e' k y)) = _
  rw [hT.mfderiv_frame, map_sum]
  exact Finset.sum_congr rfl fun l _ => map_smul _ _ _

/-- **Gauge transforms are carried to gauge transforms**, also if the spinors are turned with the
phase `exp (θ i)` besides. -/
theorem exists_gaugeField_eq (hT : T.Carries he u he' u') (hu0' : ∀ y, u' y ≠ 0) {θ : Y → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) {γ : Y → ℂ} (hγ : γ ∈ gaugeGroup Y)
    {x y : MonopoleFloer.Field Y}
    (hy : ∀ q, imQ (y.1 q) = T.form (fun _ q => imQ ((gaugeField he u γ x).1 q)) 0 q ∧
      y.2 q = T.spinor (fun _ => (gaugeField he u γ x).2) 0 q) :
    let T' : FrameTurn Y := { T with
      unit := fun y => spinorSMul (direction he' u' y) (exp (θ y * I)) (T.unit y)
      base := (gaugeField he' u' (fun y => exp (θ y * I)) (T.base, 0)).1 }
    let γ' (q : Y) : ℂ := γ (T.map q) * exp (-(θ q * I))
    γ' ∈ gaugeGroup Y ∧ ∃ y₁ : MonopoleFloer.Field Y,
      (∀ q, imQ (y₁.1 q) = T'.form (fun _ q => imQ (x.1 q)) 0 q ∧
        y₁.2 q = T'.spinor (fun _ => x.2) 0 q) ∧ gaugeField he' u' γ' y₁ = y := by
  intro T' γ'
  let δ (y : Y) : ℂ := exp (θ y * I)
  have hδ : δ ∈ gaugeGroup Y :=
    ⟨(ofRealCLM.contDiff.mul contDiff_const).cexp.comp_contMDiff hθ,
      fun y => norm_exp_ofReal_mul_I (θ y)⟩
  have hγT : (fun y => γ (T.map y)) ∈ gaugeGroup Y := ⟨hγ.1.comp T.map.contMDiff, fun y => hγ.2 _⟩
  have hγ' : γ' ∈ gaugeGroup Y := by
    refine (funext fun q => ?_ : (fun q => γ (T.map q) * (δ q)⁻¹) = γ') ▸
      mul_mem_gaugeGroup hγT (inv_mem_gaugeGroup hδ)
    rw [← exp_neg]
  let x₀ : MonopoleFloer.Field Y :=
    (fun q => T.matrix q *ᵥ x.1 (T.map q) + T.base q, fun q => T.turn q (x.2 (T.map q)))
  refine ⟨hγ', gaugeField he' u' δ x₀, fun q => ⟨?_, mul_assoc _ _ _⟩, ?_⟩
  · have h1 : (gaugeField he' u' δ x₀).1 q = T.matrix q *ᵥ x.1 (T.map q) + T'.base q :=
      funext fun k => add_sub_assoc _ _ _
    rw [h1, imQ_add, FrameTurn.form, rotQ_imQ]
  · have h1 : (fun q => δ q * γ' q) = fun q => γ (T.map q) := funext fun q => by
      rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [gaugeField_gaugeField hu0' hγ' hδ, h1]
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · have h2 : y.1 q = T.matrix q *ᵥ (gaugeField he u γ x).1 (T.map q) + T.base q := by
        have h2 := congrArg imVec (hy q).1
        rwa [FrameTurn.form, rotQ_imQ, ← imQ_add, imVec_imQ, imVec_imQ] at h2
      rw [h2]
      funext k
      change (T.matrix q *ᵥ x.1 (T.map q)) k + T.base q k -
        2 * ((γ (T.map q))⁻¹ * frameDeriv e' k (fun q => γ (T.map q)) q).im = _
      rw [hT.frameDeriv_comp hγ.1]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, gaugeField, Finset.mul_sum, im_sum,
        mul_sub, Finset.sum_sub_distrib, mul_smul_comm, smul_im, smul_eq_mul]
      rw [sub_add_eq_add_sub]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    · have h2 (n : Fin 3 → ℝ) (z : ℂ) (p : ℍ[ℝ]) :
          spinorSMul n z p = z.re • p - z.im • (p * imQ n) := by
        rw [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]
      refine Eq.trans ?_ (hy q).2.symm
      change spinorSMul _ _ (T.turn q (x.2 (T.map q))) = T.turn q (spinorSMul _ _ (x.2 (T.map q)))
      rw [h2, h2, map_sub, map_smul, map_smul, hT.turn_mul_direction]

end SeibergWitten.VortexSurface.FrameTurn.Carries
