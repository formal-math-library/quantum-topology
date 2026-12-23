/-
Rules for the deformed linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BetaMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.CrossTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Rules for the deformed linearised equations

The terms that are subtracted from the linearised Seiberg-Witten equations, to make them complex
linear, are of order zero. So the deformed equations obey the rule of Leibniz with the same symbol.

## Main results

* `SeibergWitten.VortexSurface.exists_deformedHessian_eq`: the terms of order zero.
* `SeibergWitten.VortexSurface.deformedHessian_smul_sub`: the rule of Leibniz.
* `SeibergWitten.VortexSurface.norm_deformedHessian_sub_le`: another connection and another spinor.
* `SeibergWitten.VortexSurface.exists_norm_pathHessian_sub_le`: the difference to the linearised
  equations.
* `SeibergWitten.VortexSurface.isCompactPath_deformedHessian`: the values on test fields.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hu hu0 hv hv1

/-- **The terms that are subtracted** are of order zero. -/
theorem exists_deformedHessian_eq : ∃ Z : Y → SpinorPair →L[ℝ] SpinorPair,
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z ∧
    (∀ (T : LinearTube e) (b : Y → Fin 3 → ℝ), T.IsAdapted he u v b → (∀ t, T.shear t = 0) →
      ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → Z (T p) = 0) ∧
    ∀ (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (θ : ℝ → ℝ) (δ : ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y),
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y) →
      deformedHessian he u (fun _ => v) s A φ θ δ V t y = pathHessian he u s A φ V t y -
        θ t • (Z y (V t y) + massTerm (betaPart (v y) (direction he u y) (φ t y) *
          imQ (direction he u y)) (V t y) + WithLp.toLp 2 (0, δ • (V t y).snd)) := by
  obtain ⟨Z, hZ, -, hZ0, h⟩ := exists_antilinearTerm_eq (he := he) hu hu0 hv hv1
  refine ⟨Z, hZ, hZ0, fun s A φ θ δ V t y hV => ?_⟩
  rw [deformedHessian, h s A φ V (t, y) hV]

variable {s t δ : ℝ} {y : Y} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {θ : ℝ → ℝ} {V : ℝ → Y → SpinorPair}

/-- **The rule of Leibniz.** -/
theorem deformedHessian_smul_sub {f : ℝ → Y → ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) :
    deformedHessian he u (fun _ => v) s A φ θ δ (fun t y => f t y • V t y) t y -
        f t y • deformedHessian he u (fun _ => v) s A φ θ δ V t y =
      pathHessian he u s A φ (fun t y => f t y • V t y) t y -
        f t y • pathHessian he u s A φ V t y := by
  obtain ⟨Z, -, -, h⟩ := exists_deformedHessian_eq (he := he) hu hu0 hv hv1
  have h1 : (WithLp.toLp 2 (0, δ • (f t y • V t y).snd) : SpinorPair) =
      f t y • WithLp.toLp 2 (0, δ • (V t y).snd) :=
    (WithLp.ofLp_injective 2) (Prod.ext (smul_zero _).symm (smul_comm _ _ _))
  rw [h s A φ θ δ V t y hV, h s A φ θ δ _ t y (hf.smul hV), map_smul, map_smul, h1]
  module

/-- **The deformed equations at another connection and another spinor.** -/
theorem norm_deformedHessian_sub_le (hs : s = 1 ∨ s = -1) (hθ : θ t ∈ Set.Icc 0 1)
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) :
    ‖deformedHessian he u (fun _ => v) s A' φ' θ δ V t y -
        deformedHessian he u (fun _ => v) s A φ θ δ V t y‖ ≤
      (2 * ‖φ' t y - φ t y‖ + ‖A' t y - A t y‖) * ‖V t y‖ := by
  obtain ⟨Z, -, -, h⟩ := exists_deformedHessian_eq (he := he) hu hu0 hv hv1
  have hn := dotProduct_direction_self he u (hu0 y)
  set n := direction he u y
  have h1 : betaPart (v y) n (φ' t y - φ t y) = betaPart (v y) n (φ' t y) -
      betaPart (v y) n (φ t y) := by
    simp only [betaPart, mul_sub, sub_mul]
    module
  have h2 : deformedHessian he u (fun _ => v) s A' φ' θ δ V t y -
      deformedHessian he u (fun _ => v) s A φ θ δ V t y =
        fieldTerm s n (A' t y - A t y) (φ' t y - φ t y) (V t y) -
          θ t • massTerm (betaPart (v y) n (φ' t y - φ t y) * imQ n) (V t y) := by
    rw [h s A φ θ δ V t y hV, h s A' φ' θ δ V t y hV, pathHessian_eq_add A φ A' φ', h1, sub_mul,
      map_sub, sub_apply]
    module
  have h3 : ‖θ t • massTerm (betaPart (v y) n (φ' t y - φ t y) * imQ n) (V t y)‖ ≤
      ‖φ' t y - φ t y‖ * ‖V t y‖ := by
    rw [norm_smul, norm_massTerm, norm_mul, norm_imQ hn, mul_one, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (by positivity) hθ.2).trans
      (mul_le_mul_of_nonneg_right (norm_betaPart_le (hv1 y) hn _) (norm_nonneg _))
  rw [h2]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_fieldTerm_le hs hn _ _ _) h3).trans_eq ?_)
  ring

/-- **The difference to the linearised equations.** It is smaller in tubes without shear. -/
theorem exists_norm_pathHessian_sub_le [CompactSpace Y] : ∃ C, 0 ≤ C ∧
    ∀ (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (θ : ℝ → ℝ) (δ : ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y),
      θ t ∈ Set.Icc 0 1 →
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y) →
      let D := ‖pathHessian he u s A φ V t y - deformedHessian he u (fun _ => v) s A φ θ δ V t y‖
      let β := ‖betaPart (v y) (direction he u y) (φ t y)‖
      D ≤ (C + β + |δ|) * ‖V t y‖ ∧
        ∀ (T : LinearTube e) (b : Y → Fin 3 → ℝ), T.IsAdapted he u v b → (∀ t, T.shear t = 0) →
          y ∈ T.image T.radius → D ≤ (β + |δ|) * ‖V t y‖ := by
  obtain ⟨Z, hZ, hZ0, h⟩ := exists_deformedHessian_eq (he := he) hu hu0 hv hv1
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (E := SpinorPair →L[ℝ] SpinorPair)
    isCompact_univ hZ.continuous.continuousOn
  refine ⟨|C|, abs_nonneg C, fun s A φ θ δ V t y hθ hV => ?_⟩
  have hn := dotProduct_direction_self he u (hu0 y)
  have h1 : ‖pathHessian he u s A φ V t y - deformedHessian he u (fun _ => v) s A φ θ δ V t y‖ ≤
      ‖Z y (V t y)‖ + (‖betaPart (v y) (direction he u y) (φ t y)‖ + |δ|) * ‖V t y‖ := by
    rw [h s A φ θ δ V t y hV, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hθ.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ?_
    rw [add_assoc]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
    rw [norm_massTerm, norm_mul, norm_imQ hn, mul_one, WithLp.norm_toLp_snd, norm_smul, add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ _) (abs_nonneg _)) _
  constructor
  · have h2 := (Z y).le_of_opNorm_le ((hC y trivial).trans (le_abs_self C)) (V t y)
    linarith
  · rintro T b hT hT0 ⟨p, hp, rfl⟩
    rwa [hZ0 T b hT hT0 p hp, zero_apply, norm_zero, zero_add] at h1

/-- The values on test fields. -/
theorem isCompactPath_deformedHessian {Ω : Set (ℝ × Y)}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hθ : Continuous θ) (hV : IsTestField Ω V) :
    IsCompactPath (deformedHessian he u (fun _ => v) s A φ θ δ V) := by
  obtain ⟨Z, hZ, -, h⟩ := exists_deformedHessian_eq (he := he) hu hu0 hv hv1
  have hN : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    imQCLM.continuous.comp ((contMDiff_direction he u hu hu0).continuous.comp continuous_snd)
  have hW : Continuous fun p : ℝ × Y => imQ (v p.2) :=
    imQCLM.continuous.comp (hv.continuous.comp continuous_snd)
  have hχ : Continuous fun p : ℝ × Y =>
      betaPart (v p.2) (direction he u p.2) (φ p.1 p.2) * imQ (direction he u p.2) :=
    ((hφ.continuous.add ((hW.mul hφ.continuous).mul hN)).const_smul (1 / 2 : ℝ)).mul hN
  have h1 := hV.1.continuous
  have h2 : IsCompactPath fun t y => θ t • (Z y (V t y) + massTerm (betaPart (v y)
      (direction he u y) (φ t y) * imQ (direction he u y)) (V t y) +
        (WithLp.toLp 2 (0, δ • (V t y).snd) : SpinorPair)) :=
    hV.isCompactPath.of_eq_zero ((hθ.comp continuous_fst).smul
      ((((hZ.continuous.comp continuous_snd).clm_apply h1).add
        ((massTerm.continuous.comp hχ).clm_apply h1)).add
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
            (continuous_const.prodMk (((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp
              h1).const_smul δ))))) fun t y h0 => by simp [h0]
  have h3 : deformedHessian he u (fun _ => v) s A φ θ δ V = _ := funext fun t => funext fun y =>
    h s A φ θ δ V t y (hV.1.mdifferentiableAt (by simp))
  rw [h3]
  exact (hV.pathHessian (he := he) hu hu0 hA hφ s).isCompactPath.sub h2

end SeibergWitten.VortexSurface
