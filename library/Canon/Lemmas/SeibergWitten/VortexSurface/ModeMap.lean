/-
Modes as linear maps that decay away from the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLinear
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeField
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowFibre

/-!
# Modes as linear maps

The modes of both types along a holomorphic curve are variations of the vortex, with values that
depend linearly on a spinor. They decay exponentially away from the curve.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_modeValue_sq_le`: the decay.
* `SeibergWitten.VortexSurface.exists_modeMap`: they are continuous families of linear maps, and far
  from the curve these are small for narrow vortices.
* `SeibergWitten.VortexSurface.exists_modeMap_alphaPart`: the modes of the first type.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Exponential decay beats powers. -/
private theorem pow_four_mul_exp_neg_le {c s ρ x : ℝ} (hc : 0 < c) (hs : 0 < s) (hρ : 0 < ρ)
    (hx : s ≤ x) : ρ ^ 4 * Real.exp (-(c * (ρ * x))) ≤ 24 / (c * s) ^ 4 := by
  have hx0 := hs.trans_le hx
  have h5 := Real.pow_div_factorial_le_exp (c * (ρ * x)) (by positivity) 4
  have h6 : (c * (ρ * s)) ^ 4 ≤ (c * (ρ * x)) ^ 4 := by gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  norm_num [Nat.factorial] at h5
  linarith [mul_pow ρ (c * s) 4, mul_left_comm ρ c s]

/-- **The variations of a vortex decay exponentially.** -/
theorem exists_norm_modeValue_sq_le {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {ρ r x : ℝ} {q w : ℍ[ℝ]}, 0 ≤ ρ → 0 ≤ r → ‖q‖ ≤ x → ‖w‖ ≤ x →
      ‖modeValue κ g ρ r q w‖ ^ 2 ≤ C * ρ ^ 2 * Real.exp (-(c * (ρ * r))) * x ^ 2 := by
  obtain ⟨F, -, -, ⟨c, C, hc, hF⟩, -, hF'⟩ := exists_modeDensity hg hκ
  have hC : 0 ≤ C := by
    have h1 := (hF 0 le_rfl).1
    rw [hF' 0 le_rfl, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    exact (by positivity : (0 : ℝ) ≤ _).trans h1
  refine ⟨c, C, hc, hC, fun {ρ r x q w} hρ hr hq hw => ?_⟩
  have h1 := (hF (ρ * r) (by positivity)).1
  rw [hF' _ (by positivity)] at h1
  rw [norm_modeValue_sq]
  refine (mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg q) hq 2) (sq_nonneg _)) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) hw 2) (sq_nonneg _))).trans_eq (add_mul _ _ _).symm)
        (sq_nonneg ρ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg x))
    (sq_nonneg ρ)).trans_eq ?_
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ M s : ℝ} {g : ℂ → ℝ}
  {σ : ℝ → Y → ℍ[ℝ]}

/-- **Modes are linear maps** that depend continuously on the point. Far from the curve they are
small. -/
theorem exists_modeMap (hg : IsProfile κ g) (hκ : 0 < κ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    {Q P : ℝ → Y → ℍ[ℝ] → ℍ[ℝ]} (hQ : ∀ t y, IsLinearMap ℝ (Q t y))
    (hP : ∀ t y, IsLinearMap ℝ (P t y))
    (hQc : ∀ w, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => Q p.1 p.2 w)
    (hPc : ∀ w, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2 w)
    (hM : ∀ t y w, ‖Q t y w‖ ≤ M * ‖w‖ ∧ ‖P t y w‖ ≤ M * ‖w‖) (hs : 0 < s) :
    ∃ C, 0 ≤ C ∧ ∀ ρ, 0 < ρ → ∃ T : ℝ → Y → ℍ[ℝ] →L[ℝ] SpinorPair,
      Continuous (fun p : ℝ × Y => T p.1 p.2) ∧
      (∀ t y w, T t y w = modeValue κ g ρ ‖σ t y‖ (Q t y w) (P t y w)) ∧
      ∀ t y w, s ≤ ‖σ t y‖ → (ρ * ‖T t y w‖) ^ 2 ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_norm_modeValue_sq_le hg hκ
  refine ⟨C * M ^ 2 * (24 / (c * s) ^ 4), by positivity, fun ρ hρ => ?_⟩
  let T (t : ℝ) (y : Y) : ℍ[ℝ] →ₗ[ℝ] SpinorPair :=
    { toFun := fun w => modeValue κ g ρ ‖σ t y‖ (Q t y w) (P t y w)
      map_add' := fun a b => by rw [(hQ t y).map_add, (hP t y).map_add, modeValue_add]
      map_smul' := fun a b => by
        rw [(hQ t y).map_smul, (hP t y).map_smul, modeValue_smul, RingHom.id_apply] }
  refine ⟨fun t y => (T t y).toContinuousLinearMap, continuous_clm_apply.2 fun w =>
    (contMDiff_modeValue hg hρ hn hn1 hv hv1 hσ hσv (q := fun t y => Q t y w)
      (w := fun t y => P t y w) (hQc w) (hPc w)).continuous, fun t y w => rfl, fun t y w hs' => ?_⟩
  have h1 := h hρ.le (norm_nonneg (σ t y)) (hM t y w).1 (hM t y w).2
  have h2 := mul_le_mul_of_nonneg_left (pow_four_mul_exp_neg_le hc hs hρ hs')
    (by positivity : 0 ≤ C * M ^ 2 * ‖w‖ ^ 2)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)).trans (le_of_eq_of_le ?_ (h2.trans_eq ?_))
  · ring
  · ring

/-- The modes of the first type as linear maps. -/
theorem exists_modeMap_alphaPart [CompactSpace Y] {Ω : Set (ℝ × Y)} {P B : ℝ → Y → ℍ[ℝ]}
    (hg : IsProfile κ g) (hκ : 0 < κ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hs : 0 < s) :
    ∃ C, 0 ≤ C ∧ ∀ ρ, 0 < ρ → ∃ T : ℝ → Y → ℍ[ℝ] →L[ℝ] SpinorPair,
      Continuous (fun p : ℝ × Y => T p.1 p.2) ∧
      (∀ (w : ℝ → Y → ℍ[ℝ]) t y, mode v e κ g ρ σ
        (fun t y => alphaPart (v t y) (direction he u y) (w t y)) t y = T t y (w t y)) ∧
      ∀ t y w, s ≤ ‖σ t y‖ → (ρ * ‖T t y w‖) ^ 2 ≤ C * ‖w‖ ^ 2 := by
  choose M hM using fun k : Fin 4 => hσ.exists_norm_le [k]
  have hα (w : ℍ[ℝ]) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => alphaPart (v p.1 p.2) (direction he u p.2) w :=
    (contMDiff_alphaMap (he := he) hn hv).clm_apply contMDiff_const
  have hadd (t : ℝ) (y : Y) := (alphaMap (v t y) (direction he u y)).map_add
  have hsmul (t : ℝ) (y : Y) := (alphaMap (v t y) (direction he u y)).map_smul
  simp only [alphaMap_apply] at hadd hsmul
  let Q (t : ℝ) (y : Y) (w : ℍ[ℝ]) : ℍ[ℝ] :=
    star (normalVector e σ t y (alphaPart (v t y) (direction he u y) w)) * imQ (v t y)
  have hQ (t : ℝ) (y : Y) : IsLinearMap ℝ (Q t y) :=
    ⟨fun a b => by simp only [Q, hadd, normalVector_add, star_add, add_mul],
      fun a b => by simp only [Q, hsmul, normalVector_smul, Quaternion.star_smul, smul_mul_assoc]⟩
  have hQc (w : ℍ[ℝ]) : IsSmoothFunctionFamily fun t y =>
      star (normalVector e σ t y (alphaPart (v t y) (direction he u y) w)) * imQ (v t y) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (starQuaternionCLM.contMDiff.comp
      (contMDiff_normalVector (N := fun t y => alphaPart (v t y) (direction he u y) w) he
        hσ.contMDiff (hα w))) (imQCLM.contMDiff.comp hv)
  obtain ⟨C, hC, h⟩ := exists_modeMap (M := ∑ k, M k + 1) hg hκ hn hn1 hv hv1 hσ.contMDiff
    hσ.imQ_mul hQ (fun t y => ⟨hadd t y, hsmul t y⟩) hQc hα (fun t y w => by
      have h1 : ‖alphaPart (v t y) (direction he u y) w‖ ≤ ‖w‖ :=
        le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
          (norm_sq_eq (φ := w) (hv1 t y) (hn1 y)).symm) (norm_nonneg w)
      have h2 : 0 ≤ ∑ k, M k := Finset.sum_nonneg fun k _ => (norm_nonneg _).trans (hM k t y).1
      refine ⟨?_, h1.trans (le_mul_of_one_le_left (norm_nonneg w) (by linarith))⟩
      rw [norm_mul, norm_star, norm_imQ (hv1 t y), mul_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg w))
      rw [normalVector, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_smul, norm_unit, mul_one]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hM k t y).1 h1 (norm_nonneg _)
        ((norm_nonneg _).trans (hM k t y).1))) hs
  refine ⟨C, hC, fun ρ hρ => ?_⟩
  obtain ⟨T, hT, hTm, hTs⟩ := h ρ hρ
  exact ⟨T, hT, fun w t y => by simp only [mode, hTm, Q], hTs⟩

end SeibergWitten.VortexSurface
