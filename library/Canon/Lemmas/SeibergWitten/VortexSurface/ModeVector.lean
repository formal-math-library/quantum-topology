/-
The change of the connection of a vortex if its centre moves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.LineForm
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumBounds

/-!
# The change of the connection of a vortex

If the centre of a vortex along the zeros of a section `σ` moves by a normal field, then its
connection changes along a vector that is bounded by the normal field.

## Main results

* `SeibergWitten.VortexSurface.modeVector`: the vector.
* `SeibergWitten.VortexSurface.star_modeVector`: it in terms of the connection of the vacuum.
* `SeibergWitten.VortexSurface.exists_norm_modeVector_le`: the bounds.
-/

open Manifold SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Spinors of the line bundle in terms of one of them. -/
theorem eq_smul_add_smul {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {s w : ℍ[ℝ]}
    (hs : imQ v * s = s * imQ n) (hw : imQ v * w = w * imQ n) (h0 : s ≠ 0) {p q : ℝ}
    (hp : ⟪w, s⟫ = p * ‖s‖ ^ 2) (hq : ⟪w, s * imQ n⟫ = q * ‖s‖ ^ 2) :
    w = p • s + q • (s * imQ n) := by
  have h1 := inner_smul_add_inner_smul hv hn hs w
  have h2 : betaPart v n w = 0 := by
    rw [betaPart, hw, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, add_neg_cancel,
      smul_zero]
  refine smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) ?_
  simp only
  rw [h2, sub_zero, hp, hq] at h1
  rw [← h1]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The vector along which the connection of a vortex changes if its centre moves by the normal
field `w`. -/
def modeVector (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (P σ : ℝ → Y → ℍ[ℝ]) (t : ℝ)
    (y : Y) (w : ℍ[ℝ]) : ℍ[ℝ] :=
  w * imQ (direction he u y) * star (pathDirac he u P σ t y) -
    imQ (v t y) * (normalVector e σ t y w + ⟪w, σ t y * imQ (direction he u y)⟫ •
      (lineForm he v t y - (1 / 2 : ℝ) • P t y))

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {P σ : ℝ → Y → ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

section Formula

variable (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) {t : ℝ} {y : Y} {w G T : ℍ[ℝ]}
  (hw : imQ (v t y) * w = w * imQ (direction he u y)) {p q : ℝ} (h0 : σ t y ≠ 0)
  (hp : ⟪w, σ t y⟫ = p * ‖σ t y‖ ^ 2)
  (hq : ⟪w, σ t y * imQ (direction he u y)⟫ = q * ‖σ t y‖ ^ 2)
  (hG : G = star (normalVector e σ t y (σ t y)))
  (hT : T = G * imQ (v t y) -
    pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y))

include hn hn1 hv hv1 hσ hσv hw h0 hp hq hG hT

/-- The normal vectors of spinors of the line bundle. -/
theorem star_normalVector_eq : star (normalVector e σ t y w) = p • G + q • T -
    (q * ‖σ t y‖ ^ 2) • star (lineForm he v t y - (1 / 2 : ℝ) • P t y) := by
  have h1 := normalVector_eq_adjoint (e := e) (σ := σ) (t, y)
  simp only at h1
  rw [eq_smul_add_smul (hv1 t y) (hn1 y) (hσv t y) hw h0 hp hq, h1, map_add, map_smul, map_smul,
    ← h1, ← h1, normalVector_mul_imQ hn hn1 hv hσ hσv hv1 P, hT, hG]
  simp only [star_add, star_sub, Quaternion.star_smul, star_mul, star_star, star_imQ, neg_mul,
    mul_neg, mul_assoc]
  module

/-- **The change of the connection** in terms of the connection of the vacuum. -/
theorem star_modeVector : star (modeVector he u v P σ t y w) = p • T - q • G := by
  have hnn := imQ_mul_self_of_dotProduct_self (hn1 y)
  have hvv := imQ_mul_self_of_dotProduct_self (hv1 t y)
  have h1 := star_normalVector_eq hn hn1 hv hv1 hσ hσv hw h0 hp hq hG hT
  have h2 (x : ℍ[ℝ]) : x * imQ (direction he u y) * imQ (direction he u y) = -x := by
    rw [mul_assoc, hnn, mul_neg_one]
  have h3 (x : ℍ[ℝ]) : x * imQ (v t y) * imQ (v t y) = -x := by rw [mul_assoc, hvv, mul_neg_one]
  have h4 (x : ℍ[ℝ]) :
      x * star (σ t y) * imQ (v t y) = x * imQ (direction he u y) * star (σ t y) := by
    rw [mul_assoc, star_mul_imQ (hσv t y), ← mul_assoc]
  have h5 : star w = p • star (σ t y) - q • (imQ (direction he u y) * star (σ t y)) := by
    rw [eq_smul_add_smul (hv1 t y) (hn1 y) (hσv t y) hw h0 hp hq]
    simp only [star_add, Quaternion.star_smul, star_mul, star_imQ, neg_mul, smul_neg,
      sub_eq_add_neg]
  rw [modeVector, star_sub, star_mul, star_mul, star_mul, star_add, h1, Quaternion.star_smul, hq,
    star_star, star_imQ, star_imQ, h5, hT]
  simp only [mul_sub, sub_mul, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc, h2, h3, h4, smul_sub]
  module

end Formula

section Bounds

variable [CompactSpace Y]

/-- The terms of order zero have bounded derivatives. -/
theorem hasBoundedDerivs_lineForm (hv : HasBoundedDerivs e v) :
    HasBoundedDerivs e (lineForm he v) := by
  have h1 := (HasBoundedDerivs.pi he fun k => hv.pathDeriv he k).prodMk he (hv.prodMk he
    (HasBoundedDerivs.pi he fun i => hasBoundedDerivs_const he (contMDiff_spinCoeff (he := he) i)))
  have hQ := imQCLM.contDiff (n := ∞)
  exact h1.comp he (Φ := fun x : (Fin 4 → Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin 3 → ℍ[ℝ])) =>
    (1 / 2 : ℝ) • (∑ k, imQ (x.1 k) * unit k - imQ x.2.1 * ∑ i, x.2.2 i * imQ (Pi.single i 1)))
    (((ContDiff.sum fun k _ => (hQ.comp ((contDiff_apply ℝ _ k).comp contDiff_fst)).mul
      contDiff_const).sub ((hQ.comp (contDiff_fst.comp contDiff_snd)).mul (ContDiff.sum fun i _ =>
        ((contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_snd)).mul
          contDiff_const))).const_smul (1 / 2 : ℝ))

include hn

/-- The Dirac operator of fields with bounded derivatives. -/
theorem hasBoundedDerivs_pathDirac (hP : HasBoundedDerivs e P) (hσ : HasBoundedDerivs e σ) :
    HasBoundedDerivs e (pathDirac he u P σ) := by
  have h1 := ((HasBoundedDerivs.pi he fun k => hσ.pathDeriv he k).prodMk he
    (hasBoundedDerivs_dirac hn hσ)).prodMk he ((hP.prodMk he hσ).prodMk he
      (hasBoundedDerivs_const he hn))
  have h2 : pathDirac he u P σ = fun t y => ∑ k, star (unit k) * pathDeriv e σ t y (unit k) -
      dirac he u y 0 (σ t y) 0 - (1 / 2 : ℝ) • (star (P t y) * σ t y * imQ (direction he u y)) := by
    funext t y
    rw [pathDirac_eq_sub 0 P]
    simp [pathDirac_eq_sum, spinorDeriv]
  rw [h2]
  exact h1.comp he (Φ := fun x : ((Fin 4 → ℍ[ℝ]) × ℍ[ℝ]) × ((ℍ[ℝ] × ℍ[ℝ]) × (Fin 3 → ℝ)) =>
    ∑ k, star (unit k) * x.1.1 k - x.1.2 - (1 / 2 : ℝ) • (star x.2.1.1 * x.2.1.2 * imQ x.2.2))
    (((ContDiff.sum fun k _ => contDiff_const.mul ((contDiff_apply ℝ _ k).comp
      (contDiff_fst.comp contDiff_fst))).sub (contDiff_snd.comp contDiff_fst)).sub
        ((((starQuaternionCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp
          contDiff_snd))).mul (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).mul
            (imQCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))).const_smul (1 / 2 : ℝ)))

/-- The vector of the variation and its derivatives are bounded by the normal field. -/
theorem exists_norm_modeVector_le (hv : HasBoundedDerivs e v) (hP : HasBoundedDerivs e P)
    (hσ : HasBoundedDerivs e σ) : ∃ C, 0 ≤ C ∧
      (∀ t y w, ‖modeVector he u v P σ t y w‖ ≤ C * ‖w‖) ∧ ∀ N : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => N p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × Y => modeVector he u v P σ p.1 p.2 (N p.1 p.2)) ∧ ∀ t y k,
      ‖pathDeriv e (fun s z => modeVector he u v P σ s z (N s z)) t y (unit k)‖ ≤
        C * (‖N t y‖ + ‖pathDeriv e N t y (unit k)‖) := by
  have h1 := (((HasBoundedDerivs.pi he fun k => hσ.pathDeriv he k).prodMk he hσ).prodMk he
    ((hasBoundedDerivs_pathDirac hn hP hσ).prodMk he
      ((hasBoundedDerivs_lineForm (he := he) hv).prodMk he hP))).prodMk he (hv.prodMk he
        (hasBoundedDerivs_const he hn))
  let Φ (x : (((Fin 4 → ℍ[ℝ]) × ℍ[ℝ]) × (ℍ[ℝ] × (ℍ[ℝ] × ℍ[ℝ]))) × ((Fin 3 → ℝ) × (Fin 3 → ℝ))) :
      ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ x.2.2 * star x.1.2.1) -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ x.2.1)) ∘L
      (∑ k, (innerSL ℝ (x.1.1.1 k)).smulRight (unit k) +
        (innerSL ℝ (x.1.1.2 * imQ x.2.2)).smulRight (x.1.2.2.1 - (1 / 2 : ℝ) • x.1.2.2.2))
  have h2 (t : ℝ) (y : Y) (w : ℍ[ℝ]) : modeVector he u v P σ t y w =
      Φ (((fun k => pathDeriv e σ t y (unit k), σ t y), (pathDirac he u P σ t y,
        (lineForm he v t y, P t y))), (v t y, direction he u y)) w := by
    simp [Φ, modeVector, normalVector, real_inner_comm, mul_assoc, mul_add, Finset.mul_sum]
  have h3 : ContDiff ℝ ∞ Φ := by
    refine contDiff_clm_apply_iff.2 fun w => ?_
    have h4 : (fun x => Φ x w) = fun x => w * (imQ x.2.2 * star x.1.2.1) - imQ x.2.1 *
        (∑ k, ⟪x.1.1.1 k, w⟫ • unit k + ⟪x.1.1.2 * imQ x.2.2, w⟫ •
          (x.1.2.2.1 - (1 / 2 : ℝ) • x.1.2.2.2)) := by
      funext x
      simp [Φ, mul_add, Finset.mul_sum]
    rw [h4]
    have h5 := imQCLM.contDiff (n := ∞)
    have h6 := starQuaternionCLM.contDiff (n := ∞)
    have h7 : ContDiff ℝ ∞ fun x : (((Fin 4 → ℍ[ℝ]) × ℍ[ℝ]) × (ℍ[ℝ] × (ℍ[ℝ] × ℍ[ℝ]))) ×
        ((Fin 3 → ℝ) × (Fin 3 → ℝ)) => x.1 := contDiff_fst
    have h8 : ContDiff ℝ ∞ fun x : (((Fin 4 → ℍ[ℝ]) × ℍ[ℝ]) × (ℍ[ℝ] × (ℍ[ℝ] × ℍ[ℝ]))) ×
        ((Fin 3 → ℝ) × (Fin 3 → ℝ)) => imQ x.2.2 := h5.comp (contDiff_snd.comp contDiff_snd)
    exact (contDiff_const.mul (h8.mul (h6.comp (h7.snd.fst)))).sub
      ((h5.comp contDiff_snd.fst).mul ((ContDiff.sum fun k _ => ((((contDiff_apply ℝ _ k).comp
        h7.fst.fst)).inner ℝ contDiff_const).smul contDiff_const).add
          (((h7.fst.snd.mul h8).inner ℝ contDiff_const).smul
            (h7.snd.snd.fst.sub (h7.snd.snd.snd.const_smul (1 / 2 : ℝ))))))
  set A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t y => Φ (((fun k => pathDeriv e σ t y (unit k), σ t y),
    (pathDirac he u P σ t y, (lineForm he v t y, P t y))), (v t y, direction he u y))
  have h4 : HasBoundedDerivs e A := h1.comp he h3
  replace h2 (t : ℝ) (y : Y) (w : ℍ[ℝ]) : modeVector he u v P σ t y w = A t y w := h2 t y w
  obtain ⟨C, hC⟩ := h4.exists_norm_le []
  choose D hD using fun k => h4.exists_norm_le [k]
  simp only [h2]
  have h5 (t : ℝ) (y : Y) (w : ℍ[ℝ]) : ‖A t y w‖ ≤ |C| * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right ((hC t y).trans (le_abs_self C)) (norm_nonneg w))
  have hD0 : 0 ≤ ∑ k, |D k| := by positivity
  refine ⟨|C| + ∑ k, |D k|, by positivity, fun t y w => (h5 t y w).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hD0) (norm_nonneg w)), fun N hN => ⟨h4.contMDiff.clm_apply hN,
      fun t y k => ?_⟩⟩
  rw [pathDeriv_clm_apply (p := (t, y)) (h4.contMDiff.mdifferentiableAt (by simp))
    (hN.mdifferentiableAt (by simp)) (unit k)]
  have h6 := (ContinuousLinearMap.le_opNorm (pathDeriv e A t y (unit k)) (N t y)).trans
    (mul_le_mul_of_nonneg_right ((hD k t y).trans ((le_abs_self (D k)).trans (Finset.single_le_sum
      (f := fun k => |D k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))) (norm_nonneg _))
  have h7 := norm_nonneg (N t y)
  have h8 := norm_nonneg (pathDeriv e N t y (unit k))
  refine (norm_add_le_of_le h6 (h5 t y _)).trans ?_
  nlinarith [abs_nonneg C]

end Bounds

end SeibergWitten.VortexSurface
