/-
The variation of a vortex along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeField
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeVector
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexFactors

/-!
# The variation of a vortex

The centre of a vortex along the zeros of a section `σ` may move by a normal field. The change of
the field is the mode of the normal field with a correction of order zero.

## Main results

* `SeibergWitten.VortexSurface.modeVariation`: the variation of the vortex.
* `SeibergWitten.VortexSurface.contMDiff_modeVariation`: it is smooth.
* `SeibergWitten.VortexSurface.modeCorrection`: the correction.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The variation of a vortex** if its centre moves by the normal field `w`. -/
def modeVariation (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ)
    (P σ B : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (w : ℍ[ℝ]) : SpinorPair :=
  WithLp.toLp 2 ((ρ * √(κ / 2) * -massFactor g (ρ * ‖σ t y‖)) • star (modeVector he u v P σ t y w),
    ρ • (moveFactor g (ρ * ‖σ t y‖) • w -
      (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) + 2 * moveFactor g (ρ * ‖σ t y‖)) * ⟪w, σ t y⟫) • B t y +
        (1 / 2 * turnFactor g (ρ * ‖σ t y‖) * ⟪w, σ t y * imQ (direction he u y)⟫) •
          (B t y * imQ (direction he u y))))

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ ρ : ℝ} {g : ℂ → ℝ}
  {P B σ η : ℝ → Y → ℍ[ℝ]}

/-- The product of the variation of a vortex with the spinor of the vortex. -/
theorem modeVariation_snd_mul (t : ℝ) (y : Y) (w : ℍ[ℝ]) :
    (modeVariation he u v κ g ρ P σ B t y w).snd * imQ (direction he u y) *
        star (vortexSpinor κ g ρ σ B t y) = (ρ * √(κ / 2)) •
      ((moveFactor g (ρ * ‖σ t y‖) • w - (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) +
          2 * moveFactor g (ρ * ‖σ t y‖)) * ⟪w, σ t y⟫) • B t y +
        (1 / 2 * turnFactor g (ρ * ‖σ t y‖) * ⟪w, σ t y * imQ (direction he u y)⟫) •
          (B t y * imQ (direction he u y))) * imQ (direction he u y) *
        ((2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • star (σ t y) +
          (massFactor g (ρ * ‖σ t y‖) * Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • star (B t y))) := by
  have h1 : √(2 * κ) = 2 * √(κ / 2) := by
    rw [show 2 * κ = 2 ^ 2 * (κ / 2) by ring, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq two_pos.le]
  have h2 : star (vortexSpinor κ g ρ σ B t y) = √(κ / 2) •
      ((2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • star (σ t y) +
        (massFactor g (ρ * ‖σ t y‖) * Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • star (B t y)) := by
    rw [vortexSpinor, h1, ← massFactor, star_add, Quaternion.star_smul, Quaternion.star_smul]
    module
  rw [modeVariation, WithLp.toLp_snd, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

section Smooth

variable (hg : IsProfile κ g) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
  (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)

include hg hρ hn hn1 hv hv1 hσ hσv hB hη

/-- The variation of a vortex is smooth. -/
theorem contMDiff_modeVariation (hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => modeVector he u v P σ p.1 p.2 (η p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => modeVariation he u v κ g ρ P σ B p.1 p.2 (η p.1 p.2) := by
  have h1 := contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ hσv
  have h2 := contMDiff_slope_smul hg hρ hn hn1 hv hv1 hσ hσv
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × Y => direction he u p.2 := hn.comp contMDiff_snd
  have h4 : ContDiff ℝ ∞ fun x : ((ℝ × (Fin 3 → ℝ)) × ((ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]))) × ℍ[ℝ] =>
      (WithLp.toLp 2 ((ρ * √(κ / 2) * -(1 - ρ ^ 2 * ⟪x.1.2.1.1, x.1.2.1.1⟫ *
        Real.exp x.1.1.1 ^ 2)) • x.2,
      ρ • ((Real.exp x.1.1.1 * (1 + ρ ^ 2 * ⟪x.1.2.1.1, x.1.2.1.2⟫)) • x.1.2.2.2 -
        (1 / 2 * (Real.exp (-x.1.1.1) * (1 - ρ ^ 2 * ⟪x.1.2.1.1, x.1.2.1.1⟫ *
          Real.exp x.1.1.1 ^ 2) * ⟪x.1.2.2.2, x.1.2.1.2⟫ + 2 * (Real.exp x.1.1.1 *
            (1 + ρ ^ 2 * ⟪x.1.2.1.1, x.1.2.1.2⟫)) * ⟪x.1.2.2.2, x.1.2.1.1⟫)) • x.1.2.2.1 +
        (1 / 2 * (Real.exp (-x.1.1.1) * (1 - ρ ^ 2 * ⟪x.1.2.1.1, x.1.2.1.1⟫ *
          Real.exp x.1.1.1 ^ 2)) * ⟪x.1.2.2.2, x.1.2.1.2 * imQ x.1.1.2⟫) •
            (x.1.2.2.1 * imQ x.1.1.2))) : SpinorPair) := by
    have h5 : ContDiff ℝ ∞ fun x : ((ℝ × (Fin 3 → ℝ)) × ((ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]))) × ℍ[ℝ] =>
      imQ x.1.1.2 := imQCLM.contDiff.comp contDiff_fst.fst.snd
    have h6 {f g : ((ℝ × (Fin 3 → ℝ)) × ((ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]))) × ℍ[ℝ] → ℍ[ℝ]}
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => ⟪f x, g x⟫ :=
        hf.inner ℝ hg
    have i1 := h6 contDiff_fst.snd.fst.fst contDiff_fst.snd.fst.fst
    have i2 := h6 contDiff_fst.snd.snd.snd contDiff_fst.snd.fst.snd
    have i3 := h6 contDiff_fst.snd.fst.fst contDiff_fst.snd.fst.snd
    have i4 := h6 contDiff_fst.snd.snd.snd contDiff_fst.snd.fst.fst
    have i5 := h6 contDiff_fst.snd.snd.snd (contDiff_fst.snd.fst.snd.mul h5)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp (by fun_prop)
  refine (h4.comp_contMDiff (((h1.prodMk_space h3).prodMk_space ((hσ.prodMk_space h2).prodMk_space
    (hB.prodMk_space hη))).prodMk_space (starQuaternionCLM.contMDiff.comp hX))).congr fun p => ?_
  simp only [modeVariation, turnFactor, moveFactor, massFactor, real_inner_smul_right,
    smul_mul_assoc, real_inner_self_eq_norm_sq, Function.comp_apply]
  congr 5 <;> ring_nf

end Smooth

/-- The terms of order zero in the variation of a vortex. -/
def modeCorrection (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ)
    (P σ B : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 ((ρ * √(κ / 2) * -massFactor g (ρ * ‖σ t y‖)) •
          (⟪w, σ t y * imQ (direction he u y)⟫ • (star (lineForm he v t y - (1 / 2 : ℝ) • P t y) *
            imQ (v t y)) - pathDirac he u P σ t y * imQ (direction he u y) * star w),
        ρ • ((1 / 2 * turnFactor g (ρ * ‖σ t y‖) * ⟪w, σ t y * imQ (direction he u y)⟫) •
            (B t y * imQ (direction he u y)) -
          (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) + 2 * moveFactor g (ρ * ‖σ t y‖)) * ⟪w, σ t y⟫) •
            B t y))
      map_add' w w' := by
        rw [← WithLp.toLp_add, Prod.mk_add_mk]
        congr 2
        · rw [inner_add_left, star_add, mul_add]
          module
        · rw [inner_add_left, inner_add_left]
          module
      map_smul' c w := by
        rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk]
        congr 2
        · rw [real_inner_smul_left, Quaternion.star_smul, mul_smul_comm]
          module
        · rw [real_inner_smul_left, real_inner_smul_left]
          module }

/-- The variation of a vortex is the mode of the normal field with a correction of order zero. -/
theorem mode_add_modeCorrection (t : ℝ) (y : Y) :
    mode v e κ g ρ σ η t y + modeCorrection he u v κ g ρ P σ B t y (η t y) =
      modeVariation he u v κ g ρ P σ B t y (η t y) := by
  rw [mode, modeValue, modeCorrection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, modeVariation, ← WithLp.toLp_smul, ← WithLp.toLp_add, Prod.smul_mk,
    Prod.mk_add_mk, ← massFactor, ← moveFactor]
  congr 2
  · simp only [modeVector, star_sub, star_add, star_mul, star_star, star_imQ, Quaternion.star_smul,
      mul_neg, neg_mul, add_mul, smul_mul_assoc, mul_assoc]
    module
  · module

/-- The correction is smooth. -/
theorem contMDiff_modeCorrection (hg : IsProfile κ g) (hρ : 0 < ρ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
    (hX : ∀ w, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => modeVector he u v P σ p.1 p.2 w) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] SpinorPair) ∞
      fun p : ℝ × Y => modeCorrection he u v κ g ρ P σ B p.1 p.2 := by
  refine contMDiff_clm_of_apply fun w => ?_
  have h1 : IsSmoothFunctionFamily fun t y => star (normalVector e σ t y w) * imQ (v t y) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (starQuaternionCLM.contMDiff.comp (contMDiff_normalVector (N := fun _ _ => w) he hσ
        contMDiff_const)) (imQCLM.contMDiff.comp hv)
  refine ((contMDiff_modeVariation (κ := κ) (η := fun _ _ => w) hg hρ hn hn1 hv hv1 hσ hσv hB
    contMDiff_const (hX w)).sub (contMDiff_modeValue (κ := κ) (w := fun _ _ => w)
      (q := fun t y => star (normalVector e σ t y w) * imQ (v t y)) hg hρ hn hn1 hv hv1 hσ hσv h1
        contMDiff_const)).congr fun p => ?_
  exact eq_sub_of_add_eq' (mode_add_modeCorrection (η := fun _ _ => w) p.1 p.2)

end SeibergWitten.VortexSurface
