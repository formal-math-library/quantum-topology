/-
Products of the terms of the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# Products of the terms of the linearised equations

The linearised Seiberg-Witten equations on the product consist of the symbol on the derivatives of a
variation, and of terms without derivatives, which contain the one-form of a connection and a
spinor. We compute the products of these terms.

## Main definitions

* `SeibergWitten.VortexSurface.crossTerm`, `SeibergWitten.VortexSurface.turnTerm`: products of a
  variation with a vector and a spinor, and with two vectors.

## Main results

* `SeibergWitten.VortexSurface.pathSymbol_pathSymbol_add`: the relation of Clifford.
* `SeibergWitten.VortexSurface.pathSymbol_fieldTerm_add`,
  `SeibergWitten.VortexSurface.pathSymbol_fieldTerm`: the symbol and a term without derivatives.
* `SeibergWitten.VortexSurface.fieldTerm_fieldTerm`: two terms without derivatives.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The vector `c` for `s = 1` and its conjugate for `s = -1`. -/
def sideValue (s : ℝ) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun c := c.re + s • c.im
  map_add' a b := by ext <;> simp
  map_smul' r a := by ext <;> simp <;> ring

theorem sideValue_one (c : ℍ[ℝ]) : sideValue 1 c = c := by
  ext <;> simp [sideValue]

theorem sideValue_neg_one (c : ℍ[ℝ]) : sideValue (-1) c = star c := by
  ext <;> simp [sideValue]

/-- The products of a pair with a vector and a spinor. -/
def crossTerm (s : ℝ) (V : SpinorPair) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] SpinorPair :=
  LinearMap.mk₂ ℝ (fun c χ => WithLp.toLp 2 (star (sideValue s c) * (V.snd * star χ),
      sideValue s c * (V.fst * χ)))
    (fun c c' χ => (WithLp.ofLp_injective 2) (Prod.ext (by simp [add_mul]) (by simp [add_mul])))
    (fun r c χ => (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp)))
    (fun c χ χ' => (WithLp.ofLp_injective 2) (Prod.ext (by simp [mul_add]) (by simp [mul_add])))
    (fun r c χ => (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp)))

theorem crossTerm_apply (s : ℝ) (V : SpinorPair) (c χ : ℍ[ℝ]) : crossTerm s V c χ =
    WithLp.toLp 2 (star (sideValue s c) * (V.snd * star χ), sideValue s c * (V.fst * χ)) := rfl

/-- The products of a quaternion with two vectors. -/
def turnTerm (s : ℝ) (q : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] SpinorPair :=
  LinearMap.mk₂ ℝ (fun c a => WithLp.toLp 2 (0, sideValue s c * (star (sideValue s a) * q)))
    (fun c c' χ => (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp [add_mul])))
    (fun r c χ => (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp)))
    (fun c χ χ' => (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp [mul_add, add_mul])))
    (fun r c χ => (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp)))

theorem turnTerm_apply (s : ℝ) (q c a : ℍ[ℝ]) : turnTerm s q c a =
    WithLp.toLp 2 (0, sideValue s c * (star (sideValue s a) * q)) := rfl

/-- The terms that are linear in the one-form and in the spinor. -/
theorem fieldTerm_eq_add (s : ℝ) (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (V : SpinorPair) :
    fieldTerm s n a φ V = massTerm (φ * imQ n) V +
      WithLp.toLp 2 (0, (1 / 2 : ℝ) • ((a.im - (s * a.re : ℝ)) * V.snd * imQ n)) := rfl

variable {s : ℝ} (hs : s = 1 ∨ s = -1)

/-- The symbol anticommutes with the mass term. -/
theorem pathSymbol_massTerm (s : ℝ) (c χ : ℍ[ℝ]) (V : SpinorPair) :
    pathSymbol (-s) c (massTerm χ V) = -massTerm χ (pathSymbol s c V) := by
  obtain ⟨p, q⟩ := V
  simp only [massTerm_apply, pathSymbol]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · show (c.im + ((-s * c.re : ℝ) : ℍ[ℝ])) * (q * star χ) =
      -((((s * c.re : ℝ) : ℍ[ℝ]) - c.im) * q * star χ)
    rw [mul_assoc, ← neg_mul]
    congr 1
    ext <;> simp
  · show (((-s * c.re : ℝ) : ℍ[ℝ]) - c.im) * (p * χ) =
      -((c.im + ((s * c.re : ℝ) : ℍ[ℝ])) * p * χ)
    rw [mul_assoc, ← neg_mul]
    congr 1
    ext <;> simp

include hs

/-- The vector and its conjugate have the same norm. -/
theorem norm_sideValue (c : ℍ[ℝ]) : ‖sideValue s c‖ = ‖c‖ := by
  rcases hs with rfl | rfl
  · rw [sideValue_one]
  · rw [sideValue_neg_one, norm_star]

theorem norm_crossTerm (V : SpinorPair) (c χ : ℍ[ℝ]) :
    ‖crossTerm s V c χ‖ = ‖c‖ * ‖χ‖ * ‖V‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [crossTerm_apply, mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  show ‖star (sideValue s c) * (V.snd * star χ)‖ ^ 2 + ‖sideValue s c * (V.fst * χ)‖ ^ 2 = _
  simp only [norm_mul, norm_star, norm_sideValue hs]
  ring

theorem norm_turnTerm (q c a : ℍ[ℝ]) : ‖turnTerm s q c a‖ = ‖c‖ * ‖a‖ * ‖q‖ := by
  rw [turnTerm_apply, WithLp.norm_toLp_snd, norm_mul, norm_mul, norm_star, norm_sideValue hs,
    norm_sideValue hs, mul_assoc]

/-- The factors of the symbol. -/
theorem sideValue_eq (c : ℍ[ℝ]) : c.im + ((-s * c.re : ℝ) : ℍ[ℝ]) = -s • star (sideValue s c) ∧
    ((-s * c.re : ℝ) : ℍ[ℝ]) - c.im = -s • sideValue s c ∧
    c.im - ((s * c.re : ℝ) : ℍ[ℝ]) = -s • star (sideValue s c) ∧
    c.im - ((-s * c.re : ℝ) : ℍ[ℝ]) = s • sideValue s c ∧ s * s = 1 := by
  rcases hs with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;> ext <;> simp [sideValue]
  · refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;> ext <;> simp [sideValue]

/-- **The relation of Clifford.** -/
theorem pathSymbol_pathSymbol_add (c d : ℍ[ℝ]) (V : SpinorPair) :
    pathSymbol (-s) c (pathSymbol s d V) + pathSymbol (-s) d (pathSymbol s c V) =
      -(2 * ⟪c, d⟫) • V := by
  have h1 (a b : ℍ[ℝ]) : star a * b + star b * a = ((2 * ⟪a, b⟫ : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [Quaternion.inner_def] <;> ring
  have h2 (a b : ℍ[ℝ]) : a * star b + b * star a = ((2 * ⟪a, b⟫ : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [Quaternion.inner_def] <;> ring
  have h3 : ⟪sideValue s c, sideValue s d⟫ = ⟪c, d⟫ := by
    rcases hs with rfl | rfl <;> simp [sideValue, Quaternion.inner_def]
  have h4 (c : ℍ[ℝ]) (W : SpinorPair) : pathSymbol (-s) c W =
      -s • WithLp.toLp 2 (star (sideValue s c) * W.fst, sideValue s c * W.snd) := by
    obtain ⟨i1, i2, -, -, -⟩ := sideValue_eq hs c
    rw [pathSymbol, i1, i2]
    exact (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp))
  have h5 (c : ℍ[ℝ]) (W : SpinorPair) : pathSymbol s c W =
      s • WithLp.toLp 2 (sideValue s c * W.fst, star (sideValue s c) * W.snd) := by
    rcases hs with rfl | rfl <;> refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;>
      ext <;> simp [pathSymbol, sideValue] <;> ring
  have h6 := congrArg (· * V.fst) (h1 (sideValue s c) (sideValue s d))
  have h7 := congrArg (· * V.snd) (h2 (sideValue s c) (sideValue s d))
  simp only [add_mul, mul_assoc, h3, Quaternion.coe_mul_eq_smul] at h6 h7
  rw [h4, h4, h5, h5]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp only [WithLp.fst, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
      mul_smul_comm, smul_smul, neg_mul, (sideValue_eq hs c).2.2.2.2] at h6 ⊢
    linear_combination (norm := module) (-1 : ℝ) • h6
  · simp only [WithLp.snd, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
      mul_smul_comm, smul_smul, neg_mul, (sideValue_eq hs c).2.2.2.2] at h7 ⊢
    linear_combination (norm := module) (-1 : ℝ) • h7

/-- The symbol and the terms without derivatives anticommute, up to a scalar product. -/
theorem pathSymbol_fieldTerm_add (n : Fin 3 → ℝ) (c a φ : ℍ[ℝ]) (V : SpinorPair) :
    pathSymbol (-s) c (fieldTerm s n a φ V) + fieldTerm (-s) n a φ (pathSymbol s c V) =
      WithLp.toLp 2 (0, ⟪c, a⟫ • (V.snd * imQ n)) := by
  have h1 : (((-s * c.re : ℝ) : ℍ[ℝ]) - c.im) * (a.im - ((s * a.re : ℝ) : ℍ[ℝ])) +
      (a.im - ((-s * a.re : ℝ) : ℍ[ℝ])) * (((s * c.re : ℝ) : ℍ[ℝ]) - c.im) =
        ((2 * ⟪c, a⟫ : ℝ) : ℍ[ℝ]) := by
    rcases hs with rfl | rfl <;> ext <;> simp [Quaternion.inner_def] <;> ring
  rw [fieldTerm_eq_add, fieldTerm_eq_add, ← symbolBilin_apply, map_add, symbolBilin_apply,
    symbolBilin_apply, pathSymbol_massTerm]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [pathSymbol]
  · have h2 := congrArg (fun x => (1 / 2 : ℝ) • (x * V.snd * imQ n)) h1
    simp only [add_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc, smul_smul] at h2
    rw [show (1 / 2 * (2 * ⟪c, a⟫) : ℝ) = ⟪c, a⟫ by ring] at h2
    refine Eq.trans ?_ h2
    simp [pathSymbol, mul_assoc]
    abel

/-- The symbol after the terms without derivatives. -/
theorem pathSymbol_fieldTerm (n : Fin 3 → ℝ) (c a φ : ℍ[ℝ]) (V : SpinorPair) :
    pathSymbol (-s) c (fieldTerm s n a φ V) =
      (1 / 2 : ℝ) • turnTerm s (V.snd * imQ n) c a - s • crossTerm s V c (φ * imQ n) := by
  obtain ⟨h1, h2, -, -, h4⟩ := sideValue_eq hs c
  obtain ⟨-, -, h3, -, -⟩ := sideValue_eq hs a
  rw [fieldTerm_eq_add, ← symbolBilin_apply, map_add, symbolBilin_apply, symbolBilin_apply,
    massTerm_apply, pathSymbol, pathSymbol, h1, h2, h3, turnTerm_apply, crossTerm_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp
  · simp [mul_assoc, smul_smul, h4]
    abel

/-- **The square of the terms without derivatives.** -/
theorem fieldTerm_fieldTerm {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (a φ : ℍ[ℝ]) (V : SpinorPair) :
    fieldTerm (-s) n a φ (fieldTerm s n a φ V) =
      ‖φ‖ ^ 2 • V + (1 / 4 * ‖a‖ ^ 2) • WithLp.toLp 2 (0, V.snd) -
        (s / 2) • crossTerm s V a φ := by
  obtain ⟨-, -, h1, h2, h3⟩ := sideValue_eq hs a
  have h4 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  have h5 : star (imQ n) = -imQ n := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h6 (x : ℍ[ℝ]) : imQ n * (imQ n * x) = -x := by rw [← mul_assoc, h4, neg_one_mul]
  have h7 (q x : ℍ[ℝ]) : star q * (q * x) = ‖q‖ ^ 2 • x := by
    rw [← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq,
      Quaternion.coe_mul_eq_smul]
  have h8 (x : ℍ[ℝ]) : x * (φ * star φ) = ‖φ‖ ^ 2 • x := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      Quaternion.mul_coe_eq_smul]
  have h9 (x : ℍ[ℝ]) : sideValue s a * (star (sideValue s a) * x) = ‖a‖ ^ 2 • x := by
    simpa [norm_sideValue hs] using h7 (star (sideValue s a)) x
  rw [fieldTerm_eq_add, fieldTerm_eq_add, massTerm_apply, massTerm_apply, h1, h2, crossTerm_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp only [WithLp.snd, WithLp.fst, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Prod.mk_add_mk, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, mul_assoc, add_mul, h5, h6,
      h8, star_mul, smul_mul_assoc, neg_mul, mul_neg]
    module
  · simp only [WithLp.snd, WithLp.fst, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Prod.mk_add_mk, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, mul_assoc, add_mul, mul_add, h4,
      h5, h6, h7, h9, star_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one,
      zero_mul]
    rcases hs with rfl | rfl <;> module

end SeibergWitten.VortexSurface
