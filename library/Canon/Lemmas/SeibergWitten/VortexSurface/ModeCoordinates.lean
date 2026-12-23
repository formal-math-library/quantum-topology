/-
The coordinates of a normal field along a section of the line bundle.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeVector

/-!
# The coordinates of a normal field

Off the zeros of a section `σ` a normal field `η` is the sum of multiples of `σ` and `σ n`. The
gradients of the two products of `η` with these spinors contain the first derivatives of `σ` only in
terms that also stand in the connection of the vacuum.

## Main results

* `SeibergWitten.VortexSurface.star_pathGradient_inner_sub`: the gradients of the products.
* `SeibergWitten.VortexSurface.smul_pathDirac_eq`: the Dirac operator of the normal field.
-/

open Manifold SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ η P : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- The gradient of the product of two spinors. -/
theorem pathGradient_inner
    (hη : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => η p.1 p.2) (t, y))
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (t, y)) :
    pathGradient e (fun s z => ⟪η s z, σ s z⟫) t y =
      normalVector e η t y (σ t y) + normalVector e σ t y (η t y) := by
  have h1 (h : ℍ[ℝ]) : pathDeriv e (fun s z => ⟪η s z, σ s z⟫) t y h =
      ⟪pathDeriv e η t y h, σ t y⟫ + ⟪η t y, pathDeriv e σ t y h⟫ :=
    pathDeriv_bilin (innerSL ℝ) hη hσ h
  simp only [pathGradient, normalVector, h1, add_smul, Finset.sum_add_distrib,
    real_inner_comm (η t y)]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
  (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y))
  (h0 : σ t y ≠ 0) {p q : ℝ} {G T : ℍ[ℝ]} (hp : ⟪η t y, σ t y⟫ = p * ‖σ t y‖ ^ 2)
  (hq : ⟪η t y, σ t y * imQ (direction he u y)⟫ = q * ‖σ t y‖ ^ 2)
  (hG : G = star (normalVector e σ t y (σ t y)))
  (hT : T = G * imQ (v t y) -
    pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y))

include hn hn1 hv1 hσ hσv hη hηv h0 hp hq hG hT

/-- The gradients of the coordinates of a normal field. -/
theorem star_pathGradient_inner_sub
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2) :
    star (pathGradient e (fun s z => ⟪η s z, σ s z⟫) t y) - (p • G + q • T) =
      star (normalVector e η t y (σ t y)) - (q * ‖σ t y‖ ^ 2) •
        star (lineForm he v t y - (1 / 2 : ℝ) • P t y) ∧
    star (pathGradient e (fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) t y) +
      (p • T - q • G) = star (normalVector e η t y (σ t y * imQ (direction he u y))) +
        (p * ‖σ t y‖ ^ 2) • star (lineForm he v t y - (1 / 2 : ℝ) • P t y) +
        star (∑ k, ⟪η t y, σ t y * pathDeriv e (fun _ z => imQ (direction he u z)) t y (unit k)⟫ •
          unit k) := by
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hη1 := hη.mdifferentiableAt (x := (t, y)) (by simp)
  have hn2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => imQ (direction he u p.2) := imQCLM.contMDiff.comp (hn.comp contMDiff_snd)
  have hσn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => σ p.1 p.2 * imQ (direction he u p.2) :=
    isSmoothFunctionFamily_bilin (f := σ) (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ]) hσ
      hn2
  have h8 (x : ℍ[ℝ]) : ⟪η t y, x * imQ (direction he u y)⟫ =
      -⟪x, η t y * imQ (direction he u y)⟫ := by
    have h9 := inner_mul_star_left x (imQ (direction he u y)) (η t y)
    rw [star_imQ, mul_neg, inner_neg_left] at h9
    rw [← h9, neg_neg, real_inner_comm]
  constructor
  · rw [pathGradient_inner hη1 hσ1, star_add,
      star_normalVector_eq hn hn1 hv hv1 hσ hσv (hηv t y) h0 hp hq hG hT]
    abel
  · have h7 (h : ℍ[ℝ]) := pathDeriv_quaternion_mul (e := e) (f := σ) (p := (t, y))
      (g := fun _ z => imQ (direction he u z)) hσ1 (hn2.mdifferentiableAt (by simp)) h
    have h9 : normalVector e (fun s z => σ s z * imQ (direction he u z)) t y (η t y) =
        -normalVector e σ t y (η t y * imQ (direction he u y)) +
          ∑ k, ⟪η t y, σ t y * pathDeriv e (fun _ z => imQ (direction he u z)) t y (unit k)⟫ •
            unit k := by
      simp only [normalVector, h7, real_inner_comm (η t y), inner_add_right, h8, add_smul,
        Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib]
    have h10 := star_normalVector_eq (p := -q) (q := p) (w := η t y * imQ (direction he u y))
      hn hn1 hv hv1 hσ hσv (by rw [← mul_assoc, hηv]) h0
      (by rw [real_inner_comm, ← neg_eq_iff_eq_neg.2 (h8 (σ t y)), hq, neg_mul])
      (by rw [real_inner_comm, ← neg_eq_iff_eq_neg.2 (h8 _), mul_assoc,
        imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one, inner_neg_right, neg_neg, hp]) hG hT
    rw [pathGradient_inner (σ := fun s z => σ s z * imQ (direction he u z)) hη1
      (hσn.mdifferentiableAt (by simp)), h9, star_add, star_add, star_neg, h10]
    module

/-- The Dirac operator of a normal field in terms of its coordinates. -/
theorem smul_pathDirac_eq : ‖σ t y‖ ^ 2 • pathDirac he u P η t y =
    (star (pathGradient e (fun s z => ⟪η s z, σ s z⟫) t y) - (p • G + q • T)) * σ t y +
      (star (pathGradient e (fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) t y) +
        (p • T - q • G)) * (σ t y * imQ (direction he u y)) := by
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hη1 := hη.mdifferentiableAt (x := (t, y)) (by simp)
  have hσn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => σ p.1 p.2 * imQ (direction he u p.2) :=
    isSmoothFunctionFamily_bilin (f := σ) (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ]) hσ
      (imQCLM.contMDiff.comp (hn.comp contMDiff_snd))
  have hσn1 := hσn.mdifferentiableAt (x := (t, y)) (by simp)
  have hN1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2)
    (t, y) := ((contDiff_norm_sq ℝ).comp_contMDiff hσ).mdifferentiableAt (by simp)
  have hP' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ⟪η p.1 p.2, σ p.1 p.2⟫) (t, y) :=
    (isSmoothFunctionFamily_bilin (f := η) (g := σ) (innerSL ℝ) hη hσ).mdifferentiableAt (by simp)
  have hQ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ⟪η p.1 p.2, σ p.1 p.2 * imQ (direction he u p.2)⟫) (t, y) :=
    (isSmoothFunctionFamily_bilin (f := η) (g := fun s z => σ s z * imQ (direction he u z))
      (innerSL ℝ) hη hσn).mdifferentiableAt (by simp)
  have h1 : (fun s z => ‖σ s z‖ ^ 2 • η s z) = fun s z => ⟪η s z, σ s z⟫ • σ s z +
      ⟪η s z, σ s z * imQ (direction he u z)⟫ • (σ s z * imQ (direction he u z)) := by
    funext s z
    have h2 : betaPart (v s z) (direction he u z) (η s z) = 0 := by
      rw [betaPart, hηv, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 z), mul_neg_one,
        add_neg_cancel, smul_zero]
    rw [inner_smul_add_inner_smul (hv1 s z) (hn1 z) (hσv s z), h2, sub_zero]
  have h2 := congrArg (fun f => pathDirac he u P f t y) h1
  rw [pathDirac_smul hN1 hη1, pathDirac_add (hP'.smul hσ1) (hQ'.smul hσn1), pathDirac_smul hP' hσ1,
    pathDirac_smul hQ' hσn1, pathDirac_mul_direction hn hn1 hσ, hp, hq] at h2
  have h3 : star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) = (2 : ℝ) • G := by
    rw [pathGradient_norm_sq hσ1, Quaternion.star_smul, hG]
  have hw := eq_smul_add_smul (hv1 t y) (hn1 y) (hσv t y) (hηv t y) h0 hp hq
  have hss : star (σ t y) * σ t y = ((‖σ t y‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have e1 : T * σ t y = G * σ t y * imQ (direction he u y) -
      ‖σ t y‖ ^ 2 • (pathDirac he u P σ t y * imQ (direction he u y)) := by
    rw [hT, sub_mul, mul_assoc G, hσv, mul_assoc (pathDirac he u P σ t y * imQ (direction he u y)),
      hss, Quaternion.mul_coe_eq_smul, mul_assoc]
  have e2 (x : ℍ[ℝ]) : x * imQ (direction he u y) * imQ (direction he u y) = -x := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one]
  rw [h3, hw] at h2
  rw [eq_sub_of_add_eq' h2]
  simp only [sub_mul, add_mul, smul_mul_assoc, mul_add, mul_smul_comm, ← mul_assoc, e1, e2,
    smul_sub]
  module

end SeibergWitten.VortexSurface
