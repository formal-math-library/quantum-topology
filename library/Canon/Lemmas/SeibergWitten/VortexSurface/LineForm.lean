/-
The connection of the line bundle along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# The connection of the line bundle

The spinors `σ` with `v σ = σ n` are the sections of a line bundle. The terms of order zero in the
connection of the vacuum do not depend on the section.

## Main results

* `SeibergWitten.VortexSurface.lineForm`: the terms of order zero.
* `SeibergWitten.VortexSurface.sectionTerm_eq`: those that belong to a section.
* `SeibergWitten.VortexSurface.normalVector_mul_imQ`: the normal vectors of a section, turned by a
  right angle.
-/

open Manifold SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  {u : (y : Y) → TangentSpace (𝓡 3) y} (v : ℝ → Y → Fin 3 → ℝ)

/-- The terms of order zero in the connection of the vacuum. -/
def lineForm (t : ℝ) (y : Y) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (∑ k, imQ (pathDeriv e v t y (unit k)) * unit k -
    imQ (v t y) * ∑ i, spinCoeff he i y * imQ (Pi.single i 1))

variable {he v} {σ : ℝ → Y → ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hn hn1 hv hσ hσv

/-- The terms of order zero in the connection of the vacuum of a section. -/
theorem sectionTerm_eq (t : ℝ) (y : Y) :
    sectionTerm he u v σ t y = ‖σ t y‖ ^ 2 • lineForm he v t y := by
  set n := imQ (direction he u y) with hn'
  have hnn : n * n = -1 := imQ_mul_self_of_dotProduct_self (hn1 y)
  have hs : σ t y * star (σ t y) = ((‖σ t y‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  -- the derivatives of the line bundle
  have h1 (a b : Fin 3 → ℝ) :
      σ t y * n * star ((1 / 2 : ℝ) • ((σ t y * imQ a - imQ b * σ t y) * n)) =
        (1 / 2 : ℝ) • (‖σ t y‖ ^ 2 • imQ b - σ t y * imQ a * star (σ t y)) := by
    have h2 : star ((σ t y * imQ a - imQ b * σ t y) * n) =
        n * imQ a * star (σ t y) - n * star (σ t y) * imQ b := by
      simp only [star_mul, star_sub, star_imQ, hn']
      noncomm_ring
    have h3 : σ t y * n * (n * imQ a * star (σ t y) - n * star (σ t y) * imQ b) =
        σ t y * (n * n) * (imQ a * star (σ t y)) - σ t y * (n * n) * star (σ t y) * imQ b := by
      noncomm_ring
    rw [Quaternion.star_smul, mul_smul_comm, h2, h3, hnn, mul_neg_one, neg_mul, neg_mul, hs,
      neg_mul, Quaternion.coe_mul_eq_smul, mul_assoc]
    module
  have h2 (i : Fin 3) : imQ (pathDeriv e (fun _ => direction he u) t y (unit i.succ)) =
      frameDeriv e i (fun y => imQ (direction he u y)) y := by
    have h3 : pathDeriv e (fun _ => direction he u) t y (unit i.succ) =
        frameDeriv e i (direction he u) y := by
      fin_cases i <;> simp [pathDeriv, unit]
    rw [h3]
    exact (frameDeriv_clm_apply e i imQCLM ((hn y).mdifferentiableAt (by simp))).symm
  have h3 : imQ (pathDeriv e (fun _ => direction he u) t y (unit 0)) = 0 := by
    rw [show pathDeriv e (fun _ => direction he u) t y (unit 0) = 0 by simp [pathDeriv, unit]]
    exact map_zero imQCLM
  have h4 (i : Fin 3) : unit i.succ = imQ (Pi.single i 1) := by
    fin_cases i <;> ext <;> simp [unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  -- the terms of order zero in the Dirac operator
  have h5 (i : Fin 3) : σ t y * n * star (clifford (Pi.single i 1)
      (SeibergWitten.spinorDeriv he u y 0 (σ t y) 0 i)) =
        (1 / 2 : ℝ) • (‖σ t y‖ ^ 2 • (imQ (v t y) * (spinCoeff he i y * imQ (Pi.single i 1))) -
          σ t y * frameDeriv e i (fun y => imQ (direction he u y)) y * star (σ t y) *
            imQ (Pi.single i 1)) := by
    set d := frameDeriv e i (fun y => imQ (direction he u y)) y with hd
    have h6 : star (spinCoeff he i y) = -spinCoeff he i y := Quaternion.star_eq_neg.2 rfl
    have h7 : star d = -d := by rw [hd, ← h2, star_imQ]
    have h8 : σ t y * n * star (σ t y) = ‖σ t y‖ ^ 2 • imQ (v t y) := by
      rw [hn', ← hσv, mul_assoc, hs, Quaternion.mul_coe_eq_smul]
    have h9 : star (clifford (Pi.single i 1) (SeibergWitten.spinorDeriv he u y 0 (σ t y) 0 i)) =
        (1 / 2 : ℝ) • ((star (σ t y) * spinCoeff he i y + n * d * star (σ t y)) *
          imQ (Pi.single i 1)) := by
      rw [clifford, SeibergWitten.spinorDeriv]
      simp only [Pi.zero_apply, zero_div, zero_smul, sub_zero, zero_add, star_mul, star_sub,
        Quaternion.star_smul, star_imQ, h6, h7, hn', ← hd]
      rw [← smul_sub, smul_mul_assoc]
      congr 1
      noncomm_ring
    have h10 : σ t y * n * ((star (σ t y) * spinCoeff he i y + n * d * star (σ t y)) *
        imQ (Pi.single i 1)) = σ t y * n * star (σ t y) * (spinCoeff he i y * imQ (Pi.single i 1)) +
          σ t y * (n * n) * (d * star (σ t y) * imQ (Pi.single i 1)) := by noncomm_ring
    rw [h9, mul_smul_comm, h10, h8, hnn, mul_neg_one, smul_mul_assoc, neg_mul, ← sub_eq_add_neg]
    simp only [mul_assoc]
  simp only [sectionTerm, betaPart_pathDeriv hn hn1 hv hσ hσv, ← hn', h1, dirac, star_sum,
    Finset.mul_sum, h5]
  rw [Fin.sum_univ_succ, h3]
  simp only [h2]
  simp only [h4, lineForm, Finset.mul_sum]
  rw [Fin.sum_univ_succ (f := fun k => imQ (pathDeriv e v t y (unit k)) * unit k)]
  simp only [h4, Fin.sum_univ_three, sub_mul, smul_mul_assoc, mul_zero, zero_mul, sub_zero]
  module

/-- The normal vectors of a section, turned by a right angle. -/
theorem normalVector_mul_imQ (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    normalVector e σ t y (σ t y * imQ (direction he u y)) =
      σ t y * imQ (direction he u y) * star (pathDirac he u P σ t y) -
        imQ (v t y) * normalVector e σ t y (σ t y) -
          ‖σ t y‖ ^ 2 • (lineForm he v t y - (1 / 2 : ℝ) • P t y) := by
  rw [mul_imQ_mul_star_pathDirac hn1 hv1 hσv, sectionTerm_eq hn hn1 hv hσ hσv]
  module

end SeibergWitten.VortexSurface
