import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Commutation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.CuspLink
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Develop

/-!
# The cusp link of figure-eight structures of any shape

For every Riley pair the pairings round the cusp keep its image at infinity, so the images of the
cusp shifts are upper triangular, and a matrix commuting with the meridian's image multiplies the
number `1 + (m - 1/m) z`, which vanishes at the other fixed point of the meridian, by the square of
its eigenvalue.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsRiley.exists_cornerWord_mulVec`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsRiley.exists_holonomy_cuspShift`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsRiley.endFactor_smul`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt
open scoped QuadraticAlgebra

variable {P : Parameters}

/-- The line of a vector goes to the line of another. -/
private def Sends (g : SL(2, ℂ)) (v w : Fin 2 → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = c • w

private theorem Sends.mul {g h : SL(2, ℂ)} {v w z : Fin 2 → ℂ} (hg : Sends g w z)
    (hh : Sends h v w) : Sends (g * h) v z := by
  obtain ⟨c, hc, hc'⟩ := hg
  obtain ⟨d, hd, hd'⟩ := hh
  refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hd', Matrix.mulVec_smul, hc',
    smul_smul]

private theorem Sends.inv {g : SL(2, ℂ)} {v w : Fin 2 → ℂ} (hg : Sends g v w) :
    Sends g⁻¹ w v := by
  obtain ⟨c, hc, hc'⟩ := hg
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  have h := congrArg (fun x => ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) hc'
  simp only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h
  rw [h, inv_smul_smul₀ hc]

private theorem sends_pairing (hP : P.IsRiley) (f q r : Fin 4) (hq : q ≠ f)
    (hr : pairingPerm f q = r) : Sends (P.pairing f) (P.cusp 0 q) (P.cusp 1 r) :=
  ⟨P.factor f q, hP.factor_ne_zero f q, hr ▸ hP.pairing_mulVec f q hq⟩

private theorem sends_cornerWord (hP : P.IsRiley) (i : Fin 2) (a : Fin 4) :
    Sends (cornerWord P.pairing i a) (P.cusp i a) ![1, 0] := by
  have h0 : ∀ i, Sends (1 : SL(2, ℂ)) (P.cusp i 0) ![1, 0] := fun i =>
    ⟨1, one_ne_zero, by fin_cases i <;> simp [cusp]⟩
  have hQ := sends_pairing hP
  have h02 : Sends (P.pairing 0) (P.cusp 0 2) ![1, 0] := by
    simpa [cusp] using hQ 0 2 0 (by decide) (by decide)
  have h11 : Sends (P.pairing 0 * (P.pairing 1)⁻¹) (P.cusp 1 1) ![1, 0] :=
    h02.mul (hQ 1 2 1 (by decide) (by decide)).inv
  have h12 : Sends (P.pairing 3)⁻¹ (P.cusp 1 2) ![1, 0] := by
    simpa [cusp] using (hQ 3 0 2 (by decide) (by decide)).inv
  have h03 : Sends ((P.pairing 3)⁻¹ * P.pairing 0) (P.cusp 0 3) ![1, 0] :=
    h12.mul (hQ 0 3 2 (by decide) (by decide))
  fin_cases i <;> fin_cases a
  · exact h0 0
  · exact h11.mul (hQ 2 1 1 (by decide) (by decide))
  · exact h02
  · exact h03
  · exact h0 1
  · exact h11
  · exact h12
  · exact h03.mul (hQ 1 3 3 (by decide) (by decide)).inv

/-- The product of pairings at a corner turns its cusp to infinity. -/
theorem IsRiley.exists_cornerWord_mulVec (hP : P.IsRiley) (i : Fin 2) (a : Fin 4) :
    ∃ c : ℂ, c ≠ 0 ∧
      ((cornerWord P.pairing i a : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        P.cusp i a = c • ![1, 0] :=
  sends_cornerWord hP i a

/-- The image of the longitude. -/
def longitudeLift (P : Parameters) : SL(2, ℂ) := longitudeWord P.pairing

/-- The number that vanishes at the finite fixed point of the meridian's image. -/
def endFactor (P : Parameters) (z : ℂ) : ℂ := 1 + (P.eigen - P.eigen⁻¹) * z

namespace IsRiley

variable (hP : P.IsRiley)
include hP

/-- The representation on a word in the pairings. -/
theorem holonomy_cornerWord (i : Fin 2) (a : Fin 4) :
    P.holonomy (cornerWord groupPairing i a) = toIsometryEquiv (cornerWord P.pairing i a) := by
  rw [map_cornerWord, map_cornerWord]
  congr 1
  funext f
  exact holonomy_groupPairing hP f

/-- The image of the longitude fixes infinity. -/
theorem longitudeLift_triangular :
    P.longitudeLift 1 0 = 0 ∧ P.longitudeLift 0 0 * P.longitudeLift 1 1 = 1 := by
  obtain ⟨c, -, h⟩ := ((sends_cornerWord hP 0 1).mul
    (sends_pairing hP 3 1 3 (by decide) (by decide)).inv).mul (sends_cornerWord hP 1 3).inv
  have h0 : P.longitudeLift 1 0 = 0 := by
    have h' := congrFun h 1
    simpa [Matrix.mulVec, dotProduct, longitudeLift, longitudeWord] using h'
  refine ⟨h0, ?_⟩
  have hdet := P.longitudeLift.det_coe
  rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
  exact hdet

/-- The representation on the meridian and the longitude. -/
theorem holonomy_meridian_longitude :
    P.holonomy (toGroup (cuspShift 1 0)) = toIsometryEquiv P.meridianMatrix ∧
      P.holonomy (toGroup (cuspShift 0 1)) = toIsometryEquiv P.longitudeLift := by
  constructor
  · rw [← groupPairing_one_inv, map_inv, holonomy_groupPairing hP, pairingIsometry, ← map_inv]
    exact congrArg toIsometryEquiv (by simp [pairing])
  · rw [← longitudeWord_groupPairing, map_longitudeWord, longitudeLift, map_longitudeWord]
    congr 1
    funext f
    exact holonomy_groupPairing hP f

/-- The images of the cusp shifts fix infinity. -/
theorem exists_holonomy_cuspShift (n j : ℤ) : ∃ g : SL(2, ℂ), g 1 0 = 0 ∧
    P.holonomy (toGroup (cuspShift n j)) = toIsometryEquiv g := by
  obtain ⟨hm, hl⟩ := hP.holonomy_meridian_longitude
  -- the elements with a triangular image
  let S : Subgroup figureEightGroup :=
    { carrier := {γ | ∃ g : SL(2, ℂ), g 1 0 = 0 ∧ P.holonomy γ = toIsometryEquiv g}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro γ δ ⟨g, hg, hγ⟩ ⟨h, hh, hδ⟩
        exact ⟨g * h, by simp [Matrix.mul_apply, hg, hh], by rw [map_mul, map_mul, hγ, hδ]⟩
      inv_mem' := by
        rintro γ ⟨g, hg, hγ⟩
        exact ⟨g⁻¹, by simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hg],
          by rw [map_inv, map_inv, hγ]⟩ }
  have h1 : toGroup (cuspShift 1 0) ∈ S := ⟨_, by simp [hP.coe_meridianMatrix], hm⟩
  have h2 : toGroup (cuspShift 0 1) ∈ S := ⟨_, hP.longitudeLift_triangular.1, hl⟩
  have key : ∀ n j : ℤ, toGroup (cuspShift n j) ∈ S := by
    have hone : toGroup (cuspShift 0 0) = 1 := mul_left_cancel (a := toGroup (cuspShift 0 0)) (by
      rw [mul_one, ← map_mul, ← cuspShift_add, add_zero])
    have hzero : ∀ n, toGroup (cuspShift n 0) ∈ S := fun n => by
      induction n using Int.induction_on with
      | zero => exact hone ▸ S.one_mem
      | succ k ih => rw [show cuspShift ((k : ℤ) + 1) 0 = cuspShift k 0 * cuspShift 1 0 from by
            rw [← cuspShift_add, add_zero], map_mul]; exact S.mul_mem ih h1
      | pred k ih =>
        have : toGroup (cuspShift (-(k : ℤ) - 1) 0) * toGroup (cuspShift 1 0) ∈ S := by
          rwa [← map_mul, ← cuspShift_add, sub_add_cancel, add_zero]
        exact (S.mul_mem_cancel_right h1).1 this
    intro n j
    induction j using Int.induction_on with
    | zero => exact hzero n
    | succ k ih => rw [show cuspShift n ((k : ℤ) + 1) = cuspShift n k * cuspShift 0 1 from by
          rw [← cuspShift_add, add_zero], map_mul]; exact S.mul_mem ih h2
    | pred k ih =>
      have : toGroup (cuspShift n (-(k : ℤ) - 1)) * toGroup (cuspShift 0 1) ∈ S := by
        rwa [← map_mul, ← cuspShift_add, sub_add_cancel, add_zero]
      exact (S.mul_mem_cancel_right h2).1 this
  exact key n j

/-- The meridian and the longitude multiply the number by the squares of their eigenvalues. -/
theorem endFactor_smul (y : UpperHalfSpace3) :
    P.endFactor (P.meridianMatrix • y).base = P.eigen ^ 2 * P.endFactor y.base ∧
      P.endFactor (P.longitudeLift • y).base = P.longitudeLift 0 0 ^ 2 * P.endFactor y.base := by
  have hm := hP.eigen_ne_zero
  obtain ⟨h10, hdet⟩ := hP.longitudeLift_triangular
  -- an upper triangular matrix with this corner entry
  have key : ∀ g : SL(2, ℂ), g 1 0 = 0 → g 0 0 * g 1 1 = 1 →
      (P.eigen - P.eigen⁻¹) * g 0 1 = g 0 0 - g 1 1 →
      P.endFactor (g • y).base = g 0 0 ^ 2 * P.endFactor y.base := by
    intro g h10 hdet hc
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    rw [hd] at hc
    have hbase : (g • y).base = g 0 0 ^ 2 * y.base + g 0 0 * g 0 1 := by
      simp [UpperHalfSpace3.smul_def, poincareExtension, heightFactor, h10, hd]
      rw [Complex.normSq_eq_conj_mul_self]
      have : (starRingEnd ℂ) (g 0 0) ≠ 0 := by simpa using ha
      field_simp
    rw [endFactor, endFactor, hbase]
    linear_combination g 0 0 * hc - mul_inv_cancel₀ ha
  refine ⟨?_, key _ h10 hdet ?_⟩
  · have h := key P.meridianMatrix (by simp [hP.coe_meridianMatrix])
      (by simp [hP.coe_meridianMatrix, hm]) (by simp [hP.coe_meridianMatrix])
    simpa [hP.coe_meridianMatrix] using h
  · have hcomm : Commute (toIsometryEquiv P.meridianMatrix) (toIsometryEquiv P.longitudeLift) := by
      rw [← hP.holonomy_meridian_longitude.1, ← hP.holonomy_meridian_longitude.2]
      refine Commute.map ?_ _
      rw [commute_iff_eq, ← map_mul, ← map_mul, ← cuspShift_add, ← cuspShift_add]
      rfl
    rcases mul_eq_or_eq_neg_of_commute hcomm with h | h
    · have h01 := congrArg (fun M : SL(2, ℂ) => M 0 1) h
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, hP.coe_meridianMatrix] at h01
      linear_combination h01
    · have h00 := congrArg (fun M : SL(2, ℂ) => M 0 0) h
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, hP.coe_meridianMatrix, h10] at h00
      exact absurd h00 fun e => by
        have : 2 * (P.eigen * P.longitudeLift 0 0) = 0 := by linear_combination e
        simp [hm, left_ne_zero_of_mul_eq_one hdet] at this

end IsRiley

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
