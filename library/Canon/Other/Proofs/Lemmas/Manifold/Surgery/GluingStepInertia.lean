import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.TwistLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingStep

/-!
# Indices of inertia along steps of gluings

An isotopy step keeps the numbers of signs of the linking matrix, and a unit circle step takes
away the sign of the framing of the circle: completing the square in the coordinate of the circle
leaves the matrix of the twisted link.

## Main results

* `Canon.SpatialFramedLink.IsIsotopyStep.sigma_eq`
* `Canon.SpatialFramedLink.IsCircleTwistVia.sigma_eq`
* `Canon.SpatialFramedLink.IsUnitCircleStep.exists_sigma_eq`
-/

noncomputable section

open Matrix QuadraticMap

namespace Canon.SpatialFramedLink

variable {M : Type*} {A B : SpatialFramedLink} {ψA ψB : SphereThree → M}

/-- An isotopy step keeps the numbers of signs. -/
theorem IsIsotopyStep.sigma_eq (h : A.IsIsotopyStep ψA B ψB) :
    B.sigmaPos = A.sigmaPos ∧ B.sigmaNeg = A.sigmaNeg := by
  obtain ⟨r, φ, Φ, e, -, -, hcurve, hnum, -, -⟩ := h
  have key : ∀ i k, B.linkingMatrix (e i) (e k) =
      ((reversalSign r i * reversalSign r k : ℤˣ) : ℤ) * A.linkingMatrix i k := fun i k => by
    rw [← A.linkingMatrix_reverseComponents r i k]
    by_cases hik : i = k
    · subst hik
      rw [show B.linkingMatrix (e i) (e i) = _ from dif_pos rfl, hnum]
      exact ((dif_pos rfl).trans (A.framingNumber_reverseComponents r i)).symm
    · rw [show B.linkingMatrix (e i) (e k) = _ from dif_neg (e.injective.ne hik)]
      exact (Link.linkingNumber_eq_of_isotopy (L := (A.reverseComponents r).toLink) (L' := B.toLink)
        e φ (fun _ => .id) (fun i t => hcurve i t) hik).trans
          (dif_neg hik).symm
  refine IntegralForm.indices_eq_of_apply_eq one_pos e.symm (reversalSign r) fun a b => ?_
  have := key (e.symm a) (e.symm b)
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  rw [this, one_mul]

/-- Removing a circle framed `ε = ±1` takes away the sign of `ε`. -/
theorem IsCircleTwistVia.sigma_eq {e : Option (Fin B.numComponents) ≃ Fin A.numComponents} {ε : ℤ}
    (h : A.IsCircleTwistVia B e ε) (hε : ε = 1 ∨ ε = -1) :
    A.sigmaPos = B.sigmaPos + (if ε = 1 then 1 else 0) ∧
      A.sigmaNeg = B.sigmaNeg + (if ε = -1 then 1 else 0) := by
  classical
  have hmat := h.linkingMatrix_eq
  have hdiag : A.linkingMatrix (e none) (e none) = ε := (dif_pos rfl).trans h.2.1
  have hsymm : ∀ k, A.linkingMatrix (e (some k)) (e none) = A.linkingMatrix (e none) (e (some k)) :=
    fun k => A.isSymm_linkingMatrix.apply _ _
  set a : Fin B.numComponents → ℝ := fun k => A.linkingMatrix (e none) (e (some k)) with ha
  have hεr : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let P : (Fin A.numComponents → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) × (Fin B.numComponents → ℝ) :=
    { toFun := fun x => (fun _ => x (e none) + ε * ∑ k, a k * x (e (some k)),
        fun k => x (e (some k)))
      invFun := fun q i => (e.symm i).elim (q.1 0 - ε * ∑ k, a k * q.2 k) q.2
      left_inv := fun x => funext fun i => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i <;> simp
      right_inv := fun q => Prod.ext (funext fun j => by simp [Subsingleton.elim j 0])
        (funext fun k => by simp)
      map_add' := fun x y => Prod.ext
        (funext fun _ => by simp [mul_add, Finset.sum_add_distrib]; ring) rfl
      map_smul' := fun c x => Prod.ext
        (funext fun _ => by simp [Finset.mul_sum, mul_add, mul_left_comm c]) rfl }
  have hP : (IntegralForm.realForm A.linkingMatrix).Equivalent
      ((weightedSumSquares ℝ fun _ : Fin 1 => (ε : ℝ)).prod
        (IntegralForm.realForm B.linkingMatrix)) := by
    refine ⟨⟨P, fun x => ?_⟩⟩
    show weightedSumSquares ℝ (fun _ : Fin 1 => (ε : ℝ))
        (fun _ => x (e none) + ε * ∑ k, a k * x (e (some k))) +
      IntegralForm.realForm B.linkingMatrix (fun k => x (e (some k))) =
      IntegralForm.realForm A.linkingMatrix x
    set X := x (e none) with hX
    set S := ∑ k, a k * x (e (some k)) with hS
    have hB : IntegralForm.realForm B.linkingMatrix (fun k => x (e (some k))) =
        (∑ k, ∑ l, x (e (some k)) * (A.linkingMatrix (e (some k)) (e (some l)) : ℝ) *
          x (e (some l))) - ε * (S * S) := by
      simp only [IntegralForm.realForm_apply, hmat]
      rw [hS, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [ha]
      push_cast
      ring
    have hA : IntegralForm.realForm A.linkingMatrix x = ε * (X * X) + 2 * X * S +
        ∑ k, ∑ l, x (e (some k)) * (A.linkingMatrix (e (some k)) (e (some l)) : ℝ) *
          x (e (some l)) := by
      rw [IntegralForm.realForm_apply]
      simp only [← e.sum_comp, Fintype.sum_option, hdiag, hsymm, Finset.sum_add_distrib]
      rw [hS]
      simp only [ha, hX, mul_comm (x (e (some _))) (_ * x (e none)), mul_assoc, ← Finset.mul_sum]
      ring_nf
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    rw [hA, hB, weightedSumSquares_apply, Fin.sum_univ_one, smul_eq_mul]
    linear_combination (2 * X * S + (ε : ℝ) * S * S) * hεr
  obtain ⟨hp, hn⟩ := QuadraticForm.sigPos_prod_and_sigNeg_prod (weightedSumSquares ℝ fun _ : Fin 1 => (ε : ℝ))
    (IntegralForm.realForm B.linkingMatrix)
  rw [sigmaPos, sigmaNeg, sigmaPos, sigmaNeg, hP.sigPos_eq, hP.sigNeg_eq, hp, hn,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  rcases hε with rfl | rfl <;> norm_num [add_comm]

/-- A unit circle step takes away the sign of the framing of the circle. -/
theorem IsUnitCircleStep.exists_sigma_eq (h : A.IsUnitCircleStep ψA B ψB) :
    ∃ (e : Option (Fin B.numComponents) ≃ Fin A.numComponents) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ A.IsCircleTwistVia B e ε ∧
        A.sigmaPos = B.sigmaPos + (if ε = 1 then 1 else 0) ∧
        A.sigmaNeg = B.sigmaNeg + (if ε = -1 then 1 else 0) := by
  obtain ⟨e, ε, hε, hc, hn, hk, -⟩ := h
  have htw : A.IsCircleTwistVia B e ε :=
    ⟨by rw [hc, SurgeryExamples.range_horizontalCircle]; rfl, hn, hk⟩
  exact ⟨e, ε, hε, htw, htw.sigma_eq hε⟩

end Canon.SpatialFramedLink

end
