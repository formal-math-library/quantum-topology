/-
The spin connection of a rotated frame.
-/
import Canon.SeibergWitten.Dirac
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation

/-!
# The spin connection of a rotated frame

Let `e` and `e'` be smooth frames of a three-manifold such that the matrix `A` of `e'` in `e`
(`Manifold.frameMatrix`) is a rotation at every point: the two frames are orthonormal for one
metric and define one orientation.

* `SeibergWitten.frameAngularVelocity he e' k`: the angular velocity `w k` along `e k` of the
  rows of `A` (`Manifold.angularVelocity`).
* `SeibergWitten.spinCoeff_of_rotation`: the spin connections of the two frames
  (`SeibergWitten.spinCoeff`, built from the coefficients of the Levi-Civita connection) are
  related by `Γ' i = ∑ k, A i k • rotQ A (Γ k - w k)`, the change of a connection form under a
  change of frame.
-/

open Set Manifold MeasureTheory Matrix Quaternion
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The angular velocity along `e k` of the rows of the matrix of `e'` in `e`. -/
def frameAngularVelocity (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (k : Fin 3) (x : M) : Fin 3 → ℝ :=
  angularVelocity e (fun i z => frameMatrix he e' z i) k x


/-- The Koszul combination of structure constants changed by a matrix and an antisymmetric term. -/
theorem koszul_of_change {A : Matrix (Fin 3) (Fin 3) ℝ} {c c' T : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (h : ∀ i j p, c' i j p =
      ∑ k, ∑ l, ∑ n, A i k * A j l * A p n * c k l n + T i j p - T j i p)
    (hT : ∀ i j p, T i p j = -T i j p) (i j p : Fin 3) :
    (c' i j p - c' j p i + c' p i j) / 2 =
      ∑ k, ∑ l, ∑ n, A i k * A j l * A p n * ((c k l n - c l n k + c n k l) / 2)
        + T i j p := by
  rw [h i j p, h j p i, h p i j]
  have e1 := hT i j p
  have e2 := hT j i p
  have e3 := hT p i j
  simp only [Fin.sum_univ_three]
  linear_combination (-1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2 + (1 / 2 : ℝ) * e3

/-- The triple product `(a × w) · b` is minus `(a × b) · w`. -/
theorem cross_dotProduct_eq_neg (a w b : Fin 3 → ℝ) :
    (a ⨯₃ w) ⬝ᵥ b = -((a ⨯₃ b) ⬝ᵥ w) := by
  simp_rw [cross_apply, vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  ring

/-- The triple product `(a × w) · b` is antisymmetric in `a` and `b`. -/
theorem cross_dotProduct_swap (a w b : Fin 3 → ℝ) :
    (b ⨯₃ w) ⬝ᵥ a = -((a ⨯₃ w) ⬝ᵥ b) := by
  simp_rw [cross_apply, vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  ring

/-- The Koszul combinations of structure constants changed by a rotation `A` with velocities `w`. -/
theorem koszul_of_rotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1)
    {c c' : Fin 3 → Fin 3 → Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ}
    (hc : ∀ k l n, c l k n = -c k l n)
    (h : ∀ i j n, ∑ m, c' i j m * A m n = ∑ k, ∑ l, A i k * A j l * c k l n
      + ∑ k, A i k * (A j ⨯₃ w k) n - ∑ k, A j k * (A i ⨯₃ w k) n) (i p : Fin 3) :
    (c' i (p + 1) (p + 2) - c' (p + 1) (p + 2) i + c' (p + 2) i (p + 1)) / 2 =
      ∑ k, A i k * (A *ᵥ ((fun q =>
        (c k (q + 1) (q + 2) - c (q + 1) (q + 2) k + c (q + 2) k (q + 1)) / 2) - w k)) p := by
  classical
  have horth : ∀ m p, ∑ n, A m n * A p n = if m = p then 1 else 0 := by
    intro m p
    have h := congrFun (congrFun hA m) p
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hT : ∀ i j p, ∑ k, A i k * ((A p ⨯₃ w k) ⬝ᵥ A j) =
      -∑ k, A i k * ((A j ⨯₃ w k) ⬝ᵥ A p) := by
    intro i j p
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cross_dotProduct_swap (A j) (w k) (A p), mul_neg]
  have h1 : ∀ i j p, c' i j p = ∑ k, ∑ l, ∑ n, A i k * A j l * A p n * c k l n
      + ∑ k, A i k * ((A j ⨯₃ w k) ⬝ᵥ A p) - ∑ k, A j k * ((A i ⨯₃ w k) ⬝ᵥ A p) := by
    intro i j p
    have h2 : c' i j p = ∑ n, (∑ m, c' i j m * A m n) * A p n := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, horth]
      simp
    rw [h2]
    simp only [h, dotProduct, Fin.sum_univ_three]
    ring
  rw [koszul_of_change (T := fun i j p => ∑ k, A i k * ((A j ⨯₃ w k) ⬝ᵥ A p)) h1 hT i (p + 1)
    (p + 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 := sum_mul_mul_of_rotation hA hdet
    (G := fun l n => (c k l n - c l n k + c n k l) / 2) (fun l n => by
      linear_combination (1 / 2 : ℝ) * hc n k l - (1 / 2 : ℝ) * hc l n k
        + (1 / 2 : ℝ) * hc k l n) p
  have h4 : ∑ l, ∑ n, A i k * A (p + 1) l * A (p + 2) n * ((c k l n - c l n k + c n k l) / 2) =
      A i k * ∑ l, ∑ n, A (p + 1) l * A (p + 2) n * ((c k l n - c l n k + c n k l) / 2) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [h4, h3, cross_dotProduct_eq_neg, ← row_eq_cross_of_rotation hA hdet p, ← mul_add]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
  ring

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The derivative along `e' i` of an entry of the rotation matrix, by the angular velocities. -/
theorem frameDeriv_frameMatrix_of_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) (i j n : Fin 3) (x : M) :
    frameDeriv e' i (fun y => frameMatrix he e' y j n) x =
      ∑ k, frameMatrix he e' x i k *
        (frameMatrix he e' x j ⨯₃ frameAngularVelocity he e' k x) n := by
  set R : Fin 3 → M → Fin 3 → ℝ := fun i z => frameMatrix he e' z i with hRdef
  have hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i) := fun i =>
    contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j
  have hRd : ∀ i, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (R i) :=
    fun i => (hR i).mdifferentiable (by simp)
  have hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0 := by
    intro x i j
    have h := congrFun (congrFun (hA x) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  rw [frameDeriv_eq_sum_frameMatrix_smul he e' i]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := frameDeriv_clm_apply e k
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) n) (hRd j x)
  simp only [ContinuousLinearMap.proj_apply] at h1
  rw [smul_eq_mul]
  congr 1
  rw [h1, frameDeriv_eq_cross_angularVelocity hRd hRo k j x]
  rfl

omit [BoundarylessManifold I M] in
/-- **The spin connection in a rotated frame.**  With `A` the matrix of `e'` in `e`, a rotation
at every point, and `w k` the angular velocity of its rows along `e k`:
`Γ' i = ∑ k, A i k • rotQ A (Γ k - w k)`. -/
theorem spinCoeff_of_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (i : Fin 3) (x : M) :
    spinCoeff he' i x = ∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
      (spinCoeff he k x - imQ (frameAngularVelocity he e' k x)) := by
  have hc : ∀ k l n, structureFunction he l k n x = -structureFunction he k l n x := by
    intro k l n
    unfold structureFunction
    rw [VectorField.mlieBracket_swap_apply, map_neg]
  have h : ∀ i j n, ∑ m, structureFunction he' i j m x * frameMatrix he e' x m n =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l * structureFunction he k l n x
        + ∑ k, frameMatrix he e' x i k *
          (frameMatrix he e' x j ⨯₃ frameAngularVelocity he e' k x) n
        - ∑ k, frameMatrix he e' x j k *
          (frameMatrix he e' x i ⨯₃ frameAngularVelocity he e' k x) n := by
    intro i j n
    rw [sum_structureFunction_mul_frameMatrix he he' i j n x,
      frameDeriv_frameMatrix_of_rotation he he' hA, frameDeriv_frameMatrix_of_rotation he he' hA]
  have key := fun p => koszul_of_rotation (hA x) (hdet x)
    (c := fun k l n => structureFunction he k l n x)
    (c' := fun i j m => structureFunction he' i j m x)
    (w := fun k => frameAngularVelocity he e' k x) hc h i p
  have key' : ∀ p, frameLeviCivitaCoeff he' i (p + 1) (p + 2) x =
      ∑ k, frameMatrix he e' x i k * (frameMatrix he e' x *ᵥ
        ((fun q => frameLeviCivitaCoeff he k (q + 1) (q + 2) x)
          - frameAngularVelocity he e' k x)) p := key
  have hγ : ∀ k, spinCoeff he k x - imQ (frameAngularVelocity he e' k x) =
      imQ ((fun q => frameLeviCivitaCoeff he k (q + 1) (q + 2) x)
        - frameAngularVelocity he e' k x) := by
    intro k
    have h0 : spinCoeff he k x = imQ (fun q => frameLeviCivitaCoeff he k (q + 1) (q + 2) x) := rfl
    rw [h0]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h0 : spinCoeff he' i x = imQ (fun q => frameLeviCivitaCoeff he' i (q + 1) (q + 2) x) := rfl
  simp only [hγ, rotQ_imQ]
  rw [h0]
  ext
  · simp [imQ_re, Fin.sum_univ_three]
  · simpa [imQ_imI, Fin.sum_univ_three] using key' 0
  · simpa [imQ_imJ, Fin.sum_univ_three] using key' 1
  · simpa [imQ_imK, Fin.sum_univ_three] using key' 2

end SeibergWitten
