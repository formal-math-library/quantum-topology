/-
The inverse of the rotation of configurations between two orthonormal frames.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Jets

/-!
# The inverse rotation

Let `e` and `e'` be smooth frames of a three-manifold such that the matrix `A` of `e'` in `e` is
a rotation at every point.  The matrix of `e` in `e'` is the transpose of `A`, and the rotation
of configurations from `e'` back to `e` undoes the rotation from `e` to `e'`
(`SeibergWitten.rotatedJet`).

* `SeibergWitten.frameAngularVelocity_symm`: the angular velocity of the rows of the transposed
  matrix along `e' i` is `-∑ k, A i k • A (w k)`, with `w k` the angular velocity of the rows of
  `A` along `e k`.
* `SeibergWitten.frameRotationForm_symm`: the one-form of the inverse rotation is `-A β`.
* `SeibergWitten.fst_rotatedJet_rotatedJet`: the rotation back of a rotated jet has the spinor
  and the one-form of the jet.
-/

open Set Manifold MeasureTheory Matrix Quaternion
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- For a rotation matrix `A` with rows `A m` and columns `C j`, the component `j` of the cross
product `A m × w` is the component `m` of `C j × (-(A w))`. -/
theorem cross_row_apply_of_rotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (w : Fin 3 → ℝ) (m j : Fin 3) :
    (A m ⨯₃ w) j = ((fun p => A p j) ⨯₃ (-(A *ᵥ w))) m := by
  have hadj := adjugate_eq_transpose_of_rotation hA hdet
  rw [Matrix.adjugate_fin_three] at hadj
  have H : ∀ a b : Fin 3, _ = Aᵀ a b := fun a b => congrFun (congrFun hadj a) b
  have H00 : A 1 1 * A 2 2 - A 1 2 * A 2 1 = A 0 0 := H 0 0
  have H01 : -(A 0 1 * A 2 2) + A 0 2 * A 2 1 = A 1 0 := H 0 1
  have H02 : A 0 1 * A 1 2 - A 0 2 * A 1 1 = A 2 0 := H 0 2
  have H10 : -(A 1 0 * A 2 2) + A 1 2 * A 2 0 = A 0 1 := H 1 0
  have H11 : A 0 0 * A 2 2 - A 0 2 * A 2 0 = A 1 1 := H 1 1
  have H12 : -(A 0 0 * A 1 2) + A 0 2 * A 1 0 = A 2 1 := H 1 2
  have H20 : A 1 0 * A 2 1 - A 1 1 * A 2 0 = A 0 2 := H 2 0
  have H21 : -(A 0 0 * A 2 1) + A 0 1 * A 2 0 = A 1 2 := H 2 1
  have H22 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A 2 2 := H 2 2
  fin_cases m <;> fin_cases j <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination w 1 * H20 - w 2 * H10
  · linear_combination -w 0 * H20 + w 2 * H00
  · linear_combination w 0 * H10 - w 1 * H00
  · linear_combination w 1 * H21 - w 2 * H11
  · linear_combination -w 0 * H21 + w 2 * H01
  · linear_combination w 0 * H11 - w 1 * H01
  · linear_combination w 1 * H22 - w 2 * H12
  · linear_combination -w 0 * H22 + w 2 * H02
  · linear_combination w 0 * H12 - w 1 * H02

/-- For an orthonormal triple `r` and a vector `v`, half the sum of the cross products
`(r j × v) × r j` is `v`. -/
theorem half_sum_cross_cross_of_orthonormal {r : Fin 3 → Fin 3 → ℝ}
    (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 1 else 0) (v : Fin 3 → ℝ) :
    (1 / 2 : ℝ) • ∑ j, (r j ⨯₃ v) ⨯₃ r j = v := by
  have h1 : ∀ j, (r j ⨯₃ v) ⨯₃ r j = v - (r j ⬝ᵥ v) • r j := by
    intro j
    rw [cross_cross_eq_smul_sub_smul, hr j j, if_pos rfl, one_smul, dotProduct_comm v (r j)]
  simp only [h1, Finset.sum_sub_distrib, sum_dotProduct_smul_of_orthonormal hr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext a
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **The angular velocity of the inverse rotation.**  Let the matrix `A` of the smooth frame
`e'` in the smooth frame `e` be a rotation at every point, and let `w k` be the angular velocity
of its rows along `e k`.  The angular velocity along `e' i` of the rows of the matrix of `e` in
`e'`, the transpose of `A`, is `-∑ k, A i k • A (w k)`. -/
theorem frameAngularVelocity_symm (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (i : Fin 3) (x : M) :
    frameAngularVelocity he' e i x =
      -∑ k, frameMatrix he e' x i k • (frameMatrix he e' x *ᵥ frameAngularVelocity he e' k x) := by
  -- the rows and the columns of the matrix of `e'` in `e`
  set R : Fin 3 → M → Fin 3 → ℝ := fun m z => frameMatrix he e' z m with hRdef
  set C : Fin 3 → M → Fin 3 → ℝ := fun j z m => frameMatrix he e' z m j with hCdef
  have hR : ∀ m, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R m) := fun m =>
    contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' m j
  have hC : ∀ j, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (C j) := fun j =>
    contMDiff_pi_space.2 fun m => contMDiff_frameMatrix he he' m j
  have hRd : ∀ m, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (R m) :=
    fun m => (hR m).mdifferentiable (by simp)
  have hCd : ∀ j, MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (C j) :=
    fun j => (hC j).mdifferentiable (by simp)
  have hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0 := by
    intro x i j
    have h := congrFun (congrFun (hA x) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hCo : ∀ x i j, C i x ⬝ᵥ C j x = if i = j then 1 else 0 := by
    intro x i j
    have h0 : (frameMatrix he e' x)ᵀ * frameMatrix he e' x = 1 := mul_eq_one_comm.mp (hA x)
    have h := congrFun (congrFun h0 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  -- the rows of the matrix of `e` in `e'` are the columns
  have hfun : (fun m z => frameMatrix he' e z m) = C := by
    funext m z
    rw [frameMatrix_eq_transpose he he' (hA z)]
    rfl
  -- the derivative of a column is its cross product with `-(A w)`
  have hd : ∀ k j, frameDeriv e k (C j) x =
      C j x ⨯₃ (-(frameMatrix he e' x *ᵥ frameAngularVelocity he e' k x)) := by
    intro k j
    funext m
    have h1 := frameDeriv_clm_apply e k
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m) (hCd j x)
    have h2 := frameDeriv_clm_apply e k
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) (hRd m x)
    simp only [ContinuousLinearMap.proj_apply] at h1 h2
    have h3 : (fun y => C j y m) = fun y => R m y j := rfl
    rw [← h1, h3, h2, frameDeriv_eq_cross_angularVelocity hRd hRo]
    exact cross_row_apply_of_rotation (hA x) (hdet x) _ m j
  -- the angular velocity of the columns along `e k`
  have hω : ∀ k, angularVelocity e C k x =
      -(frameMatrix he e' x *ᵥ frameAngularVelocity he e' k x) := by
    intro k
    unfold angularVelocity
    simp only [hd]
    exact half_sum_cross_cross_of_orthonormal (hCo x) _
  -- the derivatives along `e'` in terms of those along `e`
  have hsum : angularVelocity e' C i x =
      ∑ k, frameMatrix he e' x i k • angularVelocity e C k x := by
    unfold angularVelocity
    simp only [frameDeriv_eq_sum_frameMatrix_smul he e' i, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hL : frameAngularVelocity he' e i x = angularVelocity e' C i x := by
    unfold frameAngularVelocity
    rw [hfun]
  rw [hL, hsum]
  simp only [hω, smul_neg, Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **The one-form of the inverse rotation.**  Let the matrix `A` of the smooth frame `e'` in
the smooth frame `e` be a rotation at every point, and let `β` be the difference of the base
gauge fields of the two frames (`SeibergWitten.frameRotationForm he e' u`).  The one-form of the
rotation from `e'` back to `e` has the components `-∑ k, A i k β k` in the frame `e'`: it is
`-β`. -/
theorem frameRotationForm_symm (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1)
    (u : (x : M) → TangentSpace I x) (i : Fin 3) (x : M) :
    frameRotationForm he' e u i x =
      -∑ k, frameMatrix he e' x i k * frameRotationForm he e' u k x := by
  have h2 : (frameMatrix he e' x)ᵀ * frameMatrix he e' x = 1 := mul_eq_one_comm.mp (hA x)
  have hdot : ∀ v w : Fin 3 → ℝ,
      (frameMatrix he e' x *ᵥ v) ⬝ᵥ (frameMatrix he e' x *ᵥ w) = v ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
  have hav := frameAngularVelocity_symm he he' hA hdet i x
  unfold frameAngularVelocity at hav
  unfold frameRotationForm
  rw [hav, direction_eq_mulVec he he' (hA x) u, dotProduct_neg, dotProduct_sum]
  simp only [dotProduct_smul, hdot, smul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The rotation back to the first frame of a rotated jet has the spinor and the one-form of the
jet: the rotation by the transposed matrix undoes the rotation, and the one-form of the inverse
rotation is `-A β`. -/
theorem fst_rotatedJet_rotatedJet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1)
    (u : (x : M) → TangentSpace I x) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    (rotatedJet he' e u x (rotatedJet he e' u x J)).1 = J.1 := by
  have hT : frameMatrix he' e x = (frameMatrix he e' x)ᵀ :=
    frameMatrix_eq_transpose he he' (hA x)
  have h1 : (frameMatrix he e' x)ᵀ * frameMatrix he e' x = 1 := mul_eq_one_comm.mp (hA x)
  refine Prod.ext ?_ ?_
  · change rotQ (frameMatrix he' e x) (rotQ (frameMatrix he e' x) J.1.1) = J.1.1
    rw [rotQ_rotQ, hT, h1, rotQ_one]
  · funext m
    change ∑ n, frameMatrix he' e x m n *
      ((∑ l, frameMatrix he e' x n l * (J.1.2 l - frameRotationForm he e' u l x))
        - frameRotationForm he' e u n x) = J.1.2 m
    have h2 : ∀ n, (∑ l, frameMatrix he e' x n l * (J.1.2 l - frameRotationForm he e' u l x))
        - frameRotationForm he' e u n x = ∑ l, frameMatrix he e' x n l * J.1.2 l := by
      intro n
      rw [frameRotationForm_symm he he' hA hdet, sub_neg_eq_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h2]
    have h3 : (frameMatrix he' e x * frameMatrix he e' x) *ᵥ J.1.2 = J.1.2 := by
      rw [hT, h1, one_mulVec]
    rw [← mulVec_mulVec] at h3
    exact congrFun h3 m

end SeibergWitten
