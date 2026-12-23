/-
The restricted perturbations of two orthonormal frames of one orientation.
-/
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsFrames
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.Manifold.AngularVelocity
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation.Basic

/-!
# Restricted perturbations and rotations of the frame

Let `e` and `e'` be two smooth frames of a three-manifold without boundary such that the matrix
`A` of `e'` in `e` (`Manifold.frameMatrix`) is a rotation at every point: the two frames are
orthonormal for one Riemannian metric and define one orientation.  Let `u` be a smooth vector
field without zeros, with the directions `n` in `e` and `n'` in `e'`.

* `SeibergWitten.direction_eq_mulVec`: `n' = A n`.
* `SeibergWitten.frameRotationForm`: the one-form `β` with the components `n · w k` in `e`,
  where `w k` is the angular velocity along `e k` of the rows of `A`
  (`Manifold.angularVelocity`).
* `SeibergWitten.direction_dotProduct_cross_of_frames`, `SeibergWitten.curvature_of_frames`:
  the pull-backs of the area form of the sphere by `n'` and by `n` differ by the exterior
  derivative of `β`, so the base gauge fields of the two frames differ by `i β`: a one-form
  `a` has the same curvature `F_{A₀' + i a}` in `e'` as `F_{A₀ + i (a + β)}` in `e`.
* `SeibergWitten.exists_frameSobolevJets_curvature_add_eq_zero_of_rotation`,
  `SeibergWitten.restrictedPerturbations_eq_of_rotation`,
  `SeibergWitten.restrictedPerturbations_eq_of_specialOrthogonalGroup`: on a compact Hausdorff
  manifold a gauge field of class `L²_1` with `F_A + i η = 0` exists for `e` if and only if one
  exists for `e'`, and the restricted perturbation spaces
  (`SeibergWitten.restrictedPerturbations`) of the two frames are the same.
-/

open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e e' : ι → (x : M) → TangentSpace I x}

omit [DecidableEq ι] in
/-- The coefficients of a vector in the frame `e'`, in terms of its coefficients in the frame
`e` and of the matrix of `e` in `e'`. -/
theorem coeff_eq_sum_coeff_mul_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (v : TangentSpace I x) (i : ι) :
    he'.coeff i x v = ∑ j, he.coeff j x v * frameMatrix he' e x j i := by
  have hx : x ∈ (univ : Set M) := mem_univ x
  have hv : v = ∑ l, he.coeff l x v • e l x := by
    have h := (he.toBasisAt hx).sum_repr v
    simp only [he.toBasisAt_coe] at h
    simp only [IsLocalFrameOn.coeff, dif_pos hx, Module.Basis.coord_apply]
    exact h.symm
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- The matrices of two frames in each other are inverse to each other. -/
theorem frameMatrix_mul_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) :
    frameMatrix he e' x * frameMatrix he' e x = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := coeff_eq_sum_coeff_mul_frameMatrix he he' x (e' i x) j
  rw [he'.coeff_self (mem_univ x)] at h
  exact h.symm

end Manifold

namespace SeibergWitten

section Direction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- If the matrix `A` of the frame `e'` in the frame `e` is orthogonal at `x`, the matrix of `e`
in `e'` is its transpose. -/
theorem frameMatrix_eq_transpose (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {x : M}
    (hA : frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) :
    frameMatrix he' e x = (frameMatrix he e' x)ᵀ := by
  have h1 := frameMatrix_mul_frameMatrix he he' x
  have h2 : (frameMatrix he e' x)ᵀ * frameMatrix he e' x = 1 := mul_eq_one_comm.mp hA
  calc frameMatrix he' e x
      = ((frameMatrix he e' x)ᵀ * frameMatrix he e' x) * frameMatrix he' e x := by
        rw [h2, one_mul]
    _ = (frameMatrix he e' x)ᵀ := by rw [mul_assoc, h1, mul_one]

/-- **The direction of a vector field in a rotated frame.**  If the matrix `A` of the frame `e'`
in the frame `e` is orthogonal at `x`, that is if both frames are orthonormal for one metric at
`x`, the direction of `u` in `e'` is the image under `A` of its direction in `e`. -/
theorem direction_eq_mulVec (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {x : M}
    (hA : frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) (u : (x : M) → TangentSpace I x) :
    direction he' u x = frameMatrix he e' x *ᵥ direction he u x := by
  have h2 : (frameMatrix he e' x)ᵀ * frameMatrix he e' x = 1 := mul_eq_one_comm.mp hA
  have hc : (fun i => he'.coeff i x (u x)) =
      frameMatrix he e' x *ᵥ fun j => he.coeff j x (u x) := by
    funext i
    rw [coeff_eq_sum_coeff_mul_frameMatrix he he' x (u x) i, frameMatrix_eq_transpose he he' hA]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hS : ∑ j, he'.coeff j x (u x) ^ 2 = ∑ j, he.coeff j x (u x) ^ 2 := by
    have h3 : (fun i => he'.coeff i x (u x)) ⬝ᵥ (fun i => he'.coeff i x (u x)) =
        (fun j => he.coeff j x (u x)) ⬝ᵥ fun j => he.coeff j x (u x) := by
      rw [hc, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
    simp only [dotProduct, ← pow_two] at h3
    exact h3
  unfold direction
  rw [hS, hc, mulVec_smul]

end Direction

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The triple product with two combinations of a family of vectors. -/
theorem dotProduct_cross_sum_smul_sum_smul (v : Fin 3 → ℝ) (d : Fin 3 → Fin 3 → ℝ)
    (a b : Fin 3 → ℝ) :
    v ⬝ᵥ ((∑ k, a k • d k) ⨯₃ (∑ l, b l • d l)) =
      ∑ k, ∑ l, a k * b l * (v ⬝ᵥ (d k ⨯₃ d l)) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The components in the frame `e` of the one-form by whose exterior derivative the curvatures
of the base gauge fields of two orthonormal frames of one orientation differ: the scalar
products of the direction of `u` in `e` with the angular velocities, along the fields of `e`, of
the rows of the matrix of `e'` in `e`. -/
def frameRotationForm (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (u : (x : M) → TangentSpace I x) (k : Fin 3)
    (y : M) : ℝ :=
  direction he u y ⬝ᵥ angularVelocity e (fun i z => frameMatrix he e' z i) k y

/-- **The curvature of the base gauge field in a rotated frame.**  Let `e` and `e'` be smooth
frames of a manifold without boundary such that the matrix `A` of `e'` in `e` is a rotation at
every point (both frames are orthonormal for one metric and define one orientation), and let
`u` be a smooth vector field without zeros, with the directions `n` in `e` and `n'` in `e'`.
Then `n' · (e' i n' × e' j n')` is the sum over `k` and `l` of `A i k * A j l` times
`n · (e k n × e l n) - (e k (β l) - e l (β k) - ∑ m, c k l m * β m)`, where `β` is the one-form
`SeibergWitten.frameRotationForm`: the curvatures of the two base gauge fields differ by the
exterior derivative of `β`. -/
theorem direction_dotProduct_cross_of_frames (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (i j : Fin 3) (x : M) :
    direction he' u x ⬝ᵥ (frameDeriv e' i (direction he' u) x ⨯₃
        frameDeriv e' j (direction he' u) x) =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        (direction he u x ⬝ᵥ (frameDeriv e k (direction he u) x ⨯₃
            frameDeriv e l (direction he u) x)
          - (frameDeriv e k (frameRotationForm he e' u l) x
            - frameDeriv e l (frameRotationForm he e' u k) x
            - ∑ m, structureFunction he k l m x * frameRotationForm he e' u m x)) := by
  set R : Fin 3 → M → Fin 3 → ℝ := fun i z => frameMatrix he e' z i with hRdef
  have hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i) := fun i =>
    contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j
  have hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0 := by
    intro x i j
    have h := congrFun (congrFun (hA x) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hdet' : ∀ x, (Matrix.of fun i => R i x).det = 1 := hdet
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hn1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := by
    intro x
    have h := sum_direction_sq he u (hu0 x)
    simp only [dotProduct, ← pow_two]
    exact h
  have hdir : direction he' u = fun y i => R i y ⬝ᵥ direction he u y :=
    funext fun y => direction_eq_mulVec he he' (hA y) u
  rw [frameDeriv_eq_sum_frameMatrix_smul he e' i, frameDeriv_eq_sum_frameMatrix_smul he e' j,
    dotProduct_cross_sum_smul_sum_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [hdir]
  exact dotProduct_cross_frameDeriv_rows he hR hRo hdet' hn hn1 k l x

/-- **The curvature in a rotated frame.**  Let the matrix `A` of the smooth frame `e'` in the
smooth frame `e` be a rotation at every point, and let `u` be a smooth vector field without
zeros.  For a one-form with the components `a` in `e` and the derivatives `da`, with the
components `a' m = ∑ n, A m n * a n` in `e'` and their derivatives `da'` given by the product
rule, the curvature of `A₀' + i a'` computed in `e'` is the sum over `k` and `l` of
`A i k * A j l` times the curvature of `A₀ + i a` computed in `e` plus the exterior derivative
of the one-form `β` of `SeibergWitten.frameRotationForm`: the base gauge fields of the two
frames differ by `i β`. -/
theorem curvature_of_frames (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature he' u x (fun m => ∑ n, frameMatrix he e' x m n * a n)
        (fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * a l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * da k l)) i j =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        (curvature he u x a da k l
          + (frameDeriv e k (frameRotationForm he e' u l) x
            - frameDeriv e l (frameRotationForm he e' u k) x
            - ∑ m, structureFunction he k l m x * frameRotationForm he e' u m x)) := by
  have h1 := frameExteriorDerivative_of_frames he he' a da i j x
  have h2 := direction_dotProduct_cross_of_frames he he' hA hdet hu hu0 i j x
  unfold curvature
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Curvature

section Perturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The one-form `SeibergWitten.frameRotationForm` of two smooth frames and a smooth vector field
without zeros has smooth components. -/
theorem contMDiff_frameRotationForm (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (frameRotationForm he e' u k) :=
  contMDiff_dotProduct (contMDiff_direction he u hu hu0)
    (contMDiff_angularVelocity (fun k => contMDiffOn_univ.1 (he.contMDiffOn k))
      (fun i => contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j) k)

/-- **Reducible monopoles in a rotated frame.**  Let `e` and `e'` be smooth frames of a compact
Hausdorff three-manifold without boundary such that the matrix of `e'` in `e` is a rotation at
every point: both frames are orthonormal for one metric and define one orientation.  Let `u` be
a smooth vector field without zeros.  If a gauge field of class `L²_1` of the frame `e` has
`F_A + i η = 0` almost everywhere, then so has one of the frame `e'`: the base gauge fields of
the two frames differ by `i β` for the smooth one-form `β` of
`SeibergWitten.frameRotationForm`. -/
theorem exists_frameSobolevJets_curvature_add_eq_zero_of_rotation [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) :
    ∃ a' : ↥(frameSobolevJets (Fin 3 → ℝ) he'), ∀ᵐ x ∂frameVolume e', ∀ i : Fin 3,
      curvature he' u x (a'.1 x).1 (a'.1 x).2 (i + 1) (i + 2)
        + η x ![e' (i + 1) x, e' (i + 2) x] = 0 := by
  obtain ⟨a, ha⟩ := h
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  -- the jet of the one-form `β`
  set β : M → Fin 3 → ℝ := fun y k => frameRotationForm he e' u k y with hβdef
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β :=
    contMDiff_pi_space.2 fun k => contMDiff_frameRotationForm he he' hu hu0 k
  have hcont : Continuous fun x => (β x, fun i => frameDeriv e i β x) :=
    hβ.continuous.prodMk (continuous_pi fun i => (contMDiff_frameDeriv (hE i) hβ).continuous)
  have hF : MemLp (fun x => (β x, fun i => frameDeriv e i β x)) 2 (frameVolume e) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJβ : hF.toLp _ ∈ frameSobolevJets (Fin 3 → ℝ) he := by
    intro i
    refine (isWeakFrameDeriv_frameDeriv he i (hβ.of_le (by simp))).congr ?_ ?_
    · filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
  have hdβ : ∀ (i l : Fin 3) (x : M),
      frameDeriv e i β x l = frameDeriv e i (frameRotationForm he e' u l) x := by
    intro i l x
    exact (frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l)
      (hβ.mdifferentiable (by simp) x)).symm
  -- the one-form `a - β` in the frame `e`
  have hα : a.1 - hF.toLp _ ∈ frameSobolevJets (Fin 3 → ℝ) he := Submodule.sub_mem _ a.2 hJβ
  have hαe : ∀ᵐ x ∂frameVolume e, (a.1 - hF.toLp _ : Lp _ 2 (frameVolume e)) x =
      (a.1 x - (β x, fun i => frameDeriv e i β x)) := by
    filter_upwards [Lp.coeFn_sub a.1 (hF.toLp _), hF.coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  -- the equation for all pairs of frame fields
  have hswap : ∀ (x : M) (v w : TangentSpace I x), η x ![w, v] = -η x ![v, w] := by
    intro x v w
    have h1 := (η x).map_swap ![v, w] (i := 0) (j := 1) (by decide)
    have h2 : ![v, w] ∘ (Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
      funext i
      fin_cases i <;> simp
    rw [h2] at h1
    exact h1
  have hall : ∀ᵐ x ∂frameVolume e, ∀ k l : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 k l + η x ![e k x, e l x] = 0 := by
    filter_upwards [ha] with x hx
    exact eq_zero_of_cyclic
      (F := fun k l => curvature he u x (a.1 x).1 (a.1 x).2 k l + η x ![e k x, e l x])
      (fun k l => by
        rw [curvature_swap he u x _ _ k l, hswap x (e k x) (e l x)]
        ring) hx
  obtain ⟨a', ha', hae⟩ := exists_mem_frameSobolevJets_sum_frameMatrix_mul he he' hα
  refine ⟨⟨a', ha'⟩, ?_⟩
  filter_upwards [hae, (frameVolume_absolutelyContinuous_of_frames he he').ae_le (hαe.and hall)]
    with x hx hx' i
  obtain ⟨hx1, hx2⟩ := hx'
  rw [hx]
  simp only
  rw [curvature_of_frames he he' hA hdet hu hu0 x]
  conv_lhs =>
    rw [← sum_frameMatrix_smul he e' (i + 1) x, ← sum_frameMatrix_smul he e' (i + 2) x]
  rw [apply_sum_smul_sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_add, hx1]
  have h3 := curvature_sub he u x (a.1 x).1 (β x) (a.1 x).2 (fun i => frameDeriv e i β x) k l
  have h4 := hx2 k l
  simp only [hdβ] at h3
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [h3]
  simp only [hβdef]
  rw [mul_eq_zero]
  right
  linarith

/-- **The restricted perturbations do not depend on the orthonormal frame.**  Let `e` and `e'`
be smooth frames of a compact Hausdorff three-manifold without boundary such that the matrix of
`e'` in `e` is a rotation at every point, that is, both frames are orthonormal for one metric
and define one orientation, and let `u` be a smooth vector field without zeros.  Then the
restricted perturbation spaces `P_k (σ)` of the two frames are the same set of two-forms: the
space depends on the metric, the orientation and the vector field only. -/
theorem restrictedPerturbations_eq_of_rotation [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k := by
  have hT : ∀ x, frameMatrix he' e x = (frameMatrix he e' x)ᵀ :=
    fun x => frameMatrix_eq_transpose he he' (hA x)
  have hA' : ∀ x, frameMatrix he' e x * (frameMatrix he' e x)ᵀ = 1 := by
    intro x
    rw [hT x, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (hA x)
  have hdet' : ∀ x, (frameMatrix he' e x).det = 1 := by
    intro x
    rw [hT x, Matrix.det_transpose, hdet x]
  ext η
  constructor
  · rintro ⟨hcl, hno⟩
    exact ⟨closedTwoForms_eq_of_frames he he' k ▸ hcl, fun hex =>
      hno (exists_frameSobolevJets_curvature_add_eq_zero_of_rotation he' he hA' hdet' hu hu0 hex)⟩
  · rintro ⟨hcl, hno⟩
    exact ⟨closedTwoForms_eq_of_frames he he' k ▸ hcl, fun hex =>
      hno (exists_frameSobolevJets_curvature_add_eq_zero_of_rotation he he' hA hdet hu hu0 hex)⟩

/-- **The restricted perturbations depend on the metric and the orientation only.**  Let `e`
be a smooth frame of a compact Hausdorff three-manifold without boundary and let the fields
`e' i = ∑ j, A i j • e j`, for a map `A` into the rotation group `SO(3)`, form a smooth frame:
the orthonormal frames of the metric and of the orientation of `e` are of this form.  Then for
every smooth vector field `u` without zeros the restricted perturbation spaces `P_k (σ)` of the
two frames are the same set of two-forms. -/
theorem restrictedPerturbations_eq_of_specialOrthogonalGroup [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k := by
  have hM : ∀ x, frameMatrix he e' x = A x := by
    intro x
    ext i j
    change he.coeff j x (e' i x) = A x i j
    rw [hAe i x, map_sum, Finset.sum_eq_single j]
    · rw [map_smul, he.coeff_self (mem_univ x), if_pos rfl, smul_eq_mul, mul_one]
    · intro l _ hl
      rw [map_smul, he.coeff_self (mem_univ x), if_neg hl, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine restrictedPerturbations_eq_of_rotation he he' (fun x => ?_) (fun x => ?_) hu hu0 k
  · rw [hM x]
    exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hA x)).1
  · rw [hM x]
    exact (Matrix.mem_specialOrthogonalGroup_iff.1 (hA x)).2

end Perturbations

end SeibergWitten
