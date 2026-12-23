/-
The restricted perturbations of two frames of one orientation.
-/
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsExact
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.FrameChange
import Canon.Lemmas.SeibergWitten.FrameMatrixOfSum
import Canon.Lemmas.Manifold.SmoothGramSchmidt

/-!
# Restricted perturbations and the metric

Let `e` and `e'` be two smooth frames of a three-manifold without boundary such that the matrix
`A` of `e'` in `e` (`Manifold.frameMatrix`) has positive determinant at every point: the two
frames define one orientation, and they may be orthonormal for different Riemannian metrics.
Let `u` be a smooth vector field without zeros, with the directions `n` in `e` and `n'` in `e'`.

* `SeibergWitten.exists_contMDiff_areaComponent_direction_eq`: the pull-backs of the area form
  of the sphere by `n'` and by `n` differ by the exterior derivative of a one-form `β` with
  smooth components.  The rows of `A` are orthonormalised
  (`Manifold.exists_contMDiff_orthonormal_triangular`): for the rotation `β` is given by the
  angular velocities (`Manifold.angularVelocity`), and the triangular matrix moves `n` to a
  direction nowhere antipodal to `n'`, for which `β` is `SeibergWitten.areaPrimitive`.
* `SeibergWitten.curvature_of_frames_of_areaComponent`: so the base gauge fields of the two
  frames differ by `i β`.
* `SeibergWitten.exists_frameSobolevJets_curvature_add_eq_zero_of_det_pos`,
  `SeibergWitten.restrictedPerturbations_eq_of_det_pos`,
  `SeibergWitten.restrictedPerturbations_eq_of_forall_det_pos`: on a compact Hausdorff manifold
  a gauge field of class `L²_1` with `F_A + i η = 0` exists for `e` if and only if one exists
  for `e'`, and the restricted perturbation spaces (`SeibergWitten.restrictedPerturbations`) of
  the two frames are the same: the space depends on the orientation and the vector field only.
-/

open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

section Area

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **The directions of a vector field in two frames of one orientation.**  Let `e` and `e'` be
smooth frames of a manifold without boundary such that the matrix of `e'` in `e` has positive
determinant at every point, and let `u` be a smooth vector field without zeros, with the
directions `n` in `e` and `n'` in `e'`.  The pull-backs of the area form of the sphere by `n'`
and by `n` differ by an exact form: there is a one-form `β` with smooth components in `e` such
that `n' · (e k n' × e l n') = n · (e k n × e l n) - (dβ) (e k, e l)` for all `k` and `l`.
Orthonormalising the rows of the matrix gives a rotation, for which `β` is given by the angular
velocities, and a triangular matrix with positive diagonal, which moves `n` to a direction
nowhere antipodal to `n'`. -/
theorem exists_contMDiff_areaComponent_direction_eq (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ β : Fin 3 → M → ℝ, (∀ l, ContMDiff I 𝓘(ℝ) ∞ (β l)) ∧ ∀ (k l : Fin 3) (x : M),
      areaComponent e (direction he' u) k l x = areaComponent e (direction he u) k l x
        - (frameDeriv e k (β l) x - frameDeriv e l (β k) x
          - ∑ m, structureFunction he k l m x * β m x) := by
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiffOn_univ.1 (he.contMDiffOn l)
  -- the rows of the matrix and their orthonormalisation
  set a : Fin 3 → M → Fin 3 → ℝ := fun i x k => he.coeff k x (e' i x) with hadef
  have ha : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (a i) := fun i => contMDiff_coeff_frame he he' i
  have hpos : ∀ x, 0 < a 0 x ⬝ᵥ (a 1 x ⨯₃ a 2 x) := by
    intro x
    have h := hdet x
    rw [triple_product_eq_det]
    have hm : frameMatrix he e' x = ![a 0 x, a 1 x, a 2 x] := by
      ext i j
      fin_cases i <;> rfl
    rwa [hm] at h
  obtain ⟨q, hq, hqo, -, hqa, hqpos, hq1⟩ := exists_contMDiff_orthonormal_triangular I ha hpos
  have hqdet : ∀ x, (Matrix.of fun i => q i x).det = 1 := by
    intro x
    rw [← hq1 x, triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  -- the two directions and the rotated direction
  set n : M → Fin 3 → ℝ := direction he u with hndef
  set n' : M → Fin 3 → ℝ := direction he' u with hn'def
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu hu0
  have hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n' := contMDiff_direction he' u hu hu0
  have hn1 : ∀ x, n x ⬝ᵥ n x = 1 := by
    intro x
    have h := sum_direction_sq he u (hu0 x)
    simp only [dotProduct, ← pow_two]
    exact h
  have hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1 := by
    intro x
    have h := sum_direction_sq he' u (hu0 x)
    simp only [dotProduct, ← pow_two]
    exact h
  set n'' : M → Fin 3 → ℝ := fun y j => q j y ⬝ᵥ n y with hn''def
  have hn'' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n'' :=
    contMDiff_pi_space.2 fun j => contMDiff_dotProduct (hq j) hn
  have hn''1 : ∀ x, n'' x ⬝ᵥ n'' x = 1 := fun x => by
    rw [← hn1 x]
    exact dotProduct_coord_self_of_orthonormal (hqo x) (n x)
  have hna : ∀ x, 1 + n'' x ⬝ᵥ n' x ≠ 0 := by
    intro x
    obtain ⟨c, hc, hx⟩ := exists_direction_eq_smul_sum he he' u (hu0 x)
    exact one_add_dotProduct_coord_ne_zero_of_triangular (hqo x) (hqa x) (hqpos x) (hn'1 x) hc hx
      (hn1 x)
  -- the two primitives
  have hβ1 : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => n y ⬝ᵥ angularVelocity e q l y :=
    fun l => contMDiff_dotProduct hn (contMDiff_angularVelocity hE hq l)
  have hβ2 : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (areaPrimitive e n'' n' l) :=
    fun l x => contMDiffAt_areaPrimitive he hn'' hn' (hna x) l
  refine ⟨fun l y => n y ⬝ᵥ angularVelocity e q l y + areaPrimitive e n'' n' l y,
    fun l => (hβ1 l).add (hβ2 l), fun k l x => ?_⟩
  have h1 := dotProduct_cross_frameDeriv_rows he hq hqo hqdet hn hn1 k l x
  have h2 := areaComponent_sub_of_contMDiff he hn'' hn' (Filter.Eventually.of_forall hn''1)
    (Filter.Eventually.of_forall hn'1) (hna x) k l
  have hd : ∀ (i l : Fin 3), frameDeriv e i
      (fun y => n y ⬝ᵥ angularVelocity e q l y + areaPrimitive e n'' n' l y) x =
      frameDeriv e i (fun y => n y ⬝ᵥ angularVelocity e q l y) x
        + frameDeriv e i (areaPrimitive e n'' n' l) x := fun i l =>
    frameDeriv_fun_add e i (((hβ1 l) x).mdifferentiableAt (by simp))
      (((hβ2 l) x).mdifferentiableAt (by simp))
  have h1' : areaComponent e n'' k l x = areaComponent e n k l x
      - (frameDeriv e k (fun y => n y ⬝ᵥ angularVelocity e q l y) x
        - frameDeriv e l (fun y => n y ⬝ᵥ angularVelocity e q k y) x
        - ∑ m, structureFunction he k l m x * (n x ⬝ᵥ angularVelocity e q m x)) := h1
  rw [hd, hd]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end Area

section Perturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **The curvature in a second frame.**  Let `e` and `e'` be smooth frames and `u` a vector
field such that the pull-backs of the area form of the sphere by the directions of `u` in `e'`
and in `e` differ by the exterior derivative of a one-form `β`, as in
`SeibergWitten.exists_contMDiff_areaComponent_direction_eq`.  For a one-form with the components
`a` in `e` and the derivatives `da`, with the components in `e'` and their derivatives given by
the matrix `A` of `e'` in `e` and the product rule, the curvature of `A₀' + i a'` computed in
`e'` is the sum over `k` and `l` of `A i k * A j l` times the curvature of `A₀ + i a` computed
in `e` plus `(dβ) (e k, e l)`: the base gauge fields of the two frames differ by `i β`. -/
theorem curvature_of_frames_of_areaComponent (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (u : (x : M) → TangentSpace I x) {β : Fin 3 → M → ℝ}
    (hβ : ∀ (k l : Fin 3) (x : M),
      areaComponent e (direction he' u) k l x = areaComponent e (direction he u) k l x
        - (frameDeriv e k (β l) x - frameDeriv e l (β k) x
          - ∑ m, structureFunction he k l m x * β m x))
    (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature he' u x (fun m => ∑ n, frameMatrix he e' x m n * a n)
        (fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * a l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * da k l)) i j =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        (curvature he u x a da k l
          + (frameDeriv e k (β l) x - frameDeriv e l (β k) x
            - ∑ m, structureFunction he k l m x * β m x)) := by
  have h1 := frameExteriorDerivative_of_frames he he' a da i j x
  have h2 : direction he' u x ⬝ᵥ (frameDeriv e' i (direction he' u) x ⨯₃
        frameDeriv e' j (direction he' u) x) =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        (direction he u x ⬝ᵥ (frameDeriv e k (direction he u) x ⨯₃
            frameDeriv e l (direction he u) x)
          - (frameDeriv e k (β l) x - frameDeriv e l (β k) x
            - ∑ m, structureFunction he k l m x * β m x)) := by
    rw [frameDeriv_eq_sum_frameMatrix_smul he e' i, frameDeriv_eq_sum_frameMatrix_smul he e' j,
      dotProduct_cross_sum_smul_sum_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact hβ k l x
  unfold curvature
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Reducible monopoles in a second frame of the same orientation.**  Let `e` and `e'` be
smooth frames of a compact Hausdorff three-manifold without boundary such that the matrix of
`e'` in `e` has positive determinant at every point, and let `u` be a smooth vector field
without zeros.  If a gauge field of class `L²_1` of the frame `e` has `F_A + i η = 0` almost
everywhere, then so has one of the frame `e'`: the base gauge fields of the two frames differ
by `i β` for a smooth one-form `β`. -/
theorem exists_frameSobolevJets_curvature_add_eq_zero_of_det_pos [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hdet : ∀ x, 0 < (frameMatrix he e' x).det) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) :
    ∃ a' : ↥(frameSobolevJets (Fin 3 → ℝ) he'), ∀ᵐ x ∂frameVolume e', ∀ i : Fin 3,
      curvature he' u x (a'.1 x).1 (a'.1 x).2 (i + 1) (i + 2)
        + η x ![e' (i + 1) x, e' (i + 2) x] = 0 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨β, hβ, hβeq⟩ := exists_contMDiff_areaComponent_direction_eq he he' hdet hu hu0
  obtain ⟨b, hb, hbe⟩ := exists_mem_frameSobolevJets_of_forall_contMDiff he hβ
  -- the one-form `a - β` in the frame `e`
  have hα : a.1 - b ∈ frameSobolevJets (Fin 3 → ℝ) he := Submodule.sub_mem _ a.2 hb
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
  filter_upwards [hae, (frameVolume_absolutelyContinuous_of_frames he he').ae_le
    ((Lp.coeFn_sub a.1 b).and (hbe.and hall))] with x hx hx' i
  obtain ⟨hsub, hbx, hx2⟩ := hx'
  rw [hx]
  simp only
  rw [curvature_of_frames_of_areaComponent he he' u hβeq x]
  conv_lhs =>
    rw [← sum_frameMatrix_smul he e' (i + 1) x, ← sum_frameMatrix_smul he e' (i + 2) x]
  rw [apply_sum_smul_sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_add, hsub, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, curvature_sub, hbx.1, hbx.2]
  have h4 := hx2 k l
  rw [mul_eq_zero]
  right
  linarith

/-- **The restricted perturbations do not depend on the metric.**  Let `e` and `e'` be smooth
frames of a compact Hausdorff three-manifold without boundary such that the matrix of `e'` in
`e` has positive determinant at every point, that is, the two frames define one orientation;
they may be orthonormal for different metrics.  Let `u` be a smooth vector field without zeros.
Then the restricted perturbation spaces `P_k (σ)` of the two frames are the same set of
two-forms: the space depends on the orientation and the vector field only. -/
theorem restrictedPerturbations_eq_of_det_pos [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hdet : ∀ x, 0 < (frameMatrix he e' x).det) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k := by
  have hdet' : ∀ x, 0 < (frameMatrix he' e x).det := by
    intro x
    have h := congrArg Matrix.det (frameMatrix_mul_frameMatrix he he' x)
    rw [Matrix.det_mul, Matrix.det_one] at h
    by_contra hneg
    have h1 : (frameMatrix he e' x).det * (frameMatrix he' e x).det ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hdet x).le (not_lt.1 hneg)
    linarith
  ext η
  constructor
  · rintro ⟨hcl, hno⟩
    exact ⟨closedTwoForms_eq_of_frames he he' k ▸ hcl, fun hex =>
      hno (exists_frameSobolevJets_curvature_add_eq_zero_of_det_pos he' he hdet' hu hu0 hex)⟩
  · rintro ⟨hcl, hno⟩
    exact ⟨closedTwoForms_eq_of_frames he he' k ▸ hcl, fun hex =>
      hno (exists_frameSobolevJets_curvature_add_eq_zero_of_det_pos he he' hdet hu hu0 hex)⟩

/-- **The restricted perturbations depend on the orientation and the vector field only.**  Let
`e` be a smooth frame of a compact Hausdorff three-manifold without boundary and let the fields
`e' i = ∑ j, A i j • e j`, for a map `A` into the matrices of positive determinant, form a
smooth frame: a frame of the same orientation, orthonormal for another metric.  Then for every
smooth vector field `u` without zeros the restricted perturbation spaces `P_k (σ)` of the two
frames are the same set of two-forms. -/
theorem restrictedPerturbations_eq_of_forall_det_pos [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ x, 0 < (A x).det)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k := by
  refine restrictedPerturbations_eq_of_det_pos he he' (fun x => ?_) hu hu0 k
  rw [frameMatrix_eq_of_forall_eq_sum_smul he fun i => hAe i x]
  exact hA x

end Perturbations

end SeibergWitten
