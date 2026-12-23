/-
The space of oriented planes with complex frames deforms into the symmetric unitary matrices.
-/
import Canon.Lemmas.Manifold.P1Lift.RealForm
import Canon.Lemmas.Manifold.P1Lift.UnitaryRows
import Canon.Lemmas.FurtherTheorems.TangentialFibration.JoinedPlanes

/-!
# The symmetric unitary matrix of an oriented plane with a map

The matrix `A` of the map in an orthonormal frame has a unitary part `U`, and the symmetric unitary
matrix `U Uᵀ` does not depend on the frame.  Its real form is the image of the plane under a
deformation of the map.  So the identity of the space of oriented planes with maps factors up to
homotopy through the compact space of the symmetric unitary matrices.

## Main results

* `Manifold.P1Fibre.exists_unitaryPart`: the symmetric unitary matrix.
* `Manifold.P1Fibre.exists_homotopic_id`: the factorisation of the identity.
-/

open TopCat unitInterval FurtherTheorems.TangentialFibration

noncomputable section

namespace Manifold.P1Fibre

variable {U : Matrix (Fin 3) (Fin 3) ℂ}

/-- The product of a special unitary matrix with its transpose. -/
theorem mul_transpose_mem (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (h : U.det = 1) :
    U * U.transpose ∈ symmetricUnitary :=
  ⟨mul_mem hU (Matrix.transpose_mem_unitaryGroup_iff.2 hU), by simp, by simp [h]⟩

/-- The columns of a special unitary matrix are a positive basis of its real form. -/
theorem isRealFrame_mul_transpose (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (h : U.det = 1) :
    IsRealFrame (U * U.transpose) U := by
  refine ⟨?_, 1, one_pos, by simp [h]⟩
  have h1 : U.transpose * U.map (starRingEnd ℂ) = 1 := by
    have h2 := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff'.1 hU)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h2
    exact h2
  rw [mul_assoc, h1, mul_one]

variable {g : Matrix (Fin 3) (Fin 3) ℝ}

/-- A real orthogonal matrix as a complex matrix. -/
theorem map_mul_transpose (hg : g.transpose * g = 1) :
    (g.map (↑) * (g.map (↑)).transpose : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.map Complex.ofRealHom)
    (mul_eq_one_comm.1 hg)
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h

/-- The unitary part of the product with a real orthogonal matrix. -/
theorem unitaryRows_mul_map (hg : g.transpose * g = 1) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    unitaryRows (A * g.map (↑)) = unitaryRows A * g.map (↑) := by
  refine unitaryRows_mul ⟨g.map (↑), Matrix.mem_unitaryGroup_iff.2 ?_⟩
  rw [← map_mul_transpose hg]
  congr 1
  ext i j
  simp

/-- The symmetric unitary matrix of an oriented plane with a map. -/
theorem exists_unitaryPart : ∃ r : C(FramedPlane, symmetricUnitary),
    ∀ q p, (r (ofFrame q p)).1 = unitaryRows p.2.1 * (unitaryRows p.2.1).transpose := by
  let F : ∀ q, Frames q × positiveMatrices → symmetricUnitary := fun q p =>
    ⟨_, mul_transpose_mem (unitaryRows_mem (det_ne_zero p.2.2)) (det_unitaryRows p.2.2)⟩
  have hF : ∀ q, Continuous (F q) := fun q =>
    have h : Continuous fun p : Frames q × positiveMatrices => unitaryRows p.2.1 :=
      continuous_unitaryRows.comp continuous_snd
    (h.mul h.matrix_transpose).subtype_mk _
  obtain ⟨r, hr⟩ := exists_continuousMap hF fun q q' p p' h => Subtype.ext (by
    obtain ⟨g, hg, hg', -, hA⟩ := exists_orthogonal h
    show _ = unitaryRows p'.2.1 * (unitaryRows p'.2.1).transpose
    rw [hA, unitaryRows_mul_map hg', Matrix.transpose_mul, mul_assoc, ← mul_assoc (g.map _),
      map_mul_transpose hg', one_mul])
  exact ⟨r, fun q p => congrArg Subtype.val (hr q p)⟩

/-- The combinations respect sums. -/
theorem sum_smul_blend (t s : ℝ) (c : Fin 3 → ℝ) (w v : Fin 3 → (ℕ →₀ ℝ)) :
    ∑ j, c j • blend t s (w j) (v j) = blend t s (∑ j, c j • w j) (∑ j, c j • v j) := by
  simp only [blend, map_sum, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_comm (c _)]

/-- **The combinations of two frames are frames.** -/
theorem independent_blend {w v : Fin 3 → (ℕ →₀ ℝ)} (hw : LinearIndependent ℝ w)
    (hv : LinearIndependent ℝ v) (t : ℝ) :
    LinearIndependent ℝ fun j => blend t (t * (1 - t)) (w j) (v j) := by
  by_cases h : t * (1 - t) = 0
  · rcases mul_eq_zero.1 h with h1 | h1
    · simpa [blend, h1] using hw
    · obtain rfl : t = 1 := (sub_eq_zero.1 h1).symm
      simpa [blend] using hv
  · rw [Fintype.linearIndependent_iff] at hw hv ⊢
    intro c hc
    rw [sum_smul_blend] at hc
    refine hw c (eq_zero_of_blend_eq_zero h ⟨fun h => ?_, fun h => ?_⟩ hc)
    · simp [hw c h]
    · simp [hv c h]

/-- **The identity of the space of oriented planes with maps factors up to homotopy** through the
symmetric unitary matrices. -/
theorem exists_homotopic_id : ∃ (r : C(FramedPlane, symmetricUnitary))
    (i : C(symmetricUnitary, FramedPlane)), (i.comp r).Homotopic (ContinuousMap.id _) := by
  obtain ⟨r, hr⟩ := exists_unitaryPart
  obtain ⟨i, hi⟩ := exists_realForm
  let A : I → positiveMatrices → positiveMatrices := fun t B =>
    ⟨(1 - (t : ℂ)) • B.1 + (t : ℂ) • unitaryRows B.1, lineMap_unitaryRows_mem B.2 t.2.1 t.2.2⟩
  have hc : Continuous fun t : I => (t : ℂ) := Complex.continuous_ofReal.comp continuous_subtype_val
  have hA : Continuous fun p : I × positiveMatrices => A p.1 p.2 :=
    (((continuous_const.sub (hc.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add ((hc.comp continuous_fst).smul
        (continuous_unitaryRows.comp continuous_snd))).subtype_mk _
  let F : ∀ q, (Frames q × positiveMatrices) × I → FramedPlane := fun q p =>
    framed _ (independent_blend (independent_finiteCoordinates p.1.1.2.linearIndependent)
      (independent_sequenceOf (by rw [det_unitaryRows p.1.2.2]; exact one_ne_zero)) p.2)
      (A p.2 p.1.2)
  have hF : ∀ q, Continuous (F q) := fun q => by
    let T : EuclideanSpace ℝ (Fin q) × (Fin 3 → ℂ) × EuclideanSpace ℝ (Fin q) × (Fin 3 → ℂ) →ₗ[ℝ]
        (ℕ →₀ ℝ) := (finiteCoordinates q).coprod (sequenceOf.coprod
      ((toOdd ∘ₗ finiteCoordinates q).coprod (toEven ∘ₗ sequenceOf)))
    let v : (Frames q × positiveMatrices) × I → Fin 3 → EuclideanSpace ℝ (Fin q) × (Fin 3 → ℂ) ×
        EuclideanSpace ℝ (Fin q) × (Fin 3 → ℂ) := fun p j =>
      ((1 - p.2.1) • p.1.1.1 j, p.2.1 • (unitaryRows p.1.2.1).col j,
        (p.2.1 * (1 - p.2.1)) • p.1.1.1 j, (p.2.1 * (1 - p.2.1)) • (unitaryRows p.1.2.1).col j)
    have hT : ∀ p j, T (v p j) = blend p.2 (p.2 * (1 - p.2)) (finiteCoordinates q (p.1.1.1 j))
        (sequenceOf ((unitaryRows p.1.2.1).col j)) := fun p j => by
      simp [T, v, blend, smul_add, add_assoc]
    have ht : Continuous fun p : (Frames q × positiveMatrices) × I => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have h1 (j) : Continuous fun p : (Frames q × positiveMatrices) × I => p.1.1.1 j :=
      (continuous_apply j).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    have h2 (j) : Continuous fun p : (Frames q × positiveMatrices) × I =>
        (unitaryRows p.1.2.1).col j :=
      continuous_pi fun i => (continuous_apply_apply i j).comp
        (continuous_unitaryRows.comp (continuous_snd.comp continuous_fst))
    have hv : Continuous v := continuous_pi fun j => by fun_prop
    have hi : ∀ p, LinearIndependent ℝ fun j => T (v p j) := fun p => by
      simp only [hT]
      exact independent_blend (independent_finiteCoordinates p.1.1.2.linearIndependent)
        (independent_sequenceOf (by rw [det_unitaryRows p.1.2.2]; exact one_ne_zero)) p.2
    have h3 := continuous_framed_map T hv hi (A := fun p => A p.2 p.1.2)
      (hA.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    simpa only [hT] using h3
  obtain ⟨H, hH⟩ := exists_homotopy hF fun q q' p p' t h => by
    obtain ⟨g, hg, hg', hv, hB⟩ := exists_orthogonal h
    refine framed_eq_framed_iff.2 ⟨g, hg, fun j => ?_, ?_⟩
    · rw [sum_smul_blend, hv, hB, unitaryRows_mul_map hg', sequenceOf_col_mul]
    · show (1 - (t : ℂ)) • p'.2.1 + (t : ℂ) • unitaryRows p'.2.1 = _
      rw [hB, unitaryRows_mul_map hg', ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.add_mul]
  refine ⟨r, i, ContinuousMap.Homotopic.symm ⟨⟨H.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩⟩⟩
  · intro x
    obtain ⟨q, p, rfl⟩ := exists_ofFrame_eq x
    refine (hH q p 0).trans (framed_eq_framed_iff.2 ⟨1, by simp, fun j => ?_, ?_⟩)
    · simp [Matrix.one_apply, blend]
    · simp [A]
  · intro x
    obtain ⟨q, p, rfl⟩ := exists_ofFrame_eq x
    have hd := det_unitaryRows p.2.2
    refine (hH q p 1).trans (Eq.trans (framed_eq_framed_iff.2 ⟨1, by simp, fun j => ?_, ?_⟩)
      (hi _ ⟨unitaryRows p.2.1, 1, one_pos, by simp [hd]⟩ ?_).symm)
    · simp [Matrix.one_apply, blend]
    · simp [A]
    · rw [hr]
      exact isRealFrame_mul_transpose (unitaryRows_mem (det_ne_zero p.2.2)) hd

end Manifold.P1Fibre
