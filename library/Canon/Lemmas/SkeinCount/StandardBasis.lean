/-
The orientation of a tamed almost complex structure is that of the symplectic form.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.AlmostComplexOrientation
import Canon.Lemmas.SkeinCount.TameOrientation

/-!
# Standard bases of symplectic vector spaces

Every tangent space of a symplectic manifold has a basis in which the form has the standard matrix.
Its orientation is that of the frames `v₁, Jv₁, v₂, Jv₂, …` of the almost complex structures `J`
which the form tames.

## Main results

* `SymplecticForm.exists_standardBasis`: standard bases exist.
* `SymplecticForm.IsTamed.isPositiveOrientation`: the orientation of `J` is that of the form.
-/

open Matrix Module
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every tangent space of a symplectic manifold has a standard basis. -/
theorem exists_standardBasis {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (σ : SymplecticForm I X) (x : X) : ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i j : Fin (finrank ℝ E), (i : ℕ) < (j : ℕ) →
        σ.toFun x ![b i, b j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0 := by
  let e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  let β := (σ.toFun x).toAlternatingMap.bilinForm
  have hβ : β.IsAlt := (σ.toFun x).toAlternatingMap.isAlt_bilinForm
  have hskew : (LinearMap.BilinForm.toMatrix e β)ᵀ = -LinearMap.BilinForm.toMatrix e β := by
    ext i j
    simp only [transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply, hβ.neg_eq]
  have hdet : (LinearMap.BilinForm.toMatrix e β).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).1 ⟨fun v hv => σ.nondegenerate x v hv,
      fun v hv => σ.nondegenerate x v fun w => by
        have := hv w
        rwa [← hβ.neg_eq, neg_eq_zero] at this⟩
  obtain ⟨P, hP⟩ := Casson.HeegaardSign.exists_transpose_mul_symplecticMatrix_mul _ _ hskew hdet
  have hPu : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    exact hdet (by rw [hP, det_mul, h, mul_zero])
  let b := e.map (Matrix.toLinearEquiv e P⁻¹ (isUnit_nonsing_inv_det P hPu))
  have hb : e.toMatrix b = P⁻¹ := by
    ext i j
    simp [b, Basis.toMatrix_apply, Matrix.toLin_self, Finsupp.single_apply]
  have hS : LinearMap.BilinForm.toMatrix b β =
      Casson.IsCassonOrientation.symplecticMatrix _ := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e b, hb, hP, transpose_nonsing_inv]
    simp only [Matrix.mul_assoc, mul_nonsing_inv P hPu, Matrix.mul_one]
    rw [nonsing_inv_mul_cancel_left _ _ (by rwa [det_transpose])]
  refine ⟨b, fun i j hij => ?_⟩
  have := congrFun (congrFun hS i) j
  rw [LinearMap.BilinForm.toMatrix_apply, Casson.IsCassonOrientation.symplecticMatrix,
    of_apply, if_neg (c := (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1) (by omega)] at this
  refine (show σ.toFun x ![b i, b j] = β (b i) (b j) from rfl).trans ?_
  simpa only [Nat.even_iff] using this

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A frame `v₁, Jv₁, v₂, Jv₂, …` has the orientation of the standard bases. -/
theorem IsTamed.orientation_eq (hJ : σ.IsTamed J) {x : X}
    {b c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)}
    (hb : ∀ i j : Fin (finrank ℝ E), (i : ℕ) < (j : ℕ) →
      σ.toFun x ![b i, b j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0)
    (hc : SkeinCount.AlmostComplex.IsComplexFrame (J x).toLinearMap c) :
    b.orientation = c.orientation := by
  have hJJ (v : TangentSpace 𝓘(ℝ, E) x) : J x (J x v) = -v :=
    DFunLike.congr_fun (hJ.comp_self x) v
  have hn : Even (finrank ℝ E) := LinearMap.even_finrank_of_comp_self_eq_neg_id (V := E)
    (J x).toLinearMap (LinearMap.ext hJJ)
  let S := Casson.IsCassonOrientation.symplecticMatrix (finrank ℝ E)
  let β := Matrix.toBilin c S
  have hβ : ∀ i j, β (c i) (c j) = S i j := fun i j => by
    rw [← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin]
  have hδ : ∀ i j, β (c i) (J x (c j)) = if i = j then 1 else 0 := fun i j => by
    have hi := i.2
    have hj := j.2
    rcases Nat.even_or_odd j with h | h
    · refine (congrArg (β (c i)) (hc j ⟨j + 1, by grind⟩ h rfl).symm).trans ?_
      rw [hβ]
      simp only [S, Casson.IsCassonOrientation.symplecticMatrix, of_apply, Fin.ext_iff]
      grind
    · have e : c j = J x (c ⟨j - 1, by omega⟩) :=
        hc ⟨j - 1, by omega⟩ j (by grind) (by simp; grind)
      rw [e, hJJ, map_neg, hβ]
      simp only [S, Casson.IsCassonOrientation.symplecticMatrix, of_apply, Fin.ext_iff]
      grind
  have halt : β.IsAlt := fun v => by
    have h : β.flip = -β := LinearMap.BilinForm.ext_basis c fun i j => by
      rw [LinearMap.BilinForm.flip_apply, LinearMap.neg_apply, LinearMap.neg_apply, hβ, hβ]
      exact congrFun (congrFun (Casson.HeegaardSign.transpose_symplecticMatrix _) i) j
    have := LinearMap.congr_fun (LinearMap.congr_fun h v) v
    rw [LinearMap.BilinForm.flip_apply, LinearMap.neg_apply, LinearMap.neg_apply] at this
    linarith
  have hpos : ∀ v, v ≠ 0 → 0 < β v (J x v) := fun v hv => by
    have e : β.compRight (J x).toLinearMap = Matrix.toBilin c 1 :=
      LinearMap.BilinForm.ext_basis c fun i j => by
        rw [← LinearMap.BilinForm.toMatrix_apply c (Matrix.toBilin c 1),
          LinearMap.BilinForm.toMatrix_toBilin, Matrix.one_apply]
        exact hδ i j
    have e' : β v (J x v) = ∑ i, c.repr v i ^ 2 := by
      refine (LinearMap.congr_fun (LinearMap.congr_fun e v) v).trans ?_
      simp [Matrix.toBilin_apply, Matrix.one_apply, sq]
    rw [e']
    obtain ⟨i, hi⟩ : ∃ i, c.repr v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (c.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  exact ((Basis.orientation_eq_iff_det_pos _ _).2 (LinearMap.BilinForm.det_pos_of_tame
    (σ.toFun x).toAlternatingMap.isAlt_bilinForm halt (fun v hv => hJ x v hv) hpos
    (LinearMap.BilinForm.toMatrix_eq_symplecticMatrix
      (σ.toFun x).toAlternatingMap.isAlt_bilinForm hb)
    (by rw [LinearMap.BilinForm.toMatrix_toBilin]))).symm

/-- **The orientation of an almost complex structure** is that of the forms which tame it. -/
theorem IsTamed.isPositiveOrientation (hJ : σ.IsTamed J) : σ.IsPositiveOrientation
    (SkeinCount.almostComplexOrientation hJ.toIsAlmostComplexStructure) := fun x =>
  let ⟨b, hb⟩ := σ.exists_standardBasis x
  ⟨b, hb, hJ.orientation_eq hb
    (SkeinCount.AlmostComplex.exists_frame hJ.toIsAlmostComplexStructure x).choose_spec⟩

end SymplecticForm
