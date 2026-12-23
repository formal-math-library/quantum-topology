/-
Contact forms and their Reeb fields in orthonormal frames.
-/
import Canon.Lemmas.Manifold3.ReebField
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The Reeb field in an orthonormal frame

## Main results

* `SeibergWitten.VortexSurface.IsReebFrame.isContactForm`: the form is a positive contact form.
* `SeibergWitten.VortexSurface.IsReebFrame.isReebVector`: the unit field is its Reeb field.
* `SeibergWitten.VortexSurface.exists_isReebFrame_of_extDeriv`: three fields in which a positive
  contact form has these properties are a positive frame.
-/

open Manifold Manifold3 Module Set
open scoped ContDiff Manifold Matrix

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {o : Manifold.Orientation (𝓡 3) Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}

/-- The unit field is the Reeb field. -/
theorem IsReebFrame.isReebVector (h : IsReebFrame o he α v) (y : Y) :
    IsReebVector α y (∑ k, v y k • e k y) := by
  refine ⟨h.form_apply y, fun w => ?_⟩
  have h1 := h.extDeriv_apply y (v y) ((he.toBasisAt (mem_univ y)).repr w)
  have h2 := (he.toBasisAt (mem_univ y)).sum_repr w
  simp only [IsLocalFrameOn.toBasisAt_coe] at h2
  rwa [dot_self_cross, h2] at h1

/-- The value of `α ∧ dα` on the three fields is one. -/
private theorem wedgeOne_eq_one {y : Y} (h1 : α y (fun _ => ∑ k, v y k • e k y) = 1)
    (h2 : ∀ i j, Manifold.extDeriv (𝓡 3) α y ![e i y, e j y] =
      v y ⬝ᵥ (Pi.single i 1 ⨯₃ Pi.single j 1)) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y
      ![e 0 y, e 1 y, e 2 y] = 1 := by
  refine (Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := Y)
    (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y _ _ _).trans ?_
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ∀ w, α y ![w] = L w :=
    ⟨(ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm
      (α y), fun w => congrArg (α y) (Matrix.vec_single_eq_const w)⟩
  have h3 (f : Fin 3 → EuclideanSpace ℝ (Fin 3)) : L (∑ k, v y k • f k) =
      v y 0 * L (f 0) + v y 1 * L (f 1) + v y 2 * L (f 2) := by
    simp [Fin.sum_univ_three]
  have h4 := (h3 fun k => e k y).symm.trans <| (hL _).symm.trans <|
    (congrArg (α y) (Matrix.vec_single_eq_const _)).trans h1
  rw [h2, h2, h2, hL, hL, hL]
  refine Eq.trans ?_ h4
  simp [cross_apply, dotProduct, Fin.sum_univ_three, mul_comm]

/-- The values of `α ∧ dα` on a basis, by the determinant. -/
private theorem wedgeOne_eq_det (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (y : Y) (h : Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) y ![e 0 y, e 1 y, e 2 y] = 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y)) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y
        (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ((he.toBasisAt (mem_univ y)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).det b := by
  let B := (he.toBasisAt (mem_univ y)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  let Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y
  let Ω' := Ω.toAlternatingMap.domDomCongr (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hdet : Ω' b = Ω' B * B.det b :=
    congrArg (fun f : EuclideanSpace ℝ (Fin 3) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))]→ₗ[ℝ] ℝ
      => f b) (Ω'.eq_smul_basis_det B)
  have e1 : (fun i => B (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0 y, e 1 y, e 2 y] := by
    funext i
    simp [B]
    fin_cases i <;> rfl
  have h1 : Ω' B = 1 := (congrArg Ω e1).trans h
  exact hdet.trans (by rw [h1, one_mul])

/-- **The form is a positive contact form.** -/
theorem IsReebFrame.isContactForm (h : IsReebFrame o he α v) : IsContactForm o α := by
  refine ⟨h.isSmoothForm, fun y b hb => ?_⟩
  have h1 (i : Fin 3) : ∑ k, (Pi.single i 1 : Fin 3 → ℝ) k • e k y = e i y := by
    simp [Pi.single_apply]
  have h2 (i j : Fin 3) := h.extDeriv_apply y (Pi.single i 1) (Pi.single j 1)
  simp only [h1] at h2
  exact ((Basis.orientation_eq_iff_det_pos _ b).1 ((h.orientation y).trans hb.symm)).trans_eq
    (wedgeOne_eq_det he y (wedgeOne_eq_one (h.form_apply y) h2) b).symm

/-- **Three fields are an orthonormal frame** of a positive contact form, if in them `dα` is the
area form of the planes orthogonal to a unit field on which the form is one. -/
theorem exists_isReebFrame_of_extDeriv (hα : IsContactForm o α)
    (he : ∀ k, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, e k y⟩ : TangentBundle (𝓡 3) Y))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (h0 : ∀ y, v y ⬝ᵥ v y = 1)
    (h1 : ∀ y, α y (fun _ => ∑ k, v y k • e k y) = 1)
    (h2 : ∀ y i j, Manifold.extDeriv (𝓡 3) α y ![e i y, e j y] =
      v y ⬝ᵥ (Pi.single i 1 ⨯₃ Pi.single j 1)) :
    ∃ he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ, IsReebFrame o he' α v := by
  have h3 (y : Y) := wedgeOne_eq_one (h1 y) (h2 y)
  have hi (y : Y) : LinearIndependent ℝ fun k => e k y := by
    by_contra h
    let Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y
    have h4 : ![e 0 y, e 1 y, e 2 y] = fun k => e k y := by
      funext i
      fin_cases i <;> rfl
    have h5 := Ω.toAlternatingMap.map_linearDependent (fun k => e k y) h
    exact one_ne_zero ((h3 y).symm.trans ((congrArg Ω h4).trans h5))
  have he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ :=
    ⟨fun {y} _ => hi y, fun {y} _ => ((hi y).span_eq_top_of_card_eq_finrank
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)).symm).ge, fun k => (he k).contMDiffOn⟩
  refine ⟨he', fun y => ?_, hα.1, hv, h0, h1, fun y a b => ?_⟩
  · have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    have h4 := (o.toFun y).someBasis_orientation (Fintype.card_fin _)
    have h5 := hα.2 y _ h4
    rw [wedgeOne_eq_det he' y (h3 y)] at h5
    exact ((Basis.orientation_eq_iff_det_pos _ _).2 h5).trans h4
  · let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
    let f (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := e k y
    have h4 (i j : Fin 3) : Reeb.bilinearForm η (f i) (f j) =
        v y ⬝ᵥ (Pi.single i 1 ⨯₃ Pi.single j 1) :=
      (Reeb.bilinearForm_apply η _ _).trans (h2 y i j)
    refine (Reeb.bilinearForm_apply η (∑ k, a k • f k) (∑ k, b k • f k)).symm.trans ?_
    simp only [Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, h4, smul_eq_mul]
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring

end SeibergWitten.VortexSurface
