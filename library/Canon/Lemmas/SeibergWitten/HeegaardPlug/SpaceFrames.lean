/-
Frames and forms of three-space in the standard coordinates.
-/
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField

/-!
# Three-space in coordinates

Three vector fields on three-space are a frame if their determinant is not zero. A two-form is the
field whose components are its values on the standard vectors, and an exact field is a positive
multiple of this one.

## Main results

* `SeibergWitten.HeegaardPlug.isPositiveFrame_single`: the standard frame.
* `SeibergWitten.HeegaardPlug.exists_oneForm`: one-forms with given components.
* `SeibergWitten.HeegaardPlug.ExactField.exists_vector_eq_smul`: the direction of exact fields.
-/

open Manifold Matrix Module Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Vector fields on three-space with a determinant that is not zero are a frame. -/
theorem isLocalFrameOn_of_det_ne_zero
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hd : ∀ x ∈ U, (Matrix.of fun i j => f i x j).det ≠ 0) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (V := TangentSpace (M := EuclideanSpace ℝ (Fin 3)) (𝓡 3)) f U := by
  have h1 (x) (hx : x ∈ U) : LinearIndependent ℝ fun i => f i x := by
    have h2 := Matrix.linearIndependent_rows_of_det_ne_zero (hd x hx)
    exact (h2.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap (LinearEquiv.ker _))
  refine ⟨fun {x} hx => h1 x hx, fun {x} hx => ?_, fun i => ?_⟩
  · exact ((h1 x hx).span_eq_top_of_card_eq_finrank (by simp)).ge
  · exact contMDiffOn_vectorSpace_iff_contDiffOn.2 (hf i)

/-- The standard frame of three-space is positive. -/
theorem isPositiveFrame_single : IsPositiveFrame (Manifold.Orientation.euclidean 3)
    fun k _ => EuclideanSpace.single k (1 : ℝ) := by
  have h := isLocalFrameOn_of_det_ne_zero (f := fun k _ => EuclideanSpace.single k (1 : ℝ))
    (U := univ) (fun i => contDiffOn_const) fun x _ => by
      rw [show (Matrix.of fun i j : Fin 3 => EuclideanSpace.single i (1 : ℝ) j) = 1 by
        ext i j; simp [Matrix.one_apply, eq_comm], det_one]
      exact one_ne_zero
  refine ⟨h, fun x => ?_⟩
  have h1 : h.toBasisAt (mem_univ x) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :=
    Basis.eq_of_apply_eq fun i => (h.toBasisAt_coe (mem_univ x) i).trans
      (by simp : _ = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)
  exact (congrArg (fun b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) =>
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation) h1).trans
    (orientation_basisFun_reindex 3 x)

/-- The determinant of a positive frame of three-space is positive. -/
theorem IsPositiveFrame.det_pos {e : Fin 3 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame (Manifold.Orientation.euclidean 3) e) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < (Matrix.of fun i j => (show EuclideanSpace ℝ (Fin 3) from e i x) j).det := by
  have h2 := (orientation_eq_euclidean_iff _ x).1 (he.orientation x)
  have h3 (j : Fin 3) : (he.isFrame.toBasisAt (mem_univ x)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j) = e j x := by
    rw [Basis.reindex_apply, he.isFrame.toBasisAt_coe, Equiv.symm_apply_apply]
  rw [← det_transpose]
  refine h2.trans_eq (congrArg det ?_)
  ext i j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (h3 j)

/-- Vectors in the standard basis. -/
theorem sum_smul_single (X : EuclideanSpace ℝ (Fin 3)) :
    ∑ j, X j • EuclideanSpace.single j (1 : ℝ) = X := by
  ext k
  simp [Pi.single_apply]

/-- Two-forms on three-space in the standard coordinates. -/
theorem twoForm_apply (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)
    (X Y : EuclideanSpace ℝ (Fin 3)) :
    β ![X, Y] = (fun j => β ![EuclideanSpace.single (j + 1) (1 : ℝ),
      EuclideanSpace.single (j + 2) (1 : ℝ)]) ⬝ᵥ (X.ofLp ⨯₃ Y.ofLp) := by
  have h1 := twoForm_sum_smul β (fun j => EuclideanSpace.single j (1 : ℝ)) X Y
  rwa [sum_smul_single, sum_smul_single] at h1

/-- The smooth one-form on three-space with the components `h`. -/
theorem exists_oneForm {h : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ η : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) η ∧
        ∀ p (X : EuclideanSpace ℝ (Fin 3)), η p (fun _ => X) = h p ⬝ᵥ X.ofLp := by
  let L (a : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ∑ k, a k • EuclideanSpace.proj k
  refine ⟨fun p => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
    (0 : Fin 1) (L (h p)), ?_, fun p X => ?_⟩
  · refine (isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) _).2 ?_
    refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (F := ℝ) (0 : Fin 1)).contDiff.comp ?_
    exact ContDiff.sum fun k _ => (contDiff_pi.1 hh k).smul contDiff_const
  · change L (h p) X = _
    simp [L, dotProduct]

/-- The components of a smooth two-form are smooth. -/
theorem contDiff_twoForm
    {β : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 3) β) (X Y : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ fun p => β p ![X, Y] := by
  have h1 (X : EuclideanSpace ℝ (Fin 3)) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun p => (⟨p, X⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact (hβ.contMDiff_apply_vectorFields (h1 X) (h1 Y)).contDiff

/-- The field of an exact field on three-space is a positive multiple of the one that belongs to the
two-form in the flat metric. -/
theorem ExactField.exists_vector_eq_smul
    (F : ExactField (Manifold.Orientation.euclidean 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ c : ℝ, 0 < c ∧ F.vector (F.field x) x = c • WithLp.toLp 2 fun k : Fin 3 =>
      extDeriv (𝓡 3) F.form x ![EuclideanSpace.single (k + 1) (1 : ℝ),
        EuclideanSpace.single (k + 2) (1 : ℝ)] := by
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := F.frame i x
  let A : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => e i j
  refine ⟨A.det, F.isPositiveFrame.det_pos x, ?_⟩
  have h2 (i : Fin 3) : e i = ∑ j, e i j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have h3 (k : Fin 3) : F.field x k = (fun j : Fin 3 => extDeriv (𝓡 3) F.form x
      ![EuclideanSpace.single (j + 1) (1 : ℝ), EuclideanSpace.single (j + 2) (1 : ℝ)]) ⬝ᵥ
        ((fun j => e (k + 1) j) ⨯₃ fun j => e (k + 2) j) := by
    have h4 := twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) F.form x)
      (fun j => EuclideanSpace.single j (1 : ℝ)) (fun j => e (k + 1) j) fun j => e (k + 2) j
    rw [← h2, ← h2] at h4
    exact (F.field_apply x k).trans h4
  generalize (fun j : Fin 3 => extDeriv (𝓡 3) F.form x
    ![EuclideanSpace.single (j + 1) (1 : ℝ), EuclideanSpace.single (j + 2) (1 : ℝ)]) = u at h3 ⊢
  change ∑ k, F.field x k • e k = _
  ext j
  simp only [Fin.sum_univ_three, h3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A, det_fin_three,
    of_apply, cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.reduceAdd, zero_add]
  fin_cases j <;> simp <;> ring

/-- The flat frame fits to a two-form whose field is a unit vector there. -/
theorem isUnitAt_single
    {α η : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} {u : Fin 3 → ℝ}
    (hα : ∀ j : Fin 3, extDeriv (𝓡 3) α p ![EuclideanSpace.single (j + 1) (1 : ℝ),
      EuclideanSpace.single (j + 2) (1 : ℝ)] = u j)
    (hη : ∀ X : EuclideanSpace ℝ (Fin 3), η p (fun _ => X) = u ⬝ᵥ X.ofLp) (hu : u ⬝ᵥ u = 1) :
    IsUnitAt α η (fun k _ => EuclideanSpace.single k (1 : ℝ)) p := by
  have h1 : (fun k => η p fun _ => EuclideanSpace.single k (1 : ℝ)) = u := by
    funext k
    rw [hη]
    simp
  refine ⟨fun a b => ?_, by rw [h1, hu]⟩
  rw [h1, ← funext hα]
  exact twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) α p)
    (fun k => EuclideanSpace.single k 1) a b

end SeibergWitten.HeegaardPlug
