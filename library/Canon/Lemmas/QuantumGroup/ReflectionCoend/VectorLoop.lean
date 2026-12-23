/-
The map of the reflection algebra given by a loop family.
-/
import Canon.Lemmas.QuantumGroup.ReflectionCoend.PowerMatrix
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Invertible
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# The map of the reflection algebra given by a loop family

The matrix of a loop family on the vector representation of `GL_N` is invertible and has the
reflection equation.

* `QuantumGroup.ReflectionCoend.reflection_loop`: the reflection equation of a loop family.
* `QuantumGroup.ReflectionCoend.exists_vectorLoop`: the map out of the reflection algebra.
-/

open CategoryTheory MonoidalCategory TensorProduct ChainFactorization
open ShortProofs.CharacterVariety.Model QuantumGroup.QuiverFrobenius QuantumGroup.ReductiveDatum
open FurtherNotions.ModuliAlgebra

noncomputable section

namespace QuantumGroup.ReflectionCoend

section General

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {R : RFamily G ℂ q}
  {B : Type*} [Ring B] [Algebra ℂ B]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- **The reflection equation** of a loop family. -/
theorem reflection_loop (hR : IsRMatrixFamily R) (hX : IsLoopFamily R X)
    (V W : FreeLusztigRep G ℂ q) :
    rightFactor V.obj.V (X W) * Slot.sc B (flipFamily R V W).1 * leftFactor W.obj.V (X V) *
        Slot.sc B (R V W).1 =
      Slot.sc B (flipFamily R V W).1 * leftFactor W.obj.V (X V) * Slot.sc B (R V W).1 *
        rightFactor V.obj.V (X W) := by
  let κ : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) →ₐ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
    ((TensorProduct.comm ℂ V.obj.V W.obj.V).symm.conjAlgEquiv ℂ).toAlgHom
  obtain ⟨e, he⟩ := hR.exists_iso V W
  have h := hX.natural e.hom
  rw [he] at h
  have h1 : Slot.sc B (R V W).1 * tensorValue X V W =
      Slot.mat B κ (tensorValue X W V) * Slot.sc B (R V W).1 :=
    StatementNotions.TwistedTrace.sc_mul_eq_of_endIntertwines _ h
  have h2 := congrArg (Slot.mat B κ) (hX.fusion W V)
  have h3 : κ.comp (Module.End.rTensorAlgHom ℂ W.obj.V V.obj.V) =
      Module.End.lTensorAlgHom ℂ W.obj.V V.obj.V :=
    AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl
  have h4 : κ.comp (Module.End.lTensorAlgHom ℂ V.obj.V W.obj.V) =
      Module.End.rTensorAlgHom ℂ V.obj.V W.obj.V :=
    AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl
  have h5 := Slot.mat_mat (B := B) κ (Module.End.rTensorAlgHom ℂ W.obj.V V.obj.V) (X W)
  have h6 := Slot.mat_mat (B := B) κ (Module.End.lTensorAlgHom ℂ V.obj.V W.obj.V) (X V)
  rw [h3] at h5
  rw [h4] at h6
  rw [map_mul, map_mul, map_mul, Slot.mat_sc] at h2
  have h7 : rightFactor V.obj.V (X W) * Slot.sc B (flipFamily R V W).1 * leftFactor W.obj.V (X V) *
        Slot.sc B (R V W).1 =
      Slot.sc B (flipFamily R V W).1 * (Slot.sc B (R V W).1 * tensorValue X V W) := by
    rw [h1, ← mul_assoc]
    exact congrArg (· * _) (h2.trans (congrArg₂ (· * _ * ·) h5 h6)).symm
  rw [h7, hX.fusion V W]
  simp only [mul_assoc]

end General

variable {N : ℕ} {q : ℂˣ} {R : RFamily (gl N) ℂ q} {B : Type*} [Ring B] [Algebra ℂ B]
  {X : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- The R-matrix in the basis of the square of the vector representation. -/
theorem toMatrix_of_isGlFamily (hV : IsGlFamily R) :
    LinearMap.toMatrix (squareBasis N q) (squareBasis N q) (R (glVector N q) (glVector N q)).1 =
      glRMatrix q N := by
  ext ⟨e, n⟩ ⟨j, l⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, hV]
  simp only [← Module.Basis.tensorProduct_apply, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  simp [Prod.ext_iff, ite_and]

/-- The R-matrix with exchanged factors in this basis. -/
theorem toMatrix_flipFamily (hV : IsGlFamily R) :
    LinearMap.toMatrix (squareBasis N q) (squareBasis N q)
        (flipFamily R (glVector N q) (glVector N q)).1 =
      (glRMatrix q N).submatrix Prod.swap Prod.swap := by
  ext ⟨e, n⟩ ⟨j, l⟩
  have h1 := congrFun (congrFun (toMatrix_of_isGlFamily hV) (n, e)) (l, j)
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply] at h1
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]
  refine Eq.trans ?_ h1
  have hc : ∀ t : (glVector N q).obj.V ⊗[ℂ] (glVector N q).obj.V,
      (squareBasis N q).repr (TensorProduct.comm ℂ _ _ t) (e, n) =
        (squareBasis N q).repr t (n, e) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [mul_comm]
    | add x y hx hy => simp [hx, hy]
  exact hc _

/-- The matrix of a loop on the vector representation has the reflection equation. -/
theorem isReflection_loop (hR : IsRMatrixFamily R) (hV : IsGlFamily R) (hX : IsLoopFamily R X) :
    IsReflection q (entryMatrix (revBasis N q) (X (glVector N q))) := by
  let Φ := entryMatrix (A := B) (squareBasis N q)
  have h := congrArg Φ (reflection_loop hR hX (glVector N q) (glVector N q))
  have hs (f : Module.End ℂ ((glVector N q).obj.V ⊗[ℂ] (glVector N q).obj.V)) :
      Φ (Slot.sc B f) = (LinearMap.toMatrix (squareBasis N q) (squareBasis N q) f).map
        (algebraMap ℂ B) := (entryMatrix_tmul _ f 1).trans (by simp)
  have h1 : Φ (Slot.sc B (R (glVector N q) (glVector N q)).1) = rMat q N := by
    rw [hs, toMatrix_of_isGlFamily hV]
  have h2 : Φ (Slot.sc B (flipFamily R (glVector N q) (glVector N q)).1) = rMat21 q N := by
    rw [hs, toMatrix_flipFamily hV]
    rfl
  have h3 := entryMatrix_leftFactor (revBasis N q) (revBasis N q) (X (glVector N q))
  have h4 := entryMatrix_rightFactor (revBasis N q) (revBasis N q) (X (glVector N q))
  simp only [map_mul] at h
  rw [h1, h2] at h
  exact ((congrArg₂ (fun a b => rMat21 q N * a * rMat q N * b) h3 h4).symm.trans h.symm).trans
    (congrArg₂ (fun a b => b * rMat21 q N * a * rMat q N) h3 h4)

/-- **The map out of the reflection algebra** given by a loop family. -/
theorem exists_vectorLoop (hR : IsRMatrixFamily R) (hV : IsGlFamily R) (hX : IsLoopFamily R X) :
    ∃ p : ReflectionAlgebra q N →ₐ[ℂ] B,
      (reflGen q N).map p = entryMatrix (revBasis N q) (X (glVector N q)) := by
  obtain ⟨u, hu⟩ := IsLoopFamily.isUnit hR (glVector N q) hX
  let E := entryMatrix (A := B) (revBasis N q)
  have h₁ : E (X (glVector N q)) * E u⁻¹.1 = 1 := by
    rw [← map_mul, ← hu]
    exact (congrArg E u.mul_inv).trans E.map_one
  have h₂ : E u⁻¹.1 * E (X (glVector N q)) = 1 := by
    rw [← map_mul, ← hu]
    exact (congrArg E u.inv_mul).trans E.map_one
  exact ⟨reflectionLift _ _ (isReflection_loop hR hV hX) h₁ h₂,
    Matrix.ext fun i j => reflectionLift_gen _ h₁ h₂ i j⟩

end QuantumGroup.ReflectionCoend
