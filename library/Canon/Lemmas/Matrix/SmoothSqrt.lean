/-
The square root of a smooth field of positive definite matrices.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Lemmas.ChernSimons.Universal.InvSqrt

/-!
# Square roots of fields of positive definite matrices

The positive square root of a real positive definite matrix is real, and it depends smoothly on
the matrix, as the square root does in the algebra of complex matrices.

## Main results

* `Matrix.exists_contMDiffOn_sqrt`: the smooth square root.
-/

open scoped Manifold ContDiff Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The smooth square root**: a smooth field `G` of positive definite real matrices on a set is
`P * P` for a smooth field `P` of positive definite matrices there. -/
theorem exists_contMDiffOn_sqrt {n : Type} [Fintype n] [DecidableEq n] {s : Set M}
    {G : M → Matrix n n ℝ} (hGs : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => G x i j) s)
    (hG : ∀ x ∈ s, (G x).PosDef) :
    ∃ P : M → Matrix n n ℝ, (∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => P x i j) s) ∧
      ∀ x ∈ s, (P x).PosDef ∧ P x * P x = G x := by
  let emb : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  let C : M → Matrix n n ℂ := fun x => emb (G x)
  have hCe : ∀ x i j, C x i j = ((G x i j : ℝ) : ℂ) := fun _ _ _ => rfl
  have hC : ∀ x ∈ s, (C x).PosDef := fun x hx => by
    obtain ⟨A, hA, hAG⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1
      (hG x hx).isStrictlyPositive
    have h1 : C x = (emb A)ᴴ * emb A := by
      simp only [C, hAG, Matrix.star_eq_conjTranspose, map_mul]
      congr 1
      ext i j
      simp [emb, Matrix.conjTranspose_apply]
    rw [h1]
    exact Matrix.PosDef.conjTranspose_mul_self _
      (Matrix.mulVec_injective_iff_isUnit.2 (hA.map emb))
  set S : M → Matrix n n ℂ := fun x => CFC.sqrt (C x)
  have hS : ∀ x ∈ s, (S x).PosDef := fun x hx =>
    Matrix.isStrictlyPositive_iff_posDef.1 (hC x hx).isStrictlyPositive.sqrt
  have hSS : ∀ x ∈ s, S x * S x = C x := fun x hx =>
    CFC.sqrt_mul_sqrt_self _ (hC x hx).posSemidef.nonneg
  have hGt : ∀ x ∈ s, ∀ i j, G x j i = G x i j := fun x hx i j => by
    simpa using (hG x hx).isHermitian.apply i j
  have hreal : ∀ x ∈ s, ∀ i j, ((S x i j).re : ℂ) = S x i j ∧ S x j i = S x i j := by
    intro x hx i j
    have h1 : (S x)ᵀ * (S x)ᵀ = C x := by
      rw [← Matrix.transpose_mul, hSS x hx]
      ext k l
      rw [Matrix.transpose_apply, hCe, hCe, hGt x hx]
    have h2 : (S x)ᵀ = S x :=
      (CFC.sqrt_unique h1 (hS x hx).posSemidef.transpose.nonneg).symm
    have h3 : S x j i = S x i j := congrFun (congrFun h2 i) j
    have h4 : star (S x i j) = S x j i := (hS x hx).isHermitian.apply j i
    exact ⟨Complex.conj_eq_iff_re.1 (h4.trans h3), h3⟩
  set P : M → Matrix n n ℝ := fun x => Matrix.of fun i j => (S x i j).re
  have hPS : ∀ x ∈ s, emb (P x) = S x := fun x hx => by
    ext i j
    exact (hreal x hx i j).1
  refine ⟨P, fun i j => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · let Φ₀ : (n → n → ℝ) →ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℂ) :=
      { toFun := fun v => ⟨Matrix.of fun k l => (((v k l + v l k) / 2 : ℝ) : ℂ),
          show IsSelfAdjoint _ by
            ext k l
            simp [Matrix.star_apply, add_comm]⟩
        map_add' := fun v w => by
          refine Subtype.ext (Matrix.ext fun k l => ?_)
          simp
          ring
        map_smul' := fun c v => by
          refine Subtype.ext (Matrix.ext fun k l => ?_)
          simp
          ring }
    let Φ := LinearMap.toContinuousLinearMap Φ₀
    have hΦ : ∀ x ∈ s, ((Φ fun k l => G x k l) : Matrix n n ℂ) = C x := fun x hx => by
      ext k l
      rw [hCe]
      show (((G x k l + G x l k) / 2 : ℝ) : ℂ) = _
      rw [hGt x hx k l]
      congr 1
      ring
    let ev₀ : Matrix n n ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun Z => (Z i j).re
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    let ev := LinearMap.toContinuousLinearMap ev₀
    have hGe : ContMDiffOn I 𝓘(ℝ, n → n → ℝ) ∞ (fun x k l => G x k l) s :=
      contMDiffOn_pi_space.2 fun k => contMDiffOn_pi_space.2 fun l => hGs k l
    intro x hx
    have h1 : ContDiffAt ℝ ∞
        (fun b : selfAdjoint.submodule ℝ (Matrix n n ℂ) => ev (CFC.sqrt (b : Matrix n n ℂ)))
        (Φ fun k l => G x k l) :=
      ev.contDiff.contDiffAt.comp _ (ChernSimons.Universal.contDiffAt_sqrt
        (by rw [hΦ x hx]; exact (hC x hx).isStrictlyPositive))
    have h2 : ∀ y ∈ s, P y i j = ((fun b : selfAdjoint.submodule ℝ (Matrix n n ℂ) =>
        ev (CFC.sqrt (b : Matrix n n ℂ))) ∘ fun y => Φ fun k l => G y k l) y := by
      intro y hy
      simp only [Function.comp_apply, hΦ y hy]
      rfl
    exact (ContDiffAt.comp_contMDiffWithinAt (f := fun y => Φ fun k l => G y k l) h1
      (Φ.contMDiff.comp_contMDiffOn hGe x hx)).congr h2 (h2 x hx)
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_)
      fun v hv => ?_
    · exact congrArg Complex.re (hreal x hx i j).2
    · have h1 := (Complex.lt_def.1 ((hS x hx).dotProduct_mulVec_pos
        (x := fun k => (v k : ℂ)) fun h0 => hv (funext fun k => Complex.ofReal_inj.1 (congrFun h0 k)))).1
      rw [← hPS x hx] at h1
      simpa [dotProduct, Matrix.mulVec, emb] using h1
  · refine Matrix.map_injective Complex.ofRealHom.injective ?_
    show emb (P x * P x) = C x
    rw [map_mul, hPS x hx, hSS x hx]

end Matrix

end
