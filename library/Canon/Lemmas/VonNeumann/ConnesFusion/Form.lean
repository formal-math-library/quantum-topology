import Canon.Lemmas.VonNeumann.ActionInstances
import Canon.Lemmas.VonNeumann.GramPositive
import Canon.Lemmas.VonNeumann.NormalMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The form of Connes fusion

For a standard form of `N`, a bimodule `X` with right action of `N` and a bimodule `Y` with left
action of `N`, the algebraic tensor product of the bounded vectors of `X` with `Y` carries the
sesquilinear form `⟪η, ⟨ξ, ξ'⟩_N η'⟫` of Connes fusion.  This file shows that it is positive
semidefinite and that intertwiners on either factor are bounded for it.

## Main results

* `VonNeumannAlgebra.StandardForm.re_gram_self_nonneg`: positivity.
* `VonNeumannAlgebra.StandardForm.re_gram_compLeft_le`,
  `VonNeumannAlgebra.StandardForm.re_gram_compRight_le`: boundedness of intertwiners.
-/

universe u

open scoped InnerProductSpace TensorProduct ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra leftFunLike rightFunLike leftCoe rightCoe
  leftAlgHomClass rightAlgHomClass leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass leftAddHomClass rightAddHomClass leftMulHomClass rightMulHomClass
  leftSMulHomClass rightSMulHomClass

/-- For a bounded operator `A` between Hilbert spaces, `‖A‖² - A⋆ A` is `D⋆ D` for an operator
`D` that commutes with everything that commutes with `A⋆ A`. -/
theorem exists_complement {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) :
    ∃ D : E →L[ℂ] E, (∀ x y, ⟪A x, A y⟫_ℂ + ⟪D x, D y⟫_ℂ = (‖A‖ ^ 2 : ℝ) * ⟪x, y⟫_ℂ) ∧
      ∀ T : E →L[ℂ] E, Commute (ContinuousLinearMap.adjoint A ∘L A) T → Commute D T := by
  set a : E →L[ℂ] E := ((‖A‖ ^ 2 : ℝ) : ℂ) • 1 - ContinuousLinearMap.adjoint A ∘L A with ha
  have ha0 : 0 ≤ a := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ha]
    refine ⟨?_, fun x => ?_⟩
    · intro x y
      simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply,
        one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left, inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, map_sub, inner_self_eq_norm_sq_to_K]
      have h := A.le_opNorm x
      have h' : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      simp [← Complex.ofReal_pow]
      nlinarith
  refine ⟨CFC.sqrt a, fun x y => ?_, fun T hT => ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt a),
      ← ContinuousLinearMap.star_eq_adjoint, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
      ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self a ha0, ha]
    simp [inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  · exact Commute.cfcₙ_nnreal (((Commute.one_left T).smul_left _).sub_left hT) _

namespace StandardForm

variable {H H' H'' K L L' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {M'' : VonNeumannAlgebra H''}
  {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'}

section innerN

variable {S : StandardForm N} {X : Bimodule M N}

/-- `⟨ξ, ξ'⟩_N` is additive in the first vector. -/
theorem innerN_add_left (ξ₁ ξ₂ ξ' : S.boundedVectors X) :
    innerN (ξ₁ + ξ₂) ξ' = innerN ξ₁ ξ' + innerN ξ₂ ξ' :=
  S.rep_injective <| by
    simp [map_add, rep_innerN, Submodule.coe_add, ContinuousLinearMap.add_comp]

/-- `⟨ξ, ξ'⟩_N` is additive in the second vector. -/
theorem innerN_add_right (ξ ξ₁ ξ₂ : S.boundedVectors X) :
    innerN ξ (ξ₁ + ξ₂) = innerN ξ ξ₁ + innerN ξ ξ₂ :=
  S.rep_injective <| by
    simp [map_add, rep_innerN, Submodule.coe_add, ContinuousLinearMap.comp_add]

/-- `⟨ξ, ξ'⟩_N` is conjugate-linear in the first vector. -/
theorem innerN_smul_left (c : ℂ) (ξ ξ' : S.boundedVectors X) :
    innerN (c • ξ) ξ' = conj c • innerN ξ ξ' :=
  S.rep_injective <| by
    rw [map_smul, rep_innerN, rep_innerN, Submodule.coe_smul, map_smulₛₗ,
      ContinuousLinearMap.smul_comp]

/-- `⟨ξ, ξ'⟩_N` is linear in the second vector. -/
theorem innerN_smul_right (c : ℂ) (ξ ξ' : S.boundedVectors X) :
    innerN ξ (c • ξ') = c • innerN ξ ξ' :=
  S.rep_injective <| by
    simp [rep_innerN]

/-- The adjoint of `⟨ξ, ξ'⟩_N` is `⟨ξ', ξ⟩_N`. -/
theorem star_innerN (ξ ξ' : S.boundedVectors X) : star (innerN ξ ξ') = innerN ξ' ξ :=
  S.rep_injective <| by
    rw [map_star, rep_innerN, rep_innerN, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- `⟨ξ, ξ'⟩_N` has norm at most `‖ξ‖ ‖ξ'‖`. -/
theorem norm_innerN_le (ξ ξ' : S.boundedVectors X) :
    ‖(innerN ξ ξ' : K →L[ℂ] K)‖ ≤
      ‖(ξ : S.space →L[ℂ] X.space)‖ * ‖(ξ' : S.space →L[ℂ] X.space)‖ := by
  rw [← norm_starAlgHom_eq S.rep S.rep_injective, rep_innerN]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]

/-- The inner product of `ξ v` and `ξ' v'` in terms of `⟨ξ, ξ'⟩_N`. -/
theorem inner_rep_innerN (ξ ξ' : S.boundedVectors X) (v v' : S.space) :
    ⟪v, S.rep (innerN ξ ξ') v'⟫_ℂ =
      ⟪(ξ : S.space →L[ℂ] X.space) v, (ξ' : S.space →L[ℂ] X.space) v'⟫_ℂ := by
  rw [rep_innerN, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

end innerN

/-- The right action of `y⋆` is the adjoint of the right action of `y`. -/
theorem adjoint_right (X : Bimodule M N) (y : N.toStarSubalgebra) :
    ContinuousLinearMap.adjoint (X.right y).unop = (X.right (star y)).unop := by
  rw [map_star, MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint]

/-- The left action of `x⋆` is the adjoint of the left action of `x`. -/
theorem adjoint_left (X : Bimodule M N) (x : M.toStarSubalgebra) :
    ContinuousLinearMap.adjoint (X.left x) = X.left (star x) := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint]

variable (S : StandardForm N)

/-- A map that commutes with the right action of `N` acts on bounded vectors. -/
def boundedVectorsComp {X : Bimodule M N} {X' : Bimodule M' N} (A : X.space →L[ℂ] X'.space)
    (hA : ∀ y, A ∘L (X.right y).unop = (X'.right y).unop ∘L A) :
    S.boundedVectors X →ₗ[ℂ] S.boundedVectors X' where
  toFun ξ := ⟨A ∘L ξ.1, mem_boundedVectors.2 fun y => by
    rw [ContinuousLinearMap.comp_assoc, mem_boundedVectors.1 ξ.2 y,
      ← ContinuousLinearMap.comp_assoc, hA, ContinuousLinearMap.comp_assoc]⟩
  map_add' ξ ξ' := Subtype.ext (ContinuousLinearMap.comp_add A ξ.1 ξ'.1)
  map_smul' c ξ := Subtype.ext (ContinuousLinearMap.comp_smul A c ξ.1)

/-- The value of `boundedVectorsComp`. -/
@[simp] theorem coe_boundedVectorsComp {X : Bimodule M N} {X' : Bimodule M' N}
    (A : X.space →L[ℂ] X'.space) (hA) (ξ : S.boundedVectors X) :
    (S.boundedVectorsComp A hA ξ : S.space →L[ℂ] X'.space) = A ∘L ξ.1 := rfl

variable (X : Bimodule M N) (Y : Bimodule N P)

/-- The form of Connes fusion against a fixed elementary tensor. -/
def gramAux (ξ : S.boundedVectors X) (η : Y.space) :
    S.boundedVectors X ⊗[ℂ] Y.space →ₗ[ℂ] ℂ :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun ξ' η' => ⟪η, Y.left (innerN ξ ξ') η'⟫_ℂ)
    (fun _ _ _ => by rw [innerN_add_right, map_add, add_apply, inner_add_right])
    (fun _ _ _ => by rw [innerN_smul_right, map_smul, smul_apply, inner_smul_right]; rfl)
    (fun _ _ _ => by rw [map_add, inner_add_right])
    (fun _ _ _ => by rw [map_smul, inner_smul_right]; rfl)

/-- The sesquilinear form of Connes fusion on the algebraic tensor product of bounded vectors
with `Y`. -/
def gram : S.boundedVectors X ⊗[ℂ] Y.space →ₗ⋆[ℂ] S.boundedVectors X ⊗[ℂ] Y.space →ₗ[ℂ] ℂ :=
  TensorProduct.lift <| LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (S.gramAux X Y)
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by
      simp [gramAux, innerN_add_left])
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by
      simp [gramAux, innerN_smul_left])
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp [gramAux])
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp [gramAux, mul_comm])

/-- The form on elementary tensors. -/
theorem gram_tmul (ξ ξ' : S.boundedVectors X) (η η' : Y.space) :
    S.gram X Y (ξ ⊗ₜ η) (ξ' ⊗ₜ η') = ⟪η, Y.left (innerN ξ ξ') η'⟫_ℂ := rfl

/-- The form is hermitian. -/
theorem gram_conj_symm (t u : S.boundedVectors X ⊗[ℂ] Y.space) :
    conj (S.gram X Y u t) = S.gram X Y t u := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul ξ η =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul ξ' η' =>
      rw [gram_tmul, gram_tmul, inner_conj_symm, ← star_innerN ξ ξ', map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The form is positive semidefinite. -/
theorem re_gram_self_nonneg (t : S.boundedVectors X ⊗[ℂ] Y.space) :
    0 ≤ (S.gram X Y t t).re := by
  have := N.isClosed_toStarSubalgebra
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset t
  let G : CStarMatrix T T N.toStarSubalgebra :=
    CStarMatrix.ofMatrix fun i j => innerN i.1.1 j.1.1
  have hG : star G = G := CStarMatrix.ext fun i j => star_innerN j.1.1 i.1.1
  have key : matrixForm Y.left G (fun i => i.1.2) =
      S.gram X Y (∑ i ∈ T, i.1 ⊗ₜ i.2) (∑ i ∈ T, i.1 ⊗ₜ i.2) := by
    rw [← Finset.sum_coe_sort T fun i => i.1 ⊗ₜ[ℂ] i.2]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, gram_tmul]
    simp only [matrixForm, matrixAct, inner_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl)
  rw [← key]
  refine re_matrixForm_nonneg S.rep S.rep_injective Y.left G hG (fun v => ?_) _
  have hv : matrixForm S.rep G v =
      ⟪∑ i : T, i.1.1.1 (v i), ∑ i : T, i.1.1.1 (v i)⟫_ℂ := by
    simp only [matrixForm, matrixAct, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => inner_rep_innerN ..
  rw [hv]
  exact inner_self_nonneg (𝕜 := ℂ)

variable {X Y} {X' : Bimodule M' N} {Y' : Bimodule N P'}

/-- A map commuting with the right actions is bounded for the form, with its norm as bound. -/
theorem re_gram_compLeft_le (A : X.space →L[ℂ] X'.space)
    (hA : ∀ y, A ∘L (X.right y).unop = (X'.right y).unop ∘L A)
    (t : S.boundedVectors X ⊗[ℂ] Y.space) :
    (S.gram X' Y ((S.boundedVectorsComp A hA).rTensor Y.space t)
        ((S.boundedVectorsComp A hA).rTensor Y.space t)).re ≤
      ‖A‖ ^ 2 * (S.gram X Y t t).re := by
  obtain ⟨D, hD, hDT⟩ := exists_complement A
  have hDX : ∀ y, D ∘L (X.right y).unop = (X.right y).unop ∘L D := by
    intro y
    refine hDT _ ?_
    have h := congrArg (fun T => ContinuousLinearMap.adjoint T) (hA (star y))
    simp only [ContinuousLinearMap.adjoint_comp, adjoint_right, star_star] at h
    show (ContinuousLinearMap.adjoint A ∘L A) ∘L (X.right y).unop =
      (X.right y).unop ∘L (ContinuousLinearMap.adjoint A ∘L A)
    rw [ContinuousLinearMap.comp_assoc, hA, ← ContinuousLinearMap.comp_assoc, ← h,
      ContinuousLinearMap.comp_assoc]
  set f := (S.boundedVectorsComp A hA).rTensor Y.space with hf
  set d := (S.boundedVectorsComp D hDX).rTensor Y.space with hd
  have key : ∀ t u, S.gram X' Y (f t) (f u) + S.gram X Y (d t) (d u) =
      ((‖A‖ ^ 2 : ℝ) : ℂ) * S.gram X Y t u := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply]; linear_combination ha + hb
    | tmul ξ η =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add]; linear_combination ha + hb
      | tmul ξ' η' =>
        simp only [hf, hd, LinearMap.rTensor_tmul, gram_tmul]
        rw [← inner_add_right, ← inner_smul_right, ← add_apply, ← smul_apply, ← map_add,
          ← map_smul]
        congr 3
        refine S.rep_injective (ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_)
        rw [map_add, map_smul, add_apply, smul_apply, inner_add_right, inner_smul_right,
          inner_rep_innerN, inner_rep_innerN, inner_rep_innerN]
        exact hD _ _
  have h := congrArg Complex.re (key t t)
  rw [Complex.add_re, Complex.re_ofReal_mul] at h
  linarith [S.re_gram_self_nonneg X Y (d t)]

/-- A map commuting with the left actions is bounded for the form, with its norm as bound. -/
theorem re_gram_compRight_le (B : Y.space →L[ℂ] Y'.space)
    (hB : ∀ n, B ∘L Y.left n = Y'.left n ∘L B)
    (t : S.boundedVectors X ⊗[ℂ] Y.space) :
    (S.gram X Y' ((B : Y.space →ₗ[ℂ] Y'.space).lTensor (S.boundedVectors X) t)
        ((B : Y.space →ₗ[ℂ] Y'.space).lTensor (S.boundedVectors X) t)).re ≤
      ‖B‖ ^ 2 * (S.gram X Y t t).re := by
  obtain ⟨D, hD, hDT⟩ := exists_complement B
  have hDY : ∀ n, D ∘L Y.left n = Y.left n ∘L D := by
    intro n
    refine hDT _ ?_
    have h := congrArg (fun T => ContinuousLinearMap.adjoint T) (hB (star n))
    simp only [ContinuousLinearMap.adjoint_comp, adjoint_left, star_star] at h
    show (ContinuousLinearMap.adjoint B ∘L B) ∘L Y.left n =
      Y.left n ∘L (ContinuousLinearMap.adjoint B ∘L B)
    rw [ContinuousLinearMap.comp_assoc, hB, ← ContinuousLinearMap.comp_assoc, ← h,
      ContinuousLinearMap.comp_assoc]
  set f := (B : Y.space →ₗ[ℂ] Y'.space).lTensor (S.boundedVectors X) with hf
  set d := (D : Y.space →ₗ[ℂ] Y.space).lTensor (S.boundedVectors X) with hd
  have key : ∀ t u, S.gram X Y' (f t) (f u) + S.gram X Y (d t) (d u) =
      ((‖B‖ ^ 2 : ℝ) : ℂ) * S.gram X Y t u := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply]; linear_combination ha + hb
    | tmul ξ η =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add]; linear_combination ha + hb
      | tmul ξ' η' =>
        simp only [hf, hd, LinearMap.lTensor_tmul, gram_tmul, ContinuousLinearMap.coe_coe]
        rw [← ContinuousLinearMap.comp_apply (Y'.left _) B, ← hB,
          ← ContinuousLinearMap.comp_apply (Y.left _) D, ← hDY]
        exact hD _ _
  have h := congrArg Complex.re (key t t)
  rw [Complex.add_re, Complex.re_ofReal_mul] at h
  linarith [S.re_gram_self_nonneg X Y (d t)]

end StandardForm

end VonNeumannAlgebra
