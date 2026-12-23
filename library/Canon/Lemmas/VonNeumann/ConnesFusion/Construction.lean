import Canon.Lemmas.VonNeumann.ActionInstances
import Canon.Lemmas.VonNeumann.ConnesFusion.Form
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Existence of Connes fusion

For a standard form of `N`, every pair of an `M`-`N`-bimodule `X` and an `N`-`P`-bimodule `Y` has
a relative tensor product: the completion of the algebraic tensor product of the bounded vectors
of `X` with `Y` for the form of `ConnesFusion.Form`, with `M` acting on the first and `P` on the
second factor.  Intertwiners induce bounded maps of these completions.

## Main results

* `VonNeumannAlgebra.ConnesFusion.fusion`: the relative tensor product.
* `VonNeumannAlgebra.StandardForm.nonempty_relativeTensorProduct`: its existence.
-/

universe u

open Filter Topology
open scoped InnerProductSpace TensorProduct ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra leftFunLike rightFunLike leftCoe rightCoe
  leftAlgHomClass rightAlgHomClass leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass leftAddHomClass rightAddHomClass leftMulHomClass rightMulHomClass
  leftSMulHomClass rightSMulHomClass

open StandardForm

variable {H H' K L L' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'}
  {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'}

namespace ConnesFusion

variable (S : StandardForm N) (X : Bimodule M N) (Y : Bimodule N P)

/-- The algebraic tensor product of bounded vectors with `Y`, set apart to carry the seminorm of
the form of Connes fusion. -/
def Pre : Type u := S.boundedVectors X ⊗[ℂ] Y.space

/-- The addition of the algebraic tensor product. -/
instance : AddCommGroup (Pre S X Y) :=
  inferInstanceAs (AddCommGroup (S.boundedVectors X ⊗[ℂ] Y.space))

/-- The scalar multiplication of the algebraic tensor product. -/
instance : Module ℂ (Pre S X Y) :=
  inferInstanceAs (Module ℂ (S.boundedVectors X ⊗[ℂ] Y.space))

/-- The algebraic tensor product, seen as `Pre`. -/
def toPre : S.boundedVectors X ⊗[ℂ] Y.space ≃ₗ[ℂ] Pre S X Y := LinearEquiv.refl ℂ _

/-- The form of Connes fusion as a pre-inner product. -/
abbrev core : PreInnerProductSpace.Core ℂ (Pre S X Y) where
  inner t u := S.gram X Y ((toPre S X Y).symm t) ((toPre S X Y).symm u)
  conj_inner_symm t u := S.gram_conj_symm X Y _ _
  re_inner_nonneg t := S.re_gram_self_nonneg X Y _
  add_left t u w := by rw [map_add, map_add, LinearMap.add_apply]
  smul_left t u r := by rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

/-- The seminorm of the form. -/
instance : SeminormedAddCommGroup (Pre S X Y) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core S X Y)

/-- The pre-Hilbert structure of the form. -/
instance : InnerProductSpace ℂ (Pre S X Y) := InnerProductSpace.ofCore (core S X Y)

/-- The Hilbert space of Connes fusion. -/
abbrev Space : Type u := UniformSpace.Completion (Pre S X Y)

/-- The image of the algebraic tensor product in the completion. -/
def vec : S.boundedVectors X ⊗[ℂ] Y.space →ₗ[ℂ] Space S X Y :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := Pre S X Y)).toLinearMap ∘ₗ
    (toPre S X Y).toLinearMap

/-- The elementary tensor `ξ ⊠ η`. -/
def tmul (ξ : S.boundedVectors X) (η : Y.space) : Space S X Y := vec S X Y (ξ ⊗ₜ η)

/-- The inner product of the images of two algebraic tensors. -/
theorem inner_vec (t u : S.boundedVectors X ⊗[ℂ] Y.space) :
    ⟪vec S X Y t, vec S X Y u⟫_ℂ = S.gram X Y t u :=
  UniformSpace.Completion.inner_coe (𝕜 := ℂ) (toPre S X Y t) (toPre S X Y u)

/-- The inner product of elementary tensors. -/
theorem inner_tmul (ξ ξ' : S.boundedVectors X) (η η' : Y.space) :
    ⟪tmul S X Y ξ η, tmul S X Y ξ' η'⟫_ℂ = ⟪η, Y.left (innerN ξ ξ') η'⟫_ℂ :=
  inner_vec S X Y _ _

/-- The algebraic tensors are dense. -/
theorem denseRange_vec : DenseRange (vec S X Y) := by
  show DenseRange ((↑) : Pre S X Y → UniformSpace.Completion (Pre S X Y))
  exact UniformSpace.Completion.denseRange_coe

/-- The elementary tensors span a dense subspace. -/
theorem dense_span_tmul :
    Dense (Submodule.span ℂ
      (Set.range fun p : S.boundedVectors X × Y.space => tmul S X Y p.1 p.2) :
        Set (Space S X Y)) := by
  refine Dense.mono ?_ (denseRange_vec S X Y)
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul ξ η => exact Submodule.subset_span ⟨(ξ, η), rfl⟩
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

variable {S X Y}

/-- A map out of the completion is determined by its values on elementary tensors. -/
theorem ext_tmul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : Space S X Y →L[ℂ] E} (h : ∀ ξ η, A (tmul S X Y ξ η) = B (tmul S X Y ξ η)) : A = B :=
  ContinuousLinearMap.ext_on (dense_span_tmul S X Y) (by rintro _ ⟨p, rfl⟩; exact h _ _)

/-- Two operators of the completion are adjoint as soon as they are so on elementary tensors. -/
theorem eq_adjoint_of_tmul {X' : Bimodule M' N} {Y' : Bimodule N P'}
    (A : Space S X Y →L[ℂ] Space S X' Y') (B : Space S X' Y' →L[ℂ] Space S X Y)
    (h : ∀ ξ η ξ' η',
      ⟪A (tmul S X Y ξ η), tmul S X' Y' ξ' η'⟫_ℂ = ⟪tmul S X Y ξ η, B (tmul S X' Y' ξ' η')⟫_ℂ) :
    A = ContinuousLinearMap.adjoint B := by
  refine ext_tmul fun ξ η => ?_
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have : innerSL ℂ (A (tmul S X Y ξ η)) = (innerSL ℂ (tmul S X Y ξ η)) ∘L B :=
    ext_tmul fun ξ' η' => h ξ η ξ' η'
  exact congr($this w)

variable (S X Y)

/-- The extension to the completions of a map of algebraic tensors that is bounded for the
forms. -/
def extend {X' : Bimodule M' N} {Y' : Bimodule N P'}
    (f : S.boundedVectors X ⊗[ℂ] Y.space →ₗ[ℂ] S.boundedVectors X' ⊗[ℂ] Y'.space) (r : ℝ)
    (hf : ∀ t, (S.gram X' Y' (f t) (f t)).re ≤ r ^ 2 * (S.gram X Y t t).re) :
    Space S X Y →L[ℂ] Space S X' Y' :=
  (((toPre S X' Y').toLinearMap ∘ₗ f ∘ₗ (toPre S X Y).symm.toLinearMap).mkContinuous |r|
    fun t => by
      show Real.sqrt (S.gram X' Y' (f _) (f _)).re ≤ |r| * Real.sqrt (S.gram X Y _ _).re
      rw [← Real.sqrt_sq (abs_nonneg r), sq_abs, ← Real.sqrt_mul (sq_nonneg r)]
      exact Real.sqrt_le_sqrt (hf _)).completion

/-- The extension on algebraic tensors. -/
theorem extend_vec {X' : Bimodule M' N} {Y' : Bimodule N P'}
    (f : S.boundedVectors X ⊗[ℂ] Y.space →ₗ[ℂ] S.boundedVectors X' ⊗[ℂ] Y'.space) (r : ℝ)
    (hf : ∀ t, (S.gram X' Y' (f t) (f t)).re ≤ r ^ 2 * (S.gram X Y t t).re) (t) :
    extend S X Y f r hf (vec S X Y t) = vec S X' Y' (f t) :=
  ContinuousLinearMap.completion_apply_coe _ _

/-- The norm of the extension. -/
theorem norm_extend_le {X' : Bimodule M' N} {Y' : Bimodule N P'}
    (f : S.boundedVectors X ⊗[ℂ] Y.space →ₗ[ℂ] S.boundedVectors X' ⊗[ℂ] Y'.space) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ t, (S.gram X' Y' (f t) (f t)).re ≤ r ^ 2 * (S.gram X Y t t).re) :
    ‖extend S X Y f r hf‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun v => ?_
  refine (denseRange_vec S X Y).induction_on v (isClosed_le (by fun_prop) (by fun_prop))
    fun t => ?_
  rw [extend_vec, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vec, inner_vec]
  exact hf t

variable {S X}

/-- The map of completions induced by a map of the first factor commuting with the right
actions. -/
def mapLeft {X' : Bimodule M' N} (A : X.space →L[ℂ] X'.space)
    (hA : ∀ y, A ∘L (X.right y).unop = (X'.right y).unop ∘L A) :
    Space S X Y →L[ℂ] Space S X' Y :=
  extend S X Y ((S.boundedVectorsComp A hA).rTensor Y.space) ‖A‖
    (S.re_gram_compLeft_le A hA)

/-- `mapLeft` on elementary tensors. -/
@[simp] theorem mapLeft_tmul {X' : Bimodule M' N} (A : X.space →L[ℂ] X'.space) (hA) (ξ η) :
    mapLeft (S := S) Y A hA (tmul S X Y ξ η) = tmul S X' Y (S.boundedVectorsComp A hA ξ) η :=
  extend_vec ..

/-- The norm of `mapLeft`. -/
theorem norm_mapLeft_le {X' : Bimodule M' N} (A : X.space →L[ℂ] X'.space) (hA) :
    ‖mapLeft (S := S) Y A hA‖ ≤ ‖A‖ :=
  norm_extend_le S X Y _ (norm_nonneg A) _

variable (X) {Y}

/-- The map of completions induced by a map of the second factor commuting with the left
actions. -/
def mapRight {Y' : Bimodule N P'} (B : Y.space →L[ℂ] Y'.space)
    (hB : ∀ n, B ∘L Y.left n = Y'.left n ∘L B) :
    Space S X Y →L[ℂ] Space S X Y' :=
  extend S X Y ((B : Y.space →ₗ[ℂ] Y'.space).lTensor (S.boundedVectors X)) ‖B‖
    (S.re_gram_compRight_le B hB)

/-- `mapRight` on elementary tensors. -/
@[simp] theorem mapRight_tmul {Y' : Bimodule N P'} (B : Y.space →L[ℂ] Y'.space) (hB) (ξ η) :
    mapRight (S := S) X B hB (tmul S X Y ξ η) = tmul S X Y' ξ (B η) :=
  extend_vec ..

/-- The norm of `mapRight`. -/
theorem norm_mapRight_le {Y' : Bimodule N P'} (B : Y.space →L[ℂ] Y'.space) (hB) :
    ‖mapRight (S := S) X B hB‖ ≤ ‖B‖ :=
  norm_extend_le S X Y _ (norm_nonneg B) _

/-- The left action commutes with the right action, in the form used by `mapLeft`. -/
theorem left_comp_right (Z : Bimodule M N) (x : M.toStarSubalgebra) (y : N.toStarSubalgebra) :
    Z.left x ∘L (Z.right y).unop = (Z.right y).unop ∘L Z.left x :=
  Z.left_right_comm x y

/-- The right action commutes with the left action, in the form used by `mapRight`. -/
theorem right_comp_left (Z : Bimodule N P) (z : P.toStarSubalgebra) (n : N.toStarSubalgebra) :
    (Z.right z).unop ∘L Z.left n = Z.left n ∘L (Z.right z).unop :=
  (Z.left_right_comm n z).symm

variable (S Y)

/-- The value of the left action of `M` on the completion. -/
def leftCLM (x : M.toStarSubalgebra) : Space S X Y →L[ℂ] Space S X Y :=
  mapLeft Y (X.left x) (left_comp_right X x)

/-- The left action on elementary tensors. -/
theorem leftCLM_tmul (x : M.toStarSubalgebra) (ξ η) :
    leftCLM S X Y x (tmul S X Y ξ η) =
      tmul S X Y (S.boundedVectorsComp (X.left x) (left_comp_right X x) ξ) η :=
  mapLeft_tmul ..

/-- The value of the right action of `P` on the completion. -/
def rightCLM (z : P.toStarSubalgebra) : Space S X Y →L[ℂ] Space S X Y :=
  mapRight X (Y.right z).unop (right_comp_left Y z)

/-- The right action on elementary tensors. -/
theorem rightCLM_tmul (z : P.toStarSubalgebra) (ξ η) :
    rightCLM S X Y z (tmul S X Y ξ η) = tmul S X Y ξ ((Y.right z).unop η) :=
  mapRight_tmul ..

/-- `tmul` in the first variable. -/
def tmulLeft (η : Y.space) : S.boundedVectors X →ₗ[ℂ] Space S X Y :=
  vec S X Y ∘ₗ (TensorProduct.mk ℂ (S.boundedVectors X) Y.space).flip η

/-- The left action of `M` on the completion. -/
def leftRep : M.toStarSubalgebra →⋆ₐ[ℂ] (Space S X Y →L[ℂ] Space S X Y) where
  toFun := leftCLM S X Y
  map_one' := ext_tmul fun ξ η => by
    rw [leftCLM_tmul, one_apply_eq_self]
    congr 1
    exact Subtype.ext (by simp [ContinuousLinearMap.one_def])
  map_mul' a b := ext_tmul fun ξ η => by
    rw [leftCLM_tmul, mul_apply_eq_comp, leftCLM_tmul, leftCLM_tmul]
    congr 1
    exact Subtype.ext (by simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc])
  map_zero' := ext_tmul fun ξ η => by
    rw [leftCLM_tmul]
    show tmulLeft S X Y η _ = _
    rw [show S.boundedVectorsComp (X.left 0) _ ξ = 0 from Subtype.ext (by simp), map_zero]
    rfl
  map_add' a b := ext_tmul fun ξ η => by
    rw [leftCLM_tmul, add_apply, leftCLM_tmul, leftCLM_tmul]
    show tmulLeft S X Y η _ = tmulLeft S X Y η _ + tmulLeft S X Y η _
    rw [← map_add]
    congr 1
    exact Subtype.ext (by simp [ContinuousLinearMap.add_comp])
  commutes' c := ext_tmul fun ξ η => by
    rw [leftCLM_tmul, Algebra.algebraMap_eq_smul_one (R := ℂ)
      (A := Space S X Y →L[ℂ] Space S X Y), smul_apply, one_apply_eq_self]
    show tmulLeft S X Y η _ = c • tmulLeft S X Y η ξ
    rw [← map_smul]
    congr 1
    refine Subtype.ext ?_
    show X.left _ ∘L _ = _
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.smul_comp]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine eq_adjoint_of_tmul _ _ fun ξ η ξ' η' => ?_
    rw [leftCLM_tmul, leftCLM_tmul, inner_tmul, inner_tmul]
    congr 3
    refine S.rep_injective ?_
    rw [rep_innerN, rep_innerN, coe_boundedVectorsComp, coe_boundedVectorsComp,
      ContinuousLinearMap.adjoint_comp, adjoint_left, star_star, ContinuousLinearMap.comp_assoc]

/-- The right action of `P` on the completion. -/
def rightRep : P.toStarSubalgebra →⋆ₐ[ℂ] (Space S X Y →L[ℂ] Space S X Y)ᵐᵒᵖ where
  toFun z := MulOpposite.op (rightCLM S X Y z)
  map_one' := congrArg MulOpposite.op <| ext_tmul fun ξ η => by
    rw [rightCLM_tmul, map_one, MulOpposite.unop_one, one_apply_eq_self, one_apply_eq_self]
  map_mul' a b := by
    rw [← MulOpposite.op_mul]
    refine congrArg MulOpposite.op <| ext_tmul fun ξ η => ?_
    rw [rightCLM_tmul, mul_apply_eq_comp, rightCLM_tmul, rightCLM_tmul, map_mul,
      MulOpposite.unop_mul, mul_apply_eq_comp]
  map_zero' := congrArg MulOpposite.op <| ext_tmul fun ξ η => by
    rw [rightCLM_tmul, map_zero, MulOpposite.unop_zero]
    show vec S X Y (ξ ⊗ₜ (0 : Y.space)) = _
    rw [TensorProduct.tmul_zero, map_zero]
    rfl
  map_add' a b := by
    rw [← MulOpposite.op_add]
    refine congrArg MulOpposite.op <| ext_tmul fun ξ η => ?_
    rw [rightCLM_tmul, add_apply, rightCLM_tmul, rightCLM_tmul, map_add, MulOpposite.unop_add,
      add_apply]
    show vec S X Y _ = vec S X Y _ + vec S X Y _
    rw [TensorProduct.tmul_add, map_add]
  commutes' c := by
    rw [MulOpposite.algebraMap_apply]
    refine congrArg MulOpposite.op <| ext_tmul fun ξ η => ?_
    rw [rightCLM_tmul, AlgHomClass.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, smul_apply, one_apply_eq_self]
    show vec S X Y _ = c • vec S X Y _
    rw [TensorProduct.tmul_smul, map_smul]
  map_star' a := by
    rw [← MulOpposite.op_star, ContinuousLinearMap.star_eq_adjoint]
    refine congrArg MulOpposite.op <| eq_adjoint_of_tmul _ _ fun ξ η ξ' η' => ?_
    rw [rightCLM_tmul, rightCLM_tmul, inner_tmul, inner_tmul, ← adjoint_right,
      ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, ← Y.left_right_comm,
      mul_apply_eq_comp]

/-- The left action of the completion is normal. -/
theorem isNormalMap_leftRep : IsNormalMap fun x => leftRep S X Y x := by
  refine isNormalMap_of_dense _
    (fun x => (norm_mapLeft_le Y (X.left x) (left_comp_right X x)).trans (X.left_normal.1 x)) (dense_span_tmul S X Y) ?_
  rintro x hx _ ⟨⟨ξ', η'⟩, rfl⟩ _ ⟨⟨ξ, η⟩, rfl⟩
  set l := comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y : M.toStarSubalgebra | ‖(y : H →L[ℂ] H)‖ ≤ 1}
  let g : M.toStarSubalgebra → N.toStarSubalgebra := fun y =>
    innerN ξ (S.boundedVectorsComp (X.left y) (left_comp_right X y) ξ')
  have hr : ∀ᶠ y in l, ‖(g y : K →L[ℂ] K)‖ ≤ ‖ξ.1‖ * ‖ξ'.1‖ := by
    refine mem_inf_of_right (mem_principal.2 fun y hy => (norm_innerN_le _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ξ.1)
    rw [coe_boundedVectorsComp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg ξ'.1) ?_)
    exact (X.left_normal.1 y).trans hy
  have hg : Tendsto (fun y => toWOT (g y)) l (𝓝 (toWOT (g x))) :=
    tendsto_toWOT_of_injective S.rep S.rep_injective S.rep_normal hr fun v w => by
      simp only [g, inner_rep_innerN, coe_boundedVectorsComp, ContinuousLinearMap.comp_apply]
      exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
        (X.left_normal.2 x hx) _ _
  have h := IsNormalMap.tendsto Y.left Y.left_normal hr hg η' η
  show Tendsto (fun y => ⟪tmul S X Y ξ η, leftCLM S X Y y (tmul S X Y ξ' η')⟫_ℂ) l
    (𝓝 ⟪tmul S X Y ξ η, leftCLM S X Y x (tmul S X Y ξ' η')⟫_ℂ)
  simp only [leftCLM_tmul, inner_tmul]
  exact h

/-- The right action of the completion is normal. -/
theorem isNormalMap_rightRep : IsNormalMap fun z => (rightRep S X Y z).unop := by
  refine isNormalMap_of_dense _
    (fun z => (norm_mapRight_le X (Y.right z).unop (right_comp_left Y z)).trans (Y.right_normal.1 z)) (dense_span_tmul S X Y) ?_
  rintro x hx _ ⟨⟨ξ', η'⟩, rfl⟩ _ ⟨⟨ξ, η⟩, rfl⟩
  have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (Y.right_normal.2 x hx) η' (ContinuousLinearMap.adjoint (Y.left (innerN ξ ξ')) η)
  show Tendsto (fun z => ⟪tmul S X Y ξ η, rightCLM S X Y z (tmul S X Y ξ' η')⟫_ℂ) _
    (𝓝 ⟪tmul S X Y ξ η, rightCLM S X Y x (tmul S X Y ξ' η')⟫_ℂ)
  simp only [rightCLM_tmul, inner_tmul]
  simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMapWOT.coe_ofCLM] using h

/-- The completion as an `M`-`P`-bimodule. -/
def bimodule : Bimodule M P where
  space := Space S X Y
  left := leftRep S X Y
  right := rightRep S X Y
  left_normal := isNormalMap_leftRep S X Y
  right_normal := isNormalMap_rightRep S X Y
  left_right_comm x z := ext_tmul fun ξ η => by
    show leftCLM S X Y x (rightCLM S X Y z _) = rightCLM S X Y z (leftCLM S X Y x _)
    rw [rightCLM_tmul, leftCLM_tmul, leftCLM_tmul, rightCLM_tmul]

/-- The relative tensor product of `X` and `Y`. -/
def fusion : RelativeTensorProduct S X Y where
  toBimodule := bimodule S X Y
  tmul := tmul S X Y
  inner_tmul := inner_tmul S X Y
  dense_span := dense_span_tmul S X Y
  left_tmul x ξ ξ' η h := by
    show leftCLM S X Y x (tmul S X Y ξ η) = tmul S X Y ξ' η
    rw [leftCLM_tmul]
    congr 1
    exact Subtype.ext h.symm
  tmul_right z ξ η := rightCLM_tmul S X Y z ξ η

end ConnesFusion

/-- Every pair of composable bimodules has a Connes fusion over a standard form of the middle
algebra. -/
theorem StandardForm.nonempty_relativeTensorProduct (S : StandardForm N) (X : Bimodule M N)
    (Y : Bimodule N P) : Nonempty (RelativeTensorProduct S X Y) :=
  ⟨ConnesFusion.fusion S X Y⟩

end VonNeumannAlgebra
