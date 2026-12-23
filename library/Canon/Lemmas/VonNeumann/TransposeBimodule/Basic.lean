import Canon.Lemmas.VonNeumann.Transpose

/-!
# The conjugate of a bimodule

For an antiunitary involution `j` of the space of an `M`-`N`-bimodule `X` the transpose turns the
right action of `N` into a left one and the left action of `M` into a right one. The
`N`-`M`-bimodule so obtained is the conjugate of `X`, written on the space of `X`; up to a unitary
it does not depend on `j`.

## Main results

* `VonNeumannAlgebra.Bimodule.conjugate`: the conjugate bimodule.
* `VonNeumannAlgebra.StandardForm.transpose_right`, `transpose_rep`: the modular conjugation
  exchanges the two actions on a standard form, which is thus its own conjugate.
* `VonNeumannAlgebra.Bimodule.exists_conjugate_unitary`: unitarily equivalent bimodules have
  unitarily equivalent conjugates.
-/

universe u

open Filter Topology TomitaTakesaki
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

variable {H K E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Transpose

variable {j : E ≃ₗᵢ⋆[ℂ] E} (hj : ∀ v, j (j v) = v)

omit [CompleteSpace E] in
include hj in
/-- An antiunitary involution moves to the other side of an inner product. -/
theorem inner_conjugation_left (v w : E) : ⟪j v, w⟫_ℂ = ⟪j w, v⟫_ℂ := by
  conv_lhs => rw [← hj w]
  exact inner_map_map_antiunitary j v (j w)

include hj in
/-- Transposes of commuting operators commute. -/
theorem transpose_comm {a b : E →L[ℂ] E} (h : a * b = b * a) :
    transpose j a * transpose j b = transpose j b * transpose j a := by
  rw [← transpose_mul hj, ← transpose_mul hj, h]

include hj in
/-- A normal map followed by the transpose is normal. -/
theorem IsNormalMap.transpose {M : VonNeumannAlgebra H} {f : M.toStarSubalgebra → (E →L[ℂ] E)}
    (hf : IsNormalMap f) : IsNormalMap fun x => VonNeumannAlgebra.transpose j (f x) := by
  refine ⟨fun x => (norm_transpose_le _).trans (hf.1 x), fun x hx => ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  show Tendsto (fun y => ⟪w, VonNeumannAlgebra.transpose j (f y) v⟫_ℂ) _
    (𝓝 ⟪w, VonNeumannAlgebra.transpose j (f x) v⟫_ℂ)
  simp only [inner_transpose_apply hj]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (hf.2 x hx) (j w) (j v)

/-- The transpose as a homomorphism out of the opposite algebra of operators. -/
def transposeHom : (E →L[ℂ] E)ᵐᵒᵖ →⋆ₐ[ℂ] (E →L[ℂ] E) where
  toFun a := transpose j a.unop
  map_one' := by rw [MulOpposite.unop_one, transpose_one hj]
  map_mul' a b := by rw [MulOpposite.unop_mul, transpose_mul hj]
  map_zero' := by rw [MulOpposite.unop_zero, map_zero]
  map_add' a b := by rw [MulOpposite.unop_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, MulOpposite.unop_smul,
      MulOpposite.unop_one, map_smul, transpose_one hj]
  map_star' a := by rw [MulOpposite.unop_star, transpose_star hj]

/-- The value of `transposeHom`. -/
@[simp] theorem transposeHom_apply (a : (E →L[ℂ] E)ᵐᵒᵖ) :
    transposeHom hj a = transpose j a.unop := rfl

/-- The transpose as a homomorphism into the opposite algebra of operators. -/
def opTransposeHom : (E →L[ℂ] E) →⋆ₐ[ℂ] (E →L[ℂ] E)ᵐᵒᵖ where
  toFun a := MulOpposite.op (transpose j a)
  map_one' := by rw [transpose_one hj, MulOpposite.op_one]
  map_mul' a b := by rw [transpose_mul hj, MulOpposite.op_mul]
  map_zero' := by rw [map_zero, MulOpposite.op_zero]
  map_add' a b := by rw [map_add, MulOpposite.op_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      transpose_one hj, MulOpposite.op_smul, MulOpposite.op_one]
  map_star' a := by rw [transpose_star hj, MulOpposite.op_star]

end Transpose

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

namespace Bimodule

variable (X : Bimodule M N) (j : X.space ≃ₗᵢ⋆[ℂ] X.space) (hj : ∀ v, j (j v) = v)

/-- The conjugate bimodule on the same space: `N` acts from the left by the transposes of its
right action and `M` from the right by the transposes of its left action. -/
def conjugate : Bimodule N M where
  space := X.space
  left := (transposeHom hj).comp X.right
  right := (opTransposeHom hj).comp X.left
  left_normal := IsNormalMap.transpose hj X.right_normal
  right_normal := IsNormalMap.transpose hj X.left_normal
  left_right_comm y x := transpose_comm hj (X.left_right_comm x y).symm

/-- The left action of the conjugate bimodule. -/
theorem conjugate_left (y : N.toStarSubalgebra) :
    (X.conjugate j hj).left y = transpose j (X.right y).unop := rfl

/-- The right action of the conjugate bimodule. -/
theorem conjugate_right (x : M.toStarSubalgebra) :
    ((X.conjugate j hj).right x).unop = transpose j (X.left x) := rfl

/-- The left action of the conjugate bimodule at a vector. -/
theorem conjugate_left_apply (y : N.toStarSubalgebra) (v : X.space) :
    (X.conjugate j hj).left y v = j ((X.right (star y)).unop (j v)) := by
  rw [map_star, MulOpposite.unop_star]
  rfl

/-- The right action of the conjugate bimodule at a vector. -/
theorem conjugate_right_apply (x : M.toStarSubalgebra) (v : X.space) :
    ((X.conjugate j hj).right x).unop v = j (X.left (star x) (j v)) := by
  rw [map_star]
  rfl

variable {X} {Y : Bimodule M N} (k : Y.space ≃ₗᵢ⋆[ℂ] Y.space) (hk : ∀ v, k (k v) = v)

/-- A unitary between two bimodules that commutes with both actions gives one between their
conjugates, whatever the two involutions. -/
theorem exists_conjugate_unitary (U : X.space ≃ₗᵢ[ℂ] Y.space)
    (hl : ∀ x ξ, U (X.left x ξ) = Y.left x (U ξ))
    (hr : ∀ y ξ, U ((X.right y).unop ξ) = (Y.right y).unop (U ξ)) :
    ∃ V : (X.conjugate j hj).space ≃ₗᵢ[ℂ] (Y.conjugate k hk).space,
      (∀ v, V v = k (U (j v))) ∧
      (∀ y v, V ((X.conjugate j hj).left y v) = (Y.conjugate k hk).left y (V v)) ∧
      ∀ x v, V (((X.conjugate j hj).right x).unop v) =
        ((Y.conjugate k hk).right x).unop (V v) := by
  refine ⟨(j.trans U).trans k, fun v => rfl, fun y v => ?_, fun x v => ?_⟩
  · show k (U (j ((X.conjugate j hj).left y v))) = (Y.conjugate k hk).left y (k (U (j v)))
    refine (congrArg (fun z : X.space => k (U (j z))) (X.conjugate_left_apply j hj y v)).trans
      (Eq.trans ?_ (Y.conjugate_left_apply k hk y (k (U (j v)))).symm)
    rw [hj, hr, hk]
  · show k (U (j (((X.conjugate j hj).right x).unop v))) =
      ((Y.conjugate k hk).right x).unop (k (U (j v)))
    refine (congrArg (fun z : X.space => k (U (j z))) (X.conjugate_right_apply j hj x v)).trans
      (Eq.trans ?_ (Y.conjugate_right_apply k hk x (k (U (j v)))).symm)
    rw [hj, hl, hk]

end Bimodule

namespace StandardForm

variable (S : StandardForm M)

/-- The modular conjugation transposes the right action to the left one. -/
theorem transpose_right (y : M.toStarSubalgebra) :
    transpose S.J (S.right y).unop = S.rep y := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [transpose_apply, ← MulOpposite.unop_star, ← map_star, S.right_apply, star_star, S.J_J,
    S.J_J]

/-- The modular conjugation transposes the left action to the right one. -/
theorem transpose_rep (x : M.toStarSubalgebra) :
    transpose S.J (S.rep x) = (S.right x).unop := by
  rw [← S.transpose_right, transpose_transpose S.J_J]

end StandardForm

end VonNeumannAlgebra
