/-
Projective objects of a Deligne tensor product are retracts of pure tensors of projective
objects, and the evaluation and the coevaluation are exact module categories.
-/
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.Generation
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.ModuleEndRegular

/-!
# The evaluation and the coevaluation are exact module categories

Let `C` be a finite tensor category over a field `k`, let `E` be presented as the product
`C ⊠ Cᵐᵒᵖ`, and let `E'` be presented as the product `Cᵐᵒᵖ ⊠ C`. The evaluation is the
category `C` with the left action of `E` that extends `(c ⊠ d) ⊙ₗ m = (c ⊗ m) ⊗ d`, and the
coevaluation is `C` with the right action of `E'` that extends
`m ⊙ᵣ (d ⊠ c) = (d ⊗ m) ⊗ c`. Both are exact module categories: a projective object acts on
every object by a projective object. No semisimplicity is assumed.

* `TensorCat.IsDeligneTensorProduct.exists_retract_of_projective`: in a Deligne tensor
  product `T : M × N → P` of finite linear abelian categories, every projective object is a
  retract of an object `T (m, n)` with `m` and `n` projective. Indeed every object is a
  quotient of some `T (m, n)`, hence of `T (m', n')` for projective covers `m'` of `m` and
  `n'` of `n`, because `T` is right exact in each variable; an epimorphism onto a projective
  object splits.
* `TensorCat.FinTensorCat.Product.projective_evaluation_actionObj`: `Q ⊙ₗ m` is projective
  for every projective object `Q` of `C ⊠ Cᵐᵒᵖ` and every object `m` of the evaluation. Indeed
  `Q` is a retract of `p₁ ⊠ p₂` with `p₁` projective, and `(p₁ ⊗ m) ⊗ p₂` is projective
  because `C` is rigid.
* `TensorCat.FinTensorCat.Product.projective_coevaluation_actionObj`: `m ⊙ᵣ Q` is projective
  for every projective object `Q` of `Cᵐᵒᵖ ⊠ C` and every object `m` of the coevaluation.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

section Deligne

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- In a Deligne tensor product of finite linear abelian categories, every projective object
is a retract of an object `T (m, n)` with `m` and `n` projective. -/
theorem IsDeligneTensorProduct.exists_retract_of_projective {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) (p : P) (hp : Projective p) :
    ∃ (m : M) (n : N) (s : p ⟶ (T.obj m).obj n) (r : (T.obj m).obj n ⟶ p),
      Projective m ∧ Projective n ∧ s ≫ r = 𝟙 p := by
  obtain ⟨m, n, π, hπ⟩ := hT.exists_epi p
  have := (inferInstance : IsFiniteAbelian k M).enoughProjectives
  have := (inferInstance : IsFiniteAbelian k N).enoughProjectives
  have h₁ : PreservesFiniteColimits (T.obj (Projective.over m)) :=
    (hT.isRightExactBilinear.1 _).2.2
  have h₂ : PreservesFiniteColimits (T.flip.obj n) := (hT.isRightExactBilinear.2 n).2.2
  have e₁ : Epi ((T.obj (Projective.over m)).map (Projective.π n)) := inferInstance
  have e₂ : Epi ((T.flip.obj n).map (Projective.π m)) := inferInstance
  have e₃ : Epi ((T.map (Projective.π m)).app n ≫ π) := @epi_comp _ _ _ _ _ _ e₂ _ hπ
  have e₄ : Epi ((T.obj (Projective.over m)).map (Projective.π n) ≫
      (T.map (Projective.π m)).app n ≫ π) := @epi_comp _ _ _ _ _ _ e₁ _ e₃
  exact ⟨Projective.over m, Projective.over n,
    Projective.factorThru (𝟙 p) ((T.obj (Projective.over m)).map (Projective.π n) ≫
      (T.map (Projective.π m)).app n ≫ π), _, inferInstance, inferInstance,
    Projective.factorThru_comp _ _⟩

end Deligne

namespace FinTensorCat.Product

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

/-- The evaluation is an exact module category: a projective object of `C ⊠ Cᵐᵒᵖ` acts on
every object of the evaluation by a projective object. -/
theorem projective_evaluation_actionObj (P : Product C C.mop E) (Q : E.carrier)
    (m : P.evaluation.carrier) (hQ : Projective Q) : Projective (Q ⊙ₗ m) := by
  obtain ⟨hC⟩ := C.rigid
  obtain ⟨x₁, x₂, s, r, h₁, -, hsr⟩ :=
    P.isDeligneTensorProduct.exists_retract_of_projective Q hQ
  have h : Projective ((x₁ ⊗ (m : C.carrier)) ⊗ x₂.unmop : C.carrier) :=
    projective_tensorObj_of_projective _ _ (projective_tensorObj_of_projective _ _ h₁)
  have h' : Projective (P.functor.obj (x₁, x₂) ⊙ₗ m) :=
    Projective.of_iso (P.evaluationIso (x₁, x₂) m).symm h
  exact Retract.projective (p := h')
    { i := s ⊵ₗ m
      r := r ⊵ₗ m
      retract := by rw [← MonoidalLeftAction.comp_actionHomLeft, hsr,
        MonoidalLeftAction.id_actionHomLeft] }

/-- The coevaluation is an exact module category: a projective object of `Cᵐᵒᵖ ⊠ C` acts on
every object of the coevaluation by a projective object. -/
theorem projective_coevaluation_actionObj (P : Product C.mop C E) (m : P.coevaluation.carrier)
    (Q : E.carrier) (hQ : Projective Q) : Projective (m ⊙ᵣ Q) := by
  obtain ⟨hC⟩ := C.rigid
  obtain ⟨y₁, y₂, s, r, -, h₂, hsr⟩ :=
    P.isDeligneTensorProduct.exists_retract_of_projective Q hQ
  have h : Projective ((y₁.unmop ⊗ (m : C.carrier)) ⊗ y₂ : C.carrier) :=
    Ostrik.projective_actionObj (B := C.carrier) (N := C.carrier) (q := y₂)
      (y₁.unmop ⊗ (m : C.carrier))
  have h' : Projective (m ⊙ᵣ P.functor.obj (y₁, y₂)) :=
    Projective.of_iso (P.coevaluationIso m (y₁, y₂)).symm h
  exact Retract.projective (p := h')
    { i := m ⊴ᵣ s
      r := m ⊴ᵣ r
      retract := by rw [← MonoidalRightAction.actionHomRight_comp, hsr,
        MonoidalRightAction.actionHomRight_id] }

end FinTensorCat.Product

end TensorCat
