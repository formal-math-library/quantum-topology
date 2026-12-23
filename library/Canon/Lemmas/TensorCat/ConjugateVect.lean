import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Complex conjugation of finite-dimensional complex vector spaces

Conjugating the entries of matrices in chosen bases is an additive endofunctor of
finite-dimensional complex vector spaces which is the identity on the line and is not linear.
Tensoring after it is the standard example of an additive, non-linear tensoring.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

noncomputable section

/-- Conjugation of the matrices of linear maps, as a functor. -/
def conjugateVect : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ where
  obj V := FGModuleCat.of ℂ (Fin (Module.finrank ℂ V) → ℂ)
  map {V W} f := FGModuleCat.ofHom (Matrix.toLin' ((LinearMap.toMatrix (Module.finBasis ℂ V)
    (Module.finBasis ℂ W) f.hom.hom).map (starRingEnd ℂ)))
  map_id V := by
    apply FGModuleCat.hom_ext
    change Matrix.toLin' ((LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V)
      LinearMap.id).map (starRingEnd ℂ)) = LinearMap.id
    rw [LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]
  map_comp {U V W} f g := by
    apply FGModuleCat.hom_ext
    change Matrix.toLin' ((LinearMap.toMatrix (Module.finBasis ℂ U) (Module.finBasis ℂ W)
      (g.hom.hom ∘ₗ f.hom.hom)).map (starRingEnd ℂ)) = Matrix.toLin' _ ∘ₗ Matrix.toLin' _
    rw [LinearMap.toMatrix_comp _ (Module.finBasis ℂ V), Matrix.map_mul, Matrix.toLin'_mul]

instance : conjugateVect.Additive where
  map_add {V W} f g := by
    apply FGModuleCat.hom_ext
    change Matrix.toLin' ((LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ W)
      (f.hom.hom + g.hom.hom)).map (starRingEnd ℂ)) = Matrix.toLin' _ + Matrix.toLin' _
    rw [map_add, Matrix.map_add _ (map_add _), map_add]

/-- Tensoring after conjugation. -/
def conjugateTensor : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ :=
  conjugateVect ⋙ curriedTensor _

/-- Tensoring after conjugation is additive in the space. -/
theorem conjugateTensor_flip_additive (X : FGModuleCat.{0} ℂ) :
    (conjugateTensor.flip.obj X).Additive :=
  inferInstanceAs (conjugateVect ⋙ tensorRight X).Additive

/-- Conjugation fixes the line. -/
def conjugateVectLineIso :
    conjugateVect.obj (FGModuleCat.of ℂ ℂ) ≅ 𝟙_ (FGModuleCat.{0} ℂ) :=
  (Module.finBasis ℂ (FGModuleCat.of ℂ ℂ)).equivFun.symm.toFGModuleCatIso

/-- Tensoring after conjugation is the identity at the line. -/
def conjugateTensorUnitIso : conjugateTensor.obj (FGModuleCat.of ℂ ℂ) ≅ 𝟭 _ :=
  (curriedTensor _).mapIso conjugateVectLineIso ≪≫ leftUnitorNatIso _

/-- Conjugating the matrix of a scalar conjugates the scalar. -/
theorem toLin'_map_smul_id {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ V) (c : ℂ) :
    Matrix.toLin' ((LinearMap.toMatrix b b (c • LinearMap.id)).map (starRingEnd ℂ)) =
      starRingEnd ℂ c • (LinearMap.id : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  rw [map_smul, LinearMap.toMatrix_id, Matrix.smul_one_eq_diagonal,
    Matrix.diagonal_map (map_zero _), ← Matrix.toLin'_one, ← map_smul,
    Matrix.smul_one_eq_diagonal]

/-- Tensoring after conjugation is not linear in the space. -/
theorem not_linear_conjugateTensor :
    ¬ (conjugateTensor.flip.obj (𝟙_ (FGModuleCat.{0} ℂ))).Linear ℂ := by
  intro h
  have h1 : conjugateVect.map (Complex.I • 𝟙 (FGModuleCat.of ℂ ℂ)) =
      (-Complex.I) • 𝟙 _ := by
    rw [← Complex.conj_I]
    exact FGModuleCat.hom_ext (toLin'_map_smul_id (Module.finBasis ℂ (FGModuleCat.of ℂ ℂ)) _)
  have h2 := h.map_smul (𝟙 (FGModuleCat.of ℂ ℂ)) Complex.I
  rw [CategoryTheory.Functor.map_id] at h2
  change conjugateVect.map (Complex.I • 𝟙 _) ▷ _ = Complex.I • 𝟙 _ at h2
  rw [h1, MonoidalLinear.smul_whiskerRight, id_whiskerRight] at h2
  have h3 : ((-Complex.I) - Complex.I) • (𝟙 (conjugateVect.obj (FGModuleCat.of ℂ ℂ) ⊗
      𝟙_ (FGModuleCat.{0} ℂ))) = 0 := by
    rw [sub_smul, h2]
    exact sub_self _
  rcases smul_eq_zero.1 h3 with hI | hid
  · have := congrArg Complex.im hI
    norm_num at this
  · let φ := (conjugateTensorUnitIso).app (𝟙_ (FGModuleCat.{0} ℂ))
    have h4 : 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = 0 := by
      calc 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = φ.inv ≫ 𝟙 _ ≫ φ.hom := by
            rw [Category.id_comp, φ.inv_hom_id]; rfl
        _ = φ.inv ≫ (0 : _ ⟶ _) ≫ φ.hom := congrArg (fun t => φ.inv ≫ t ≫ φ.hom) hid
        _ = 0 := by rw [Limits.zero_comp, Limits.comp_zero]
    exact one_ne_zero (α := ℂ) (congrArg (fun f => f.hom.hom (1 : ℂ)) h4)

end

end TensorCat
