import Canon.Lemmas.TensorCat.FusionTower.SectorFunctor
import Canon.Lemmas.TensorCat.UnitarySubcategory

/-!
# The sector functor of a family of frames and the daggers

Let `A` be an object of a unitary fusion category `C`, `P` a full monoidal subcategory of `C`
and `Fr` a family of frames of the objects of `P` in the tower of `A`. The sector functor
`TensorCat.towerSect P Fr` sends a morphism to its matrix in two frames, with entries in the
algebra `TensorCat.towerAlg A`. Since the frames are orthonormal, this functor is unitary in the
sense of matrices:

* `TensorCat.towerSect_map_dagger_mat`: the matrix of the dagger of a morphism is the conjugate
  transpose of its matrix;
* `TensorCat.towerSect_δ_mat`, `TensorCat.towerSect_η_mat`: the matrices of the inverses of the
  tensorator and of the unit of the monoidal structure are the conjugate transposes of their
  matrices.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory Subfactor

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd
  daggerFullSubcategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C} {P : ObjectProperty C} [P.IsMonoidal]
  (Fr : ∀ c : P.FullSubcategory, TowerFrame A c.obj)

omit [P.IsMonoidal] in
/-- The matrix of the dagger of a morphism is the conjugate transpose of its matrix. -/
theorem towerSect_map_dagger_mat {c d : P.FullSubcategory} (g : c ⟶ d) :
    ((towerSect P Fr).map (dagger g)).mat = ((towerSect P Fr).map g).mat.conjTranspose :=
  TowerFrame.intertwiner_dagger (Fr c) (Fr d) g.hom

/-- The matrix of the unit of the monoidal structure of the sector functor: that of the
identity from the unit frame. -/
theorem towerSect_ε_mat :
    (Functor.LaxMonoidal.ε (towerSect P Fr)).mat =
      (TowerFrame.unit A).intertwiner (Fr (𝟙_ P.FullSubcategory)) (𝟙 (𝟙_ C)) := by
  have h := towerSect_ε_comp_map_mat Fr (𝟙 (𝟙_ P.FullSubcategory))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- The matrix of the tensorator of the sector functor: that of the identity from the product
frame. -/
theorem towerSect_μ_mat (c d : P.FullSubcategory) :
    (Functor.LaxMonoidal.μ (towerSect P Fr) c d).mat =
      ((Fr c).tensor (Fr d)).intertwiner (Fr (c ⊗ d)) (𝟙 (c.obj ⊗ d.obj)) := by
  have h := towerSect_μ_comp_map_mat Fr (𝟙 (c ⊗ d))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

omit [P.IsMonoidal] in
/-- A matrix that inverts, on the left, the matrix of the identity from a frame `F` to a frame
`G` of the same object is the conjugate transpose of that matrix. -/
theorem TowerFrame.eq_conjTranspose_intertwiner_id {c : C} (F G : TowerFrame A c)
    (D : Matrix F.J G.J (towerAlg A)) (h1 : D * G.sector 1 = D)
    (h2 : D * F.intertwiner G (𝟙 c) = F.sector 1) :
    D = (F.intertwiner G (𝟙 c)).conjTranspose := by
  rw [← TowerFrame.intertwiner_dagger, dagger_id]
  calc D = D * G.sector 1 := h1.symm
    _ = D * (F.intertwiner G (𝟙 c) * G.intertwiner F (𝟙 c)) := by
        rw [← TowerFrame.intertwiner_comp, Category.comp_id, TowerFrame.intertwiner_id]
    _ = F.sector 1 * G.intertwiner F (𝟙 c) := by rw [← Matrix.mul_assoc, h2]
    _ = G.intertwiner F (𝟙 c) := TowerFrame.sector_one_mul_intertwiner G F (𝟙 c)

/-- The matrix of the inverse of the tensorator of the sector functor is the conjugate transpose
of the matrix of the tensorator. -/
theorem towerSect_δ_mat (c d : P.FullSubcategory) :
    (Functor.OplaxMonoidal.δ (towerSect P Fr) c d).mat =
      (Functor.LaxMonoidal.μ (towerSect P Fr) c d).mat.conjTranspose := by
  have h3 : (𝟙 ((towerSect P Fr).obj c ⊗ (towerSect P Fr).obj d) :
      (towerSect P Fr).obj c ⊗ (towerSect P Fr).obj d ⟶ _).mat =
      ((Fr c).tensor (Fr d)).sector 1 := by
    rw [Sect.id_mat]
    ext p q
    refine (TowerFrame.tensorObj_toSect_toFun_apply (Fr c) (Fr d) 1 p q).trans ?_
    exact (TowerFrame.sector_tensor (Fr c) (Fr d) 1 p q).symm
  have h2 : (Functor.LaxMonoidal.μ (towerSect P Fr) c d ≫
      Functor.OplaxMonoidal.δ (towerSect P Fr) c d).mat = ((Fr c).tensor (Fr d)).sector 1 := by
    rw [Functor.Monoidal.μ_δ]
    exact h3
  rw [Sect.comp_mat, towerSect_μ_mat] at h2
  rw [towerSect_μ_mat]
  exact TowerFrame.eq_conjTranspose_intertwiner_id ((Fr c).tensor (Fr d)) (Fr (c ⊗ d)) _
    (Sect.Hom.mul_one (Functor.OplaxMonoidal.δ (towerSect P Fr) c d)) h2

/-- The matrix of the inverse of the unit of the monoidal structure of the sector functor is the
conjugate transpose of the matrix of the unit. -/
theorem towerSect_η_mat :
    (Functor.OplaxMonoidal.η (towerSect P Fr)).mat =
      (Functor.LaxMonoidal.ε (towerSect P Fr)).mat.conjTranspose := by
  have h3 : (𝟙 (𝟙_ (Sect ℂ (towerAlg A))) : 𝟙_ (Sect ℂ (towerAlg A)) ⟶ _).mat =
      (TowerFrame.unit A).sector 1 := by
    rw [Sect.id_mat, TowerFrame.sector_unit]
    rfl
  have h2 : (Functor.LaxMonoidal.ε (towerSect P Fr) ≫
      Functor.OplaxMonoidal.η (towerSect P Fr)).mat = (TowerFrame.unit A).sector 1 := by
    rw [Functor.Monoidal.ε_η]
    exact h3
  rw [Sect.comp_mat, towerSect_ε_mat] at h2
  rw [towerSect_ε_mat]
  exact TowerFrame.eq_conjTranspose_intertwiner_id (TowerFrame.unit A)
    (Fr (𝟙_ P.FullSubcategory)) _
    (Sect.Hom.mul_one (Functor.OplaxMonoidal.η (towerSect P Fr))) h2

end TensorCat
