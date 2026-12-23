import Canon.Lemmas.TensorCat.FusionTower.Intertwiner
import Canon.Lemmas.Sector.Monoidal

/-!
# Sectors and morphisms of sectors from frames

Let `A` be an object of a unitary fusion category `C` and `towerAlg A` the algebra of
endomorphisms of the unit object of the limit category of the tower of `A`. A frame `F` of an
object `c` gives a sector `F.toSect` of `towerAlg A`, an object of the category of sectors, and a
morphism `g : c ⟶ d` of `C` gives the morphism of sectors `F.sectHom G g` whose matrix is the
matrix of `g` in a frame `F` of `c` and a frame `G` of `d`. This file proves that these
assignments are functorial, linear and faithful, and that they respect the tensor products, the
associators and the unitors up to the reindexing isomorphisms `F.tensorToSect G` between the
product of the sectors of two frames and the sector of the product frame.

## Main definitions

* `TensorCat.TowerFrame.toSect F`: the sector of a frame, as an object of the category of
  sectors.
* `TensorCat.TowerFrame.sectHom F G g`: the morphism of sectors of a morphism of `C`.
* `TensorCat.TowerFrame.tensorToSect F G`, `TensorCat.TowerFrame.unitToSect A`: the product of
  the sectors of two frames is the sector of the product frame, and the unit sector is the sector
  of the unit frame.

## Main statements

* `TensorCat.TowerFrame.sectHom_comp`, `TensorCat.TowerFrame.sectHom_injective`: functoriality
  and faithfulness.
* `TensorCat.TowerFrame.sectHom_tensorHom`, `TensorCat.TowerFrame.tensorToSect_associator`,
  `TensorCat.TowerFrame.tensorToSect_leftUnitor`, `TensorCat.TowerFrame.tensorToSect_rightUnitor`:
  compatibility with the monoidal structures.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory Subfactor

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C}

namespace TowerFrame

/-- The sector of a frame, as an object of the category of sectors of `N₀`. -/
noncomputable def toSect {c : C} (F : TowerFrame A c) : Sect ℂ (towerAlg A) where
  J := F.J
  fintype := F.fintype
  decEq := F.decEq
  toFun := F.sector.toNonUnitalAlgHom

/-- The homomorphism of the sector `F.toSect` is `F.sector`. -/
@[simp] theorem toSect_toFun_apply {c : C} (F : TowerFrame A c) (x : towerAlg A) :
    F.toSect.toFun x = F.sector x := rfl

/-- The morphism of sectors of a morphism of `C`: its matrix in the two frames. -/
noncomputable def sectHom {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d) :
    F.toSect ⟶ G.toSect :=
  ⟨F.intertwiner G g, fun x => intertwiner_mul_sector F G g x, sector_one_mul_intertwiner F G g⟩

/-- The matrix of the morphism of sectors `F.sectHom G g` is the intertwiner of `g`. -/
@[simp] theorem sectHom_mat {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d) :
    (F.sectHom G g).mat = F.intertwiner G g := rfl

/-- The morphism of sectors of an identity, from a frame to itself, is an identity. -/
@[simp] theorem sectHom_id {c : C} (F : TowerFrame A c) : F.sectHom F (𝟙 c) = 𝟙 F.toSect :=
  Sect.hom_ext (intertwiner_id F)

/-- The morphisms of sectors of composable morphisms compose. -/
@[reassoc]
theorem sectHom_comp {c d e : C} (F : TowerFrame A c) (G : TowerFrame A d) (H : TowerFrame A e)
    (g : c ⟶ d) (h : d ⟶ e) : F.sectHom H (g ≫ h) = F.sectHom G g ≫ G.sectHom H h :=
  Sect.hom_ext (intertwiner_comp F G H g h)

/-- `sectHom` is additive in the morphism. -/
theorem sectHom_add {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g h : c ⟶ d) :
    F.sectHom G (g + h) = F.sectHom G g + F.sectHom G h :=
  Sect.hom_ext (intertwiner_add F G g h)

/-- `sectHom` commutes with scalar multiplication. -/
theorem sectHom_smul {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (r : ℂ) (g : c ⟶ d) :
    F.sectHom G (r • g) = r • F.sectHom G g :=
  Sect.hom_ext (intertwiner_smul F G r g)

/-- `sectHom` is injective when the unit object is a retract of `A`. -/
theorem sectHom_injective (r : Retract (𝟙_ C) A) {c d : C} (F : TowerFrame A c)
    (G : TowerFrame A d) : Function.Injective (F.sectHom G) :=
  fun _ _ h => intertwiner_injective r F G (congrArg Sect.Hom.mat h)

/-- The homomorphism of the product of the sectors of two frames. -/
theorem tensorObj_toSect_toFun_apply {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (x : towerAlg A) (p q : F.J × G.J) :
    (F.toSect ⊗ G.toSect).toFun x p q = G.sector (F.sector x p.1 q.1) p.2 q.2 :=
  Sect.tensorObj_toFun_apply F.toSect G.toSect x p q

/-- The product of the sectors of two frames is the sector of the product frame. -/
noncomputable def tensorToSect {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) :
    F.toSect ⊗ G.toSect ≅ (F.tensor G).toSect :=
  Sect.isoOfEquiv (Equiv.refl _) fun x p q =>
    (sector_tensor F G x p q).trans (tensorObj_toSect_toFun_apply F G x p q).symm

/-- The unit sector is the sector of the unit frame. -/
noncomputable def unitToSect (A : C) : 𝟙_ (Sect ℂ (towerAlg A)) ≅ (unit A).toSect :=
  Sect.isoOfEquiv (Equiv.refl _) fun x _ _ => by
    rw [toSect_toFun_apply, sector_unit]
    rfl

/-- The isomorphism from the product of the sectors of two frames to the sector of the product
frame is the reindexing along the identity. -/
theorem isReindex_tensorToSect_hom {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) :
    Sect.IsReindex (F.tensorToSect G).hom (Equiv.refl _) :=
  Sect.isReindex_isoOfEquiv_hom _ _

/-- The isomorphism from the unit sector to the sector of the unit frame is the reindexing along
the identity. -/
theorem isReindex_unitToSect_hom (A : C) :
    Sect.IsReindex (unitToSect A).hom (Equiv.refl _) :=
  Sect.isReindex_isoOfEquiv_hom _ _

/-- The tensor product of two morphisms of sectors of frames, in product frames. -/
@[reassoc]
theorem sectHom_tensorHom {c c' d d' : C} (F : TowerFrame A c) (F' : TowerFrame A c')
    (G : TowerFrame A d) (G' : TowerFrame A d') (g : c ⟶ c') (h : d ⟶ d') :
    (F.sectHom F' g ⊗ₘ G.sectHom G' h) ≫ (F'.tensorToSect G').hom =
      (F.tensorToSect G).hom ≫ (F.tensor G).sectHom (F'.tensor G') (g ⊗ₘ h) := by
  refine Sect.hom_ext ?_
  rw [Sect.comp_mat_of_isReindex _ (isReindex_tensorToSect_hom F' G'),
    Sect.mat_comp_of_isReindex (isReindex_tensorToSect_hom F G)]
  ext p q
  exact (Sect.tensorHom_mat (F.sectHom F' g) (G.sectHom G' h) p q).trans
    ((Matrix.mul_apply).trans (intertwiner_tensor F F' G G' g h p q).symm)

/-- The associator of sectors is the matrix of the associator of `C` in product frames. -/
theorem tensorToSect_associator {c d e : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (H : TowerFrame A e) :
    (F.tensorToSect G).hom ▷ H.toSect ≫ ((F.tensor G).tensorToSect H).hom ≫
        ((F.tensor G).tensor H).sectHom (F.tensor (G.tensor H)) (α_ c d e).hom =
      (α_ F.toSect G.toSect H.toSect).hom ≫ F.toSect ◁ (G.tensorToSect H).hom ≫
        (F.tensorToSect (G.tensor H)).hom := by
  have h1 : Sect.IsReindex ((F.tensorToSect G).hom ▷ H.toSect)
      ((Equiv.refl _).prodCongr (Equiv.refl _)) :=
    Sect.IsReindex.tensorHom (isReindex_tensorToSect_hom F G) (Sect.isReindex_id H.toSect)
  have h2 := h1.comp (isReindex_tensorToSect_hom (F.tensor G) H)
  have h3 : Sect.IsReindex (α_ F.toSect G.toSect H.toSect).hom (Equiv.prodAssoc _ _ _) :=
    Sect.isReindex_associator_hom F.toSect G.toSect H.toSect
  have h4 : Sect.IsReindex (F.toSect ◁ (G.tensorToSect H).hom)
      ((Equiv.refl _).prodCongr (Equiv.refl _)) :=
    Sect.IsReindex.tensorHom (Sect.isReindex_id F.toSect) (isReindex_tensorToSect_hom G H)
  have h5 := h3.comp (h4.comp (isReindex_tensorToSect_hom F (G.tensor H)))
  refine Sect.hom_ext ?_
  rw [← Category.assoc, Sect.mat_comp_of_isReindex h2, h5.mat_eq]
  ext p q
  obtain ⟨⟨a, b⟩, k⟩ := q
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, sectHom_mat, toSect_toFun_apply]
  exact intertwiner_associator_hom F G H p ((a, b), k)

/-- The left unitor of sectors is the matrix of the left unitor of `C`. -/
theorem tensorToSect_leftUnitor {c : C} (F : TowerFrame A c) :
    (λ_ F.toSect).hom = (unitToSect A).hom ▷ F.toSect ≫ ((unit A).tensorToSect F).hom ≫
      ((unit A).tensor F).sectHom F (λ_ c).hom := by
  have h1 : Sect.IsReindex ((unitToSect A).hom ▷ F.toSect)
      ((Equiv.refl _).prodCongr (Equiv.refl _)) :=
    Sect.IsReindex.tensorHom (isReindex_unitToSect_hom A) (Sect.isReindex_id F.toSect)
  have h2 := h1.comp (isReindex_tensorToSect_hom (unit A) F)
  refine Sect.hom_ext ?_
  rw [← Category.assoc, Sect.mat_comp_of_isReindex h2]
  ext a q
  obtain ⟨⟨⟩, b⟩ := q
  rw [Matrix.submatrix_apply, sectHom_mat, Sect.leftUnitor_hom_mat, toSect_toFun_apply]
  exact (intertwiner_leftUnitor_hom F a ((), b)).symm

/-- The right unitor of sectors is the matrix of the right unitor of `C`. -/
theorem tensorToSect_rightUnitor {c : C} (F : TowerFrame A c) :
    (ρ_ F.toSect).hom = F.toSect ◁ (unitToSect A).hom ≫ (F.tensorToSect (unit A)).hom ≫
      (F.tensor (unit A)).sectHom F (ρ_ c).hom := by
  have h1 : Sect.IsReindex (F.toSect ◁ (unitToSect A).hom)
      ((Equiv.refl _).prodCongr (Equiv.refl _)) :=
    Sect.IsReindex.tensorHom (Sect.isReindex_id F.toSect) (isReindex_unitToSect_hom A)
  have h2 := h1.comp (isReindex_tensorToSect_hom F (unit A))
  refine Sect.hom_ext ?_
  rw [← Category.assoc, Sect.mat_comp_of_isReindex h2]
  ext a q
  obtain ⟨b, ⟨⟩⟩ := q
  rw [Matrix.submatrix_apply, sectHom_mat, Sect.rightUnitor_hom_mat, toSect_toFun_apply]
  exact (intertwiner_rightUnitor_hom F a (b, ())).symm

end TowerFrame

end TensorCat
