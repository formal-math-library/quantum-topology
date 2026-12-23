import Canon.Lemmas.CategoryTheory.MatRetract
import Canon.Lemmas.Published5.StringNet.CircleTube
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.TubeNetIso

/-!
# Objects over boundary values on the circle

Every object of the completed category of boundary values on the circle is the image of an
idempotent string net on one boundary value.

## Main results

* `Published5.StringNet.annulusHom`: the string nets without a strand around the annulus.
* `Published5.StringNet.exists_sum`: boundary values on the circle have direct sums.
* `Published5.StringNet.exists_retract`: objects of the completion as images of idempotents.
-/

open CategoryTheory MonoidalCategory Autonomous Limits TensorCat Idempotents

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {U V W : CircleValue C}

/-- The string net on the annulus of a morphism from the product of the colours above to the product
of those below. -/
noncomputable def annulusHom
    (f : listObj (fun X => X) V.colours ⟶ listObj (fun X => X) W.colours) :
    CircleCat.obj k V ⟶ CircleCat.obj k W :=
  (cutAnnulus k (isUnitCentral_of_isFusion k C) V W).symm (Tube.ofHom k f)

theorem annulusHom_id : annulusHom k (𝟙 (listObj (fun X => X) V.colours)) = 𝟙 _ := by
  refine (LinearEquiv.symm_apply_eq _).2 ((Tube.ofHom_id k _).trans ?_)
  exact (cutEquiv_identityGraph k _ _).symm

theorem annulusHom_comp (f : listObj (fun X => X) U.colours ⟶ listObj (fun X => X) V.colours)
    (g : listObj (fun X => X) V.colours ⟶ listObj (fun X => X) W.colours) :
    annulusHom k f ≫ annulusHom k g = annulusHom k (f ≫ g) := by
  refine ((LinearEquiv.symm_apply_eq _).2 ?_).symm
  refine Eq.trans ?_ (cutAnnulus_stackSpace k _ _ _).symm
  exact ((congrArg₂ (fun x y => Tube.comp k _ _ _ x y) (LinearEquiv.apply_symm_apply _ _)
    (LinearEquiv.apply_symm_apply _ _)).trans (Tube.ofHom_comp k f g)).symm

theorem annulusHom_zero : annulusHom k (V := V) (W := W) 0 = 0 := by
  have h : Tube.ofHom k
      (0 : listObj (fun X => X) V.colours ⟶ listObj (fun X => X) W.colours) = 0 := by
    simp [Tube.ofHom]
  exact (congrArg _ h).trans (map_zero (cutAnnulus k _ V W).symm)

/-- Boundary values on the circle have direct sums. -/
theorem exists_sum {ι : Type} [Fintype ι] (V : ι → CircleValue C) : ∃ (W : CircleValue C)
    (i : ∀ j, CircleCat.obj k (V j) ⟶ CircleCat.obj k W)
    (r : ∀ j, CircleCat.obj k W ⟶ CircleCat.obj k (V j)),
    (∀ j, i j ≫ r j = 𝟙 _) ∧ ∀ j j', j ≠ j' → i j ≫ r j' = 0 := by
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  let F : ι → C := fun j => listObj (fun X => X) (V j).colours
  refine ⟨⟨[(0, ⨁ F)], List.pairwise_singleton _ _, by norm_num⟩,
    fun j => annulusHom k (biproduct.ι F j ≫ (ρ_ _).inv),
    fun j => annulusHom k ((ρ_ _).hom ≫ biproduct.π F j), fun j => ?_, fun j j' h => ?_⟩
  · refine (annulusHom_comp k _ _).trans ((congrArg _ ?_).trans (annulusHom_id k))
    exact (Category.assoc ..).trans ((congrArg _ (Iso.inv_hom_id_assoc ..)).trans
      (biproduct.ι_π_self F j))
  · refine (annulusHom_comp k _ _).trans ((congrArg _ ?_).trans (annulusHom_zero k))
    exact (Category.assoc ..).trans ((congrArg _ (Iso.inv_hom_id_assoc ..)).trans
      (biproduct.ι_π_ne F h))

variable (C) in
/-- The boundary values on the circle as objects of the completion. -/
noncomputable abbrev circleEmbedding : CircleCat k C ⥤ Karoubi (Mat_ (CircleCat k C)) :=
  Mat_.embedding _ ⋙ toKaroubi _

/-- **Every object of the completion** is the image of an idempotent string net. -/
theorem exists_retract (Y : Karoubi (Mat_ (CircleCat k C))) : ∃ (W : CircleValue C)
    (i : Y ⟶ (circleEmbedding k C).obj (CircleCat.obj k W))
    (r : (circleEmbedding k C).obj (CircleCat.obj k W) ⟶ Y), i ≫ r = 𝟙 Y :=
  Karoubi.exists_retract_of_sums (D := CircleCat k C) (fun _ _ V => exists_sum k V) Y

end Published5.StringNet
