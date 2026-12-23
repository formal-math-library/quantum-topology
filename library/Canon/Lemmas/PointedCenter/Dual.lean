/-
Finite braid group images for a braided fusion category mapping to the centre of a category
whose monoidal opposite is tensor equivalent to a pointed fusion category, and for braided
fusion categories that are Morita equivalent to a pointed fusion category.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.PointedCenter.BraidImage
import Canon.Lemmas.PointedCenter.OfPointed
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.PropertyF.Basic
import Canon.TensorCat.Functor
import Canon.TensorCat.Morita

/-!
# Braided fusion categories mapping to the centre of a dual of a pointed category

Let `C` be a braided fusion category with a braided functor `A` to the centre of a linear
monoidal category `E`, and suppose that the monoidal opposite of `E` is tensor equivalent to a
pointed fusion category `D`. Then `C` has finite braid group images:

* the invertible objects of `D` give a group family that generates every object, which the
  equivalence carries to `E`, so the centre of `E` has finite braid group images;
* the unit object of `E` is not zero, so the functor from `C` to `E` under `A` is faithful,
  and so is `A`;
* a faithful braided functor reflects finiteness of braid group images.

This is the form in which the dual category of a module category enters: `E` is the category
of module endofunctors and `A` sends an object to the action by it.
-/

namespace PointedCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [TensorCat.IsFusion k C]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [Preadditive Eᴹᵒᵖ] [Linear k Eᴹᵒᵖ]
  {D : Type u₃} [Category.{v₃} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [TensorCat.IsFusion k D]

omit [IsAlgClosed k] [MonoidalPreadditive E] [MonoidalLinear k E] [Linear k E] in
/-- The unit object of a category `E` is not zero when the monoidal opposite of `E` is tensor
equivalent to a fusion category. -/
theorem id_unit_ne_zero_of_isTensorEquivalent_mop
    (hzero : ∀ X Y : Eᴹᵒᵖ, (0 : X ⟶ Y).unmop = 0)
    (hDE : TensorCat.IsTensorEquivalent k D Eᴹᵒᵖ) : 𝟙 (𝟙_ E) ≠ 0 := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := hDE
  have h1 : 𝟙 (𝟙_ D) ≠ 0 :=
    TensorCat.id_ne_zero_of_bijective_algebraMap (TensorCat.IsTensor.unit_end (k := k) (C := D))
  intro h0
  apply h1
  have h2 : 𝟙 (𝟙_ Eᴹᵒᵖ) = 0 := by
    apply Quiver.Hom.unmop_inj
    rw [hzero]
    exact h0
  have h3 : F.map (𝟙 (𝟙_ D)) = F.map 0 := by
    rw [F.map_id, F.map_zero]
    calc 𝟙 (F.obj (𝟙_ D)) = Functor.OplaxMonoidal.η F ≫ 𝟙 (𝟙_ Eᴹᵒᵖ) ≫ Functor.LaxMonoidal.ε F := by
          rw [Category.id_comp, Functor.Monoidal.η_ε]
      _ = 0 := by rw [h2, zero_comp, comp_zero]
  exact F.map_injective h3

/-- **Finite braid group images through the centre of a dual of a pointed category.** A
braided fusion category `C` over an algebraically closed field has finite braid group images
when it has a braided functor `A` to the centre of a linear monoidal category `E` whose monoidal
opposite is tensor equivalent to a pointed fusion category `D`. The functor from `C` to `E`
under `A` is assumed additive, and the first three hypotheses say that the linear structure of
the monoidal opposite is that of `E`. -/
theorem hasFiniteBraidGroupImages_of_functor_center
    (hzero : ∀ X Y : Eᴹᵒᵖ, (0 : X ⟶ Y).unmop = 0)
    (hsmul : ∀ (c : k) {X Y : Eᴹᵒᵖ} (f : X ⟶ Y), (c • f).unmop = c • f.unmop)
    (hadd : ∀ {X Y : Eᴹᵒᵖ} (f g : X ⟶ Y), (f + g).unmop = f.unmop + g.unmop)
    (hD : TensorCat.IsPointed D) (hDE : TensorCat.IsTensorEquivalent k D Eᴹᵒᵖ)
    (A : C ⥤ Center E) [A.Braided] [(A ⋙ Center.forget E).Additive] :
    PropertyF.HasFiniteBraidGroupImages C := by
  have hE : 𝟙 (𝟙_ E) ≠ 0 := id_unit_ne_zero_of_isTensorEquivalent_mop hzero hDE
  obtain ⟨G, _, _, P, hP⟩ := exists_groupFamily_of_isPointed k D hD
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := hDE
  have : (A ⋙ Center.forget E).Faithful := TensorCat.faithful_of_isFusion k _ hE
  have : A.Faithful := Functor.Faithful.of_comp A (Center.forget E)
  intro X n
  exact BraidRep.finite_range_rep_of_map A X n
    (finite_range_rep_center_of_functor_mop P hP F hzero hsmul hadd (A.obj X) n)

end PointedCenter

/-!
# Braided fusion categories Morita equivalent to a pointed fusion category

A braided fusion category `C` over an algebraically closed field that is categorically Morita
equivalent to a pointed fusion category `D` has finite braid group images. Indeed, let `M` be
an exact module category over `C` whose dual category, the category of module endofunctors of
`M`, is tensor equivalent to `D` with the opposite tensor product. Acting by an object of `C`
is a module endofunctor of `M`, through the braiding of `C`, and this gives a braided functor
from `C` to the centre of the dual category; the general statement of
`Canon.Lemmas.PointedCenter.Dual` applies to it.
-/

namespace PointedCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [TensorCat.IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [TensorCat.IsFusion k D]

/-- **Finite braid group images from a Morita equivalence with a pointed category.** A braided
fusion category over an algebraically closed field that is categorically Morita equivalent to
a pointed fusion category has finite braid group images. -/
theorem hasFiniteBraidGroupImages_of_isMoritaEquivalent (hD : TensorCat.IsPointed D)
    (h : TensorCat.IsMoritaEquivalent k C D) : PropertyF.HasFiniteBraidGroupImages C := by
  obtain ⟨-, -, M, _, _, _, _, _, hDE⟩ := h
  let _ : RigidCategory C := TensorCat.IsMultitensor.rigidCategory k C
  have : ∀ X : C, PreservesFiniteColimits (actionLeft M X) := fun X =>
    TensorCat.preservesFiniteColimits_actionLeft M X
  exact hasFiniteBraidGroupImages_of_functor_center (E := TensorCat.ModuleEnd k C M)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hD hDE
    (TensorCat.alphaInduction k C M)

end PointedCenter
