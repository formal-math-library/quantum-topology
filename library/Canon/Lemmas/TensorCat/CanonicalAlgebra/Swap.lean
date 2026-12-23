import Canon.Lemmas.TensorCat.CanonicalAlgebra.Kleisli
import Canon.Lemmas.TensorCat.FreeMod.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The two embeddings of `B` become isomorphic over the coend

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Kleisli`, let
`L = ⨁ᵢ E (X' i, X i)`.  For an object `b` of `B` the free `L`-modules on `E (𝟙, b)` and on
`E (b, 𝟙)` are isomorphic:

* `toFst b b' : E (𝟙, b) ⟶ E (b, 𝟙) ⊗ L`, for a right dual `b'` of `b`, is given by the
  coevaluation `𝟙 ⟶ b ⊗ b'` and the canonical morphism of `b`;
* `toSnd Z b : E (b, 𝟙) ⟶ E (𝟙, b) ⊗ L`, for a left dual `Z` of `b`, is given by the
  coevaluation `𝟙 ⟶ Z ⊗ b` followed by the inverse braiding, and the canonical morphism of `Z`;
* `toSnd_comp_toFst`, `toFst_comp_toSnd`: they are inverse to each other as morphisms of free
  modules;
* `emap_comp_toFst`: `toFst` is natural in `b`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

section Mate

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- For the tensor pairing of `(Z, b)` and `(b, b')`, the mate of the coevaluation of `(Z, b)`
is the evaluation of `(b, b')`. -/
theorem rightMate_coevaluation (Z b b' : C) [ExactPairing Z b] [ExactPairing b b'] :
    rightMate (𝟙_ C) (𝟙_ C) (Z ⊗ b) (b' ⊗ b) (η_ Z b) = ε_ b b' := by
  symm
  apply CenterInduction.eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation]
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [hη]
  calc
    _ = η_ Z b ⊗≫ Z ◁ (η_ b b' ▷ b ⊗≫ b ◁ ε_ b b') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- For the tensor pairing of `(b, b')` and `(Z, b)`, the mate of the evaluation of `(Z, b)` is
the coevaluation of `(b, b')`. -/
theorem rightMate_evaluation' (Z b b' : C) [ExactPairing Z b] [ExactPairing b b'] :
    rightMate (b ⊗ Z) (b ⊗ b') (𝟙_ C) (𝟙_ C) (ε_ Z b) = η_ b b' := by
  symm
  apply CenterInduction.eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation]
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [hη]
  symm
  calc
    _ = η_ b b' ⊗≫ (b ◁ η_ Z b ⊗≫ ε_ Z b ▷ b) ▷ b' ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

end Mate

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]

variable (E) in
/-- The morphism `E (𝟙, b) ⟶ E (b, 𝟙) ⊗ L` of free modules over the coend `L`, for an object
`b` with a right dual `b'`: the coevaluation `𝟙 ⟶ b ⊗ b'` in the first variable, and the
canonical morphism `E (b', b) ⟶ L`. -/
noncomputable def toFst (h : CenterInduction.IsSplitSemisimple k X) (b b' : B)
    [ExactPairing b b'] : E.obj (𝟙_ B, b) ⟶ E.obj (b, 𝟙_ B) ⊗ coendObj E X X' :=
  kl E X' h b b' (η_ b b') (λ_ b).inv

variable (E) in
/-- The morphism `E (b, 𝟙) ⟶ E (𝟙, b) ⊗ L` of free modules over the coend `L`, for an object
`b` with a left dual `Z`: the coevaluation `𝟙 ⟶ Z ⊗ b` followed by the inverse braiding
`Z ⊗ b ⟶ b ⊗ Z` in the second variable, and the canonical morphism `E (b, Z) ⟶ L`. -/
noncomputable def toSnd (h : CenterInduction.IsSplitSemisimple k X) (Z b : B)
    [ExactPairing Z b] : E.obj (b, 𝟙_ B) ⟶ E.obj (𝟙_ B, b) ⊗ coendObj E X X' :=
  kl E X' h Z b (λ_ b).inv (η_ Z b ≫ (β_ b Z).inv)

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
include hE

/-- `toSnd` followed by `toFst`, as morphisms of free modules over the coend, is the unit of
the free module on `E (b, 𝟙)`. -/
theorem toSnd_comp_toFst (Z b b' : B) [ExactPairing Z b] [ExactPairing b b'] :
    toSnd E X' h Z b ≫ toFst E X' h b b' ▷ coendObj E X X' ≫
        (α_ (E.obj (b, 𝟙_ B)) (coendObj E X X') (coendObj E X X')).hom ≫
        E.obj (b, 𝟙_ B) ◁ mul E X' h =
      (ρ_ (E.obj (b, 𝟙_ B))).inv ≫ E.obj (b, 𝟙_ B) ◁ one E X' h := by
  have hg : (η_ Z b ≫ (β_ b Z).inv) ≫ (λ_ b).inv ▷ Z ≫ (α_ (𝟙_ B) b Z).hom ≫
      𝟙_ B ◁ (β_ b Z).hom = (ρ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ η_ Z b := by
    have e1 : (λ_ b).inv ▷ Z ≫ (α_ (𝟙_ B) b Z).hom = (λ_ (b ⊗ Z)).inv := by monoidal
    rw [Category.assoc, reassoc_of% e1, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc,
      leftUnitor_inv_naturality, unitors_inv_equal]
  have ha : ((λ_ b).inv ≫ η_ b b' ▷ b ≫ (α_ b b' b).hom) ≫
      b ◁ rightMate (𝟙_ B) (𝟙_ B) (Z ⊗ b) (b' ⊗ b) (η_ Z b) = (ρ_ b).inv := by
    rw [rightMate_coevaluation, Category.assoc, Category.assoc,
      ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc]
  rw [toSnd, toFst, kl_comp X' hE h, hg,
    ← kl_dinatural X' hE h (𝟙_ B) (𝟙_ B) (Z ⊗ b) (b' ⊗ b) (η_ Z b), ha, kl_unit]

/-- `toFst` followed by `toSnd`, as morphisms of free modules over the coend, is the unit of
the free module on `E (𝟙, b)`. -/
theorem toFst_comp_toSnd (Z b b' : B) [ExactPairing Z b] [ExactPairing b b'] :
    toFst E X' h b b' ≫ toSnd E X' h Z b ▷ coendObj E X X' ≫
        (α_ (E.obj (𝟙_ B, b)) (coendObj E X X') (coendObj E X X')).hom ≫
        E.obj (𝟙_ B, b) ◁ mul E X' h =
      (ρ_ (E.obj (𝟙_ B, b))).inv ≫ E.obj (𝟙_ B, b) ◁ one E X' h := by
  have ha : η_ b b' ≫ (λ_ b).inv ▷ b' ≫ (α_ (𝟙_ B) b b').hom =
      (ρ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ rightMate (b ⊗ Z) (b ⊗ b') (𝟙_ B) (𝟙_ B) (ε_ Z b) := by
    have e1 : (λ_ b).inv ▷ b' ≫ (α_ (𝟙_ B) b b').hom = (λ_ (b ⊗ b')).inv := by monoidal
    rw [rightMate_evaluation', e1, leftUnitor_inv_naturality, unitors_inv_equal]
  have hg : ((λ_ b).inv ≫ (η_ Z b ≫ (β_ b Z).inv) ▷ b ≫ (α_ b Z b).hom ≫
      b ◁ (β_ Z b).hom) ≫ b ◁ ε_ Z b = (ρ_ b).inv := by
    have e := @ExactPairing.evaluation_coevaluation B _ _ b Z
      (BraidedCategory.exactPairing_swap Z b)
    have e' : (η_ Z b ≫ (β_ b Z).inv) ▷ b ≫ (α_ b Z b).hom ≫
        b ◁ ((β_ Z b).hom ≫ ε_ Z b) = (λ_ b).hom ≫ (ρ_ b).inv := e
    rw [Category.assoc, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e',
      Iso.inv_hom_id_assoc]
  rw [toSnd, toFst, kl_comp X' hE h, ha,
    kl_dinatural X' hE h (b ⊗ Z) (b ⊗ b') (𝟙_ B) (𝟙_ B) (ε_ Z b), hg, kl_unit]

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] in
/-- `toFst` is natural in `b`. -/
theorem emap_comp_toFst (b₁ b₁' b₂ b₂' : B) [ExactPairing b₁ b₁'] [ExactPairing b₂ b₂']
    (f : b₁ ⟶ b₂) :
    emap E (𝟙 (𝟙_ B)) f ≫ toFst E X' h b₂ b₂' =
      toFst E X' h b₁ b₁' ≫ emap E f (𝟙 (𝟙_ B)) ▷ coendObj E X X' := by
  rw [toFst, toFst, emap_comp_kl, kl_comp_whiskerRight_emap, Category.id_comp,
    ← coevaluation_rightMate b₁ b₁' b₂ b₂' f, kl_dinatural X' hE h, id_whiskerRight,
    Category.comp_id, leftUnitor_inv_naturality]

end CanonicalAlgebra

end TensorCat
