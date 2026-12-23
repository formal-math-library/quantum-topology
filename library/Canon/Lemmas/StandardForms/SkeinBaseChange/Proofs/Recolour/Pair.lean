/-
The category of pairs of colours joined by maps whose composites are scalars.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.MapColours

/-!
# Pairs of colours

To compare a ribbon graph with the same graph in other colours both colourings are carried by one
graph whose colours are pairs: two objects, morphisms in both directions whose two composites are
one scalar, and a list of booleans that remembers signs. A morphism of pairs is a pair of morphisms
with a scalar, and the two projections carry tensor products and duals to themselves. The
geometry of ribbon graphs asks nothing more of a category of colours.

## Main definitions

* `StandardForms.SkeinBaseChange.ColourPair C k`: pairs of colours.
* `StandardForms.SkeinBaseChange.ColourPair.fst`, `snd`: the two projections.
* `StandardForms.SkeinBaseChange.IsScaled`: the second morphism is the first, conjugated, up to
  the scalar.
* `StandardForms.SkeinBaseChange.IsAllUp`: all remembered signs of the two ends are positive.
-/

open CategoryTheory MonoidalCategory

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

variable (C : Type u) [Category.{v} C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]

/-- Two objects, morphisms in both directions with the composite `scalar • 𝟙` either way, and a
list of signs. -/
structure ColourPair where
  /-- The first colour. -/
  left : C
  /-- The second colour. -/
  right : C
  /-- The morphism from the first colour to the second. -/
  fwd : left ⟶ right
  /-- The morphism from the second colour to the first. -/
  bwd : right ⟶ left
  /-- The composites of the two morphisms. -/
  scalar : k
  /-- The signs. -/
  signs : List Bool
  fwd_bwd : fwd ≫ bwd = scalar • 𝟙 left
  bwd_fwd : bwd ≫ fwd = scalar • 𝟙 right

namespace ColourPair

variable {C k}

/-- A morphism of pairs of colours: two morphisms and a scalar. -/
@[ext]
structure Hom (P Q : ColourPair C k) where
  /-- The morphism of the first colours. -/
  left : P.left ⟶ Q.left
  /-- The morphism of the second colours. -/
  right : P.right ⟶ Q.right
  /-- The scalar. -/
  weight : k

/-- Pairs of colours form a category, componentwise. -/
instance instCategory : Category (ColourPair C k) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, 1⟩
  comp f g := ⟨f.left ≫ g.left, f.right ≫ g.right, f.weight * g.weight⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (one_mul _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (mul_one _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (mul_assoc _ _ _)

/-- Morphisms of pairs are equal when their three components are. -/
@[ext]
theorem hom_ext {P Q : ColourPair C k} {f g : P ⟶ Q} (h₁ : f.left = g.left)
    (h₂ : f.right = g.right) (h₃ : f.weight = g.weight) : f = g :=
  Hom.ext h₁ h₂ h₃

/-- The first component of a composite. -/
@[simp] theorem comp_left {P Q R : ColourPair C k} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).left = f.left ≫ g.left := rfl

/-- The second component of a composite. -/
@[simp] theorem comp_right {P Q R : ColourPair C k} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).right = f.right ≫ g.right := rfl

/-- The scalar of a composite. -/
@[simp] theorem comp_weight {P Q R : ColourPair C k} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).weight = f.weight * g.weight := rfl

/-- The first component of an identity. -/
@[simp] theorem id_left (P : ColourPair C k) : (𝟙 P : P ⟶ P).left = 𝟙 P.left := rfl

/-- The second component of an identity. -/
@[simp] theorem id_right (P : ColourPair C k) : (𝟙 P : P ⟶ P).right = 𝟙 P.right := rfl

/-- The scalar of an identity. -/
@[simp] theorem id_weight (P : ColourPair C k) : (𝟙 P : P ⟶ P).weight = 1 := rfl

/-- An isomorphism of pairs from isomorphisms of both colours. -/
@[simps]
def isoMk {P Q : ColourPair C k} (e : P.left ≅ Q.left) (e' : P.right ≅ Q.right) : P ≅ Q where
  hom := ⟨e.hom, e'.hom, 1⟩
  inv := ⟨e.inv, e'.inv, 1⟩
  hom_inv_id := hom_ext e.hom_inv_id e'.hom_inv_id (one_mul _)
  inv_hom_id := hom_ext e.inv_hom_id e'.inv_hom_id (one_mul _)

variable (C k) in
/-- The first projection. -/
@[simps]
def fst : ColourPair C k ⥤ C where
  obj P := P.left
  map f := f.left

variable (C k) in
/-- The second projection. -/
@[simps]
def snd : ColourPair C k ⥤ C where
  obj P := P.right
  map f := f.right

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The tensor product of scalar multiples of identities is the product of the scalars times the
identity. -/
theorem smul_id_tensor (a b : k) (X Y : C) :
    (a • 𝟙 X) ⊗ₘ (b • 𝟙 Y) = (a * b) • 𝟙 (X ⊗ Y) := by
  simp [MonoidalCategory.tensorHom_def, Linear.comp_smul, smul_smul, mul_comm]

/-- Pairs of colours with the componentwise tensor product. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (ColourPair C k) where
  tensorObj P Q :=
    { left := P.left ⊗ Q.left
      right := P.right ⊗ Q.right
      fwd := P.fwd ⊗ₘ Q.fwd
      bwd := P.bwd ⊗ₘ Q.bwd
      scalar := P.scalar * Q.scalar
      signs := P.signs ++ Q.signs
      fwd_bwd := by rw [tensorHom_comp_tensorHom, P.fwd_bwd, Q.fwd_bwd, smul_id_tensor]
      bwd_fwd := by rw [tensorHom_comp_tensorHom, P.bwd_fwd, Q.bwd_fwd, smul_id_tensor] }
  whiskerLeft P _ _ f := ⟨P.left ◁ f.left, P.right ◁ f.right, f.weight⟩
  whiskerRight f P := ⟨f.left ▷ P.left, f.right ▷ P.right, f.weight⟩
  tensorHom f g := ⟨f.left ⊗ₘ g.left, f.right ⊗ₘ g.right, f.weight * g.weight⟩
  tensorUnit :=
    { left := 𝟙_ C
      right := 𝟙_ C
      fwd := 𝟙 _
      bwd := 𝟙 _
      scalar := 1
      signs := []
      fwd_bwd := by simp
      bwd_fwd := by simp }
  associator P Q R := isoMk (α_ _ _ _) (α_ _ _ _)
  leftUnitor P := isoMk (λ_ _) (λ_ _)
  rightUnitor P := isoMk (ρ_ _) (ρ_ _)

/-- Pairs of colours form a monoidal category. -/
instance instMonoidalCategory : MonoidalCategory (ColourPair C k) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun P Q => hom_ext (id_tensorHom_id _ _) (id_tensorHom_id _ _) (one_mul _))
    (id_tensorHom := fun P _ _ f =>
      hom_ext (id_tensorHom _ _) (id_tensorHom _ _) (one_mul _))
    (tensorHom_id := fun f P => hom_ext (tensorHom_id _ _) (tensorHom_id _ _) (mul_one _))
    (tensorHom_comp_tensorHom := fun f g h i =>
      hom_ext (tensorHom_comp_tensorHom _ _ _ _) (tensorHom_comp_tensorHom _ _ _ _)
        (mul_mul_mul_comm _ _ _ _))
    (associator_naturality := fun f g h =>
      hom_ext (associator_naturality _ _ _) (associator_naturality _ _ _)
        (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator,
          mul_assoc]))
    (leftUnitor_naturality := fun f => hom_ext
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.leftUnitor,
        MonoidalCategoryStruct.tensorUnit])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.leftUnitor,
        MonoidalCategoryStruct.tensorUnit])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.leftUnitor]))
    (rightUnitor_naturality := fun f => hom_ext
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.rightUnitor,
        MonoidalCategoryStruct.tensorUnit])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.rightUnitor,
        MonoidalCategoryStruct.tensorUnit])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.rightUnitor]))
    (pentagon := fun P Q R S => hom_ext
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator,
        MonoidalCategoryStruct.tensorObj])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator,
        MonoidalCategoryStruct.tensorObj])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator]))
    (triangle := fun P Q => hom_ext
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator,
        MonoidalCategoryStruct.leftUnitor, MonoidalCategoryStruct.rightUnitor,
        MonoidalCategoryStruct.tensorUnit, MonoidalCategoryStruct.tensorObj])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator,
        MonoidalCategoryStruct.leftUnitor, MonoidalCategoryStruct.rightUnitor,
        MonoidalCategoryStruct.tensorUnit, MonoidalCategoryStruct.tensorObj])
      (by simp [isoMk, MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator,
        MonoidalCategoryStruct.leftUnitor, MonoidalCategoryStruct.rightUnitor]))

variable [RightRigidCategory C]

/-- The dual of a pair: the duals of both colours, joined by the mates. -/
def dual (P : ColourPair C k) : ColourPair C k where
  left := P.leftᘁ
  right := P.rightᘁ
  fwd := P.bwdᘁ
  bwd := P.fwdᘁ
  scalar := P.scalar
  signs := (P.signs.map not).reverse
  fwd_bwd := by
    rw [← comp_rightAdjointMate, P.fwd_bwd, rightAdjointMate_smul, rightAdjointMate_id]
  bwd_fwd := by
    rw [← comp_rightAdjointMate, P.bwd_fwd, rightAdjointMate_smul, rightAdjointMate_id]

/-- Every pair has its dual as a right dual, with both dualities and the scalar `1`. -/
instance instRightRigidCategory : RightRigidCategory (ColourPair C k) where
  rightDual P :=
    { rightDual := P.dual
      exact :=
        { coevaluation' := ⟨η_ P.left P.leftᘁ, η_ P.right P.rightᘁ, 1⟩
          evaluation' := ⟨ε_ P.left P.leftᘁ, ε_ P.right P.rightᘁ, 1⟩
          coevaluation_evaluation' := hom_ext
            (ExactPairing.coevaluation_evaluation P.left P.leftᘁ)
            (ExactPairing.coevaluation_evaluation P.right P.rightᘁ)
            (show (1 : k) * (1 * 1) = 1 * 1 by simp)
          evaluation_coevaluation' := hom_ext
            (ExactPairing.evaluation_coevaluation P.left P.leftᘁ)
            (ExactPairing.evaluation_coevaluation P.right P.rightᘁ)
            (show (1 : k) * (1 * 1) = 1 * 1 by simp) } }

/-- The first projection carries tensor products, the unit and duals to themselves. -/
theorem isStrictOnObjects_fst :
    LatticeConjectures.Skein.IsStrictOnObjects (fst C k) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The second projection carries tensor products, the unit and duals to themselves. -/
theorem isStrictOnObjects_snd :
    LatticeConjectures.Skein.IsStrictOnObjects (snd C k) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- A morphism of pairs is scaled: the first morphism, carried to the second colours by the maps
of the two pairs, is the second times the scalar. -/
def IsScaled (φ : Arrow (ColourPair C k)) : Prop :=
  φ.left.bwd ≫ φ.hom.left ≫ φ.right.fwd = φ.hom.weight • φ.hom.right

/-- All signs of the source and of the target of a morphism of pairs are positive. -/
def IsAllUp (φ : Arrow (ColourPair C k)) : Prop :=
  (∀ b ∈ φ.left.signs, b = true) ∧ ∀ b ∈ φ.right.signs, b = true

end ColourPair

end StandardForms.SkeinBaseChange

end
