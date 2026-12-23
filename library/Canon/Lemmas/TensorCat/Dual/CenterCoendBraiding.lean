/-
The half-braiding and the counit on the coend of `Z ↦ Z' ⊗ Z`, from its universal property.
-/
import Canon.Lemmas.TensorCat.Dual.CenterCoend
import Canon.Lemmas.Center.HalfBraiding

/-!
# The half-braiding and the counit of the coend of `Z ↦ Z' ⊗ Z`

Let `D` be a cowedge of `Z ↦ Z' ⊗ Z` in a monoidal preadditive category which is additively
presented (`TensorCat.DinaturalCoend.IsAdditivelyPresented`), so that it stays universal after
tensoring with any object. If every object has a right dual and a left dual, the point of `D`
carries a half-braiding and a counit:

* `TensorCat.DinaturalCoend.sigma D U U' : D.pt ⊗ U ⟶ U ⊗ D.pt`, for a right dual `U'` of `U`,
  is the morphism that on the structure morphism of `Z` inserts a coevaluation of `U` and
  applies the structure morphism of `Z ⊗ U` (`iota_whiskerRight_sigma`). It is natural in `U`
  (`sigma_natural`), does not depend on the dual (`sigma_eq`) and is monoidal (`sigma_tensor`).
* `TensorCat.DinaturalCoend.tau D U₀ U : U ⊗ D.pt ⟶ D.pt ⊗ U`, for a left dual `U₀` of `U`, is
  its inverse (`tau_sigma`, `sigma_tau`).
* `TensorCat.DinaturalCoend.exists_centralCoend`: `D` underlies a `TensorCat.CentralCoend`.
* `TensorCat.CentralCoend.ε_β`: the counit of a central coend commutes with the half-braidings
  of the point and of the unit object, so that it is a morphism of the Drinfeld centre.

The computations follow `Canon.Lemmas.Center.HalfBraiding`, where the cowedge is the direct sum
over the simple objects of a split semisimple category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Pivotal CenterInduction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Push

/-- Insert a coevaluation of `U` on the left of `(A' ⊗ Z) ⊗ T` and reassociate. -/
def coendPushRightAux (U U' A' Z T : C) [ExactPairing U U'] :
    (A' ⊗ Z) ⊗ T ⟶ U ⊗ ((U' ⊗ A') ⊗ (Z ⊗ T)) :=
  𝟙 _ ⊗≫ η_ U U' ▷ ((A' ⊗ Z) ⊗ T) ⊗≫ 𝟙 _

/-- `coendPushRight` is the insertion of a coevaluation up to reassociation. -/
theorem coendPushRight_eq (U U' Z' Z : C) [ExactPairing U U'] :
    coendPushRight U U' Z' Z = coendPushRightAux U U' Z' Z U := by
  dsimp only [coendPushRight, coendPushRightAux]
  monoidal

/-- The insertion of a coevaluation on the left is natural in the first object. -/
theorem coendPushRightAux_natural_left (U U' Z T : C) [ExactPairing U U'] {A' B' : C}
    (a : A' ⟶ B') :
    (a ▷ Z) ▷ T ≫ coendPushRightAux U U' B' Z T =
      coendPushRightAux U U' A' Z T ≫ U ◁ ((U' ◁ a) ▷ (Z ⊗ T)) := by
  dsimp only [coendPushRightAux]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((a ▷ Z) ▷ T) ≫ η_ U U' ▷ ((B' ⊗ Z) ⊗ T)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((A' ⊗ Z) ⊗ T) ≫ (U ⊗ U') ◁ ((a ▷ Z) ▷ T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- The insertion of a coevaluation on the left is natural in the second object. -/
theorem coendPushRightAux_natural_right (U U' A' T : C) [ExactPairing U U'] {Z W : C}
    (b : Z ⟶ W) :
    (A' ◁ b) ▷ T ≫ coendPushRightAux U U' A' W T =
      coendPushRightAux U U' A' Z T ≫ U ◁ ((U' ⊗ A') ◁ (b ▷ T)) := by
  dsimp only [coendPushRightAux]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((A' ◁ b) ▷ T) ≫ η_ U U' ▷ ((A' ⊗ W) ⊗ T)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((A' ⊗ Z) ⊗ T) ≫ (U ⊗ U') ◁ ((A' ◁ b) ▷ T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- The insertion of a coevaluation on the left is natural in the last object. -/
theorem coendPushRightAux_natural_last (U U' A' Z : C) [ExactPairing U U'] {T T₂ : C}
    (g : T ⟶ T₂) :
    (A' ⊗ Z) ◁ g ≫ coendPushRightAux U U' A' Z T₂ =
      coendPushRightAux U U' A' Z T ≫ U ◁ ((U' ⊗ A') ◁ (Z ◁ g)) := by
  dsimp only [coendPushRightAux]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((A' ⊗ Z) ◁ g) ≫ η_ U U' ▷ ((A' ⊗ Z) ⊗ T₂)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((A' ⊗ Z) ⊗ T) ≫ (U ⊗ U') ◁ ((A' ⊗ Z) ◁ g)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- The insertion of a coevaluation is compatible with a morphism `g : U ⟶ W` of the inserted
object and its mate. -/
theorem coendPushRightAux_mate (U U' W W' A' Z T : C) [ExactPairing U U'] [ExactPairing W W']
    (g : U ⟶ W) :
    coendPushRightAux W W' A' Z T ≫ W ◁ ((rightMate U U' W W' g ▷ A') ▷ (Z ⊗ T)) =
      coendPushRightAux U U' A' Z T ≫ g ▷ ((U' ⊗ A') ⊗ (Z ⊗ T)) := by
  dsimp only [coendPushRightAux]
  calc
    _ = 𝟙 _ ⊗≫ (η_ W W' ≫ W ◁ rightMate U U' W W' g) ▷ ((A' ⊗ Z) ⊗ T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [coevaluation_rightMate]; monoidal

/-- The insertion of a coevaluation of a tensor product `U ⊗ W`, with the tensor pairing, is
the composite of the insertions for `U` and for `W`. -/
theorem coendPushRightAux_tensor (U U' W W' A' Z : C) [ExactPairing U U'] [ExactPairing W W'] :
    coendPushRightAux (U ⊗ W) (W' ⊗ U') A' Z (U ⊗ W) ≫
        (U ⊗ W) ◁ ((α_ W' U' A').hom ▷ (Z ⊗ (U ⊗ W)) ≫ (W' ⊗ (U' ⊗ A')) ◁ (α_ Z U W).inv) =
      (α_ (A' ⊗ Z) U W).inv ≫ coendPushRightAux U U' A' Z U ▷ W ≫
        (α_ U ((U' ⊗ A') ⊗ (Z ⊗ U)) W).hom ≫ U ◁ coendPushRightAux W W' (U' ⊗ A') (Z ⊗ U) W ≫
          (α_ U W _).inv := by
  dsimp only [coendPushRightAux]
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- Insert a coevaluation `𝟙 ⟶ U₀ ⊗ U` on the right of `T ⊗ (A' ⊗ Z)` and reassociate. -/
def coendPushLeftAux (U₀ U A' Z T : C) [ExactPairing U₀ U] :
    T ⊗ (A' ⊗ Z) ⟶ ((T ⊗ A') ⊗ (Z ⊗ U₀)) ⊗ U :=
  𝟙 _ ⊗≫ (T ⊗ (A' ⊗ Z)) ◁ η_ U₀ U ⊗≫ 𝟙 _

/-- `coendPushLeft` is the insertion of a coevaluation up to reassociation. -/
theorem coendPushLeft_eq (U₀ U Z' Z : C) [ExactPairing U₀ U] :
    coendPushLeft U₀ U Z' Z = coendPushLeftAux U₀ U Z' Z U := by
  dsimp only [coendPushLeft, coendPushLeftAux]
  monoidal

/-- The insertion of a coevaluation on the right is natural in the first object. -/
theorem coendPushLeftAux_natural_left (U₀ U Z T : C) [ExactPairing U₀ U] {A' B' : C}
    (a : A' ⟶ B') :
    T ◁ (a ▷ Z) ≫ coendPushLeftAux U₀ U B' Z T =
      coendPushLeftAux U₀ U A' Z T ≫ ((T ◁ a) ▷ (Z ⊗ U₀)) ▷ U := by
  dsimp only [coendPushLeftAux]
  calc
    _ = 𝟙 _ ⊗≫ ((T ◁ (a ▷ Z)) ▷ 𝟙_ C ≫ (T ⊗ (B' ⊗ Z)) ◁ η_ U₀ U) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ (A' ⊗ Z)) ◁ η_ U₀ U ≫ (T ◁ (a ▷ Z)) ▷ (U₀ ⊗ U)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- The insertion of a coevaluation on the right is natural in the second object. -/
theorem coendPushLeftAux_natural_right (U₀ U A' T : C) [ExactPairing U₀ U] {Z W : C}
    (b : Z ⟶ W) :
    T ◁ (A' ◁ b) ≫ coendPushLeftAux U₀ U A' W T =
      coendPushLeftAux U₀ U A' Z T ≫ ((T ⊗ A') ◁ (b ▷ U₀)) ▷ U := by
  dsimp only [coendPushLeftAux]
  calc
    _ = 𝟙 _ ⊗≫ ((T ◁ (A' ◁ b)) ▷ 𝟙_ C ≫ (T ⊗ (A' ⊗ W)) ◁ η_ U₀ U) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ (A' ⊗ Z)) ◁ η_ U₀ U ≫ (T ◁ (A' ◁ b)) ▷ (U₀ ⊗ U)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Inserting a coevaluation on the right and then one on the left, in the other order. -/
theorem coendPushLeftAux_pushRightAux (U₀ U U' A' Z : C) [ExactPairing U₀ U]
    [ExactPairing U U'] :
    coendPushLeftAux U₀ U A' Z U ≫ coendPushRightAux U U' (U ⊗ A') (Z ⊗ U₀) U =
      (𝟙 _ ⊗≫ η_ U U' ▷ (U ⊗ (A' ⊗ Z)) ⊗≫ 𝟙 _ :
          U ⊗ (A' ⊗ Z) ⟶ U ⊗ ((U' ⊗ (U ⊗ A')) ⊗ Z)) ≫
        U ◁ ((U' ⊗ (U ⊗ A')) ◁
          (𝟙 _ ⊗≫ Z ◁ η_ U₀ U ⊗≫ 𝟙 _ : Z ⟶ (Z ⊗ U₀) ⊗ U)) := by
  dsimp only [coendPushLeftAux, coendPushRightAux]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((U ⊗ (A' ⊗ Z)) ◁ η_ U₀ U) ≫
          η_ U U' ▷ ((U ⊗ (A' ⊗ Z)) ⊗ (U₀ ⊗ U))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((U ⊗ (A' ⊗ Z)) ⊗ 𝟙_ C) ≫
          (U ⊗ U') ◁ ((U ⊗ (A' ⊗ Z)) ◁ η_ U₀ U)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Inserting a coevaluation on the left and then one on the right, in the other order. -/
theorem coendPushRightAux_pushLeftAux (U₀ U U' A' Z : C) [ExactPairing U₀ U]
    [ExactPairing U U'] :
    coendPushRightAux U U' A' Z U ≫ coendPushLeftAux U₀ U (U' ⊗ A') (Z ⊗ U) U =
      (𝟙 _ ⊗≫ ((A' ⊗ Z) ⊗ U) ◁ η_ U₀ U ⊗≫ 𝟙 _ :
          (A' ⊗ Z) ⊗ U ⟶ (A' ⊗ ((Z ⊗ U) ⊗ U₀)) ⊗ U) ≫
        ((𝟙 _ ⊗≫ η_ U U' ▷ A' ⊗≫ 𝟙 _ : A' ⟶ U ⊗ (U' ⊗ A')) ▷ ((Z ⊗ U) ⊗ U₀)) ▷ U := by
  dsimp only [coendPushLeftAux, coendPushRightAux]
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ (((A' ⊗ Z) ⊗ U) ⊗ 𝟙_ C) ≫
          (U ⊗ U') ◁ (((A' ⊗ Z) ⊗ U) ◁ η_ U₀ U)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (((A' ⊗ Z) ⊗ U) ◁ η_ U₀ U) ≫
          η_ U U' ▷ (((A' ⊗ Z) ⊗ U) ⊗ (U₀ ⊗ U))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- A zigzag: inserting a coevaluation of `(U, U')` and evaluating it again is the identity. -/
theorem coend_zigzag_left (U U' A' Z : C) [ExactPairing U U'] :
    (𝟙 _ ⊗≫ η_ U U' ▷ (U ⊗ (A' ⊗ Z)) ⊗≫ 𝟙 _ :
          U ⊗ (A' ⊗ Z) ⟶ U ⊗ ((U' ⊗ (U ⊗ A')) ⊗ Z)) ≫
        U ◁ ((𝟙 _ ⊗≫ ε_ U U' ▷ A' ⊗≫ 𝟙 _ : U' ⊗ (U ⊗ A') ⟶ A') ▷ Z) = 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ▷ (A' ⊗ Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A zigzag: inserting a coevaluation of `(U₀, U)` and evaluating it again is the identity. -/
theorem coend_zigzag_right (U₀ U A' Z : C) [ExactPairing U₀ U] :
    (𝟙 _ ⊗≫ ((A' ⊗ Z) ⊗ U) ◁ η_ U₀ U ⊗≫ 𝟙 _ :
          (A' ⊗ Z) ⊗ U ⟶ (A' ⊗ ((Z ⊗ U) ⊗ U₀)) ⊗ U) ≫
        (A' ◁ (𝟙 _ ⊗≫ Z ◁ ε_ U₀ U ⊗≫ 𝟙 _ : (Z ⊗ U) ⊗ U₀ ⟶ Z)) ▷ U = 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ Z) ◁ (U ◁ η_ U₀ U ⊗≫ ε_ U₀ U ▷ U) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Push


namespace DinaturalCoend

section Braiding

variable (D : DinaturalCoend C)

/-- The component on `Z' ⊗ Z` of the half-braiding with `U`: insert a coevaluation of `U` and
apply the structure morphism of `Z ⊗ U`. -/
def braidComp (U U' Z Z' : C) [ExactPairing U U'] [ExactPairing Z Z'] :
    (Z' ⊗ Z) ⊗ U ⟶ U ⊗ D.pt :=
  coendPushRight U U' Z' Z ≫ U ◁ D.ι (Z ⊗ U) (U' ⊗ Z')

/-- The components of the half-braiding are dinatural in `Z`. -/
theorem braidComp_dinatural (U U' Z Z' W W' : C) [ExactPairing U U'] [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    (rightMate Z Z' W W' f ▷ Z) ▷ U ≫ D.braidComp U U' Z Z' =
      (W' ◁ f) ▷ U ≫ D.braidComp U U' W W' := by
  rw [braidComp, braidComp, coendPushRight_eq, coendPushRight_eq, ← Category.assoc,
    ← Category.assoc, coendPushRightAux_natural_left, coendPushRightAux_natural_right,
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← rightMate_whiskerRight f U U', D.ι_dinatural]

/-- The half-braiding of the point with an object `U` with right dual `U'`. -/
def sigma (U U' : C) [ExactPairing U U'] : D.pt ⊗ U ⟶ U ⊗ D.pt :=
  D.π ▷ U ≫ D.braidComp U U' D.gen D.gen'

/-- Two morphisms out of `pt ⊗ U` that agree on the structure morphism of `gen` are equal. -/
theorem whiskerRight_hom_ext {U T : C} {f g : D.pt ⊗ U ⟶ T}
    (h : D.ι D.gen D.gen' ▷ U ≫ f = D.ι D.gen D.gen' ▷ U ≫ g) : f = g :=
  D.map_hom_ext (tensorRight U) h

/-- Two morphisms out of `U ⊗ pt` that agree on the structure morphism of `gen` are equal. -/
theorem whiskerLeft_hom_ext {U T : C} {f g : U ⊗ D.pt ⟶ T}
    (h : U ◁ D.ι D.gen D.gen' ≫ f = U ◁ D.ι D.gen D.gen' ≫ g) : f = g :=
  D.map_hom_ext (tensorLeft U) h

/-- The components of the half-braiding are natural in `U`. -/
theorem braidComp_natural (U U' W W' Z Z' : C) [ExactPairing U U'] [ExactPairing W W']
    [ExactPairing Z Z'] (g : U ⟶ W) :
    (Z' ⊗ Z) ◁ g ≫ D.braidComp W W' Z Z' = D.braidComp U U' Z Z' ≫ g ▷ D.pt := by
  rw [braidComp, braidComp, coendPushRight_eq, coendPushRight_eq, ← Category.assoc,
    coendPushRightAux_natural_last, Category.assoc, Category.assoc, whisker_exchange,
    ← Category.assoc (coendPushRightAux U U' Z' Z U),
    ← coendPushRightAux_mate U U' W W' Z' Z U g, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← rightMate_whiskerLeft Z Z' g, D.ι_dinatural]

/-- The structure morphisms of `(Z ⊗ U) ⊗ W` and `Z ⊗ (U ⊗ W)` correspond under the
associators. -/
theorem iota_associator (Z Z' U U' W W' : C) [ExactPairing Z Z'] [ExactPairing U U']
    [ExactPairing W W'] :
    ((α_ W' U' Z').hom ▷ (Z ⊗ (U ⊗ W)) ≫ (W' ⊗ (U' ⊗ Z')) ◁ (α_ Z U W).inv) ≫
        D.ι ((Z ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ Z')) =
      D.ι (Z ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ Z') := by
  have key := D.ι_dinatural ((Z ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ Z')) (Z ⊗ (U ⊗ W))
    ((W' ⊗ U') ⊗ Z') (α_ Z U W).hom
  rw [rightMate_associator_hom] at key
  rw [← whisker_exchange, Category.assoc, key, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The component on `Z' ⊗ Z` of the inverse half-braiding with `U`, for a left dual `U₀` of
`U`: insert a coevaluation `𝟙 ⟶ U₀ ⊗ U` and apply the structure morphism of `Z ⊗ U₀`. -/
def braidInvComp (U₀ U Z Z' : C) [ExactPairing U₀ U] [ExactPairing Z Z'] :
    U ⊗ (Z' ⊗ Z) ⟶ D.pt ⊗ U :=
  coendPushLeft U₀ U Z' Z ≫ D.ι (Z ⊗ U₀) (U ⊗ Z') ▷ U

/-- The components of the inverse half-braiding are dinatural in `Z`. -/
theorem braidInvComp_dinatural (U₀ U Z Z' W W' : C) [ExactPairing U₀ U] [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    U ◁ (rightMate Z Z' W W' f ▷ Z) ≫ D.braidInvComp U₀ U Z Z' =
      U ◁ (W' ◁ f) ≫ D.braidInvComp U₀ U W W' := by
  rw [braidInvComp, braidInvComp, coendPushLeft_eq, coendPushLeft_eq, ← Category.assoc,
    ← Category.assoc, coendPushLeftAux_natural_left, coendPushLeftAux_natural_right,
    Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    ← rightMate_whiskerRight f U₀ U, D.ι_dinatural]

/-- The inverse of the half-braiding of the point with `U`, for a left dual `U₀` of `U`. -/
def tau (U₀ U : C) [ExactPairing U₀ U] : U ⊗ D.pt ⟶ D.pt ⊗ U :=
  U ◁ D.π ≫ D.braidInvComp U₀ U D.gen D.gen'

end Braiding

section Additive

variable [Preadditive C] [MonoidalPreadditive C] (D : DinaturalCoend C)
  (hD : D.IsAdditivelyPresented)

include hD

/-- The half-braiding restricted along a structure morphism. -/
theorem iota_whiskerRight_sigma (U U' Z Z' : C) [ExactPairing U U'] [ExactPairing Z Z'] :
    D.ι Z Z' ▷ U ≫ D.sigma U U' = D.braidComp U U' Z Z' :=
  hD.isUniversalFor (tensorRight U) (U ⊗ D.pt) (fun Z Z' _ => D.braidComp U U' Z Z')
    (fun Z Z' W W' _ _ f => D.braidComp_dinatural U U' Z Z' W W' f) Z Z'

/-- The half-braiding is natural in `U`. -/
theorem sigma_natural (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] (g : U ⟶ W) :
    D.pt ◁ g ≫ D.sigma W W' = D.sigma U U' ≫ g ▷ D.pt := by
  apply D.whiskerRight_hom_ext
  rw [← Category.assoc, ← whisker_exchange, Category.assoc,
    D.iota_whiskerRight_sigma hD W W' D.gen D.gen', ← Category.assoc,
    D.iota_whiskerRight_sigma hD U U' D.gen D.gen',
    D.braidComp_natural U U' W W' D.gen D.gen' g]

/-- The half-braiding with `U` does not depend on the right dual of `U`. -/
theorem sigma_eq (U U' U'' : C) [ExactPairing U U'] [ExactPairing U U''] :
    D.sigma U U' = D.sigma U U'' := by
  have h := D.sigma_natural hD U U' U U'' (𝟙 U)
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The half-braiding is monoidal in `U`, for the tensor pairing on `U ⊗ W`. -/
theorem sigma_tensor (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] :
    D.sigma (U ⊗ W) (W' ⊗ U') =
      (α_ D.pt U W).inv ≫ D.sigma U U' ▷ W ≫ (α_ U D.pt W).hom ≫
        U ◁ D.sigma W W' ≫ (α_ U W D.pt).inv := by
  apply D.whiskerRight_hom_ext
  rw [D.iota_whiskerRight_sigma hD (U ⊗ W) (W' ⊗ U') D.gen D.gen']
  symm
  calc
    _ = 𝟙 _ ⊗≫ (D.ι D.gen D.gen' ▷ U ≫ D.sigma U U') ▷ W ⊗≫
          U ◁ D.sigma W W' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (coendPushRightAux U U' D.gen' D.gen U ≫
          U ◁ D.ι (D.gen ⊗ U) (U' ⊗ D.gen')) ▷ W ⊗≫ U ◁ D.sigma W W' ⊗≫ 𝟙 _ := by
      rw [D.iota_whiskerRight_sigma hD U U' D.gen D.gen', braidComp, coendPushRight_eq]
    _ = 𝟙 _ ⊗≫ coendPushRightAux U U' D.gen' D.gen U ▷ W ⊗≫
          U ◁ (D.ι (D.gen ⊗ U) (U' ⊗ D.gen') ▷ W ≫ D.sigma W W') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ coendPushRightAux U U' D.gen' D.gen U ▷ W ⊗≫
          U ◁ (coendPushRightAux W W' (U' ⊗ D.gen') (D.gen ⊗ U) W ≫
            W ◁ D.ι ((D.gen ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ D.gen'))) ⊗≫ 𝟙 _ := by
      rw [D.iota_whiskerRight_sigma hD W W' (D.gen ⊗ U) (U' ⊗ D.gen'), braidComp,
        coendPushRight_eq]
    _ = ((α_ (D.gen' ⊗ D.gen) U W).inv ≫ coendPushRightAux U U' D.gen' D.gen U ▷ W ≫
          (α_ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) W).hom ≫
            U ◁ coendPushRightAux W W' (U' ⊗ D.gen') (D.gen ⊗ U) W ≫ (α_ U W _).inv) ≫
          (U ⊗ W) ◁ D.ι ((D.gen ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ D.gen')) := by
      monoidal
    _ = _ := by
      rw [← coendPushRightAux_tensor, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        D.iota_associator, braidComp, coendPushRight_eq]

/-- The inverse half-braiding restricted along a structure morphism. -/
theorem whiskerLeft_iota_tau (U₀ U Z Z' : C) [ExactPairing U₀ U] [ExactPairing Z Z'] :
    U ◁ D.ι Z Z' ≫ D.tau U₀ U = D.braidInvComp U₀ U Z Z' :=
  hD.isUniversalFor (tensorLeft U) (D.pt ⊗ U) (fun Z Z' _ => D.braidInvComp U₀ U Z Z')
    (fun Z Z' W W' _ _ f => D.braidInvComp_dinatural U₀ U Z Z' W W' f) Z Z'

/-- `tau` is a right inverse of `sigma`. -/
theorem tau_sigma (U₀ U U' : C) [ExactPairing U₀ U] [ExactPairing U U'] :
    D.tau U₀ U ≫ D.sigma U U' = 𝟙 (U ⊗ D.pt) := by
  apply D.whiskerLeft_hom_ext
  rw [← Category.assoc, D.whiskerLeft_iota_tau hD U₀ U D.gen D.gen', braidInvComp,
    Category.assoc, D.iota_whiskerRight_sigma hD U U' (D.gen ⊗ U₀) (U ⊗ D.gen'), braidComp,
    coendPushLeft_eq, coendPushRight_eq, ← Category.assoc, coendPushLeftAux_pushRightAux,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← D.ι_dinatural D.gen D.gen',
    rightMate_coevaluation, MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
    coend_zigzag_left, Category.id_comp, Category.comp_id]

/-- `tau` is a left inverse of `sigma`. -/
theorem sigma_tau (U₀ U U' : C) [ExactPairing U₀ U] [ExactPairing U U'] :
    D.sigma U U' ≫ D.tau U₀ U = 𝟙 (D.pt ⊗ U) := by
  apply D.whiskerRight_hom_ext
  rw [← Category.assoc, D.iota_whiskerRight_sigma hD U U' D.gen D.gen', braidComp,
    Category.assoc, D.whiskerLeft_iota_tau hD U₀ U (D.gen ⊗ U) (U' ⊗ D.gen'), braidInvComp,
    coendPushRight_eq, coendPushLeft_eq, ← Category.assoc, coendPushRightAux_pushLeftAux,
    Category.assoc, ← comp_whiskerRight, ← rightMate_evaluation' U₀ U U' D.gen D.gen',
    D.ι_dinatural ((D.gen ⊗ U) ⊗ U₀) (U ⊗ (U' ⊗ D.gen')) D.gen D.gen',
    comp_whiskerRight, ← Category.assoc, coend_zigzag_right, Category.id_comp, Category.comp_id]

/-- The half-braiding of the point of an additively presented cowedge, for a choice `R U` of a
right dual and `L U` of a left dual of every object `U`. -/
def halfBraidingOfDuals (R L : C → C) [∀ U, ExactPairing U (R U)]
    [∀ U, ExactPairing (L U) U] : HalfBraiding D.pt where
  β U :=
    { hom := D.sigma U (R U)
      inv := D.tau (L U) U
      hom_inv_id := D.sigma_tau hD (L U) U (R U)
      inv_hom_id := D.tau_sigma hD (L U) U (R U) }
  monoidal U W := by
    change D.sigma (U ⊗ W) (R (U ⊗ W)) = _
    rw [D.sigma_eq hD (U ⊗ W) (R (U ⊗ W)) (R W ⊗ R U), D.sigma_tensor hD U (R U) W (R W)]
  naturality {U W} f := D.sigma_natural hD U (R U) W (R W) f

/-- The point of an additively presented cowedge of `Z ↦ Z' ⊗ Z`, in a category in which every
object has a right and a left dual, carries a half-braiding and a counit. -/
theorem exists_centralCoend (hr : ∀ U : C, ∃ U' : C, Nonempty (ExactPairing U U'))
    (hl : ∀ U : C, ∃ U₀ : C, Nonempty (ExactPairing U₀ U)) :
    ∃ D' : CentralCoend C, D'.toDinaturalCoend = D := by
  choose R hR using hr
  choose L hL using hl
  let _ : ∀ U, ExactPairing U (R U) := fun U => (hR U).some
  let _ : ∀ U, ExactPairing (L U) U := fun U => (hL U).some
  refine ⟨{ toDinaturalCoend := D
            β := D.halfBraidingOfDuals hD R L
            ι_β := ?_
            ε := D.π ≫ ε_ D.gen D.gen'
            ι_ε := ?_ }, rfl⟩
  · intro U U' Z Z' _ _
    change D.ι Z Z' ▷ U ≫ D.sigma U (R U) = _
    rw [D.sigma_eq hD U (R U) U', D.iota_whiskerRight_sigma hD U U' Z Z', braidComp]
  · intro Z Z' _
    exact hD.isUniversalFor (𝟭 C) (𝟙_ C) (fun Z Z' _ => ε_ Z Z')
      (fun Z Z' W W' _ _ f => rightMate_evaluation Z Z' W W' f) Z Z'

end Additive

end DinaturalCoend

/-- The counit of a central coend is compatible with the half-braiding: it is a morphism of the
Drinfeld centre to the unit object, on every object `U` with a right dual. -/
theorem CentralCoend.ε_β (D : CentralCoend C) (U U' : C) [ExactPairing U U'] :
    D.ε ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = (D.β.β U).hom ≫ U ◁ D.ε := by
  apply D.toDinaturalCoend.whiskerRight_hom_ext
  rw [← Category.assoc, ← comp_whiskerRight, D.ι_ε, D.ι_β_assoc U U' D.gen D.gen',
    ← MonoidalCategory.whiskerLeft_comp, D.ι_ε, coendPushRight_eq, coendPushRightAux,
    ExactPairing.tensor_evaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ (D.gen' ⊗ D.gen) ≫ (U ⊗ U') ◁ ε_ D.gen D.gen') ▷ U ⊗≫
          U ◁ ε_ U U' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ε_ D.gen D.gen' ≫ η_ U U' ▷ 𝟙_ C) ▷ U ⊗≫ U ◁ ε_ U U' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = ε_ D.gen D.gen' ▷ U ⊗≫ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end TensorCat
