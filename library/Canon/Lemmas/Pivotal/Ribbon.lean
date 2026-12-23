/-
The trace, dimension and double-braiding pairing of a braided monoidal category with duals and
a twist, through the trace calculus for two-sided duals.
-/
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.Pivotal.Twist
import Canon.TensorCat.Ribbon

/-!
# Traces in a braided monoidal category with a twist

An automorphism `θ` of the identity functor of a braided monoidal category with right duals
makes every right dual `Xᘁ` a two-sided dual of `X` (`TensorCat.twistedPairing`), and
`TensorCat.ribbonTrace θ` is the right trace of `Canon.Lemmas.Pivotal.Trace` for it. From the
naturality of `θ` alone:

* `TensorCat.ribbonTrace_comm`: the trace is cyclic, across objects;
* `TensorCat.sPairing_symm`, `TensorCat.sPairing_unit_right`: `s_{X,Y} = s_{Y,X}` and
  `s_{X,𝟙} = dim X`;
* additivity, linearity, and additivity of the trace, the dimension and `s` over
  decompositions of the identity.

If `θ` is a twist (`TensorCat.IsTwist`):

* `TensorCat.IsTwist.app_unit`: a twist is the identity on the unit object;
* `TensorCat.IsTwist.trans`, `TensorCat.IsRibbon.trans`, `TensorCat.ribbonTrace_trans`: a twist
  or a ribbon structure composed with a monoidal automorphism of the identity functor, and the
  trace of the composite;
* `TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace`: a trace on `V ⊗ X` is the trace on
  `V` of the partial trace over `X`;
* `TensorCat.ribbonTrace_tensorHom`, `TensorCat.ribbonDim_tensor`: the trace and the dimension
  are multiplicative;
* `TensorCat.sPairing_tensor_comp_ribbonDim`: `s_{V,Y ⊗ Z} · dim V = s_{V,Y} · s_{V,Z}` when
  every endomorphism of `V` is a scalar (EGNO (8.49) for arbitrary `Y`, `Z`).
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The left duality of `X` determined by an automorphism `θ` of the identity functor: the
pairing `(Xᘁ, X)` whose evaluation `X ⊗ Xᘁ ⟶ 𝟙` is `θ_X ⊗ 𝟙`, the braiding, and the evaluation
of the right dual. -/
@[instance_reducible]
def twistedPairing (θ : 𝟭 C ≅ 𝟭 C) (X : C) : ExactPairing Xᘁ X :=
  Pivotal.twistedSwap X Xᘁ (θ.app X)

/-- The evaluation of `Xᘁ` after the Drinfeld morphism is the evaluation of `X` after the
braiding. -/
theorem drinfeldMorphism_whiskerRight_comp_evaluation (X : C) :
    drinfeldMorphism X ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  dsimp only [drinfeldMorphism]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
            𝟙_ C ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫
          ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The trace with respect to `θ` without double duals: the coevaluation of `X`, then
`θ_X ∘ f` on the left factor, the braiding, and the evaluation of `X`. -/
theorem ribbonTrace_eq_braiding_comp_evaluation (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) :
    ribbonTrace θ f =
      η_ X (Xᘁ : C) ≫ (f ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  dsimp only [ribbonTrace, quantumTraceB]
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation]
  simp

/-- The trace with respect to `θ` is the right trace for the two-sided dual `Xᘁ` of `X`, the
second pairing being the one twisted by `θ`. -/
theorem ribbonTrace_eq_rightTrace (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) :
    ribbonTrace θ f = @Pivotal.rightTrace C _ _ X Xᘁ _ (twistedPairing θ X) f := by
  let _ := twistedPairing θ X
  rw [ribbonTrace_eq_braiding_comp_evaluation]
  dsimp only [Pivotal.rightTrace]
  rw [Pivotal.twistedSwap_evaluation]
  simp [Pivotal.swapEvaluation]

/-- For the pairings twisted by a natural automorphism `θ`, the two mates of every morphism
agree. -/
theorem matesAgree_twistedPairing (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    @Pivotal.MatesAgree C _ _ X Xᘁ Y Yᘁ _ (twistedPairing θ X) _ (twistedPairing θ Y) f :=
  Pivotal.matesAgree_twistedSwap X Xᘁ Y Yᘁ (θ.app X) (θ.app Y) f (by
    simpa using (θ.hom.naturality f).symm)

/-- The trace with respect to `θ` is cyclic, across objects: `Tr (g ∘ f) = Tr (f ∘ g)` for
`f : X ⟶ Y` and `g : Y ⟶ X`. -/
theorem ribbonTrace_comm (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    ribbonTrace θ (f ≫ g) = ribbonTrace θ (g ≫ f) := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ Y
  rw [ribbonTrace_eq_rightTrace, ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_cyclic X Xᘁ Y Yᘁ f (matesAgree_twistedPairing θ f) g

/-- The trace with respect to `θ` is invariant under conjugation by an isomorphism. -/
theorem ribbonTrace_conj (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    ribbonTrace θ (e.inv ≫ f ≫ e.hom) = ribbonTrace θ f := by
  rw [ribbonTrace_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Isomorphic objects have the same dimension. -/
theorem ribbonDim_eq_of_iso (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    ribbonDim θ X = ribbonDim θ Y := by
  have h := ribbonTrace_conj θ e (𝟙 X)
  rw [Category.id_comp, Iso.inv_hom_id] at h
  exact h.symm


/-- The trace with respect to `θ` can be computed with any right dual `X'` of `X`, made a left
dual by the braiding and `θ`. -/
theorem ribbonTrace_eq_rightTrace_of_exactPairing (θ : 𝟭 C ≅ 𝟭 C) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    ribbonTrace θ f = @Pivotal.rightTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f := by
  rw [ribbonTrace_eq_rightTrace]
  exact @Pivotal.rightTrace_eq_of_matesAgree C _ _ X Xᘁ X' _ (twistedPairing θ X) _
    (Pivotal.twistedSwap X X' (θ.app X))
    (Pivotal.matesAgree_twistedSwap X Xᘁ X X' (θ.app X) (θ.app X) (𝟙 X) (by simp)) f

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The tensor product of two endomorphisms of the unit object is their composite, up to the
left unitor. -/
theorem tensorHom_comp_leftUnitor_unit (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f ≫ g := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    ← rightUnitor_naturality_assoc]

omit [RightRigidCategory C] in
/-- A twist is the identity on the unit object: `θ_𝟙 = id`. -/
theorem IsTwist.app_unit {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have h1 : θ.hom.app (𝟙_ C ⊗ 𝟙_ C) = θ.hom.app (𝟙_ C) ⊗ₘ θ.hom.app (𝟙_ C) := by
    rw [h (𝟙_ C) (𝟙_ C), hβ, Category.id_comp, Category.id_comp]
  have hnat : (λ_ (𝟙_ C)).hom ≫ θ.hom.app (𝟙_ C) =
      θ.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := θ.hom.naturality (λ_ (𝟙_ C)).hom
  rw [h1, tensorHom_comp_leftUnitor_unit] at hnat
  have h2 : θ.hom.app (𝟙_ C) ≫ 𝟙 (𝟙_ C) = θ.hom.app (𝟙_ C) ≫ θ.hom.app (𝟙_ C) :=
    (Category.comp_id _).trans ((cancel_epi (λ_ (𝟙_ C)).hom).mp hnat)
  exact ((cancel_epi (θ.hom.app (𝟙_ C))).mp h2).symm

omit [RightRigidCategory C] in
/-- A twist composed with a monoidal automorphism of the identity functor is a twist. -/
theorem IsTwist.trans {θ φ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (hφ : ∀ X Y : C, φ.hom.app (X ⊗ Y) = φ.hom.app X ⊗ₘ φ.hom.app Y) : IsTwist (θ ≪≫ φ) := by
  intro X Y
  rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, hθ X Y, hφ X Y,
    Category.assoc, Category.assoc, tensorHom_comp_tensorHom]

/-- A ribbon structure composed with a monoidal automorphism of the identity functor that
commutes with duals is a ribbon structure. -/
theorem IsRibbon.trans {θ φ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (hφ : ∀ X Y : C, φ.hom.app (X ⊗ Y) = φ.hom.app X ⊗ₘ φ.hom.app Y)
    (hφ' : ∀ X : C, (φ.hom.app X)ᘁ = φ.hom.app Xᘁ) : IsRibbon (θ ≪≫ φ) := by
  refine ⟨hθ.1.trans hφ, fun X => ?_⟩
  have h : φ.hom.app (Xᘁ : C) ≫ θ.hom.app (Xᘁ : C) = θ.hom.app (Xᘁ : C) ≫ φ.hom.app (Xᘁ : C) :=
    θ.hom.naturality (φ.hom.app (Xᘁ : C))
  change ((θ ≪≫ φ).hom.app X)ᘁ = (θ ≪≫ φ).hom.app (Xᘁ : C)
  rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, comp_rightAdjointMate, hφ' X,
    show (θ.hom.app X)ᘁ = θ.hom.app (Xᘁ : C) from hθ.2 X, h]

/-- The trace with respect to a composite `θ ≪≫ φ` of automorphisms of the identity functor
is the trace with respect to `θ` of the composite with the component of `φ`. -/
theorem ribbonTrace_trans (θ φ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) :
    ribbonTrace (θ ≪≫ φ) f = ribbonTrace θ (f ≫ φ.hom.app X) := by
  have h : φ.hom.app X ≫ θ.hom.app X = θ.hom.app X ≫ φ.hom.app X :=
    θ.hom.naturality (φ.hom.app X)
  rw [ribbonTrace, ribbonTrace, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    Category.assoc, ← Category.assoc (φ.hom.app X), h, Category.assoc]

/-- If `θ` is the identity on the unit object (as for a twist), the unit object has
dimension `𝟙`. -/
theorem ribbonDim_unit (θ : 𝟭 C ≅ 𝟭 C) (h : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)) :
    ribbonDim θ (𝟙_ C) = 𝟙 (𝟙_ C) := by
  dsimp only [ribbonDim]
  rw [ribbonTrace_eq_braiding_comp_evaluation, h, Category.id_comp, id_whiskerRight,
    Category.id_comp]
  exact Pivotal.coevaluation_comp_swapEvaluation_unit _

/-- Tensor compatibility of the pairings twisted by a twist `θ`: the twisted pairing of
`X ⊗ Y` with its chosen dual and the tensor product of the twisted pairings of `X` and `Y`
with `Yᘁ ⊗ Xᘁ` are identified by the canonical isomorphism of duals. -/
theorem matesAgree_twistedPairing_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    @Pivotal.MatesAgree C _ _ (X ⊗ Y) (X ⊗ Y)ᘁ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) _ (twistedPairing θ (X ⊗ Y)) _
      (@ExactPairing.tensor C _ _ Yᘁ Xᘁ Y X (twistedPairing θ Y) (twistedPairing θ X))
      (𝟙 (X ⊗ Y)) :=
  Pivotal.matesAgree_twistedSwap_tensor X Xᘁ Y Yᘁ (X ⊗ Y)ᘁ (θ.app X) (θ.app Y) (θ.app (X ⊗ Y))
    (by simpa [Pivotal.monodromy] using hθ X Y)

/-- For a twist `θ`, the trace on `V ⊗ X` computed with the chosen dual of `V ⊗ X` is the
trace computed with the tensor pairings on `Xᘁ ⊗ Vᘁ`. -/
theorem ribbonTrace_eq_rightTrace_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V X : C}
    (h : V ⊗ X ⟶ V ⊗ X) :
    ribbonTrace θ h = @Pivotal.rightTrace C _ _ (V ⊗ X) (Xᘁ ⊗ Vᘁ) _
      (@ExactPairing.tensor C _ _ Xᘁ Vᘁ X V (twistedPairing θ X) (twistedPairing θ V)) h := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ V
  rw [ribbonTrace_eq_rightTrace]
  exact @Pivotal.rightTrace_eq_of_matesAgree C _ _ (V ⊗ X) (V ⊗ X)ᘁ (Xᘁ ⊗ Vᘁ) _
    (twistedPairing θ (V ⊗ X)) _ _ (matesAgree_twistedPairing_tensor hθ V X) h

/-- For a twist `θ`, the trace of an endomorphism of `V ⊗ X` is the trace on `V` of its
partial trace over `X`. -/
theorem ribbonTrace_eq_ribbonTrace_rightPartialTrace {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V X : C}
    (h : V ⊗ X ⟶ V ⊗ X) :
    ribbonTrace θ h = ribbonTrace θ
      (@Pivotal.rightPartialTrace C _ _ X Xᘁ _ (twistedPairing θ X) V V h) := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ V
  rw [ribbonTrace_eq_rightTrace_tensor hθ, ribbonTrace_eq_rightTrace,
    Pivotal.rightTrace_tensor X Xᘁ h]

/-- For a twist `θ`, the trace of a tensor product of endomorphisms is the product of the
traces. -/
theorem ribbonTrace_tensorHom {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X Y : C} (f : X ⟶ X)
    (g : Y ⟶ Y) : ribbonTrace θ (f ⊗ₘ g) = ribbonTrace θ f ≫ ribbonTrace θ g := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ Y
  rw [ribbonTrace_eq_rightTrace_tensor hθ, ribbonTrace_eq_rightTrace, ribbonTrace_eq_rightTrace,
    Pivotal.rightTrace_tensorHom X Xᘁ Y Yᘁ f g]

/-- For a twist `θ`, the dimension is multiplicative: `dim (X ⊗ Y) = dim X ∘ dim Y`. -/
theorem ribbonDim_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    ribbonDim θ (X ⊗ Y) = ribbonDim θ X ≫ ribbonDim θ Y := by
  dsimp only [ribbonDim]
  rw [← ribbonTrace_tensorHom hθ, id_tensorHom_id]

/-- The trace of the double braiding is symmetric: `s_{X,Y} = s_{Y,X}`. -/
theorem sPairing_symm (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) : sPairing θ X Y = sPairing θ Y X := by
  dsimp only [sPairing]
  rw [ribbonTrace_comm]

/-- The trace of the double braiding depends on the two objects only up to isomorphism. -/
theorem sPairing_congr (θ : 𝟭 C ≅ 𝟭 C) {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    sPairing θ X Y = sPairing θ X' Y' := by
  have h : (e ⊗ᵢ e').inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (e ⊗ᵢ e').hom =
      (β_ X' Y').hom ≫ (β_ Y' X').hom := by
    simp
  dsimp only [sPairing]
  rw [← h, ribbonTrace_conj]

/-- The double braiding with the unit object is trivial: `s_{X,𝟙} = dim X`. -/
theorem sPairing_unit_right (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    sPairing θ X (𝟙_ C) = ribbonDim θ X := by
  have h : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 (X ⊗ 𝟙_ C) := by simp
  dsimp only [sPairing]
  rw [h]
  exact ribbonDim_eq_of_iso θ (ρ_ X)

/-- The double braiding with the unit object is trivial: `s_{𝟙,X} = dim X`. -/
theorem sPairing_unit_left (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    sPairing θ (𝟙_ C) X = ribbonDim θ X := by
  rw [sPairing_symm, sPairing_unit_right]

/-- For a twist `θ`, `s_{X,Y}` is the trace on `X` of the loop coloured `Y` around `X`. -/
theorem sPairing_eq_ribbonTrace_encircle {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    sPairing θ X Y =
      ribbonTrace θ (@Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) X) :=
  ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ _

/-- For a twist `θ`, a loop coloured `Y ⊗ Z` around `V` (closed with the chosen dual of
`Y ⊗ Z`) is a loop coloured `Z` followed by a loop coloured `Y`. -/
theorem encircle_tensor_twistedPairing {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (Y Z V : C) :
    @Pivotal.encircle C _ _ _ (Y ⊗ Z) (Y ⊗ Z)ᘁ _ (twistedPairing θ (Y ⊗ Z)) V =
      @Pivotal.encircle C _ _ _ Z Zᘁ _ (twistedPairing θ Z) V ≫
        @Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) V := by
  let _ := twistedPairing θ Y
  let _ := twistedPairing θ Z
  rw [← Pivotal.encircle_tensor Y Yᘁ Z Zᘁ V]
  exact @Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ (Y ⊗ Z) (Y ⊗ Z)ᘁ (Zᘁ ⊗ Yᘁ) _
    (twistedPairing θ (Y ⊗ Z)) _ _ (matesAgree_twistedPairing_tensor hθ Y Z) _ _ _

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The trace with respect to `θ` is additive. -/
theorem ribbonTrace_add (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f g : X ⟶ X) :
    ribbonTrace θ (f + g) = ribbonTrace θ f + ribbonTrace θ g := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_add _ _ _ _

/-- The trace of zero is zero. -/
theorem ribbonTrace_zero (θ : 𝟭 C ≅ 𝟭 C) (X : C) : ribbonTrace θ (0 : X ⟶ X) = 0 := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_zero _ _

/-- The trace with respect to `θ` commutes with finite sums. -/
theorem ribbonTrace_sum (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    ribbonTrace θ (∑ j ∈ s, f j) = ∑ j ∈ s, ribbonTrace θ (f j) := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_sum _ _ _ _

/-- If `𝟙 X = ∑ j, p j ≫ q j` through objects `Z j`, the trace of `f : X ⟶ X` is the sum of the
traces of the compressions `q j ≫ f ≫ p j`. -/
theorem ribbonTrace_eq_sum_of_decomposition (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J)
    (Z : J → C) (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (f : X ⟶ X) : ribbonTrace θ f = ∑ j ∈ s, ribbonTrace θ (q j ≫ f ≫ p j) := by
  calc
    ribbonTrace θ f = ribbonTrace θ ((∑ j ∈ s, p j ≫ q j) ≫ f) := by
      rw [hpq, Category.id_comp]
    _ = ∑ j ∈ s, ribbonTrace θ (p j ≫ q j ≫ f) := by
      rw [Preadditive.sum_comp, ribbonTrace_sum]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ribbonTrace_comm]
      simp

/-- The dimension is additive over decompositions: if `𝟙 X = ∑ j, p j ≫ q j` through objects
`Z j` with `q j ≫ p j = 𝟙`, then `dim X = ∑ j, dim (Z j)`. -/
theorem ribbonDim_eq_sum_of_decomposition (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J)
    (Z : J → C) (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (hqp : ∀ j ∈ s, q j ≫ p j = 𝟙 (Z j)) : ribbonDim θ X = ∑ j ∈ s, ribbonDim θ (Z j) := by
  dsimp only [ribbonDim]
  rw [ribbonTrace_eq_sum_of_decomposition θ s Z p q hpq]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Category.id_comp, hqp j hj]

/-- The trace of the double braiding is additive in the second object over decompositions:
if `𝟙 Y = ∑ j, p j ≫ q j` through objects `Z j` with `q j ≫ p j = 𝟙`, then
`s_{V,Y} = ∑ j, s_{V,Z j}`. -/
theorem sPairing_eq_sum_of_decomposition (θ : 𝟭 C ≅ 𝟭 C) (V : C) {Y : C} {J : Type*}
    (s : Finset J) (Z : J → C) (p : ∀ j, Y ⟶ Z j) (q : ∀ j, Z j ⟶ Y)
    (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 Y) (hqp : ∀ j ∈ s, q j ≫ p j = 𝟙 (Z j)) :
    sPairing θ V Y = ∑ j ∈ s, sPairing θ V (Z j) := by
  have hpq' : ∑ j ∈ s, V ◁ p j ≫ V ◁ q j = 𝟙 (V ⊗ Y) := by
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [← whiskerLeft_sum, hpq, MonoidalCategory.whiskerLeft_id]
  dsimp only [sPairing]
  rw [ribbonTrace_eq_sum_of_decomposition θ s (fun j => V ⊗ Z j) (fun j => V ◁ p j)
    (fun j => V ◁ q j) hpq']
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Pivotal.monodromy_naturality_right V (q j)
  dsimp only [Pivotal.monodromy] at h
  rw [← Category.assoc, h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hqp j hj,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

end Preadditive

section Linear

variable {k : Type*} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The trace with respect to `θ` is `k`-linear. -/
theorem ribbonTrace_smul (θ : 𝟭 C ≅ 𝟭 C) {X : C} (a : k) (f : X ⟶ X) :
    ribbonTrace θ (a • f) = a • ribbonTrace θ f := by
  let _ := twistedPairing θ X
  simp only [ribbonTrace_eq_rightTrace]
  exact Pivotal.rightTrace_smul _ _ _ _

/-- The multiplicativity of the double-braiding traces (EGNO (8.49)) for arbitrary objects:
if every endomorphism of `V` is a scalar multiple of the identity, then
`s_{V,Y ⊗ Z} · dim V = s_{V,Y} · s_{V,Z}`. -/
theorem sPairing_tensor_comp_ribbonDim {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : C)
    (hV : ∀ f : V ⟶ V, ∃ c : k, f = c • 𝟙 V) (Y Z : C) :
    sPairing θ V (Y ⊗ Z) ≫ ribbonDim θ V = sPairing θ V Y ≫ sPairing θ V Z := by
  obtain ⟨a, ha⟩ := hV (@Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) V)
  obtain ⟨b, hb⟩ := hV (@Pivotal.encircle C _ _ _ Z Zᘁ _ (twistedPairing θ Z) V)
  have hY : sPairing θ V Y = a • ribbonDim θ V := by
    rw [sPairing_eq_ribbonTrace_encircle hθ, ha, ribbonTrace_smul]; rfl
  have hZ : sPairing θ V Z = b • ribbonDim θ V := by
    rw [sPairing_eq_ribbonTrace_encircle hθ, hb, ribbonTrace_smul]; rfl
  have hYZ : sPairing θ V (Y ⊗ Z) = (b * a) • ribbonDim θ V := by
    rw [sPairing_eq_ribbonTrace_encircle hθ, encircle_tensor_twistedPairing hθ, ha, hb,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ribbonTrace_smul]
    rfl
  rw [hY, hZ, hYZ, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

end Linear

end TensorCat
