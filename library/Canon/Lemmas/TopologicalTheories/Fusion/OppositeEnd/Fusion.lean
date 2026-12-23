/-
Fusion of the opposite tensor product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair.Defs
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.LinearEndMonoidal

/-!
# The opposite tensor product of a fusion 2-category of module endofunctors

Dual pairs of the composition product become dual pairs of the opposite product with the two
objects exchanged, so the opposite product is fusion when the composition product is.

## Main results

* `FarTopology.Fusion.OppEnd.exists_dualPair`: the exchanged dual pair.
* `FarTopology.Fusion.OppEnd.isFusionTwoCategory`: the fusion 2-category.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

/-- The component of an equivalence of pseudofunctors. -/
def appIso {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
    {F G : B ⥤ᵖ D} {σ τ : F ⟶ G} (e : σ ≅ τ) (x : B) : σ.app x ≅ τ.app x :=
  ⟨e.hom.as.app x, e.inv.as.app x, congrArg (fun m => m.as.app x) e.hom_inv_id,
    congrArg (fun m => m.as.app x) e.inv_hom_id⟩

/-- Two inverses of a 1-morphism are isomorphic. -/
theorem nonempty_iso_of_inverses {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} {f : a ⟶ b}
    {g g' : b ⟶ a} (h : Nonempty (g ≫ f ≅ 𝟙 b)) (h' : Nonempty (f ≫ g' ≅ 𝟙 a)) :
    Nonempty (g ≅ g') := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨(ρ_ g).symm ≪≫ whiskerLeftIso g e'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e g' ≪≫
    λ_ g'⟩

namespace OppEnd

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The inverse of the left unitor of the opposite product is that of the right unitor of the
product. -/
theorem nonempty_iso_lInv (X : LinearModuleEnd k A) :
    Nonempty (@id (X ⟶ (OppEnd.monoidal k A).tensorObj (LinearModuleEnd.unit k A) X)
      ((OppEnd.monoidal k A).tensorUnit.leftUnitor.inv.app X) ≅
        (LinearModuleEnd.monoidal k A).tensorUnit.rightUnitor.inv.app X) :=
  nonempty_iso_of_inverses
    ⟨appIso (OppEnd.monoidal k A).tensorUnit.leftUnitor.counit X⟩
    ⟨(appIso (LinearModuleEnd.monoidal k A).tensorUnit.rightUnitor.unit X).symm⟩

/-- The inverse of the right unitor of the opposite product is that of the left unitor of the
product. -/
theorem nonempty_iso_rInv (X : LinearModuleEnd k A) :
    Nonempty (@id (X ⟶ (OppEnd.monoidal k A).tensorObj X (LinearModuleEnd.unit k A))
      ((OppEnd.monoidal k A).tensorUnit.rightUnitor.inv.app X) ≅
        (LinearModuleEnd.monoidal k A).tensorUnit.leftUnitor.inv.app X) :=
  nonempty_iso_of_inverses
    ⟨appIso (OppEnd.monoidal k A).tensorUnit.rightUnitor.counit X⟩
    ⟨(appIso (LinearModuleEnd.monoidal k A).tensorUnit.leftUnitor.unit X).symm⟩

/-- The associator of the opposite product is the inverse associator of the product. -/
theorem nonempty_iso_assocApp (X Y Z : LinearModuleEnd k A) :
    Nonempty ((OppEnd.monoidal k A).assocApp X Y Z ≅
      (LinearModuleEnd.monoidal k A).assocInvApp Z Y X) :=
  nonempty_iso_of_inverses (f := (LinearModuleEnd.monoidal k A).assocApp Z Y X)
    ⟨InducedBicategory.isoMk (ModuleTwoFunctor.assocCounitIso Z.1 Y.1 X.1)⟩
    ⟨(appIso (LinearModuleEnd.monoidal k A).associator.unit ((Z, Y), X)).symm⟩

/-- The inverse associator of the opposite product is the associator of the product. -/
theorem nonempty_iso_assocInvApp (X Y Z : LinearModuleEnd k A) :
    Nonempty ((OppEnd.monoidal k A).assocInvApp X Y Z ≅
      (LinearModuleEnd.monoidal k A).assocApp Z Y X) :=
  nonempty_iso_of_inverses (f := (OppEnd.monoidal k A).assocApp X Y Z)
    ⟨appIso (OppEnd.monoidal k A).associator.counit ((X, Y), Z)⟩
    ⟨InducedBicategory.isoMk (ModuleTwoFunctor.assocCounitIso Z.1 Y.1 X.1)⟩

/-- A dual pair of the product gives one of the opposite product with the objects exchanged. -/
theorem exists_dualPair (P : (LinearModuleEnd.monoidal k A).DualPair) :
    ∃ Q : (OppEnd.monoidal k A).DualPair, Q.left = P.right ∧ Q.right = P.left := by
  obtain ⟨l⟩ := nonempty_iso_lInv k A P.left
  obtain ⟨r⟩ := nonempty_iso_rInv k A P.right
  obtain ⟨a⟩ := nonempty_iso_assocApp k A P.left P.right P.left
  obtain ⟨a'⟩ := nonempty_iso_assocInvApp k A P.right P.left P.right
  exact ⟨⟨P.right, P.left, P.ev, P.coev,
    whiskerRightIso r _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso a' _)) ≪≫
      P.cuspRight,
    whiskerRightIso l _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso a _)) ≪≫
      P.cuspLeft⟩, rfl, rfl⟩

/-- The opposite product of 2-morphisms is the product in the other order. -/
theorem tensor_map₂ {E E' F F' : LinearModuleEnd k A} {f g : E ⟶ E'} {f' g' : F ⟶ F'}
    (η : f ⟶ g) (θ : f' ⟶ g') :
    (FarTopology.Fusion.OppEnd.tensor k A).map₂ (f := f ×ₘ f') (g := g ×ₘ g') (η ×ₘ θ) =
      (LinearModuleEnd.tensor k A).map₂ (f := f' ×ₘ f) (g := g' ×ₘ g) (θ ×ₘ η) :=
  rfl

variable {k A} [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [LocallyLinear k M] [A.IsLinear k]

/-- The opposite product is linear when the product is. -/
theorem isLinear (h : (LinearModuleEnd.monoidal k A).IsLinear k) :
    (OppEnd.monoidal k A).IsLinear k where
  toLocallyLinear := h.toLocallyLinear
  map₂_add_smul_right η θ θ' c := (tensor_map₂ k A η (θ + c • θ')).trans
    ((h.map₂_add_smul_left θ θ' η c).trans
      (congrArg₂ (fun x y => x + c • y) (tensor_map₂ k A η θ).symm (tensor_map₂ k A η θ').symm))
  map₂_add_smul_left η η' θ c := (tensor_map₂ k A (η + c • η') θ).trans
    ((h.map₂_add_smul_right θ η η' c).trans
      (congrArg₂ (fun x y => x + c • y) (tensor_map₂ k A η θ).symm (tensor_map₂ k A η' θ).symm))

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] in
/-- The unit of the opposite product is the identity. -/
theorem unit_eq : (OppEnd.monoidal k A).tensorUnit.unit = LinearModuleEnd.unit k A := rfl

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] in
/-- The unit of the product is the identity. -/
theorem unit_eq' : (LinearModuleEnd.monoidal k A).tensorUnit.unit = LinearModuleEnd.unit k A := rfl

/-- The unit of the opposite product is simple when that of the product is. -/
theorem simple_unit (h : Simple (𝟙 (LinearModuleEnd.monoidal k A).tensorUnit.unit)) :
    Simple (𝟙 (OppEnd.monoidal k A).tensorUnit.unit) := by
  rw [unit_eq]
  rw [unit_eq'] at h
  exact h

/-- **The opposite product is fusion when the product is.** -/
theorem isFusionTwoCategory (h : IsFusionTwoCategory k (LinearModuleEnd.monoidal k A)) :
    IsFusionTwoCategory k (OppEnd.monoidal k A) where
  isLinear := isLinear h.isLinear
  isFiniteSemisimpleTwoCategory := h.isFiniteSemisimpleTwoCategory
  exists_rightDual X := by
    obtain ⟨P, hP⟩ := h.exists_leftDual X
    obtain ⟨Q, hQ, -⟩ := exists_dualPair k A P
    exact ⟨Q, hQ.trans hP⟩
  exists_leftDual X := by
    obtain ⟨P, hP⟩ := h.exists_rightDual X
    obtain ⟨Q, -, hQ⟩ := exists_dualPair k A P
    exact ⟨Q, hQ.trans hP⟩
  simple_unit := simple_unit h.simple_unit

end OppEnd

end FarTopology.Fusion

end
