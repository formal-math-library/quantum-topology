/-
Comparisons of module transformations as squares.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.HigherFusion.FusionTwo.ModuleAssociator
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Comparisons as squares

The comparison of a module transformation is read as a square between the comparisons of its
source and target. A modification is a module modification when it commutes with the squares,
the square of a composite is the pasting of the squares, and that of an associativity is a
change of end.

* `FarTopology.Fusion.isModuleModification_of_legsComm`: the criterion.
* `FarTopology.Fusion.legsComm_compSquare`, `FarTopology.Fusion.preSquare_eq`,
  `FarTopology.Fusion.postSquare_eq`: composites and whiskerings.
* `FarTopology.Fusion.legsComm_assocSquare`, `FarTopology.Fusion.legsComm_assocInvSquare`:
  associativities.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {D : Type u} [Bicategory.{w, v} D] {a a' b b' c c' : D}

/-- The square `𝟙 ≫ x' ≅ x ≫ 𝟙` of an isomorphism `x' ≅ x`. -/
abbrev endSquare {x x' : a ⟶ b} (ε : x' ≅ x) : 𝟙 a ≫ x' ≅ x ≫ 𝟙 b :=
  λ_ x' ≪≫ ε ≪≫ (ρ_ x).symm

/-- Pasting an end change on the first leg is a conjugation. -/
theorem legsComm_endSquare_sqVPaste {y : a ⟶ a'} {z : b ⟶ b'} {u : a ⟶ b} {u' : a' ⟶ b'}
    {x : a ⟶ a'} (σ : u ≫ z ≅ y ≫ u') (ε : y ≅ x) :
    LegsComm (sqVPaste (endSquare ε) σ) (conjSquare σ ε (Iso.refl z)) (λ_ u).hom (λ_ u').hom := by
  unfold LegsComm
  simp only [sqVPaste, conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_inv]
  calc
    _ = 𝟙 _ ⊗≫ σ.hom ⊗≫ ε.hom ▷ u' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ σ.hom) ⊗≫ ε.hom ▷ u' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by bicategory

/-- A pasting read backwards. -/
theorem symm_pasteNat {u : a ⟶ a'} {v : b ⟶ b'} {w₀ : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {y : b ⟶ c} {y' : b' ⟶ c'} (n : x ≫ v ≅ u ≫ x') (m : y ≫ w₀ ≅ v ≫ y') :
    (α_ x y w₀ ≪≫ whiskerLeftIso x m ≪≫ (α_ x v y').symm ≪≫ whiskerRightIso n y' ≪≫
        α_ u x' y').symm = pasteNat n.symm m.symm := by
  ext
  simp [pasteNat]

/-- The square of an identity at a changed end. -/
theorem legsComm_idSquare {x y : a ⟶ b} {j : a ⟶ a} (i : j ≅ 𝟙 a) (ε : y ≅ x) :
    LegsComm (whiskerRightIso ε (𝟙 b) ≪≫ ρ_ x ≪≫ (λ_ x).symm ≪≫ whiskerRightIso i.symm x).symm
      (endSquare ε.symm) i.hom (𝟙 (𝟙 b)) := by
  simp [LegsComm]

end Plain

open HigherFusion HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {E : ModuleTwoCategory MC P}

/-- The comparison of a transformation as a square. -/
abbrev comparisonSquare {F G : ModuleTwoFunctor A B} (θ : F ⟶ G) (c : C) (m : M) :
    B.actHom (𝟙 c) (θ.trans.app m) ≫ G.χApp c m ≅ F.χApp c m ≫ θ.trans.app (A.actObj c m) :=
  (θ.comparison c m).symm

/-- **A modification that commutes with the squares is a module modification.** -/
theorem isModuleModification_of_legsComm {F G : ModuleTwoFunctor A B} {θ θ' : F ⟶ G}
    (Γ : θ.trans ⟶ θ'.trans)
    (h : ∀ c m, LegsComm (comparisonSquare θ c m) (comparisonSquare θ' c m)
      (B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app m) (g := 𝟙 c ×ₘ θ'.trans.app m)
        (𝟙 (𝟙 c) ×ₘ Γ.as.app m))
      (Γ.as.app (A.actObj c m))) :
    Transformation.IsModuleModification Γ := by
  intro c m
  have h' := h c m
  unfold LegsComm at h'
  simp only [Iso.symm_hom] at h'
  rw [← cancel_mono (θ'.comparison c m).inv, ← cancel_epi (θ.comparison c m).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id]
  exact h'.symm

/-- The square of a composite is the pasting of the squares. -/
theorem legsComm_compSquare {F G H : ModuleTwoFunctor A B} (θ : F ⟶ G) (φ : G ⟶ H) (c : C)
    (m : M) :
    LegsComm (comparisonSquare (θ ≫ φ) c m)
      (sqVPaste (comparisonSquare θ c m) (comparisonSquare φ c m))
      (B.mergeRight c (θ.trans.app m) (φ.trans.app m)).inv
      (𝟙 (θ.trans.app (A.actObj c m) ≫ φ.trans.app (A.actObj c m))) := by
  have h : comparisonSquare (θ ≫ φ) c m =
      whiskerRightIso (B.mergeRight c (θ.trans.app m) (φ.trans.app m)).symm _ ≪≫
        sqVPaste (comparisonSquare θ c m) (comparisonSquare φ c m) := by
    ext
    simp [comp_comparison, Transformation.compComparison, sqVPaste, ActionData.mergeRight]
    rfl
  rw [h]
  simp only [LegsComm, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  erw [Bicategory.whiskerLeft_id, Category.comp_id]
  rfl

/-- The square of a restricted transformation. -/
theorem preSquare_eq (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B E} (θ : G ⟶ G')
    (c : C) (m : M) :
    comparisonSquare (preTransformation F θ) c m =
      pasteNat (comparisonSquare θ c (F.obj m)) (θ.trans.naturality (F.χApp c m)).symm :=
  symm_pasteNat (θ.comparison c (F.obj m)) (θ.trans.naturality (F.χApp c m))

/-- The square of an image of a transformation. -/
theorem postSquare_eq {F F' : ModuleTwoFunctor A B} (θ : F ⟶ F')
    (G : ModuleTwoFunctor B E) (c : C) (m : M) :
    comparisonSquare (postTransformation θ G) c m =
      pasteNat (G.χNat (𝟙 c) (θ.trans.app m))
        (G.toPseudofunctor.mapSquare (comparisonSquare θ c m)) :=
  (symm_pasteNat (G.χNat (𝟙 c) (θ.trans.app m)).symm
    (G.toPseudofunctor.mapSquare (θ.comparison c m))).trans
    (congrArg₂ pasteNat (Iso.symm_symm_eq _)
      (G.toPseudofunctor.mapSquare_symm (θ.comparison c m)).symm)

variable {Q : Type u} [Bicategory.{w, v} Q] {R : ModuleTwoCategory MC Q}
  (E₀ : ModuleTwoFunctor A B) (F₀ : ModuleTwoFunctor B E) (G₀ : ModuleTwoFunctor E R) (c : C)
  (m : M)

/-- The square of an associativity changes the end. -/
theorem legsComm_assocSquare :
    LegsComm
      (comparisonSquare (assocTransformation E₀ F₀ G₀ : (E₀.comp F₀).comp G₀ ⟶ _) c m)
      (endSquare (assocχIso E₀ F₀ G₀ c m).symm)
      (R.actIdIso c ((E₀.comp (F₀.comp G₀)).obj m)).hom
      (𝟙 (𝟙 ((E₀.comp (F₀.comp G₀)).obj (A.actObj c m)))) :=
  legsComm_idSquare (R.actIdIso c _) (assocχIso E₀ F₀ G₀ c m)

/-- The square of an inverse associativity changes the end. -/
theorem legsComm_assocInvSquare :
    LegsComm
      (comparisonSquare (assocTransformationInv E₀ F₀ G₀ : E₀.comp (F₀.comp G₀) ⟶ _) c m)
      (endSquare (assocχIso E₀ F₀ G₀ c m))
      (R.actIdIso c (((E₀.comp F₀).comp G₀).obj m)).hom
      (𝟙 (𝟙 (((E₀.comp F₀).comp G₀).obj (A.actObj c m)))) :=
  legsComm_idSquare (R.actIdIso c _) (assocχIso E₀ F₀ G₀ c m).symm

end FarTopology.Fusion

end
