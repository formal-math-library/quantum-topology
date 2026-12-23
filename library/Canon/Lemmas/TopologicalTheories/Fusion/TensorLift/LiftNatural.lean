/-
The lift cell against the composites of module transformations.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ComparisonSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares

/-!
# The lift cell with units inserted

With identities inserted between its factors the lift cell compares the composite of a join and
a passing with that of the two passings, the associativities and the image of the join, and it
is natural in the point.

* `FarTopology.Fusion.liftComponent`: the cell.
* `FarTopology.Fusion.squareComm_liftComponent`: its naturality.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {D : Type u} [Bicategory.{w, v} D] {a b c d a' b' c' d' : D}

/-- Identities inserted around three 1-morphisms. -/
def insertUnits (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h ≅ 𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c ≫ h :=
  α_ f g h ≪≫ (λ_ (f ≫ g ≫ h)).symm ≪≫
    whiskerLeftIso (𝟙 a) (whiskerLeftIso f
      ((λ_ (g ≫ h)).symm ≪≫ whiskerLeftIso (𝟙 b) (whiskerLeftIso g (λ_ h).symm)))

/-- Inserting identities is natural. -/
theorem squareComm_insertUnits {u₀ : a ⟶ a'} {u₁ : b ⟶ b'} {u₂ : c ⟶ c'} {u₃ : d ⟶ d'}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d'}
    (nf : u₀ ≫ f' ≅ f ≫ u₁) (ng : u₁ ≫ g' ≅ g ≫ u₂) (nh : u₂ ≫ h' ≅ h ≫ u₃) :
    SquareComm (pasteNat (pasteNat nf ng) nh)
      (pasteNat (idNat u₀) (pasteNat nf (pasteNat (idNat u₁) (pasteNat ng
        (pasteNat (idNat u₂) nh)))))
      (insertUnits f g h).hom (insertUnits f' g' h').hom :=
  (SquareComm.associator_hom nf ng nh).comp <|
    (SquareComm.leftUnitor_inv _).comp <|
      SquareComm.whiskerLeft _ (SquareComm.whiskerLeft _
        ((SquareComm.leftUnitor_inv _).comp (SquareComm.whiskerLeft _
          (SquareComm.whiskerLeft _ (SquareComm.leftUnitor_inv _)))))

/-- A change of the last leg of two squares keeps their law. -/
theorem squareComm_of_lastLeg {u : a ⟶ a'} {v v' : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {m₁ : u ≫ x' ≅ x ≫ v'}
    {m₂ : u ≫ y' ≅ y ≫ v'} {σ : x ⟶ y} {σ' : x' ⟶ y'} (W : v ⟶ v')
    (h : SquareComm n₁ n₂ σ σ') (h₁ : LegsComm n₁ m₁ (𝟙 u) W)
    (h₂ : LegsComm n₂ m₂ (𝟙 u) W) : SquareComm m₁ m₂ σ σ' := by
  unfold SquareComm at *
  unfold LegsComm at h₁ h₂
  simp only [id_whiskerRight, Category.id_comp] at h₁ h₂
  rw [h₁, h₂, ← Category.assoc, h, Category.assoc, Category.assoc, whisker_exchange]

/-- A square against the same square with its last leg changed. -/
theorem legsComm_trans_whiskerLeft {u : a ⟶ a'} {v v' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) (W : v ≅ v') :
    LegsComm n (n ≪≫ whiskerLeftIso x W) (𝟙 u) W.hom := by
  simp [LegsComm]

end Plain

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

/-- Changing the unit legs of the inverse associativity. -/
theorem legsComm_assocInvIdNat (x y : C) {m m' : N} (g : m ⟶ m') :
    LegsComm (actInvNat B (𝟙 x) (𝟙 y) g) (assocInvIdNat B x y g)
      (𝟙 (B.actHom (𝟙 x) (B.actHom (𝟙 y) g)))
      (B.actHomIso (MC.tensorIdIso x y) (Iso.refl g)).hom := by
  unfold assocInvIdNat
  exact legsComm_trans_whiskerLeft _ _

/-- The comparisons at `x` and `y` commute with the lift cell, natural in the point. -/
theorem squareComm_liftCell_id (x y : C) {m m' : M} (g : m ⟶ m') :
    SquareComm
      (pasteNat (assocInvIdNat B x y (F.map g)) (F.χNat (𝟙 (MC.tensorObj x y)) g))
      (pasteNat (pasteNat ((actLeft B x).mapSquare (F.χNat (𝟙 y) g))
          (F.χNat (𝟙 x) (A.actHom (𝟙 y) g)))
        (F.toPseudofunctor.mapSquare (assocInvIdNat A x y g)))
      (liftCell F x y m).hom (liftCell F x y m').hom := by
  have hn : LegsComm (F.χNat (MC.tensorHom (𝟙 x) (𝟙 y)) g) (F.χNat (𝟙 (MC.tensorObj x y)) g)
      (B.actHomIso (MC.tensorIdIso x y) (Iso.refl (F.map g))).hom
      (F.map₂ (A.actHomIso (MC.tensorIdIso x y) (Iso.refl g)).hom) := by
    have h := F.χ.naturality_naturality (a := (MC.tensorObj x y, m)) (b := (MC.tensorObj x y, m'))
      (f := MC.tensorHom (𝟙 x) (𝟙 y) ×ₘ g) (g := 𝟙 (MC.tensorObj x y) ×ₘ g)
      ((MC.tensorIdIso x y).hom ×ₘ 𝟙 g)
    refine LegsComm.of_eq h ?_ rfl
    exact congrArg B.act.map₂ (Prod.ext rfl (F.map₂_id g))
  rw [mapSquare_actLeft]
  exact squareComm_of_lastLeg _ (liftCell_naturality F (𝟙 x) (𝟙 y) g)
    ((legsComm_assocInvIdNat x y (F.map g)).pasteNat hn)
    ((LegsComm.refl _).pasteNat
      (LegsComm.of_eq (F.toPseudofunctor.mapSquare_legsComm (legsComm_assocInvIdNat x y g))
        (F.map₂_id _) rfl))

/-- **The lift cell with identities inserted.** -/
def liftComponent (x y : C) (m : M) :
    B.assoc.inv.app ((x, y), F.obj m) ≫ F.χApp (MC.tensorObj x y) m ≅
      𝟙 _ ≫ B.actHom (𝟙 x) (F.χApp y m) ≫ 𝟙 _ ≫ F.χApp x (A.actObj y m) ≫ 𝟙 _ ≫
        F.map (A.assoc.inv.app ((x, y), m)) :=
  liftCell F x y m ≪≫ insertUnits _ _ _

/-- **It is natural in the point.** -/
theorem squareComm_liftComponent (x y : C) {m m' : M} (g : m ⟶ m') :
    SquareComm
      (pasteNat (assocInvIdNat B x y (F.map g)) (F.χNat (𝟙 (MC.tensorObj x y)) g))
      (pasteNat (idNat _) (pasteNat ((actLeft B x).mapSquare (F.χNat (𝟙 y) g))
        (pasteNat (idNat _) (pasteNat (F.χNat (𝟙 x) (A.actHom (𝟙 y) g))
          (pasteNat (idNat _) (F.toPseudofunctor.mapSquare (assocInvIdNat A x y g)))))))
      (liftComponent F x y m).hom (liftComponent F x y m').hom :=
  (squareComm_liftCell_id F x y g).comp (squareComm_insertUnits _ _ _)

end FarTopology.Fusion

end
