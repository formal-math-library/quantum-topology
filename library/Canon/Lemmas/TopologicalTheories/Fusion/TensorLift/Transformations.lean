/-
Lift cells and module transformations.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Transfer
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftCell

/-!
# Lift cells and module transformations

A module transformation carries the lift cell of its source to that of its target.

* `FarTopology.Fusion.squareComm_assocCell`: the axiom of a module transformation as a square law.
* `FarTopology.Fusion.liftCell_transformation`: the law of the lift cells.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Pastings

variable {B : Type u} [Bicategory.{w, v} B]

/-- Changes of the middle leg cancel in a pasting. -/
theorem pasteNat_conj_middle {a b c a' b' c' : B} {u : a ⟶ a'} {v v₂ : b ⟶ b'} {z : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} (n : u ≫ x' ≅ x ≫ v)
    (e : v ≅ v₂) (m : v ≫ y' ≅ y ≫ z) :
    pasteNat (n ≪≫ whiskerLeftIso x e) (whiskerRightIso e.symm y' ≪≫ m) = pasteNat n m := by
  ext
  simp [pasteNat]

end Pastings

open HigherFusion HigherFusion.Reduction

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

/-- A transformation commutes with the image of a unit. -/
theorem squareComm_mapUnitIso {F G : M ⥤ᵖ N} (θ : F ⟶ G) {m m' : M} {l : m ⟶ m'} {r : m' ⟶ m}
    (η : 𝟙 m ≅ l ≫ r) :
    SquareComm (idNat (θ.app m)) (pasteNat (transSq θ l) (transSq θ r))
      (F.mapUnitIso η).hom (G.mapUnitIso η).hom := by
  have h₀ : LegsComm (θ.naturality (𝟙 m)) (idNat (θ.app m)).symm
      (F.mapId m).hom (G.mapId m).hom := by
    simp [LegsComm, idNat, θ.naturality_id m]
  have h₁ : SquareComm (transSq θ (l ≫ r)) (pasteNat (transSq θ l) (transSq θ r))
      (F.mapComp l r).hom (G.mapComp l r).hom := by
    have h := SquareComm.of_legsComm
      (LegsComm.inv (F.mapComp l r).symm (G.mapComp l r).symm (θ.naturality_sqVPaste l r))
    rw [sqVPaste_symm] at h
    exact h
  exact (SquareComm.inv (F.mapId m) (G.mapId m) (SquareComm.of_legsComm h₀)).comp
    ((SquareComm.of_legsComm (θ.naturality_naturality η.hom)).comp h₁)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

variable (B) in
/-- The square `(1 ▷ (1 ▷ x)) ≫ α• ≅ α• ≫ (1 ▷ x)` of the inverse associativity. -/
def assocInvIdNat (a b : C) {m m' : N} (x : m ⟶ m') :
    B.actHom (𝟙 a) (B.actHom (𝟙 b) x) ≫ B.assoc.inv.app ((a, b), m') ≅
      B.assoc.inv.app ((a, b), m) ≫ B.actHom (𝟙 (MC.tensorObj a b)) x :=
  actInvNat B (𝟙 a) (𝟙 b) x ≪≫
    whiskerLeftIso _ (B.actHomIso (MC.tensorIdIso a b) (Iso.refl x))

/-- The counit of the associativity satisfies the modification law at identities of objects. -/
theorem assocCounitId_squareComm (a b : C) {m m' : N} (x : m ⟶ m') :
    SquareComm (pasteNat (assocInvIdNat B a b x) (B.assocIdNat a b x))
      (idNat (B.actHom (𝟙 a) (B.actHom (𝟙 b) x)))
      (modAppIso B.assoc.counit ((a, b), m)).hom (modAppIso B.assoc.counit ((a, b), m')).hom := by
  have h := assocCounit_squareComm (A := B) (𝟙 a) (𝟙 b) x
  unfold SquareComm at *
  rw [show pasteNat (assocInvIdNat B a b x) (B.assocIdNat a b x) = _ from
    pasteNat_conj_middle (actInvNat B (𝟙 a) (𝟙 b) x)
      (B.actHomIso (MC.tensorIdIso a b) (Iso.refl x)) (B.assocNat (𝟙 a) (𝟙 b) x)]
  exact h

variable {F G : ModuleTwoFunctor A B} (θ : F ⟶ G)

/-- The comparison of a module transformation, read along it. -/
abbrev cmpSq (c : C) (m : M) :
    B.actHom (𝟙 c) (θ.trans.app m) ≫ G.χApp c m ≅ F.χApp c m ≫ θ.trans.app (A.actObj c m) :=
  (θ.comparison c m).symm

/-- The square of the two commutations along a module transformation. -/
abbrev cmpSq₂ (a b : C) (m : M) :=
  pasteNat (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)).symm (cmpSq θ b m)) (cmpSq θ a (A.actObj b m))

/-- The axiom of a module transformation as a square law of the associativity cells. -/
theorem squareComm_assocCell (a b : C) (m : M) :
    SquareComm (pasteNat (cmpSq θ (MC.tensorObj a b) m) (transSq θ.trans (A.assocApp a b m)))
      (pasteNat (B.assocIdNat a b (θ.trans.app m)) (cmpSq₂ θ a b m))
      (F.ω a b m).hom (G.ω a b m).hom := by
  have h := (core_assocPrism_iff (F.ω a b m) (G.ω a b m)
    (θ.trans.naturality (A.assocApp a b m)) (θ.comparison (MC.tensorObj a b) m)
    (θ.comparison a (A.actObj b m))
    (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.comparison b m))
    (B.assocIdNat a b (θ.trans.app m))).1 (θ.assoc_axiom a b m)
  rw [B.actNat_symm] at h
  exact h

/-- **A module transformation carries lift cells to lift cells.** -/
theorem liftCell_transformation (a b : C) (m : M) :
    SquareComm
      (pasteNat (assocInvIdNat B a b (θ.trans.app m)) (cmpSq θ (MC.tensorObj a b) m))
      (pasteNat (cmpSq₂ θ a b m) (transSq θ.trans (A.assoc.inv.app ((a, b), m))))
      (liftCell F a b m).hom (liftCell G a b m).hom :=
  squareComm_mate (squareComm_mapUnitIso θ.trans _)
    (assocCounitId_squareComm a b (θ.trans.app m)) (squareComm_assocCell θ a b m)

end FarTopology.Fusion

end
