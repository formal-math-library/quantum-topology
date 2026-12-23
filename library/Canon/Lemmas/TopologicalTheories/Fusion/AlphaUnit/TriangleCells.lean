/-
The open triangle of the unit cancellations as squares.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Cells
import Canon.Lemmas.Bicategory.UnitTriangle

/-!
# The open triangle of the cancellations

The unit equation of the two cancellations with the join of inverse associativities, written as
squares along the associator, the left and the right unitor. Either cancellation in it determines
the other.

* `FarTopology.Fusion.UnitTriangleRel`: the relation of two cancellations.
* `FarTopology.Fusion.unitTriangleRel_canonical`: the triangles satisfy it.
* `FarTopology.Fusion.UnitTriangleRel.right_unique`,
  `FarTopology.Fusion.UnitTriangleRel.left_unique`: uniqueness.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o o₁ o₂ o₃ o₄ o₅ o₆ : Q}

/-- The square of a join below an identity, with rebracketed ends. -/
def plainJoinSquare {S : o ⟶ o₁} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃} {W : o₃ ⟶ o₄} {p' : o₁ ⟶ o₅}
    {q' : o₅ ⟶ o₄} (j : p ≫ q ≫ W ≅ p' ≫ q') :
    𝟙 o ≫ ((S ≫ p') ≫ q') ≅ ((S ≫ p) ≫ q) ≫ W :=
  λ_ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso S j.symm ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm

/-- The square of a cancellation followed by a naturality square. -/
def plainCancelSquare {x : o ⟶ o₁} {y : o₁ ⟶ o₂} {z : o₂ ⟶ o} {e₀ : o ⟶ o₃} {g : o₂ ⟶ o₄}
    {w : o₄ ⟶ o₃} (K : x ≫ y ≫ z ≅ 𝟙 o) (n : z ≫ e₀ ≅ g ≫ w) :
    𝟙 o ≫ e₀ ≅ ((x ≫ y) ≫ g) ≫ w :=
  whiskerRightIso K.symm e₀ ≪≫ whiskerRightIso (α_ x y z).symm e₀ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (x ≫ y) n ≪≫ (α_ _ _ _).symm

/-- An equation of two composites is a relation of squares. -/
theorem core_unitTriangle {S : o ⟶ o₁} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃} {W : o₃ ⟶ o₄}
    {p' : o₁ ⟶ o₅} {q' : o₅ ⟶ o₄} {V : o₄ ⟶ o₆} {T : o₃ ⟶ o₆} {e₀ : o ⟶ o₆} {za : o₂ ⟶ o}
    {zl : o₅ ⟶ o} (j : p ≫ q ≫ W ≅ p' ≫ q') (mid : W ≫ V ≅ T) (nR : za ≫ e₀ ≅ q ≫ T)
    (nL : zl ≫ e₀ ≅ q' ≫ V) (R : S ≫ p ≫ za ≅ 𝟙 o) (L : S ≫ p' ≫ zl ≅ 𝟙 o)
    (h : 𝟙 (S ≫ p ≫ q ≫ W ≫ V) ⊗≫ (S ≫ p ≫ q) ◁ mid.hom ⊗≫ (S ≫ p) ◁ nR.inv ⊗≫
        R.hom ▷ e₀ ⊗≫ 𝟙 e₀ =
      𝟙 _ ⊗≫ S ◁ j.hom ▷ V ⊗≫ (S ≫ p') ◁ nL.inv ⊗≫ L.hom ▷ e₀ ⊗≫ 𝟙 e₀) :
    LegsComm (sqVPaste (plainJoinSquare j) (plainCancelSquare L nL)) (plainCancelSquare R nR)
      (λ_ (𝟙 o)).hom mid.hom := by
  have key : ((S ≫ p) ≫ q) ◁ mid.hom ≫ (plainCancelSquare R nR).inv ≫ (λ_ e₀).hom =
      (sqVPaste (plainJoinSquare j) (plainCancelSquare L nL)).inv ≫
        (λ_ (𝟙 o)).hom ▷ e₀ ≫ (λ_ e₀).hom := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (S ≫ p ≫ q ≫ W ≫ V) ⊗≫ (S ≫ p ≫ q) ◁ mid.hom ⊗≫ (S ≫ p) ◁ nR.inv ⊗≫
            R.hom ▷ e₀ ⊗≫ 𝟙 e₀) := by
        simp only [plainCancelSquare, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
          whiskerLeftIso_inv]
        bicategory
      _ = _ := by
        rw [h]
        simp only [plainCancelSquare, plainJoinSquare, sqVPaste, Iso.trans_inv, Iso.symm_inv,
          whiskerRightIso_inv, whiskerLeftIso_inv]
        bicategory
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at key
  unfold LegsComm
  rw [Iso.comp_inv_eq] at key
  rw [key]
  simp

/-- The cancellation at the top is determined. -/
theorem plainCancelSquare_injective {x : o ⟶ o₁} {y : o₁ ⟶ o₂} {z : o₂ ⟶ o} {e₀ : o ⟶ o₃}
    {g : o₂ ⟶ o₄} {w : o₄ ⟶ o₃} {f : o₃ ⟶ o} (e : e₀ ≫ f ≅ 𝟙 o) {n : z ≫ e₀ ≅ g ≫ w}
    {K K' : x ≫ y ≫ z ≅ 𝟙 o} (h : plainCancelSquare K n = plainCancelSquare K' n) : K = K' := by
  have h' : K.inv ▷ e₀ = K'.inv ▷ e₀ := by
    have e := congrArg Iso.hom h
    simp only [plainCancelSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom] at e
    exact (cancel_mono _).1 e
  exact Iso.symm_eq_iff.1 (Iso.ext (eq_of_whiskerRight e h') : K.symm = K'.symm)

/-- Squares below a given square are determined by the pasting. -/
theorem sqVPaste_left_cancel {a a' b' : Q} {p : o ⟶ o} {p₂ : o ⟶ o} {x : o ⟶ a} {y : o ⟶ a'}
    {z : o ⟶ b'} {u : a ⟶ a'} {v : a' ⟶ b'} (F : p ≫ y ≅ x ≫ u) {n m : p₂ ≫ z ≅ y ≫ v}
    (e : p ≅ 𝟙 o) (h : (sqVPaste F n).hom = (sqVPaste F m).hom) : n = m := by
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    cancel_epi] at h
  rw [← Category.assoc, ← Category.assoc (p ◁ m.hom), cancel_mono, cancel_mono] at h
  exact Iso.ext (whiskerLeft_cancel_of_retract (f := 𝟙 o) (p := p) (λ_ p ≪≫ e) h)

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (a c : C) (y : M)

/-- The section, then two inverse associativities. -/
abbrev unitEndLeft : A.actObj a (A.actObj c y) ⟶
    A.actObj (MC.tensorObj (MC.tensorObj a MC.tensorUnit.unit) c) y :=
  (A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫
      actInvApp A a MC.tensorUnit.unit (A.actObj c y)) ≫
    actInvApp A (MC.tensorObj a MC.tensorUnit.unit) c y

/-- The section, then two nested inverse associativities. -/
abbrev unitEndRight : A.actObj a (A.actObj c y) ⟶
    A.actObj (MC.tensorObj a (MC.tensorObj MC.tensorUnit.unit c)) y :=
  (A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫
      A.actHom (𝟙 a) (actInvApp A MC.tensorUnit.unit c y)) ≫
    actInvApp A a (MC.tensorObj MC.tensorUnit.unit c) y

/-- The type of a middle cancellation at `c ▷ y`. -/
abbrev RightCancel (z : M) :=
  A.actHom (𝟙 a) (unitSection A z) ≫ actInvApp A a MC.tensorUnit.unit z ≫
      A.actHom (MC.tensorUnit.rApp a) (𝟙 z) ≅ 𝟙 (A.actObj a z)

/-- The type of a left cancellation under `a`. -/
abbrev LeftCancel :=
  A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫
      A.actHom (𝟙 a) (actInvApp A MC.tensorUnit.unit c y) ≫
      A.actHom (𝟙 a) (A.actHom (MC.tensorUnit.lApp c) (𝟙 y)) ≅
    𝟙 (A.actObj a (A.actObj c y))

/-- The square of the join. -/
abbrev unitJoinSquare :
    𝟙 (A.actObj a (A.actObj c y)) ≫ unitEndRight A a c y ≅
      unitEndLeft A a c y ≫ A.actHom (MC.assocApp a MC.tensorUnit.unit c) (𝟙 y) :=
  plainJoinSquare (joinCell A a MC.tensorUnit.unit c y)

/-- The square of a left cancellation. -/
abbrev unitLeftSquare (L : LeftCancel A a c y) :
    𝟙 (A.actObj a (A.actObj c y)) ≫ actInvApp A a c y ≅
      unitEndRight A a c y ≫ A.actHom (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 y) :=
  plainCancelSquare L (actInvMidNat A a (MC.tensorUnit.lApp c) y)

/-- The square of a middle cancellation. -/
abbrev unitRightSquare (R : RightCancel A a (A.actObj c y)) :
    𝟙 (A.actObj a (A.actObj c y)) ≫ actInvApp A a c y ≅
      unitEndLeft A a c y ≫ A.actHom (MC.tensorHom (MC.tensorUnit.rApp a) (𝟙 c)) (𝟙 y) :=
  plainCancelSquare R (actInvIdNat A (MC.tensorUnit.rApp a) c y)

/-- The open triangle of two cancellations. -/
def UnitTriangleRel (R : RightCancel A a (A.actObj c y)) (L : LeftCancel A a c y) : Prop :=
  LegsComm (sqVPaste (unitJoinSquare A a c y) (unitLeftSquare A a c y L))
    (unitRightSquare A a c y R) (λ_ (𝟙 (A.actObj a (A.actObj c y)))).hom
    (middleImage A a c y).hom

/-- **The triangles satisfy the relation.** -/
theorem unitTriangleRel_canonical :
    UnitTriangleRel A a c y (unitRightCell A a (A.actObj c y)) (actUnitLeftCell A a c y) :=
  core_unitTriangle (joinCell A a MC.tensorUnit.unit c y) (middleImage A a c y)
    (actInvIdNat A (MC.tensorUnit.rApp a) c y) (actInvMidNat A a (MC.tensorUnit.lApp c) y)
    (unitRightCell A a (A.actObj c y)) (actUnitLeftCell A a c y) (joinCell_unitPrism A a c y)

variable {A a c y}

/-- A middle cancellation is determined by the left one. -/
theorem UnitTriangleRel.right_unique {R R' : RightCancel A a (A.actObj c y)}
    {L : LeftCancel A a c y} (h : UnitTriangleRel A a c y R L)
    (h' : UnitTriangleRel A a c y R' L) : R = R' :=
  plainCancelSquare_injective (actCounit A a c y)
    (Iso.ext ((cancel_epi _).1 (h.trans h'.symm)))

/-- A left cancellation is determined by the middle one. -/
theorem UnitTriangleRel.left_unique {R : RightCancel A a (A.actObj c y)}
    {L L' : LeftCancel A a c y} (h : UnitTriangleRel A a c y R L)
    (h' : UnitTriangleRel A a c y R L') : L = L' :=
  plainCancelSquare_injective (actCounit A a c y)
    (sqVPaste_left_cancel _ (Iso.refl _) ((cancel_mono _).1 (h.symm.trans h')))

end FarTopology.Fusion

end
