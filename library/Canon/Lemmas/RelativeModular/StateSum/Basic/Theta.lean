/-
The theta pairing of the multiplicity spaces.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TrivalentInvariance
import Canon.RelativeModular.Spherical.StateSum

/-!
# The theta pairing

The theta graph with vectors `x : 𝟙 ⟶ A ⊗ (B ⊗ D)` and `y : 𝟙 ⟶ D' ⊗ (B' ⊗ A')`, cut open at `A`,
is the composite `Pivotal.thetaEnd` of two bent vertices. So the pairing `thetaPairing` of three
colours is the number of that composite when the first colour is in the class.

## Main results

* `CategoryTheory.PivotalCategoryB.cutEnd_thetaGraph`: the cut theta graph.
* `FurtherTheory.IsTrivalentAmbidextrous.thetaPairing_eq`: the pairing of the two bent vertices.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The theta graph with the vectors `x`, `y`, cut open at its edge `A`. -/
def thetaEnd {A B D : C} (A' B' D' : C) [ExactPairing A A'] [ExactPairing B' B]
    [ExactPairing D' D] (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) (y : 𝟙_ C ⟶ D' ⊗ (B' ⊗ A')) : A ⟶ A :=
  splitLast A y ≫ (tensorRightHomEquiv D' B' B A).symm (splitLast D' x)

/-- The rows of the theta graph, with the last pair of ends closed round `A`, are the composite of
the two bent vertices. -/
theorem thetaRows_eq {A B D A' B' D' : C} [ExactPairing A A'] [ExactPairing B' B]
    [ExactPairing D' D] (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) (y : 𝟙_ C ⟶ D' ⊗ (B' ⊗ A')) :
    (λ_ A).inv ≫
        (rowLayer [] [] (a := []) (b := [A, B, D]) x ≫
          rowLayer [A, B, D] [] (a := []) (b := [D', B', A']) y ≫
          rowLayer [A, B] [B', A'] (a := [D, D']) (b := []) (ε_ D' D) ≫
          rowLayer [A] [A'] (a := [B, B']) (b := []) (ε_ B' B)) ▷ A ≫
        (α_ A A' A).hom ≫ A ◁ ε_ A A' ≫ (ρ_ A).hom =
      thetaEnd A' B' D' x y := by
  simp only [thetaEnd, rowLayer, rowAppend, rowObj, List.cons_append, List.nil_append, splitLast,
    tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  dsimp only [rowAppend, rowObj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeftIso]
  calc
    _ = 𝟙 _ ⊗≫ x ▷ A ⊗≫ (A ⊗ (B ⊗ D)) ◁ (y ▷ A) ⊗≫
          ((A ◁ (B ◁ (ε_ D' D ▷ B') ⊗≫ ε_ B' B)) ▷ (A' ⊗ A) ≫ (A ⊗ 𝟙_ C) ◁ ε_ A A') ⊗≫
          𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (x ▷ (𝟙_ C ⊗ A) ≫
          (A ⊗ (B ⊗ D)) ◁ (y ▷ A ⊗≫ (D' ⊗ B') ◁ ε_ A A')) ⊗≫
          A ◁ (B ◁ (ε_ D' D ▷ B') ⊗≫ ε_ B' B) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end Pivotal

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- The two ends of a strand as duals. -/
@[instance_reducible]
def flipPairing (e : C × Bool) : ExactPairing (signedEnd id e) (signedEnd id (flipEnd e)) :=
  endPairing rfl

/-- The other end of a strand and the end as duals. -/
@[instance_reducible]
def flipPairing' (e : C × Bool) : ExactPairing (signedEnd id (flipEnd e)) (signedEnd id e) :=
  endPairing (e := flipEnd e) (e' := e) (by simp [flipEnd])

attribute [local instance] flipPairing flipPairing'

/-- The pairing of the two ends of a strand is compatible with the pivotal structure. -/
theorem flipPairing_compatible (e : C × Bool) :
    Pivotal.MatesAgree (signedEnd id e) (signedEnd id (flipEnd e)) (signedEnd id e)
      ((signedEnd id e)ᘁ : C) (𝟙 (signedEnd id e)) :=
  endPairing_compatible rfl _

/-- The pairing of the other end of a strand is compatible with the pivotal structure. -/
theorem flipPairing'_compatible (e : C × Bool) :
    Pivotal.MatesAgree (signedEnd id (flipEnd e)) (signedEnd id e) (signedEnd id (flipEnd e))
      ((signedEnd id (flipEnd e))ᘁ : C) (𝟙 (signedEnd id (flipEnd e))) :=
  endPairing_compatible _ rfl

/-- Turning a vertex carries its first leg round. -/
theorem turnEnds_eq {e₁ e₂ e₃ : C × Bool} (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])) :
    turnEnds x = Pivotal.rotateFirst (A := signedEnd id e₁) (B := signedEnd id e₂)
      (D := signedEnd id e₃) (signedEnd id (flipEnd e₁)) x :=
  denote_map_bendVertex_triple rfl _ x

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem map_comp_four {E : Type*} [Category E] (F : E ⥤ C) {X₀ X₁ X₂ X₃ X₄ : E}
    {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ X₃} {f₄ : X₃ ⟶ X₄}
    {g₁ : F.obj X₀ ⟶ F.obj X₁} {g₂ : F.obj X₁ ⟶ F.obj X₂} {g₃ : F.obj X₂ ⟶ F.obj X₃}
    {g₄ : F.obj X₃ ⟶ F.obj X₄} (h₁ : F.map f₁ = 𝟙 _ ≫ g₁ ≫ 𝟙 _)
    (h₂ : F.map f₂ = 𝟙 _ ≫ g₂ ≫ 𝟙 _) (h₃ : F.map f₃ = 𝟙 _ ≫ g₃ ≫ 𝟙 _)
    (h₄ : F.map f₄ = 𝟙 _ ≫ g₄ ≫ 𝟙 _) :
    F.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄) = g₁ ≫ g₂ ≫ g₃ ≫ g₄ := by
  simp [h₁, h₂, h₃, h₄]

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem leftPartialTrace_unit {Y : C} (f : Y ⟶ Y) :
    Pivotal.leftPartialTrace (𝟙_ C) (𝟙_ C) ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) = f := by
  dsimp only [Pivotal.leftPartialTrace]
  change (λ_ Y).inv ≫ (ρ_ (𝟙_ C)).inv ▷ Y ≫ (α_ (𝟙_ C) (𝟙_ C) Y).hom ≫
    𝟙_ C ◁ ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) Y).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ Y ≫ (λ_ Y).hom = f
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem rightPartialTrace_cap_comp {P N : C} [ExactPairing P N] [ExactPairing N P]
    (low : 𝟙_ C ⟶ P ⊗ N) :
    Pivotal.rightPartialTrace N P (ε_ N P ≫ low : P ⊗ N ⟶ P ⊗ N) =
      (λ_ P).inv ≫ low ▷ P ≫ (α_ P N P).hom ≫ P ◁ ε_ P N ≫ (ρ_ P).hom := by
  dsimp only [Pivotal.rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (P ◁ η_ N P ⊗≫ ε_ N P ▷ P) ⊗≫ low ▷ P ⊗≫ P ◁ ε_ P N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The theta graph cut open is the composite of its two bent vertices. -/
theorem cutEnd_thetaGraph (e₁ e₂ e₃ : C × Bool)
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    (thetaGraph e₁ e₂ e₃ x y).cutEnd =
      Pivotal.thetaEnd (A := signedEnd id e₁) (B := signedEnd id e₂) (D := signedEnd id e₃)
        (signedEnd id (flipEnd e₁)) (signedEnd id (flipEnd e₂)) (signedEnd id (flipEnd e₃))
        x y := by
  have hlow : (denote (graphCoupons C)).map (thetaGraph e₁ e₂ e₃ x y).lower =
      Pivotal.rowLayer [] [] (a := []) (b := endRow id [e₁, e₂, e₃]) x ≫
      Pivotal.rowLayer [signedEnd id e₁, signedEnd id e₂, signedEnd id e₃] [] (a := [])
        (b := endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]) y ≫
      Pivotal.rowLayer [signedEnd id e₁, signedEnd id e₂]
        [signedEnd id (flipEnd e₂), signedEnd id (flipEnd e₁)]
        (a := [signedEnd id e₃, signedEnd id (flipEnd e₃)]) (b := [])
        (ε_ (signedEnd id (flipEnd e₃)) (signedEnd id e₃)) ≫
      Pivotal.rowLayer [signedEnd id e₁] [signedEnd id (flipEnd e₁)]
        (a := [signedEnd id e₂, signedEnd id (flipEnd e₂)]) (b := [])
        (ε_ (signedEnd id (flipEnd e₂)) (signedEnd id e₂)) := by
    refine map_comp_four (denote (graphCoupons C)) ?_ ?_ ?_ ?_
    · exact denote_map_vertexAmong [] [] _ _ _ x rfl rfl rfl rfl
    · exact denote_map_vertexAmong [e₁, e₂, e₃] [] _ _ _ y rfl rfl rfl rfl
    · exact denote_map_capLayer (e := e₃) (e' := flipEnd e₃) rfl (by simp [flipEnd])
        _ _ _ _ _ _ rfl rfl
    · exact denote_map_capLayer (e := e₂) (e' := flipEnd e₂) rfl (by simp [flipEnd])
        _ _ _ _ _ _ rfl rfl
  have hup : (denote (graphCoupons C)).map (thetaGraph e₁ e₂ e₃ x y).upper =
      ε_ (signedEnd id (flipEnd e₁)) (signedEnd id e₁) := by
    refine Eq.trans (b := 𝟙 _ ≫ Pivotal.rowLayer [] [] (a := [signedEnd id e₁,
        signedEnd id (flipEnd e₁)])
      (b := []) (ε_ (signedEnd id (flipEnd e₁)) (signedEnd id e₁)) ≫ 𝟙 _) ?_ ?_
    · exact denote_map_capLayer (e := e₁) (e' := flipEnd e₁) rfl (by simp [flipEnd])
        [] [] _ _ rfl rfl rfl rfl
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    simp only [Pivotal.rowLayer]
    dsimp only [rowAppend, rowObj, endRow, List.map_nil, List.nil_append, List.cons_append,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
      MonoidalCategory.whiskerLeftIso]
    monoidal
  have hRow : ∀ f : signedEnd id e₁ ⊗ signedEnd id (flipEnd e₁) ⟶
      signedEnd id e₁ ⊗ signedEnd id (flipEnd e₁),
      TensorCat.partialTraceMinus pivotalNatIso
        ((thetaGraph e₁ e₂ e₃ x y).rowIso.inv ≫ f ≫ (thetaGraph e₁ e₂ e₃ x y).rowIso.hom) = f := by
    intro f
    have hi : (thetaGraph e₁ e₂ e₃ x y).rowIso =
        (λ_ (signedEnd id e₁ ⊗ signedEnd id (flipEnd e₁))).symm :=
      Iso.ext (show 𝟙 _ ≫ (λ_ _).inv ≫ 𝟙_ C ◁ 𝟙 _ = (λ_ _).inv by simp)
    rw [hi, partialTraceMinus_eq_ptrLeft]
    refine (Pivotal.leftPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _
      matesAgree_id_unit _).symm.trans (leftPartialTrace_unit f)
  dsimp only [MarkedDrawing.cutEnd]
  rw [hlow, hup]
  erw [hRow, partialTracePlus_eq_ptrRight]
  refine (Pivotal.rightPartialTrace_eq_of_matesAgree (signedEnd id (flipEnd e₁)) (signedEnd id e₁) _
    (flipPairing'_compatible e₁) _).symm.trans ?_
  refine (rightPartialTrace_cap_comp (P := signedEnd id e₁) (N := signedEnd id (flipEnd e₁))
    _).trans ?_
  exact Pivotal.thetaRows_eq (A := signedEnd id e₁) (B := signedEnd id e₂)
    (D := signedEnd id e₃) (A' := signedEnd id (flipEnd e₁)) (B' := signedEnd id (flipEnd e₂))
    (D' := signedEnd id (flipEnd e₃)) x y

end CategoryTheory.PivotalCategoryB

namespace FurtherTheory

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] flipPairing flipPairing'

/-- With the first colour in the class the pairing is the number of the two bent vertices. -/
theorem IsTrivalentAmbidextrous.thetaPairing_eq (h : IsTrivalentAmbidextrous k A d)
    {e₁ e₂ e₃ : C × Bool} (h₁ : A e₁.1) (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k A d x y = h.value (h.signedEnd h₁).1
      (Pivotal.thetaEnd (A := PivotalCategoryB.signedEnd id e₁)
        (B := PivotalCategoryB.signedEnd id e₂) (D := PivotalCategoryB.signedEnd id e₃)
        (PivotalCategoryB.signedEnd id (flipEnd e₁)) (PivotalCategoryB.signedEnd id (flipEnd e₂))
        (PivotalCategoryB.signedEnd id (flipEnd e₃)) x y) := by
  rw [thetaPairing, if_pos h₁, MarkedDrawing.cutValue, cutEnd_thetaGraph]
  exact congrArg (· * _) (h.signedEnd h₁).2.symm

end FurtherTheory
