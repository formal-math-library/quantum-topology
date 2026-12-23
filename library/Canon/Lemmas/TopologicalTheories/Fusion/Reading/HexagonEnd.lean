/-
The two hexagon laws of a central homomorphism into the opposite tensor product, from readings.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Hexagon
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd

/-!
# The hexagon laws at an object, from readings

The two pastings of each hexagon law of a central homomorphism into the endofunctors of a module
agree at an object as soon as their cells read there as cells of the module for which the two
shorter pastings agree.

* `FarTopology.Fusion.hexagonImageSide`, `FarTopology.Fusion.hexagonTargetSide`: the two shapes of
  pasting.
* `FarTopology.Fusion.OppEnd.firstHexagon_of_readings`: the first law.
* `FarTopology.Fusion.OppEnd.secondHexagon_of_readings`: the second law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
open HigherFusion.LinearModuleEnd (cellApp cellIso)

noncomputable section

namespace FarTopology.Fusion

section Shapes

variable {Q : Type*} [Bicategory Q]

/-- The side of a hexagon law through the image of a hexagonator. -/
abbrev hexagonImageSide {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₈ o₀' r₂ r₂' r₃ r₄ o₉ : Q}
    {F₁ : o₀ ⟶ o₁} {F₂ : o₁ ⟶ o₂} {F₃ : o₂ ⟶ o₃} {F₄ : o₃ ⟶ o₄} {F₅ : o₄ ⟶ o₅} {Ga : o₂ ⟶ o₆}
    {Gb : o₆ ⟶ o₈} {Gc : o₈ ⟶ o₅} {T₁ : o₀ ⟶ o₀'} {P : o₀' ⟶ r₃} {R : r₃ ⟶ o₆} {hbd : r₃ ⟶ r₄}
    {R₂ : r₄ ⟶ o₈} {T₂ : o₀' ⟶ r₂} {S : r₂ ⟶ r₄} {T₃ : r₂ ⟶ r₂'} {T₄ : r₂' ⟶ o₉} {T₅ : o₉ ⟶ o₅}
    (hex : F₃ ≫ F₄ ≫ F₅ ≅ Ga ≫ Gb ≫ Gc) (ω₁ : F₁ ≫ F₂ ≫ Ga ≅ T₁ ≫ P ≫ R)
    (u₁ : hbd ≫ R₂ ≅ R ≫ Gb) (sq : P ≫ hbd ≅ T₂ ≫ S) (ω₂ : S ≫ R₂ ≫ Gc ≅ T₃ ≫ T₄ ≫ T₅)
    :
    F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅ ≅ T₁ ≫ T₂ ≫ T₃ ≫ T₄ ≫ T₅ :=
  whiskerLeftIso F₁ (whiskerLeftIso F₂ hex) ≪≫
        whiskerLeftIso F₁ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ω₁ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso u₁.symm _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerRightIso sq _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ω₂)

/-- The side of a hexagon law through the hexagonator of the target. -/
abbrev hexagonTargetSide {o₀ o₁ o₂ o₃ o₄ o₅ o₁₀ o₁₁ o₉ r₁ r₁' o₀' r₂ r₂' : Q}
    {F₁ : o₀ ⟶ o₁} {F₂ : o₁ ⟶ o₂} {F₃ : o₂ ⟶ o₃} {F₄ : o₃ ⟶ o₄} {F₅ : o₄ ⟶ o₅}
    {N : o₁ ⟶ o₁₀} {R₃ : o₁₀ ⟶ o₃} {Nh : o₀ ⟶ r₁} {Sba : r₁ ⟶ o₁₀} {T' : r₁ ⟶ r₁'}
    {Qc : r₁' ⟶ o₁₁} {R₄ : o₁₁ ⟶ o₄} {N₂ : o₁₁ ⟶ o₉} {T₅ : o₉ ⟶ o₅} {Nh₂ : r₁' ⟶ r₂'}
    {T₄ : r₂' ⟶ o₉} {T₁ : o₀ ⟶ o₀'} {T₂ : o₀' ⟶ r₂} {T₃ : r₂ ⟶ r₂'}
    (nat₁ : N ≫ R₃ ≅ F₂ ≫ F₃) (t : F₁ ≫ N ≅ Nh ≫ Sba) (ω₃ : Sba ≫ R₃ ≫ F₄ ≅ T' ≫ Qc ≫ R₄)
    (nat₂ : N₂ ≫ T₅ ≅ R₄ ≫ F₅) (t' : Qc ≫ N₂ ≅ Nh₂ ≫ T₄)
    (mono : T₁ ≫ T₂ ≫ T₃ ≅ Nh ≫ T' ≫ Nh₂) :
    F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅ ≅ T₁ ≫ T₂ ≫ T₃ ≫ T₄ ≫ T₅ :=
  whiskerLeftIso F₁ ((α_ F₂ F₃ (F₄ ≫ F₅)).symm) ≪≫
        whiskerLeftIso _ (whiskerRightIso nat₁.symm _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso t _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ whiskerLeftIso _ (whiskerRightIso ω₃ _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ nat₂.symm)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso t' _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso mono.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

/-- The cell between two bracketings of a composite with trivial factors. -/
abbrev middleUnit {a b c : Q} (f : a ⟶ b) (g : b ⟶ c) :
    𝟙 a ≫ (f ≫ g) ≫ 𝟙 c ⟶ f ≫ 𝟙 b ≫ g :=
  𝟙 (𝟙 a ≫ (f ≫ g) ≫ 𝟙 c) ⊗≫ 𝟙 (f ≫ 𝟙 b ≫ g)

/-- The image of an inverse square is the inverse of the image. -/
theorem mapSquare_symm_hom {R : Type*} [Bicategory R] (G : Q ⥤ᵖ R)
    {a b c d : Q} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    (G.mapSquare n.symm).hom = (G.mapSquare n).inv := by
  simp [Pseudofunctor.mapSquare]
  rfl

end Shapes

namespace OppEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The component of the first shape is the pasting of the components. -/
theorem cellApp_hexagonImageSide {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₈ o₀' r₂ r₂' r₃ r₄ o₉ : LinearModuleEnd k A}
    {F₁ : o₀ ⟶ o₁} {F₂ : o₁ ⟶ o₂} {F₃ : o₂ ⟶ o₃} {F₄ : o₃ ⟶ o₄} {F₅ : o₄ ⟶ o₅} {Ga : o₂ ⟶ o₆}
    {Gb : o₆ ⟶ o₈} {Gc : o₈ ⟶ o₅} {T₁ : o₀ ⟶ o₀'} {P : o₀' ⟶ r₃} {R : r₃ ⟶ o₆} {hbd : r₃ ⟶ r₄}
    {R₂ : r₄ ⟶ o₈} {T₂ : o₀' ⟶ r₂} {S : r₂ ⟶ r₄} {T₃ : r₂ ⟶ r₂'} {T₄ : r₂' ⟶ o₉} {T₅ : o₉ ⟶ o₅}
    (hex : F₃ ≫ F₄ ≫ F₅ ≅ Ga ≫ Gb ≫ Gc) (ω₁ : F₁ ≫ F₂ ≫ Ga ≅ T₁ ≫ P ≫ R)
    (u₁ : hbd ≫ R₂ ≅ R ≫ Gb) (sq : P ≫ hbd ≅ T₂ ≫ S) (ω₂ : S ≫ R₂ ≫ Gc ≅ T₃ ≫ T₄ ≫ T₅)
    (m : M) :
    cellApp k A (hexagonImageSide hex ω₁ u₁ sq ω₂).hom m =
      let f₁ := F₁.hom.trans.app m
      let f₂ := F₂.hom.trans.app m
      let ga := Ga.hom.trans.app m
      let gb := Gb.hom.trans.app m
      let gc := Gc.hom.trans.app m
      let t₁ := T₁.hom.trans.app m
      let p := P.hom.trans.app m
      let r := R.hom.trans.app m
      let hb := hbd.hom.trans.app m
      let r₂' := R₂.hom.trans.app m
      let t₂ := T₂.hom.trans.app m
      let s := S.hom.trans.app m
      f₁ ◁ f₂ ◁ (cellIso k A hex m).hom ≫ f₁ ◁ (α_ f₂ ga (gb ≫ gc)).inv ≫
        (α_ f₁ (f₂ ≫ ga) (gb ≫ gc)).inv ≫ (cellIso k A ω₁ m).hom ▷ (gb ≫ gc) ≫
        (α_ t₁ (p ≫ r) (gb ≫ gc)).hom ≫ t₁ ◁ (α_ p r (gb ≫ gc)).hom ≫
        t₁ ◁ p ◁ (α_ r gb gc).inv ≫ t₁ ◁ p ◁ ((cellIso k A u₁ m).inv ▷ gc) ≫
        t₁ ◁ p ◁ (α_ hb r₂' gc).hom ≫ t₁ ◁ (α_ p hb (r₂' ≫ gc)).inv ≫
        t₁ ◁ ((cellIso k A sq m).hom ▷ (r₂' ≫ gc)) ≫
        t₁ ◁ (α_ t₂ s (r₂' ≫ gc)).hom ≫ t₁ ◁ t₂ ◁ (cellIso k A ω₂ m).hom :=
  rfl

/-- The component of the second shape is the pasting of the components. -/
theorem cellApp_hexagonTargetSide
    {o₀ o₁ o₂ o₃ o₄ o₅ o₁₀ o₁₁ o₉ r₁ r₁' o₀' r₂ r₂' : LinearModuleEnd k A}
    {F₁ : o₀ ⟶ o₁} {F₂ : o₁ ⟶ o₂} {F₃ : o₂ ⟶ o₃} {F₄ : o₃ ⟶ o₄} {F₅ : o₄ ⟶ o₅}
    {N : o₁ ⟶ o₁₀} {R₃ : o₁₀ ⟶ o₃} {Nh : o₀ ⟶ r₁} {Sba : r₁ ⟶ o₁₀} {T' : r₁ ⟶ r₁'}
    {Qc : r₁' ⟶ o₁₁} {R₄ : o₁₁ ⟶ o₄} {N₂ : o₁₁ ⟶ o₉} {T₅ : o₉ ⟶ o₅} {Nh₂ : r₁' ⟶ r₂'}
    {T₄ : r₂' ⟶ o₉} {T₁ : o₀ ⟶ o₀'} {T₂ : o₀' ⟶ r₂} {T₃ : r₂ ⟶ r₂'}
    (nat₁ : N ≫ R₃ ≅ F₂ ≫ F₃) (t : F₁ ≫ N ≅ Nh ≫ Sba) (ω₃ : Sba ≫ R₃ ≫ F₄ ≅ T' ≫ Qc ≫ R₄)
    (nat₂ : N₂ ≫ T₅ ≅ R₄ ≫ F₅) (t' : Qc ≫ N₂ ≅ Nh₂ ≫ T₄)
    (mono : T₁ ≫ T₂ ≫ T₃ ≅ Nh ≫ T' ≫ Nh₂) (m : M) :
    cellApp k A (hexagonTargetSide nat₁ t ω₃ nat₂ t' mono).hom m =
      let f₁ := F₁.hom.trans.app m
      let f₂ := F₂.hom.trans.app m
      let f₃ := F₃.hom.trans.app m
      let f₄ := F₄.hom.trans.app m
      let f₅ := F₅.hom.trans.app m
      let n := N.hom.trans.app m
      let r₃ := R₃.hom.trans.app m
      let nh := Nh.hom.trans.app m
      let sb := Sba.hom.trans.app m
      let t'' := T'.hom.trans.app m
      let qc := Qc.hom.trans.app m
      let r₄ := R₄.hom.trans.app m
      let n₂ := N₂.hom.trans.app m
      let t₅ := T₅.hom.trans.app m
      let nh₂ := Nh₂.hom.trans.app m
      let t₄ := T₄.hom.trans.app m
      let t₁ := T₁.hom.trans.app m
      let t₂ := T₂.hom.trans.app m
      let t₃ := T₃.hom.trans.app m
      f₁ ◁ (α_ f₂ f₃ (f₄ ≫ f₅)).inv ≫ f₁ ◁ ((cellIso k A nat₁ m).inv ▷ (f₄ ≫ f₅)) ≫
        f₁ ◁ (α_ n r₃ (f₄ ≫ f₅)).hom ≫ (α_ f₁ n (r₃ ≫ f₄ ≫ f₅)).inv ≫
        (cellIso k A t m).hom ▷ (r₃ ≫ f₄ ≫ f₅) ≫ (α_ nh sb (r₃ ≫ f₄ ≫ f₅)).hom ≫
        nh ◁ sb ◁ (α_ r₃ f₄ f₅).inv ≫ nh ◁ (α_ sb (r₃ ≫ f₄) f₅).inv ≫
        nh ◁ ((cellIso k A ω₃ m).hom ▷ f₅) ≫ nh ◁ (α_ t'' (qc ≫ r₄) f₅).hom ≫
        nh ◁ t'' ◁ (α_ qc r₄ f₅).hom ≫ nh ◁ t'' ◁ qc ◁ (cellIso k A nat₂ m).inv ≫
        nh ◁ t'' ◁ (α_ qc n₂ t₅).inv ≫ nh ◁ t'' ◁ ((cellIso k A t' m).hom ▷ t₅) ≫
        nh ◁ t'' ◁ (α_ nh₂ t₄ t₅).hom ≫ nh ◁ (α_ t'' nh₂ (t₄ ≫ t₅)).inv ≫
        (α_ nh (t'' ≫ nh₂) (t₄ ≫ t₅)).inv ≫ (cellIso k A mono m).inv ▷ (t₄ ≫ t₅) ≫
        (α_ t₁ (t₂ ≫ t₃) (t₄ ≫ t₅)).hom ≫ t₁ ◁ (α_ t₂ t₃ (t₄ ≫ t₅)).hom :=
  rfl

/-- **The first hexagon law at an object, from readings.** -/
theorem firstHexagon_of_readings
    {X Y Z AB BA BD AD DA W₁ W₂ W₃ W₄ W₅ W₆ : LinearModuleEnd k A} (m : M)
    (χab : (tensorAssociator k A).tensorObj X Y ⟶ AB)
    (χba : (tensorAssociator k A).tensorObj Y X ⟶ BA)
    (χbd : (tensorAssociator k A).tensorObj Y Z ⟶ BD)
    (χad : (tensorAssociator k A).tensorObj X Z ⟶ AD)
    (χda : (tensorAssociator k A).tensorObj Z X ⟶ DA)
    (χ₁ : (tensorAssociator k A).tensorObj AB Z ⟶ W₁)
    (χ₂ : (tensorAssociator k A).tensorObj X BD ⟶ W₂)
    (χ₃ : (tensorAssociator k A).tensorObj BA Z ⟶ W₃)
    (χ₄ : (tensorAssociator k A).tensorObj Y AD ⟶ W₄)
    (χ₅ : (tensorAssociator k A).tensorObj Y DA ⟶ W₅)
    (χ₆ : (tensorAssociator k A).tensorObj BD X ⟶ W₆)
    {F₃ : W₁ ⟶ W₃} {F₄ : W₃ ⟶ W₄} {F₅ : W₄ ⟶ W₅} {Ga : W₁ ⟶ W₂} {Gb : W₂ ⟶ W₆} {Gc : W₆ ⟶ W₅}
    (βab : AB ⟶ BA) (βad : AD ⟶ DA)
    (hY : (tensorAssociator k A).tensorObj X Y ⟶ (tensorAssociator k A).tensorObj Y X)
    (hZ : (tensorAssociator k A).tensorObj X Z ⟶ (tensorAssociator k A).tensorObj Z X)
    (hBD : (tensorAssociator k A).tensorObj X BD ⟶ (tensorAssociator k A).tensorObj BD X)
    (hYZ : (tensorAssociator k A).tensorObj X ((tensorAssociator k A).tensorObj Y Z) ⟶
      (tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj Y Z) X)
    (hex : F₃ ≫ F₄ ≫ F₅ ≅ Ga ≫ Gb ≫ Gc)
    (ω₁ : (tensorAssociator k A).tensorHom χab (𝟙 Z) ≫ χ₁ ≫ Ga ≅
      (tensorAssociator k A).assocApp X Y Z ≫ (tensorAssociator k A).tensorHom (𝟙 X) χbd ≫ χ₂)
    (u₁ : hBD ≫ χ₆ ≅ χ₂ ≫ Gb)
    (sq : (tensorAssociator k A).tensorHom (𝟙 X) χbd ≫ hBD ≅
      hYZ ≫ (tensorAssociator k A).tensorHom χbd (𝟙 X))
    (ω₂ : (tensorAssociator k A).tensorHom χbd (𝟙 X) ≫ χ₆ ≫ Gc ≅
      (tensorAssociator k A).assocApp Y Z X ≫ (tensorAssociator k A).tensorHom (𝟙 Y) χda ≫ χ₅)
    (nat₁ : (tensorAssociator k A).tensorHom βab (𝟙 Z) ≫ χ₃ ≅ χ₁ ≫ F₃)
    (uab : hY ≫ χba ≅ χab ≫ βab)
    (ω₃ : (tensorAssociator k A).tensorHom χba (𝟙 Z) ≫ χ₃ ≫ F₄ ≅
      (tensorAssociator k A).assocApp Y X Z ≫ (tensorAssociator k A).tensorHom (𝟙 Y) χad ≫ χ₄)
    (nat₂ : (tensorAssociator k A).tensorHom (𝟙 Y) βad ≫ χ₅ ≅ χ₄ ≫ F₅)
    (uad : hZ ≫ χda ≅ χad ≫ βad)
    (mono : (tensorAssociator k A).assocApp X Y Z ≫ hYZ ≫ (tensorAssociator k A).assocApp Y Z X ≅
      (tensorAssociator k A).tensorHom hY (𝟙 Z) ≫ (tensorAssociator k A).assocApp Y X Z ≫
        (tensorAssociator k A).tensorHom (𝟙 Y) hZ)
    {jab : X.1.obj (Y.1.obj (Z.1.obj m)) ⟶ AB.1.obj (Z.1.obj m)}
    {jba : Y.1.obj (X.1.obj (Z.1.obj m)) ⟶ BA.1.obj (Z.1.obj m)}
    {jbd : Y.1.obj (Z.1.obj m) ⟶ BD.1.obj m}
      {jbd' : Y.1.obj (Z.1.obj (X.1.obj m)) ⟶ BD.1.obj (X.1.obj m)}
    {jad : X.1.obj (Z.1.obj m) ⟶ AD.1.obj m} {jda : Z.1.obj (X.1.obj m) ⟶ DA.1.obj m}
    {j₁ : AB.1.obj (Z.1.obj m) ⟶ W₁.1.obj m} {j₂ : X.1.obj (BD.1.obj m) ⟶ W₂.1.obj m}
    {j₃ : BA.1.obj (Z.1.obj m) ⟶ W₃.1.obj m} {j₄ : Y.1.obj (AD.1.obj m) ⟶ W₄.1.obj m}
    {j₅ : Y.1.obj (DA.1.obj m) ⟶ W₅.1.obj m} {j₆ : BD.1.obj (X.1.obj m) ⟶ W₆.1.obj m}
    {f₃ : W₁.1.obj m ⟶ W₃.1.obj m} {f₄ : W₃.1.obj m ⟶ W₄.1.obj m} {f₅ : W₄.1.obj m ⟶ W₅.1.obj m}
    {ga : W₁.1.obj m ⟶ W₂.1.obj m} {gb : W₂.1.obj m ⟶ W₆.1.obj m} {gc : W₆.1.obj m ⟶ W₅.1.obj m}
    {bab : AB.1.obj (Z.1.obj m) ⟶ BA.1.obj (Z.1.obj m)} {bad : AD.1.obj m ⟶ DA.1.obj m}
    {ny : X.1.obj (Y.1.obj (Z.1.obj m)) ⟶ Y.1.obj (X.1.obj (Z.1.obj m))}
    {nz : X.1.obj (Z.1.obj m) ⟶ Z.1.obj (X.1.obj m)}
    {nbd : X.1.obj (BD.1.obj m) ⟶ BD.1.obj (X.1.obj m)}
    (eab : χab.hom.trans.app (Z.1.obj m) ≅ jab) (eba : χba.hom.trans.app (Z.1.obj m) ≅ jba)
    (ebd : χbd.hom.trans.app m ≅ jbd) (ebd' : χbd.hom.trans.app (X.1.obj m) ≅ jbd')
    (ead : χad.hom.trans.app m ≅ jad) (eda : χda.hom.trans.app m ≅ jda)
    (e₁ : χ₁.hom.trans.app m ≅ j₁) (e₂ : χ₂.hom.trans.app m ≅ j₂) (e₃ : χ₃.hom.trans.app m ≅ j₃)
    (e₄ : χ₄.hom.trans.app m ≅ j₄) (e₅ : χ₅.hom.trans.app m ≅ j₅) (e₆ : χ₆.hom.trans.app m ≅ j₆)
    (ef₃ : F₃.hom.trans.app m ≅ f₃) (ef₄ : F₄.hom.trans.app m ≅ f₄) (ef₅ : F₅.hom.trans.app m ≅ f₅)
    (ega : Ga.hom.trans.app m ≅ ga) (egb : Gb.hom.trans.app m ≅ gb) (egc : Gc.hom.trans.app m ≅ gc)
    (eby : βab.hom.trans.app (Z.1.obj m) ≅ bab) (ebz : βad.hom.trans.app m ≅ bad)
    (ey : hY.hom.trans.app (Z.1.obj m) ≅ ny) (ez : hZ.hom.trans.app m ≅ nz)
    (ehb : hBD.hom.trans.app m ≅ nbd) (eyz : hYZ.hom.trans.app m ≅ ny ≫ Y.1.map nz)
    (hex' : f₃ ≫ f₄ ≫ f₅ ≅ ga ≫ gb ≫ gc) (ω₁' : jab ≫ j₁ ≫ ga ≅ X.1.map jbd ≫ j₂)
    (u₁' : nbd ≫ j₆ ≅ j₂ ≫ gb) (κ : (ny ≫ Y.1.map nz) ≫ jbd' ≅ X.1.map jbd ≫ nbd)
    (ω₂' : jbd' ≫ j₆ ≫ gc ≅ Y.1.map jda ≫ j₅) (nat₁' : bab ≫ j₃ ≅ j₁ ≫ f₃)
    (uab' : ny ≫ jba ≅ jab ≫ bab) (ω₃' : jba ≫ j₃ ≫ f₄ ≅ Y.1.map jad ≫ j₄)
    (nat₂' : Y.1.map bad ≫ j₅ ≅ j₄ ≫ f₅) (uad' : nz ≫ jda ≅ jad ≫ bad)
    (h_hex : Reads (cellApp k A hex.hom m) (readComp ef₃ (readComp ef₄ ef₅))
      (readComp ega (readComp egb egc)) hex'.hom)
    (h_ω₁ : Reads (cellApp k A ω₁.hom m)
      (readComp (readRight k A χab Z m ≪≫ eab) (readComp e₁ ega))
      (readComp (readAssoc k A X Y Z m) (readComp (readLeft k A X χbd m ≪≫ X.1.map₂Iso ebd) e₂))
      (ω₁'.hom ≫ (λ_ (X.1.map jbd ≫ j₂)).inv))
    (h_u₁ : Reads (cellApp k A u₁.hom m) (readComp ehb e₆) (readComp e₂ egb) u₁'.hom)
    (h_sq : Reads (cellApp k A sq.hom m)
      (readComp (readLeft k A X χbd m ≪≫ X.1.map₂Iso ebd) ehb)
      (readComp eyz (readRight k A χbd X m ≪≫ ebd')) κ.inv)
    (h_ω₂ : Reads (cellApp k A ω₂.hom m)
      (readComp (readRight k A χbd X m ≪≫ ebd') (readComp e₆ egc))
      (readComp (readAssoc k A Y Z X m) (readComp (readLeft k A Y χda m ≪≫ Y.1.map₂Iso eda) e₅))
      (ω₂'.hom ≫ (λ_ (Y.1.map jda ≫ j₅)).inv))
    (h_nat₁ : Reads (cellApp k A nat₁.hom m) (readComp (readRight k A βab Z m ≪≫ eby) e₃)
      (readComp e₁ ef₃) nat₁'.hom)
    (h_uab : Reads (cellApp k A uab.hom (Z.1.obj m)) (readComp ey eba) (readComp eab eby) uab'.hom)
    (h_ω₃ : Reads (cellApp k A ω₃.hom m)
      (readComp (readRight k A χba Z m ≪≫ eba) (readComp e₃ ef₄))
      (readComp (readAssoc k A Y X Z m) (readComp (readLeft k A Y χad m ≪≫ Y.1.map₂Iso ead) e₄))
      (ω₃'.hom ≫ (λ_ (Y.1.map jad ≫ j₄)).inv))
    (h_nat₂ : Reads (cellApp k A nat₂.hom m)
      (readComp (readLeft k A Y βad m ≪≫ Y.1.map₂Iso ebz) e₅) (readComp e₄ ef₅) nat₂'.hom)
    (h_uad : Reads (cellApp k A uad.hom m) (readComp ez eda) (readComp ead ebz) uad'.hom)
    (h_mono : Reads (cellApp k A mono.hom m)
      (readComp (readAssoc k A X Y Z m) (readComp eyz (readAssoc k A Y Z X m)))
      (readComp (readRight k A hY Z m ≪≫ ey)
        (readComp (readAssoc k A Y X Z m) (readLeft k A Y hZ m ≪≫ Y.1.map₂Iso ez)))
      (middleUnit ny (Y.1.map nz)))
    (h' : 𝟙 (jab ≫ j₁ ≫ f₃ ≫ f₄ ≫ f₅) ⊗≫ jab ◁ j₁ ◁ hex'.hom ⊗≫ ω₁'.hom ▷ (gb ≫ gc) ⊗≫
        X.1.map jbd ◁ (u₁'.inv ▷ gc) ⊗≫ κ.inv ▷ (j₆ ≫ gc) ⊗≫
        (ny ≫ Y.1.map nz) ◁ ω₂'.hom ⊗≫ 𝟙 (ny ≫ Y.1.map nz ≫ Y.1.map jda ≫ j₅) =
      𝟙 (jab ≫ j₁ ≫ f₃ ≫ f₄ ≫ f₅) ⊗≫ (jab ◁ nat₁'.inv) ▷ (f₄ ≫ f₅) ⊗≫
        uab'.inv ▷ (j₃ ≫ f₄ ≫ f₅) ⊗≫ ny ◁ (ω₃'.hom ▷ f₅) ⊗≫
        (ny ≫ Y.1.map jad) ◁ nat₂'.inv ⊗≫ (ny ◁ (Y.1.toPseudofunctor.mapSquare uad').inv) ▷ j₅ ⊗≫
        𝟙 (ny ≫ Y.1.map nz ≫ Y.1.map jda ≫ j₅)) :
    cellApp k A (hexagonImageSide hex ω₁ u₁ sq ω₂).hom m =
      cellApp k A (hexagonTargetSide nat₁ ((tensorAssociator k A).tensorNat uab.symm (Iso.refl
        (𝟙 Z ≫ 𝟙 Z)))
        ω₃ nat₂ ((tensorAssociator k A).tensorNat (Iso.refl (𝟙 Y ≫ 𝟙 Y)) uad.symm) mono).hom m := by
  refine (cellApp_hexagonImageSide k A hex ω₁ u₁ sq ω₂ m).trans
    (Eq.trans ?_ (cellApp_hexagonTargetSide k A nat₁ ((tensorAssociator k A).tensorNat uab.symm
        (Iso.refl (𝟙 Z ≫ 𝟙 Z))) ω₃ nat₂
      ((tensorAssociator k A).tensorNat (Iso.refl (𝟙 Y ≫ 𝟙 Y)) uad.symm) mono m).symm)
  exact core_hexagonJoined_eq_hexagonSplit
    (readRight k A χab Z m ≪≫ eab) e₁ ef₃ ef₄ ef₅ ega egb egc (readAssoc k A X Y Z m)
    (readAssoc k A Y Z X m) (readAssoc k A Y X Z m) (readLeft k A X χbd m ≪≫ X.1.map₂Iso ebd) e₂
    ehb e₆ eyz (readRight k A χbd X m ≪≫ ebd') (readLeft k A Y χda m ≪≫ Y.1.map₂Iso eda) e₅
    (readRight k A βab Z m ≪≫ eby) e₃ (readRight k A hY Z m ≪≫ ey)
    (readRight k A χba Z m ≪≫ eba) (readLeft k A Y χad m ≪≫ Y.1.map₂Iso ead) e₄
    (readLeft k A Y βad m ≪≫ Y.1.map₂Iso ebz) (readLeft k A Y hZ m ≪≫ Y.1.map₂Iso ez)
    _ hex' _ ω₁' _ u₁' _ κ _ ω₂' _ nat₁' _ uab' _ ω₃' _ nat₂' _ (Y.1.toPseudofunctor.mapSquare uad')
    _ h_hex h_ω₁ h_u₁ h_sq h_ω₂ h_nat₁
    ((reads_tensorNat_right k A uab.symm Z m).transComp
      (Reads.inv (η := cellIso k A uab (Z.1.obj m)) (η' := uab') h_uab))
    h_ω₃ h_nat₂
    (((reads_tensorNat_left k A Y uad.symm m).transComp
      (Reads.mapSquare Y.1.toPseudofunctor (n := (cellIso k A uad m).symm) (n' := uad'.symm)
        (Reads.inv (η := cellIso k A uad m) (η' := uad') h_uad))).of_eq rfl
      (mapSquare_symm_hom Y.1.toPseudofunctor uad'))
    h_mono h'

/-- **The second hexagon law at an object, from readings.** -/
theorem secondHexagon_of_readings
    {X Y Z AB BD DB AD DA W₁ W₂ W₃ W₄ W₅ W₆ : LinearModuleEnd k A} (m : M)
    (χab : (tensorAssociator k A).tensorObj X Y ⟶ AB)
    (χbd : (tensorAssociator k A).tensorObj Y Z ⟶ BD)
    (χdb : (tensorAssociator k A).tensorObj Z Y ⟶ DB)
    (χad : (tensorAssociator k A).tensorObj X Z ⟶ AD)
    (χda : (tensorAssociator k A).tensorObj Z X ⟶ DA)
    (χ₁ : (tensorAssociator k A).tensorObj AB Z ⟶ W₁)
    (χ₂ : (tensorAssociator k A).tensorObj X BD ⟶ W₂)
    (χ₃ : (tensorAssociator k A).tensorObj X DB ⟶ W₃)
    (χ₄ : (tensorAssociator k A).tensorObj AD Y ⟶ W₄)
    (χ₅ : (tensorAssociator k A).tensorObj DA Y ⟶ W₅)
    (χ₆ : (tensorAssociator k A).tensorObj Z AB ⟶ W₆)
    {F₃ : W₂ ⟶ W₃} {F₄ : W₃ ⟶ W₄} {F₅ : W₄ ⟶ W₅} {Ga : W₂ ⟶ W₁} {Gb : W₁ ⟶ W₆} {Gc : W₆ ⟶ W₅}
    (βbd : BD ⟶ DB) (βad : AD ⟶ DA)
    (hY : (tensorAssociator k A).tensorObj Y Z ⟶ (tensorAssociator k A).tensorObj Z Y)
    (hX : (tensorAssociator k A).tensorObj X Z ⟶ (tensorAssociator k A).tensorObj Z X)
    (hAB : (tensorAssociator k A).tensorObj AB Z ⟶ (tensorAssociator k A).tensorObj Z AB)
    (hXY : (tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj X Y) Z ⟶
      (tensorAssociator k A).tensorObj Z ((tensorAssociator k A).tensorObj X Y))
    (hex : F₃ ≫ F₄ ≫ F₅ ≅ Ga ≫ Gb ≫ Gc)
    (ω₁ : (tensorAssociator k A).tensorHom (𝟙 X) χbd ≫ χ₂ ≫ Ga ≅
      (tensorAssociator k A).assocInvApp X Y Z ≫
        (tensorAssociator k A).tensorHom χab (𝟙 Z) ≫ χ₁)
    (u₁ : hAB ≫ χ₆ ≅ χ₁ ≫ Gb)
    (sq : (tensorAssociator k A).tensorHom χab (𝟙 Z) ≫ hAB ≅
      hXY ≫ (tensorAssociator k A).tensorHom (𝟙 Z) χab)
    (ω₂ : (tensorAssociator k A).tensorHom (𝟙 Z) χab ≫ χ₆ ≫ Gc ≅
      (tensorAssociator k A).assocInvApp Z X Y ≫
        (tensorAssociator k A).tensorHom χda (𝟙 Y) ≫ χ₅)
    (nat₁ : (tensorAssociator k A).tensorHom (𝟙 X) βbd ≫ χ₃ ≅ χ₂ ≫ F₃)
    (ubd : hY ≫ χdb ≅ χbd ≫ βbd)
    (ω₃ : (tensorAssociator k A).tensorHom (𝟙 X) χdb ≫ χ₃ ≫ F₄ ≅
      (tensorAssociator k A).assocInvApp X Z Y ≫
        (tensorAssociator k A).tensorHom χad (𝟙 Y) ≫ χ₄)
    (nat₂ : (tensorAssociator k A).tensorHom βad (𝟙 Y) ≫ χ₅ ≅ χ₄ ≫ F₅)
    (uad : hX ≫ χda ≅ χad ≫ βad)
    (mono : (tensorAssociator k A).assocInvApp X Y Z ≫ hXY ≫
        (tensorAssociator k A).assocInvApp Z X Y ≅
      (tensorAssociator k A).tensorHom (𝟙 X) hY ≫ (tensorAssociator k A).assocInvApp X Z Y ≫
        (tensorAssociator k A).tensorHom hX (𝟙 Y))
    {jab : X.1.obj (Y.1.obj (Z.1.obj m)) ⟶ AB.1.obj (Z.1.obj m)}
    {jab' : X.1.obj (Y.1.obj m) ⟶ AB.1.obj m}
    {jbd : Y.1.obj (Z.1.obj m) ⟶ BD.1.obj m} {jdb : Z.1.obj (Y.1.obj m) ⟶ DB.1.obj m}
    {jad : X.1.obj (Z.1.obj (Y.1.obj m)) ⟶ AD.1.obj (Y.1.obj m)}
    {jda : Z.1.obj (X.1.obj (Y.1.obj m)) ⟶ DA.1.obj (Y.1.obj m)}
    {j₁ : AB.1.obj (Z.1.obj m) ⟶ W₁.1.obj m} {j₂ : X.1.obj (BD.1.obj m) ⟶ W₂.1.obj m}
    {j₃ : X.1.obj (DB.1.obj m) ⟶ W₃.1.obj m} {j₄ : AD.1.obj (Y.1.obj m) ⟶ W₄.1.obj m}
    {j₅ : DA.1.obj (Y.1.obj m) ⟶ W₅.1.obj m} {j₆ : Z.1.obj (AB.1.obj m) ⟶ W₆.1.obj m}
    {f₃ : W₂.1.obj m ⟶ W₃.1.obj m} {f₄ : W₃.1.obj m ⟶ W₄.1.obj m} {f₅ : W₄.1.obj m ⟶ W₅.1.obj m}
    {ga : W₂.1.obj m ⟶ W₁.1.obj m} {gb : W₁.1.obj m ⟶ W₆.1.obj m} {gc : W₆.1.obj m ⟶ W₅.1.obj m}
    {bbd : BD.1.obj m ⟶ DB.1.obj m} {bad : AD.1.obj (Y.1.obj m) ⟶ DA.1.obj (Y.1.obj m)}
    {ny : Y.1.obj (Z.1.obj m) ⟶ Z.1.obj (Y.1.obj m)}
    {nx : X.1.obj (Z.1.obj (Y.1.obj m)) ⟶ Z.1.obj (X.1.obj (Y.1.obj m))}
    {nab : AB.1.obj (Z.1.obj m) ⟶ Z.1.obj (AB.1.obj m)}
    (eab : χab.hom.trans.app (Z.1.obj m) ≅ jab) (eab' : χab.hom.trans.app m ≅ jab')
    (ebd : χbd.hom.trans.app m ≅ jbd) (edb : χdb.hom.trans.app m ≅ jdb)
    (ead : χad.hom.trans.app (Y.1.obj m) ≅ jad) (eda : χda.hom.trans.app (Y.1.obj m) ≅ jda)
    (e₁ : χ₁.hom.trans.app m ≅ j₁) (e₂ : χ₂.hom.trans.app m ≅ j₂) (e₃ : χ₃.hom.trans.app m ≅ j₃)
    (e₄ : χ₄.hom.trans.app m ≅ j₄) (e₅ : χ₅.hom.trans.app m ≅ j₅) (e₆ : χ₆.hom.trans.app m ≅ j₆)
    (ef₃ : F₃.hom.trans.app m ≅ f₃) (ef₄ : F₄.hom.trans.app m ≅ f₄) (ef₅ : F₅.hom.trans.app m ≅ f₅)
    (ega : Ga.hom.trans.app m ≅ ga) (egb : Gb.hom.trans.app m ≅ gb) (egc : Gc.hom.trans.app m ≅ gc)
    (ebbd : βbd.hom.trans.app m ≅ bbd) (ebad : βad.hom.trans.app (Y.1.obj m) ≅ bad)
    (ey : hY.hom.trans.app m ≅ ny) (ex : hX.hom.trans.app (Y.1.obj m) ≅ nx)
    (eh : hAB.hom.trans.app m ≅ nab) (exy : hXY.hom.trans.app m ≅ X.1.map ny ≫ nx)
    (hex' : f₃ ≫ f₄ ≫ f₅ ≅ ga ≫ gb ≫ gc) (ω₁' : X.1.map jbd ≫ j₂ ≫ ga ≅ jab ≫ j₁)
    (u₁' : nab ≫ j₆ ≅ j₁ ≫ gb) (κ : (X.1.map ny ≫ nx) ≫ Z.1.map jab' ≅ jab ≫ nab)
    (ω₂' : Z.1.map jab' ≫ j₆ ≫ gc ≅ jda ≫ j₅) (nat₁' : X.1.map bbd ≫ j₃ ≅ j₂ ≫ f₃)
    (ubd' : ny ≫ jdb ≅ jbd ≫ bbd) (ω₃' : X.1.map jdb ≫ j₃ ≫ f₄ ≅ jad ≫ j₄)
    (nat₂' : bad ≫ j₅ ≅ j₄ ≫ f₅) (uad' : nx ≫ jda ≅ jad ≫ bad)
    (h_hex : Reads (cellApp k A hex.hom m) (readComp ef₃ (readComp ef₄ ef₅))
      (readComp ega (readComp egb egc)) hex'.hom)
    (h_ω₁ : Reads (cellApp k A ω₁.hom m)
      (readComp (readLeft k A X χbd m ≪≫ X.1.map₂Iso ebd) (readComp e₂ ega))
      (readComp (readAssocInv k A X Y Z m) (readComp (readRight k A χab Z m ≪≫ eab) e₁))
      (ω₁'.hom ≫ (λ_ (jab ≫ j₁)).inv))
    (h_u₁ : Reads (cellApp k A u₁.hom m) (readComp eh e₆) (readComp e₁ egb) u₁'.hom)
    (h_sq : Reads (cellApp k A sq.hom m) (readComp (readRight k A χab Z m ≪≫ eab) eh)
      (readComp exy (readLeft k A Z χab m ≪≫ Z.1.map₂Iso eab')) κ.inv)
    (h_ω₂ : Reads (cellApp k A ω₂.hom m)
      (readComp (readLeft k A Z χab m ≪≫ Z.1.map₂Iso eab') (readComp e₆ egc))
      (readComp (readAssocInv k A Z X Y m) (readComp (readRight k A χda Y m ≪≫ eda) e₅))
      (ω₂'.hom ≫ (λ_ (jda ≫ j₅)).inv))
    (h_nat₁ : Reads (cellApp k A nat₁.hom m)
      (readComp (readLeft k A X βbd m ≪≫ X.1.map₂Iso ebbd) e₃) (readComp e₂ ef₃) nat₁'.hom)
    (h_ubd : Reads (cellApp k A ubd.hom m) (readComp ey edb) (readComp ebd ebbd) ubd'.hom)
    (h_ω₃ : Reads (cellApp k A ω₃.hom m)
      (readComp (readLeft k A X χdb m ≪≫ X.1.map₂Iso edb) (readComp e₃ ef₄))
      (readComp (readAssocInv k A X Z Y m) (readComp (readRight k A χad Y m ≪≫ ead) e₄))
      (ω₃'.hom ≫ (λ_ (jad ≫ j₄)).inv))
    (h_nat₂ : Reads (cellApp k A nat₂.hom m) (readComp (readRight k A βad Y m ≪≫ ebad) e₅)
      (readComp e₄ ef₅) nat₂'.hom)
    (h_uad : Reads (cellApp k A uad.hom (Y.1.obj m)) (readComp ex eda) (readComp ead ebad)
      uad'.hom)
    (h_mono : Reads (cellApp k A mono.hom m)
      (readComp (readAssocInv k A X Y Z m) (readComp exy (readAssocInv k A Z X Y m)))
      (readComp (readLeft k A X hY m ≪≫ X.1.map₂Iso ey)
        (readComp (readAssocInv k A X Z Y m) (readRight k A hX Y m ≪≫ ex)))
      (middleUnit (X.1.map ny) nx))
    (h' : 𝟙 (X.1.map jbd ≫ j₂ ≫ f₃ ≫ f₄ ≫ f₅) ⊗≫ X.1.map jbd ◁ j₂ ◁ hex'.hom ⊗≫
        ω₁'.hom ▷ (gb ≫ gc) ⊗≫ jab ◁ (u₁'.inv ▷ gc) ⊗≫ κ.inv ▷ (j₆ ≫ gc) ⊗≫
        (X.1.map ny ≫ nx) ◁ ω₂'.hom ⊗≫ 𝟙 (X.1.map ny ≫ nx ≫ jda ≫ j₅) =
      𝟙 (X.1.map jbd ≫ j₂ ≫ f₃ ≫ f₄ ≫ f₅) ⊗≫ (X.1.map jbd ◁ nat₁'.inv) ▷ (f₄ ≫ f₅) ⊗≫
        (X.1.toPseudofunctor.mapSquare ubd').inv ▷ (j₃ ≫ f₄ ≫ f₅) ⊗≫
        X.1.map ny ◁ (ω₃'.hom ▷ f₅) ⊗≫ (X.1.map ny ≫ jad) ◁ nat₂'.inv ⊗≫
        (X.1.map ny ◁ uad'.inv) ▷ j₅ ⊗≫ 𝟙 (X.1.map ny ≫ nx ≫ jda ≫ j₅)) :
    cellApp k A (hexagonImageSide hex ω₁ u₁ sq ω₂).hom m =
      cellApp k A (hexagonTargetSide nat₁
        ((tensorAssociator k A).tensorNat (Iso.refl (𝟙 X ≫ 𝟙 X)) ubd.symm) ω₃ nat₂
        ((tensorAssociator k A).tensorNat uad.symm (Iso.refl (𝟙 Y ≫ 𝟙 Y))) mono).hom m := by
  refine (cellApp_hexagonImageSide k A hex ω₁ u₁ sq ω₂ m).trans
    (Eq.trans ?_ (cellApp_hexagonTargetSide k A nat₁
      ((tensorAssociator k A).tensorNat (Iso.refl (𝟙 X ≫ 𝟙 X)) ubd.symm) ω₃ nat₂
      ((tensorAssociator k A).tensorNat uad.symm (Iso.refl (𝟙 Y ≫ 𝟙 Y))) mono m).symm)
  exact core_hexagonJoined_eq_hexagonSplit
    (readLeft k A X χbd m ≪≫ X.1.map₂Iso ebd) e₂ ef₃ ef₄ ef₅ ega egb egc
    (readAssocInv k A X Y Z m) (readAssocInv k A Z X Y m) (readAssocInv k A X Z Y m)
    (readRight k A χab Z m ≪≫ eab) e₁ eh e₆ exy (readLeft k A Z χab m ≪≫ Z.1.map₂Iso eab')
    (readRight k A χda Y m ≪≫ eda) e₅ (readLeft k A X βbd m ≪≫ X.1.map₂Iso ebbd) e₃
    (readLeft k A X hY m ≪≫ X.1.map₂Iso ey) (readLeft k A X χdb m ≪≫ X.1.map₂Iso edb)
    (readRight k A χad Y m ≪≫ ead) e₄ (readRight k A βad Y m ≪≫ ebad)
    (readRight k A hX Y m ≪≫ ex)
    _ hex' _ ω₁' _ u₁' _ κ _ ω₂' _ nat₁' _ (X.1.toPseudofunctor.mapSquare ubd') _ ω₃' _ nat₂' _
    uad' _ h_hex h_ω₁ h_u₁ h_sq h_ω₂ h_nat₁
    (((reads_tensorNat_left k A X ubd.symm m).transComp
      (Reads.mapSquare X.1.toPseudofunctor (n := (cellIso k A ubd m).symm) (n' := ubd'.symm)
        (Reads.inv (η := cellIso k A ubd m) (η' := ubd') h_ubd))).of_eq rfl
      (mapSquare_symm_hom X.1.toPseudofunctor ubd'))
    h_ω₃ h_nat₂
    ((reads_tensorNat_right k A uad.symm Y m).transComp
      (Reads.inv (η := cellIso k A uad (Y.1.obj m)) (η' := uad') h_uad))
    h_mono h'

end OppEnd

end FarTopology.Fusion

end
