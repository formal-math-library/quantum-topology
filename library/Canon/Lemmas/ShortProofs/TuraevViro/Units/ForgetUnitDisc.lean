/-
Some discs coloured by the unit of the Drinfeld centre made ordinary 2-cells.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.AnyCharacteristic

/-!
# Discs coloured by the unit are ordinary 2-cells

An embedded disc coloured by the unit of the Drinfeld centre differs from an ordinary 2-cell by
a leg coloured by the unit object, which every loop crosses by the unit isomorphisms.  Filling
some such discs, the other discs keeping any colours, is a linear equivalence of the state
spaces which intertwines the cylinder operators, so it identifies the images of the two
operators.  This is the Turaev–Viro side of the unit cells of the presentation: a disc glued
along a circle with the unit colour.

## Main definitions

* `ShortProofs.TuraevViroExtended.unitColoured`, `filledColour`: the colours before and after.
* `ShortProofs.TuraevViroExtended.fillUnitEquiv`: the equivalence of the state spaces.

## Main results

* `ShortProofs.TuraevViroExtended.fillUnitEquiv_comp_cylinder`: it intertwines the cylinder
  operators.
* `ShortProofs.TuraevViroExtended.map_range_cylinder_fillUnit`: it identifies their images.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The colour `y`, or the unit of the Drinfeld centre where `b` is true. -/
def unitColoured : Bool → Option (Center C) → Option (Center C)
  | true, _ => some (𝟙_ (Center C))
  | false, y => y

/-- The colour `y`, or none, an ordinary 2-cell, where `b` is true. -/
def filledColour : Bool → Option (Center C) → Option (Center C)
  | true, _ => none
  | false, y => y

/-- The removal of the leg of a filled disc. -/
def fillWordIso : ∀ (b : Bool) (y : Option (Center C)) (W : C),
    discWord (unitColoured b y) W ≅ discWord (filledColour b y) W
  | true, _, W => λ_ W
  | false, _, _ => Iso.refl _

/-- The removal of the leg is natural in the word of the sides. -/
theorem discMap_comp_fillWordIso : ∀ (b : Bool) (y : Option (Center C)) {W W' : C} (g : W ⟶ W'),
    discMap (unitColoured b y) g ≫ (fillWordIso b y W').hom =
      (fillWordIso b y W).hom ≫ discMap (filledColour b y) g
  | true, _, _, _, g => leftUnitor_naturality g
  | false, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm

end Word

section Vertex

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : StringNet.Orientation M)
  (base : F → D)

include k in
/-- The loop around the marked point of a filled disc becomes the loop of an ordinary 2-cell. -/
theorem discCornerVertex_fillWordIso (a : V → C) (X : E → C) (f : F) :
    ∀ (b : Bool) (y : Option (Center C))
      (ψ : 𝟙_ C ⟶ discWord (unitColoured b y) (boundaryWord M o base X f)),
      discCornerVertex o base a X f (unitColoured b y) ψ ≫ (fillWordIso b y _).hom =
        discCornerVertex o base a X f (filledColour b y) (ψ ≫ (fillWordIso b y _).hom)
  | false, y, ψ =>
      (Category.comp_id _).trans
        (congrArg (discCornerVertex o base a X f y) (Category.comp_id ψ).symm)
  | true, _, ψ => by
      have h := discCornerVertex_unitDisc (k := k) o base a X f (some (𝟙_ (Center C)).2) 1
        (isCrossScalar_tensorUnit k _) ψ
      rw [one_smul] at h
      exact h

end Vertex

section Cells

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : F → D) (b : F → Bool) (Z : F → Option (Center C))

/-- The removal of the legs of the filled discs, on the vertex colours of one labelling. -/
def fillWordEquiv (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (unitColoured (b f) (Z f)) (boundaryWord M o base X f))) ≃ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ discWord (filledColour (b f) (Z f)) (boundaryWord M o base X f)) :=
  PiTensorProduct.congr fun f => Linear.homCongr k (Iso.refl (𝟙_ C)) (fillWordIso (b f) (Z f) _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The removal of the legs on a pure tensor. -/
theorem fillWordEquiv_tprod (X : E → C)
    (x : ∀ f : F, 𝟙_ C ⟶ discWord (unitColoured (b f) (Z f)) (boundaryWord M o base X f)) :
    fillWordEquiv k M o base b Z X (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun f => x f ≫ (fillWordIso (b f) (Z f) _).hom := by
  rw [fillWordEquiv, PiTensorProduct.congr_tprod]
  congr 1
  funext f
  rw [Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]

/-- The removal of the legs commutes with the prisms and the tubes. -/
theorem fillWordEquiv_discLoopsTensor (a : V → C) (X : E → C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord (unitColoured (b f) (Z f)) (boundaryWord M o base X f))) :
    fillWordEquiv k M o base b Z (loopColour o a X)
        (discLoopsTensor k M o base (fun f => unitColoured (b f) (Z f)) a X x) =
      discLoopsTensor k M o base (fun f => filledColour (b f) (Z f)) a X
        (fillWordEquiv k M o base b Z X x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, discLoopsTensor, PiTensorProduct.map_tprod, fillWordEquiv_tprod,
      LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
    funext f
    exact discCornerVertex_fillWordIso (k := k) o base a X f (b f) (Z f) (x f)
  | add x x' hx hx' => simp only [map_add, hx, hx']

end Cells

section Space

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (b : F → Bool) (Z : F → Option (Center C))

omit [IsSpherical C] in
/-- The removal of the legs commutes with the vertical 2-cells. -/
theorem fillWordEquiv_discProject (X X' : E → C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶
      discWord (unitColoured (b f) (Z f)) (boundaryWord M o base.1 X f))) :
    fillWordEquiv k M o base.1 b Z X'
        (discProject k M o base.1 (fun f => unitColoured (b f) (Z f)) X X' x) =
      discProject k M o base.1 (fun f => filledColour (b f) (Z f)) X X'
        (fillWordEquiv k M o base.1 b Z X x) := by
  classical
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  unfold discProject
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, PiTensorProduct.map_tprod, fillWordEquiv_tprod, Linear.rightComp_apply]
    congr 2
    funext f
    rw [Category.assoc, Category.assoc, discMap_comp_fillWordIso]
  | add x x' hx hx' => simp only [map_add, hx, hx']

open Classical in
/-- **Filling discs coloured by the unit.**  The equivalence of the state spaces in which the
discs chosen by `b` are coloured by the unit of the Drinfeld centre, or are ordinary 2-cells. -/
def fillUnitEquiv :
    extendedStateSpace k C M o base (fun f => unitColoured (b f) (Z f)) ≃ₗ[k]
      extendedStateSpace k C M o base (fun f => filledColour (b f) (Z f)) :=
  DFinsupp.mapRange.linearEquiv fun l : E → SimpleClass C =>
    fillWordEquiv k M o base.1 b Z fun e => (l e).out

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The equivalence keeps the labelling of the edges. -/
theorem fillUnitEquiv_discLabelIncl (l : E → SimpleClass C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord (unitColoured (b f) (Z f))
      (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    fillUnitEquiv k M o base b Z (discLabelIncl k M o base _ l x) =
      discLabelIncl k M o base (fun f => filledColour (b f) (Z f)) l
        (fillWordEquiv k M o base.1 b Z (fun e => (l e).out) x) := by
  classical
  exact (DFinsupp.mapRange_single (f := fun l : E → SimpleClass C =>
    ⇑(fillWordEquiv k M o base.1 b Z fun e => (l e).out)) (hf := fun _ => map_zero _))

/-- The equivalence intertwines the cylinder operators. -/
theorem fillUnitEquiv_comp_cylinder
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    (fillUnitEquiv k M o base b Z).toLinearMap ∘ₗ
        TuraevViro.cylinderOperator k M o base (fun f => unitColoured (b f) (Z f)) r =
      TuraevViro.cylinderOperator k M o base (fun f => filledColour (b f) (Z f)) r ∘ₗ
        (fillUnitEquiv k M o base b Z).toLinearMap := by
  classical
  refine discLabelIncl_hom_ext k M o base _ fun l x => ?_
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    fillUnitEquiv_discLabelIncl, cylinder_discLabelIncl, cylinder_discLabelIncl, map_smul]
  congr 1
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
  rw [fillUnitEquiv_discLabelIncl]
  congr 2
  exact (fillWordEquiv_discProject k M o base b Z _ _ _).trans
    (congrArg _ (fillWordEquiv_discLoopsTensor k M o base.1 b Z _ _ x))

/-- The equivalence identifies the images of the cylinder operators. -/
theorem map_range_cylinder_fillUnit
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Submodule.map (fillUnitEquiv k M o base b Z).toLinearMap
        (LinearMap.range
          (TuraevViro.cylinderOperator k M o base (fun f => unitColoured (b f) (Z f)) r)) =
      LinearMap.range
        (TuraevViro.cylinderOperator k M o base (fun f => filledColour (b f) (Z f)) r) := by
  rw [← LinearMap.range_comp, fillUnitEquiv_comp_cylinder]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

end Space

end ShortProofs.TuraevViroExtended

end
