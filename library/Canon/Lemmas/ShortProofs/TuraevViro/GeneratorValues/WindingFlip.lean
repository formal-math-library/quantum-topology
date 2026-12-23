/-
The flip of the edge of a tube to the edge wound once more around it, on the state spaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingBases

/-!
# The flip that winds the edge of a tube

Reading the tube from the edge, adding the edge wound once more around it, reading the two
2-cells from the old edge and erasing it is an isomorphism of the state spaces of the tube.  It
intertwines the cylinder operators, in every characteristic.

## Main definitions

* `colourCast`: the states with equal colours of the 2-cells.
* `windFlip`: the isomorphism.

## Main results

* `windFlip_comp_cylinder`: it intertwines the cylinder operators.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat
open TuraevViro (cylinderOperator)
open TuraevViro.Excision (eraseEdgeState eraseEdgeState_comp_cylinder rebaseState
  rebaseState_comp_cylinder)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D]

section Cast

variable (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {Y Y' : F → Option (Center C)}
  (hY : ∀ a, Y a = Y' a)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The states with equal colours of the 2-cells. -/
def colourCast : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y' :=
  (funext hY : Y = Y') ▸ LinearEquiv.refl k _

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- Equal colours on the vertices of a labelling. -/
theorem colourCast_tprod (l : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    colourCast k M o base hY (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k M o base Y' l
        (PiTensorProduct.tprod k fun f => ψ f ≫ eqToHom (by rw [hY f])) := by
  obtain rfl : Y = Y' := funext hY
  simp [colourCast]

/-- Equal colours intertwine the cylinder operators. -/
theorem colourCast_comp_cylinder
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    (colourCast k M o base hY).toLinearMap ∘ₗ cylinderOperator k M o base Y r =
      cylinderOperator k M o base Y' r ∘ₗ (colourCast k M o base hY).toLinearMap := by
  obtain rfl : Y = Y' := funext hY
  rfl

end Cast

variable {M : CombinatorialMapB D V E F} (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)
  (hv : M.vert (base.1 f) ≠ M.vert (base.1 g)) (Y : F → Option (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The discs of the tube keep their first sides. -/
theorem tubeBase_eq_tubeBase' {a : {a : F // a ≠ g}} (ha : tubeColours f g Y a ≠ none) :
    (tubeBase M base h).1 a = (tubeBase' M base h).1 a := by
  classical
  by_cases hf : a.1 = f
  · exact absurd (if_pos hf) ha
  · simp [tubeBase, tubeBase', hf]

include hv in
omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The discs of the tube with two edges keep their first sides. -/
theorem windBase₁_eq_windBase₂ {a : F}
    (ha : tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a) ≠ none) :
    (windBase₁ M base h).1 a = (windBase₂ M base h).1 a := by
  classical
  rw [tubeColours_faceMap base h hv] at ha
  have h' : ¬(a = f ∨ a = g) := fun e => ha (if_pos e)
  push Not at h'
  simp [windBase₁, windBase₂, h'.1, h'.2]

/-- **The flip of the edge of the tube to the edge wound once more around it.** -/
def windFlip :
    extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) ≃ₗ[k]
      extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) :=
  ((rebaseState k (base := tubeBase M base h) (base' := tubeBase' M base h)
      (tubeOrientation base o h) (tubeColours f g Y)
      (fun _ ha => tubeBase_eq_tubeBase' base h Y ha) r).trans
    (eraseEdgeState k (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
      (tubeColours_faceMap_face base h hv Y) r).symm).trans
  ((rebaseState k (base := windBase₁ M base h) (base' := windBase₂ M base h)
      (windOrientation base h o)
      (fun a => tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a))
      (fun _ ha => windBase₁_eq_windBase₂ base h hv Y ha) r).trans
    ((colourCast k (windMap M base h) (windOrientation base h o) (windBase₂ M base h)
      fun a => (tubeColours_faceMap base h hv Y a).trans
        (tubeColours_faceMap_inclusion base h hv Y a).symm).trans
      (eraseEdgeState k (eraseCompatible_windMap_inclusion base h o hv) (tubeColours f g Y)
        (tubeColours_faceMap_inclusion_face base h hv Y) r)))

/-- **The flip intertwines the cylinder operators.** -/
theorem windFlip_comp_cylinder :
    (windFlip k o base h hv Y r).toLinearMap ∘ₗ cylinderOperator k (tubeMap M base h)
        (tubeOrientation base o h) (tubeBase M base h) (tubeColours f g Y) r =
      cylinderOperator k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
          (tubeColours f g Y) r ∘ₗ (windFlip k o base h hv Y r).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun (rebaseState_comp_cylinder k (base := tubeBase M base h)
    (base' := tubeBase' M base h) (tubeOrientation base o h) (tubeColours f g Y)
    (fun _ ha => tubeBase_eq_tubeBase' base h Y ha) r) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  simp only [windFlip, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [h1]
  generalize rebaseState k (base := tubeBase M base h) (base' := tubeBase' M base h)
    (tubeOrientation base o h) (tubeColours f g Y)
    (fun _ ha => tubeBase_eq_tubeBase' base h Y ha) r x = y
  have h2 := LinearMap.congr_fun (eraseEdgeState_comp_cylinder k
    (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
    (tubeColours_faceMap_face base h hv Y) r)
    ((eraseEdgeState k (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
      (tubeColours_faceMap_face base h hv Y) r).symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
  have h3 := congrArg (eraseEdgeState k (eraseCompatible_windMap base h o hv)
    (tubeColours f g Y) (tubeColours_faceMap_face base h hv Y) r).symm h2
  simp only [LinearEquiv.symm_apply_apply] at h3
  refine (congrArg _ (congrArg _ (congrArg _ h3.symm))).trans ?_
  generalize (eraseEdgeState k (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
      (tubeColours_faceMap_face base h hv Y) r).symm y = z
  have h4 := LinearMap.congr_fun (rebaseState_comp_cylinder k (base := windBase₁ M base h)
    (base' := windBase₂ M base h) (windOrientation base h o)
    (fun a => tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a))
    (fun _ ha => windBase₁_eq_windBase₂ base h hv Y ha) r) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h4
  refine (congrArg _ (congrArg _ h4)).trans ?_
  generalize rebaseState k (base := windBase₁ M base h)
    (base' := windBase₂ M base h) (windOrientation base h o)
    (fun a => tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a))
    (fun _ ha => windBase₁_eq_windBase₂ base h hv Y ha) r z = w
  have h5 := LinearMap.congr_fun (colourCast_comp_cylinder k (windMap M base h)
    (windOrientation base h o) (windBase₂ M base h) (fun a =>
      (tubeColours_faceMap base h hv Y a).trans
        (tubeColours_faceMap_inclusion base h hv Y a).symm) r) w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h5
  refine (congrArg _ h5).trans ?_
  exact LinearMap.congr_fun (eraseEdgeState_comp_cylinder k
    (eraseCompatible_windMap_inclusion base h o hv) (tubeColours f g Y)
    (tubeColours_faceMap_inclusion_face base h hv Y) r) _

end ShortProofs.TuraevViroExtended
