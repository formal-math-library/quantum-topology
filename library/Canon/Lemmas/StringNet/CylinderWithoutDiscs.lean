/-
The operator of the cylinder over an extended surface without discs.
-/
import Canon.Lemmas.StringNet.ExtendedCylinder

/-!
# The cylinder over a surface without discs

The operator of the cylinder over an extended surface (`TuraevViro.cylinderOperator`) is written
with the words of the 2-cells and of the embedded discs.  On a surface without discs it is the state
sum of the cylinder (`StringNet.cylinderStateSum`).

## Main results

* `StringNet.comp_cylinderOperator_of_eq_none`
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **On a surface without discs** the operator of the cylinder is the state sum of the cylinder. -/
theorem comp_cylinderOperator_of_eq_none {Y : F → Option (Center C)} (hY : ∀ f, Y f = none)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (Φ : extendedStateSpace k C M o base Y →ₗ[k] stateSpace k C M o base)
    (hΦ : ∀ (l : E → SimpleClass C)
      (x : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)),
      Φ (discLabelIncl k M o base Y l (PiTensorProduct.tprod k x)) =
        labelIncl k C M o base.1 l (PiTensorProduct.tprod k fun f =>
          x f ≫ eqToHom (by rw [hY f]; rfl))) :
    Φ ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
      weightedCylinderSum k M o base.1 r.1 ∘ₗ Φ := by
  classical
  obtain rfl : Y = fun _ => none := funext hY
  let b : F → Option (HalfBraiding (𝟙_ C)) := fun _ => none
  have hΦ' : ∀ l y, Φ (discLabelIncl k M o base (fun f => unitDisc (b f)) l y) =
      labelIncl k C M o base.1 l (unitDiscEquiv o base.1 b (fun e => (l e).out) y) := fun l => by
    refine LinearMap.congr_fun (f := Φ ∘ₗ discLabelIncl k M o base (fun f => unitDisc (b f)) l)
      (g := labelIncl k C M o base.1 l ∘ₗ
        (unitDiscEquiv o base.1 b fun e => (l e).out).toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
    exact (hΦ l x).trans (congrArg (labelIncl k C M o base.1 l)
      (unitDiscEquiv_tprod o base.1 b _ x).symm)
  refine discLabelIncl_hom_ext k M o base _ fun l y => ?_
  have hfinF : Finite F := Finite.of_surjective M.face M.face_surjective
  obtain ⟨T, hT, hTl⟩ := exists_cylinderOperator_eq_smul k M o base (fun f => unitDisc (b f)) r
  have h := unitDisc_apply_discLabelIncl k M o base b (fun _ _ => 1) (fun _ _ => rfl) _ T hTl Φ
    hΦ' l y
  simp only [finprod_one, mul_one] at h
  have h3 := toModule_apply_labelIncl k M o base.1
    (fun l : E → SimpleClass C => ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
      ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
        (labelIncl k C M o base.1 l' ∘ₗ
          project k M o base.1 (loopColour o (fun v => (κ v).out) fun e => (l e).out)
            (fun e => (l' e).out) ∘ₗ
          loopsTensor k M o base.1 (fun v => (κ v).out) fun e => (l e).out))
    l (unitDiscEquiv o base.1 b (fun e => (l e).out) y)
  refine (congrArg Φ (LinearMap.congr_fun hT _)).trans ?_
  refine (map_smul Φ _ _).trans ?_
  refine (congrArg (fun z => (∑ᶠ i : SimpleClass C,
    PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • z) (h.trans h3.symm)).trans ?_
  exact congrArg (weightedCylinderSum k M o base.1 r.1) (hΦ' l y).symm

end StringNet
