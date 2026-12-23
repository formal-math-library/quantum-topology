import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.LeftDual
import Canon.Other.Proofs.HopfAlgebra.Ribbon.Reverse

/-!
# Braiding and twist of the modules over a ribbon Hopf algebra

A universal R-matrix of a Hopf algebra makes its category of finite-dimensional modules braided:
the braiding is the action of the R-matrix followed by the flip; its antipode is bijective, so
they have left and right duals. A ribbon element makes it a ribbon category: the twist is the action
of the inverse of the ribbon element.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct Coalgebra

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- The action of `H ⊗ H` on the tensor product of two modules, factor by factor. -/
def pairAction (X Y : FinDimModule k H) : H ⊗[k] H →ₐ[k] Module.End k (X ⊗[k] Y) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map X.action Y.action)

@[simp] lemma pairAction_tmul (X Y : FinDimModule k H) (a b : H) (x : X) (y : Y) :
    pairAction X Y (a ⊗ₜ b) (x ⊗ₜ y) = X.action a x ⊗ₜ Y.action b y := rfl

lemma tensorAction_eq_pairAction (X Y : FinDimModule k H) (h : H) :
    tensorAction X Y h = pairAction X Y (Coalgebra.comul h) := rfl

lemma comm_pairAction (X Y : FinDimModule k H) (z : H ⊗[k] H) (t : X ⊗[k] Y) :
    TensorProduct.comm k X Y (pairAction X Y z t) =
      pairAction Y X (tensorFlip k z) (TensorProduct.comm k X Y t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [tensorFlip]
    | add s t hs ht => simp [hs, ht]
  | add z w hz hw => simp [hz, hw]

/-- The linear map `x ⊗ y ↦ ∑ bᵢ y ⊗ aᵢ x` of an element `∑ aᵢ ⊗ bᵢ` of `H ⊗ H`. -/
def braidingMap (X Y : FinDimModule k H) : H ⊗[k] H →ₗ[k] (X ⊗[k] Y →ₗ[k] Y ⊗[k] X) :=
  (LinearMap.llcomp k _ _ _ (TensorProduct.comm k X Y).toLinearMap) ∘ₗ
    (pairAction X Y).toLinearMap

@[simp] lemma braidingMap_tmul (X Y : FinDimModule k H) (a b : H) (x : X) (y : Y) :
    braidingMap X Y (a ⊗ₜ b) (x ⊗ₜ y) = Y.action b y ⊗ₜ X.action a x := rfl

variable {R : H ⊗[k] H}

lemma braidingMap_comm (hR : IsUniversalRMatrix R) (X Y : FinDimModule k H) (h : H) :
    braidingMap X Y R ∘ₗ tensorAction X Y h = tensorAction Y X h ∘ₗ braidingMap X Y R := by
  refine LinearMap.ext fun t => ?_
  show TensorProduct.comm k X Y (pairAction X Y R (pairAction X Y (Coalgebra.comul h) t)) =
    pairAction Y X (Coalgebra.comul h) (TensorProduct.comm k X Y (pairAction X Y R t))
  rw [← Module.End.mul_apply, ← map_mul, ← hR.flip_comul_mul, map_mul, Module.End.mul_apply,
    comm_pairAction]
  congr 2
  exact TensorProduct.comm_comm _ _ _ _

/-- The braiding of two modules given by a universal R-matrix `R = ∑ aᵢ ⊗ bᵢ`:
`x ⊗ y ↦ ∑ bᵢ y ⊗ aᵢ x`, the flip after the action of `R`. -/
def braiding (hR : IsUniversalRMatrix R) (X Y : FinDimModule k H) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (((LinearEquiv.ofBijective (pairAction X Y R)
      ((Module.End.isUnit_iff _).1 (hR.isUnit.map (pairAction X Y)))).trans
      (TensorProduct.comm k X Y)).toFGModuleCatIso)
    fun h => braidingMap_comm hR X Y h

lemma braidingMap_naturality_right (z : H ⊗[k] H) (X : FinDimModule k H) {Y Z : FinDimModule k H}
    (f : Y ⟶ Z) (t : X ⊗[k] Y) :
    braidingMap X Z z (f.hom.hom.hom.lTensor X t) =
      f.hom.hom.hom.rTensor X (braidingMap X Y z t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [← comm_apply]
    | add s t hs ht => simp [hs, ht]
  | add z w hz hw => simp [hz, hw]

lemma braidingMap_naturality_left (z : H ⊗[k] H) {X Y : FinDimModule k H} (f : X ⟶ Y)
    (Z : FinDimModule k H) (t : X ⊗[k] Z) :
    braidingMap Y Z z (f.hom.hom.hom.rTensor Z t) =
      f.hom.hom.hom.lTensor Z (braidingMap X Z z t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [← comm_apply]
    | add s t hs ht => simp [hs, ht]
  | add z w hz hw => simp [hz, hw]

/-- `(a ⊗ (b ⊗ c), x ⊗ y ⊗ z) ↦ b y ⊗ (c z ⊗ a x)`. -/
def forwardMap (X Y Z : FinDimModule k H) (x : X) (y : Y) (z : Z) :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] Y ⊗[k] (Z ⊗[k] X) :=
  (TensorProduct.assoc k Y Z X).toLinearMap ∘ₗ
    (TensorProduct.comm k X (Y ⊗[k] Z)).toLinearMap ∘ₗ
      TensorProduct.map (X.action.toLinearMap.flip x)
        (TensorProduct.map (Y.action.toLinearMap.flip y) (Z.action.toLinearMap.flip z))

/-- `(a ⊗ (b ⊗ c), x ⊗ y ⊗ z) ↦ (c z ⊗ a x) ⊗ b y`. -/
def reverseMap (X Y Z : FinDimModule k H) (x : X) (y : Y) (z : Z) :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] (Z ⊗[k] X) ⊗[k] Y :=
  (TensorProduct.assoc k Z X Y).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k (X ⊗[k] Y) Z).toLinearMap ∘ₗ
      (TensorProduct.assoc k X Y Z).symm.toLinearMap ∘ₗ
        TensorProduct.map (X.action.toLinearMap.flip x)
          (TensorProduct.map (Y.action.toLinearMap.flip y) (Z.action.toLinearMap.flip z))

lemma braidingMap_forward_whole (X Y Z : FinDimModule k H) (x : X) (y : Y) (z : Z)
    (r : H ⊗[k] H) :
    TensorProduct.assoc k Y Z X (braidingMap X (Y ⊗ Z : FinDimModule k H) r (x ⊗ₜ[k] (y ⊗ₜ[k] z))) =
      forwardMap X Y Z x y z ((Coalgebra.comul (R := k) (A := H)).lTensor H r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    show TensorProduct.assoc k Y Z X (pairAction Y Z (Coalgebra.comul b) (y ⊗ₜ z) ⊗ₜ X.action a x) =
      forwardMap X Y Z x y z (a ⊗ₜ Coalgebra.comul b)
    generalize Coalgebra.comul (R := k) b = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [forwardMap]
    | add w₁ w₂ h₁ h₂ => simp [TensorProduct.add_tmul, TensorProduct.tmul_add, h₁, h₂]
  | add r s hr hs => simp [hr, hs]

lemma braidingMap_forward_steps (X Y Z : FinDimModule k H) (x : X) (y : Y) (z : Z)
    (r r' : H ⊗[k] H) :
    (braidingMap X Z r').lTensor Y
        (TensorProduct.assoc k Y X Z ((braidingMap X Y r).rTensor Z ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) =
      forwardMap X Y Z x y z (tensorLeg13 k r' * tensorLeg12 k r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction r' using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [forwardMap, tensorLeg12, tensorLeg13]
    | add s t hs ht =>
      simp only [map_add, LinearMap.lTensor_add, LinearMap.add_apply, add_mul, hs, ht]
  | add s t hs ht =>
    simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply, mul_add, hs, ht]

lemma braidingMap_reverse_whole (X Y Z : FinDimModule k H) (x : X) (y : Y) (z : Z)
    (r : H ⊗[k] H) :
    (TensorProduct.assoc k Z X Y).symm
        (braidingMap (X ⊗ Y : FinDimModule k H) Z r ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      reverseMap X Y Z x y z (TensorProduct.assoc k H H H
        ((Coalgebra.comul (R := k) (A := H)).rTensor H r)) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    show (TensorProduct.assoc k Z X Y).symm
        (Z.action b z ⊗ₜ pairAction X Y (Coalgebra.comul a) (x ⊗ₜ y)) =
      reverseMap X Y Z x y z (TensorProduct.assoc k H H H (Coalgebra.comul a ⊗ₜ b))
    generalize Coalgebra.comul (R := k) a = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [reverseMap]
    | add w₁ w₂ h₁ h₂ => simp [TensorProduct.add_tmul, TensorProduct.tmul_add, h₁, h₂]
  | add r s hr hs => simp [hr, hs]

lemma braidingMap_reverse_steps (X Y Z : FinDimModule k H) (x : X) (y : Y) (z : Z)
    (r r' : H ⊗[k] H) :
    (braidingMap X Z r').rTensor Y ((TensorProduct.assoc k X Z Y).symm
        ((braidingMap Y Z r).lTensor X (x ⊗ₜ[k] (y ⊗ₜ[k] z)))) =
      reverseMap X Y Z x y z (tensorLeg13 k r' * tensorLeg23 k r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction r' using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [reverseMap, tensorLeg23, tensorLeg13]
    | add s t hs ht =>
      simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply, add_mul, hs, ht]
  | add s t hs ht =>
    simp only [map_add, LinearMap.lTensor_add, LinearMap.add_apply, mul_add, hs, ht]

lemma braidingMap_braidingMap (X Y : FinDimModule k H) (z w : H ⊗[k] H) (t : X ⊗[k] Y) :
    braidingMap Y X w (braidingMap X Y z t) = pairAction X Y (tensorFlip k w * z) t := by
  show TensorProduct.comm k Y X (pairAction Y X w (TensorProduct.comm k X Y (pairAction X Y z t)))
    = _
  rw [comm_pairAction Y X, map_mul, Module.End.mul_apply]
  congr 1
  exact TensorProduct.comm_comm _ _ _ _

/-- The reverse `R₂₁⁻¹` gives the inverse braiding. -/
theorem braiding_reverse (hR : IsUniversalRMatrix R) (X Y : FinDimModule k H) :
    braiding hR.reverse Y X = (braiding hR X Y).symm := by
  refine Iso.ext ?_
  rw [Iso.symm_hom, ← cancel_epi (braiding hR X Y).hom, Iso.hom_inv_id]
  refine hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun t => ?_
  show braidingMap Y X hR.reverseElement (braidingMap X Y R t) = t
  have h : tensorFlip k hR.reverseElement * R = 1 := by
    rw [IsUniversalRMatrix.reverseElement,
      show tensorFlip k (tensorFlip k _) = _ from TensorProduct.comm_comm _ _ _ _]
    exact hR.isUnit.val_inv_mul
  rw [braidingMap_braidingMap, h, map_one]
  rfl

/-- The braided category of finite-dimensional modules over a quasitriangular Hopf algebra: the
braiding is the action of the universal R-matrix followed by the flip.


-/
@[instance_reducible]
def braidedCategory (hR : IsUniversalRMatrix R) : BraidedCategory (FinDimModule k H) where
  braiding := braiding hR
  braiding_naturality_right X {_ _} f := hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun t =>
    braidingMap_naturality_right R X f t
  braiding_naturality_left {_ _} f Z := hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun t =>
    braidingMap_naturality_left R f Z t
  hexagon_forward X Y Z := hom_ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext_threefold fun x y z =>
      (braidingMap_forward_whole X Y Z x y z R).trans <|
        (congrArg (forwardMap X Y Z x y z) hR.comul_lTensor).trans
          (braidingMap_forward_steps X Y Z x y z R R).symm
  hexagon_reverse X Y Z := hom_ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext (LinearMap.ext fun x => TensorProduct.ext' fun y z =>
      (braidingMap_reverse_whole X Y Z x y z R).trans <|
        (congrArg (reverseMap X Y Z x y z) hR.comul_rTensor).trans
          (braidingMap_reverse_steps X Y Z x y z R R).symm)

/-! ### The twist of a ribbon element -/

section Twist

variable {v : H} (hv : IsRibbonElement R v)

/-- The inverse of a ribbon element. -/
def ribbonInv : H := (hv.isUnit.unit⁻¹ : Hˣ)

lemma mul_ribbonInv : v * ribbonInv hv = 1 := hv.isUnit.mul_val_inv

lemma ribbonInv_mul : ribbonInv hv * v = 1 := hv.isUnit.val_inv_mul

lemma ribbonInv_commute (x : H) : ribbonInv hv * x = x * ribbonInv hv :=
  (Commute.units_inv_left (u := hv.isUnit.unit) (hv.mem_center x)).eq

lemma antipode_ribbonInv : HopfAlgebra.antipode k (ribbonInv hv) = ribbonInv hv := by
  have h := congrArg (HopfAlgebra.antipode k) (mul_ribbonInv hv)
  rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_one, hv.antipode_eq] at h
  exact left_inv_eq_right_inv h (mul_ribbonInv hv)

lemma comul_ribbonInv :
    Coalgebra.comul (ribbonInv hv) = (ribbonInv hv ⊗ₜ[k] ribbonInv hv) * monodromy R := by
  refine (left_inv_eq_right_inv (a := Coalgebra.comul (R := k) v) ?_ ?_).symm
  · rw [mul_assoc, hv.monodromy_mul_comul, Algebra.TensorProduct.tmul_mul_tmul, ribbonInv_mul]
    rfl
  · rw [← Bialgebra.comul_mul, mul_ribbonInv, Bialgebra.comul_one]

/-- The twist of a module: the action of the inverse of the ribbon element. -/
def twistIso (X : FinDimModule k H) : X ≅ X :=
  isoMk ((LinearEquiv.ofBijective (X.action (ribbonInv hv))
      ((Module.End.isUnit_iff _).1
        ((hv.isUnit.unit⁻¹ : Hˣ).isUnit.map X.action))).toFGModuleCatIso)
    fun h => by
      show X.action (ribbonInv hv) * X.action h = X.action h * X.action (ribbonInv hv)
      rw [← map_mul, ribbonInv_commute, map_mul]

lemma twist_tensor_apply (X Y : FinDimModule k H) (t : X ⊗[k] Y) :
    tensorAction X Y (ribbonInv hv) t =
      TensorProduct.map (X.action (ribbonInv hv)) (Y.action (ribbonInv hv))
        (braidingMap Y X R (braidingMap X Y R t)) := by
  rw [braidingMap_braidingMap, tensorAction_eq_pairAction, comul_ribbonInv, map_mul,
    Module.End.mul_apply]
  rfl

/-- The ribbon category of finite-dimensional modules over a ribbon Hopf algebra: the twist is
the action of the inverse of the ribbon element.


-/
@[instance_reducible]
def ribbonCategory :
    letI := braidedCategory hv.isUniversalRMatrix
    RibbonCategory (FinDimModule k H) :=
  letI := braidedCategory hv.isUniversalRMatrix
  { twist := twistIso hv
    twist_naturality :=
      fun {_ _} f => hom_ext <| FGModuleCat.hom_ext <| (f.comm (ribbonInv hv)).symm
    twist_tensor := fun X Y => hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun t =>
      twist_tensor_apply hv X Y t
    twist_rightDual := fun X => hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext fun φ =>
      LinearMap.ext fun x => by
        refine Eq.trans (?_ : _ = DFunLike.coe (F := Module.Dual k X) φ
          (X.action (ribbonInv hv) x))
          (congrArg (fun m : (X.toFGModuleCatᘁ : FGModuleCat k) ⊗ X.toFGModuleCat ⟶
              𝟙_ (FGModuleCat k) => m.hom.hom (φ ⊗ₜ[k] x))
            (rightAdjointMate_comp_evaluation (twistIso hv X).hom.hom)).symm
        show DFunLike.coe (F := Module.Dual k X) φ
          (X.action (HopfAlgebra.antipode k (ribbonInv hv)) x) = _
        rw [antipode_ribbonInv] }

end Twist

end

end Canon.FinDimModule
