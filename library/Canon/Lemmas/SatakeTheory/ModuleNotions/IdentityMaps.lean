import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback

/-!
# Maps of D-modules over the identity

On a smooth scheme over a field of characteristic zero the maps of D-modules over the identity are
the maps that are linear over all differential operators.

## Main results

* `SatakeTheory.app_operatorSMul`: such maps commute with differential operators.
* `SatakeTheory.identityMapEquiv`: they are the morphisms of D-modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A map of D-modules over the identity commutes with all differential operators. -/
theorem app_operatorSMul (φ : DModuleMap (𝟙 X) M M') {U : X.left.Opens}
    (P : differentialOperatorsOn X U) (m : DSections M U) :
    φ.app U (operatorSMul M P m) = operatorSMul M' P (φ.app U m) := by
  refine dSections_ext_nhds fun x (hx : x ∈ U) => ?_
  obtain ⟨T, hxT, hTU, hT, n, ⟨c⟩⟩ := exists_coordinateSystem_le hx
  refine ⟨T, hTU, hxT, ?_⟩
  let g : dSections M T →+ dSections M' T := φ.app T
  have key : ∀ (Q : differentialOperatorsOn X T) (t : dSections M T), g (Q • t) = Q • g t := by
    refine (differentialFrameOn X hT c).map_smul_of_generators g (fun a t => ?_) fun i t => ?_
    · rw [coe_differentialFrameOn_coeff]
      exact φ.app_smul T a t
    · classical
      have hv : IsVectorField ((differentialFrameOn X hT c).op i) := fun V =>
        isVectorField_restrictOperators_op hT c (le_refl T) i V
      have hval : ∀ l, ((differentialFrameOn X hT c).op i).1 ⟨T, le_rfl⟩
          (pullbackSections (𝟙 X) (le_refl T) (c.coord l)) = if i = l then 1 else 0 := fun l =>
        (congrArg _ (restrictSections_self X T _)).trans
          ((differentialFrameOn_op_apply X hT c i _).trans (c.deriv_coord i l))
      refine Eq.trans ?_ ((φ.operatorSMul_restrict_app (𝟙 X) hT c (le_refl T) hv t).symm.trans
        (congrArg (operatorSMul M' _) (ConcreteCategory.congr_hom (M'.val.presheaf.map_id _) _)))
      refine Eq.trans ?_ (Finset.sum_eq_single i (fun l _ hl => ?_)
        fun h => (h (Finset.mem_univ i)).elim).symm
      · rw [hval, if_pos rfl]
        exact ((congrArg (operatorSMul M' · _) (map_one (mulOn X T))).trans
          ((one_smul ((differentialOperatorSheaf X).obj.obj (op T)) _).trans
            (ConcreteCategory.congr_hom (M'.val.presheaf.map_id _) _))).symm
      · rw [hval, if_neg hl.symm]
        exact (congrArg (operatorSMul M' · _) (map_zero (mulOn X T))).trans
          (zero_smul ((differentialOperatorSheaf X).obj.obj (op T)) _)
  have hres : ∀ t : DSections M U, restrictDSection M' hTU (φ.app U t) =
      φ.app T (restrictDSection M hTU t) := fun t => (φ.app_restrict hTU t).symm
  refine (hres _).trans ((congrArg (φ.app T) (restrictDSection_operatorSMul hTU P m)).trans ?_)
  refine (key _ _).trans ?_
  refine Eq.trans ?_ (restrictDSection_operatorSMul (M := M') hTU P (φ.app U m)).symm
  exact congrArg (operatorSMul M' _) (hres m).symm

variable (M M') in
/-- **The maps of D-modules over the identity are the morphisms of D-modules.** -/
def identityMapEquiv : (M ⟶ M') ≃ DModuleMap (𝟙 X) M M' where
  toFun := DModuleMap.ofHom
  invFun φ := ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (φ.app U.unop)
      naturality := fun _ _ i => AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun m => φ.app_restrict i.unop.le m) }
    fun _ P m => app_operatorSMul φ P m⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SatakeTheory

end
