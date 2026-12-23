import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BimoduleConstants

/-!
# The constants act alike on the two sides of a transfer bimodule

* `ClassicalLanglands.hasConstants_transferBimoduleLeft`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

/-- A family of operators composed with multiplication by one constant, before and after. -/
theorem OperatorSetting.eq_of_eq_comp {k : Type u} [Field k] {X Y : TopCat.{u}} {f : X ⟶ Y}
    {S : OperatorSetting f k} {U : Opens X} (φ : S.operators U) {V₀ : Opens Y}
    {h₀ : U ≤ (Opens.map f).obj V₀} {p : OperatorIndex f U} {c : k}
    {T T' : S.M p.1.1 →ₗ[k] S.N p.1.2} {Q : Module.End k (S.N p.1.2)}
    {P : Module.End k (S.M (p.1.1 ⊓ V₀))} (hT : T = Q ∘ₗ φ.1 p)
    (hT' : T' = φ.1 (OperatorSetting.shrink h₀ p) ∘ₗ P ∘ₗ S.resM inf_le_left) (hQ : ∀ n, Q n = c •
        n)
    (hP : ∀ m, P m = c • m) (m : S.M p.1.1) : T m = T' m := by
  subst hT hT'
  exact (hQ _).trans ((((congrArg (φ.1 (OperatorSetting.shrink h₀ p)) (hP _)).trans
    (map_smul (φ.1 (OperatorSetting.shrink h₀ p)) c _)).trans
      (congrArg (c • ·) (OperatorSetting.apply_shrink φ h₀ p m S.resN_id))).symm)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Y'.hom] (f : Y ⟶ Y')

omit [Smooth Y'.hom] in
/-- The transpose of a constant is that constant. -/
theorem transpose_algebraMap_apply {U : Y.left.Opens} (c : k)
    (W : {W : Y.left.Opens // W ≤ U}) (η : TopForm Y W.1) :
    (transpose Y U (algebraMap k (differentialOperatorsOn Y U) c)).unop.1 W η = c • η := by
  rw [AlgHom.commutes]
  rfl

/-- A constant composed after is the constant composed before. -/
theorem formPostcompose_transpose_constant {U V : Y.left.Opens} {V' : Y'.left.Opens}
    (h : U ≤ V) (h' : U ≤ f.left ⁻¹ᵁ V') (c : k) (φ : (formSetting f).operators U) :
    formPostcompose f (transposeOn h (algebraMap k (differentialOperatorsOn Y V) c)) φ =
      formPrecompose f h' (algebraMap k (differentialOperatorsOn Y' V') c) φ :=
  OperatorSetting.operators_ext fun p => OperatorSetting.eq_of_eq_comp φ (h₀ := h') rfl rfl
    (transpose_algebraMap_apply c ⟨p.1.2, p.2.1.trans h⟩)
    (transpose_algebraMap_apply c ⟨p.1.1 ⊓ V', inf_le_right⟩)

/-- The constants of `f⁻¹D_{Y'}` act as constants of `Y'`. -/
theorem formRelativeAction_smul_constant {U : Y.left.Opens} (c : k)
    (φ : (formRelativeAction f).carrier.obj (op U)) :
    (formRelativeAction f).smul (((operatorConstants Y').pullback f.left.base).toRingHom U c) φ =
      (formRelativeAction f).act (U := U) (V := ⊤) (fun _ _ => trivial)
        (constantOperator Y' (op ⊤) c) φ :=
  (formRelativeAction f).smul_toGerms (U := U) (V := ⊤) (fun _ _ => trivial) _ φ

/-- The right action of a constant. -/
theorem transferBimoduleLeft_act_constant {U V : Opens Y.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 Y.left.toTopCat)).obj V)
    (c : k) (φ : (transferBimoduleLeft f).carrier.obj (op U)) :
    (transferBimoduleLeft f).act h (MulOpposite.op ((operatorConstants Y).toRingHom V c)) φ =
      formPostcompose f (transposeOn h (algebraMap k (differentialOperatorsOn Y V) c)) φ := rfl

/-- The left action on the transfer bimodule. -/
theorem transferBimoduleLeft_smul {U : Y.left.Opens}
    (s : (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.obj (op U))
    (φ : (transferBimoduleLeft f).carrier.obj (op U)) :
    HSMul.hSMul (α := ((inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.obj
        (op U))) (β := (transferBimoduleLeft f).carrier.obj (op U)) s φ =
      (formRelativeAction f).smul s φ :=
  rfl

/-- The left action of a constant. -/
theorem formRelativeAction_act_constant {U : Y.left.Opens} {V : Y'.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V) (c : k) (φ : (formRelativeAction f).carrier.obj (op U)) :
    formPrecompose f h (algebraMap k (differentialOperatorsOn Y' V) c) φ =
      (formRelativeAction f).act h (constantOperator Y' (op V) c) φ :=
  rfl

/-- The two actions of a constant agree. -/
theorem formPostcompose_constant {U V : Y.left.Opens} (h : U ≤ V) (c : k)
    (φ : (formRelativeAction f).carrier.obj (op U)) :
    formPostcompose f (transposeOn h (algebraMap k (differentialOperatorsOn Y V) c)) φ =
      (formRelativeAction f).smul (((operatorConstants Y').pullback f.left.base).toRingHom U c) φ :=
  (formPostcompose_transpose_constant f h (V' := ⊤) (fun _ _ => trivial) c φ).trans
    ((formRelativeAction_act_constant f _ c φ).trans (formRelativeAction_smul_constant f c φ).symm)

/-- The constants act alike from the two sides of `D_{Y'←Y}`. -/
theorem hasConstants_transferBimoduleLeft :
    (transferBimoduleLeft f).HasConstants ((operatorConstants Y').pullback f.left.base)
      (operatorConstants Y) :=
  fun h c φ => ((transferBimoduleLeft_act_constant f h c φ).trans
    (formPostcompose_constant f h c φ)).trans (transferBimoduleLeft_smul f _ φ).symm

end SatakePackage.ClassicalLanglands

end
