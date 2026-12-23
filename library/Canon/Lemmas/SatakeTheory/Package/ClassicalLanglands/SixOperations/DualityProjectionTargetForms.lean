import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BimoduleConstants
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTargetTransfer

/-!
# The transfer module of forms tensored with `D ⊗ ω⁻¹` of the source

An operator from forms to functions on `X` and an operator `f⁻¹ω_Y → ω_X` compose to an operator
`f⁻¹ω_Y → O_X`, and this identifies `D_{Y←X} ⊗ (D_X ⊗ ω⁻¹)`, formed for the first action, with
these operators as modules over `f⁻¹D_Y`. The second action then becomes composition after.

## Main definitions

* `ClassicalLanglands.mixedTargetInverse`: the operators as modules over `f⁻¹D_Y`.
* `ClassicalLanglands.formTargetIso`: the isomorphism.

## Main results

* `ClassicalLanglands.isHom_formTargetIso`: it commutes with the actions of `D_X`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

section TensorMaps

variable {Z : TopCat.{u}} {A R P : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (T : RelativeBimodule (𝟙 Z) A.obj R.obj) {M : SheafOfModules.{u} R} {N : SheafOfModules.{u} A}

/-- A balanced family over the identity that is bijective at local generators and takes one action
to the other gives an isomorphism commuting with the actions. -/
theorem RelativeBimodule.exists_iso_isHom_map_of_balanced
    (φ : ∀ (U : Opens Z) (W : RelativeBimodule.Nhds (𝟙 Z) U),
      T.carrier.obj (op U) → M.val.obj (op W.1) → N.val.obj (op U))
    (F : ∀ (U : Opens Z) (W : RelativeBimodule.Nhds (𝟙 Z) U),
      T.carrier.obj (op U) →+ M.val.obj (op W.1) →+ N.val.obj (op U))
    (hF : ∀ U W t m, F U W t m = φ U W t m)
    (hS : ∀ U W (s : A.obj.obj (op U)) t m, φ U W (s • t) m = s • φ U W t m)
    (hR : ∀ U W r t m, φ U W (T.act W.2 (MulOpposite.op r) t) m = φ U W t (r • m))
    (hV : ∀ U (W W' : RelativeBimodule.Nhds (𝟙 Z) U) (j : W'.1 ⟶ W.1) t m,
      φ U W t m = φ U W' t (M.val.map j.op m))
    (hres : ∀ (U U' : Opens Z) (i : U' ⟶ U) W t m,
      N.val.map i.op (φ U W t m) = φ U' (RelativeBimodule.nhdsMap i W) (T.res i t) m)
    (hb : ∀ x : Z, ∃ U₀ : Opens Z, x ∈ U₀ ∧ ∀ U ≤ U₀,
      ∃ (W₀ : RelativeBimodule.Nhds (𝟙 Z) U) (m₀ : M.val.obj (op W₀.1)),
        (∀ (V : Opens Z) (hV : V ≤ W₀.1),
          Function.Surjective fun r : R.obj.obj (op V) => r • resHom M hV m₀) ∧
        Function.Bijective fun t => φ U W₀ t m₀)
    (c : CommutingAction P M) (hΘ : IsLocalAlong (𝟙 Z) T.sheafTensorOnSheaves)
    (d : CommutingAction P N)
    (hact : ∀ (U V : Opens Z) (i : U ≤ V) (p : P.obj.obj (op V))
      (W : RelativeBimodule.Nhds (𝟙 Z) U) (t : T.carrier.obj (op U)) (m : M.val.obj (op W.1)),
      φ U ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, i hx⟩⟩ t
          (c.act (W.1 ⊓ V) (P.obj.map (homOfLE inf_le_right).op p) (resHom M inf_le_left m)) =
        d.act U (P.obj.map (homOfLE i).op p) (φ U W t m)) :
    ∃ e : T.sheafTensorOnSheaves.obj M ≅ N, (c.map hΘ).IsHom d e.hom := by
  obtain rfl : φ = fun U W t m => F U W t m :=
    funext fun U => funext fun W => funext fun t => funext fun m => (hF U W t m).symm
  have := T.isIso_sheafTensorDesc (M := M) F hS hR hV hres hb
  exact ⟨asIso (T.sheafTensorDesc M F hS hR hV hres),
    CommutingAction.isHom_map_sheafTensorDesc T c d F hS hR hV hres hact⟩

end TensorMaps

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] (f : X ⟶ Y)

/-- The operators `f⁻¹ω → O` as a sheaf of modules over `f⁻¹D_Y`. -/
def mixedTargetInverse :
    SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj) where
  val := (mixedRelativeAction f).toPresheafOfModules
  isSheaf := (mixedRelativeAction f).isSheaf

/-- The action of `D_X` on the operators `f⁻¹ω → O`, commuting with that of `f⁻¹D_Y`. -/
def mixedInverseAction :
    CommutingAction (differentialOperatorSheaf X) (mixedTargetInverse f) where
  act U :=
    { toFun := fun Q =>
        { toFun := fun φ => mixedPostcompose f Q φ
          map_add' := fun φ ψ => map_add (mixedPostcompose f Q) φ ψ
          map_smul' := fun s φ => (mixedRelativeAction_smul_comm f s Q φ).symm }
      map_one' := LinearMap.ext fun φ => DFunLike.congr_fun (map_one (mixedLeftAction f U)) φ
      map_mul' := fun P Q => LinearMap.ext fun φ =>
        DFunLike.congr_fun (map_mul (mixedLeftAction f U) P Q) φ
      map_zero' := LinearMap.ext fun φ => DFunLike.congr_fun (map_zero (mixedLeftAction f U)) φ
      map_add' := fun P Q => LinearMap.ext fun φ =>
        DFunLike.congr_fun (map_add (mixedLeftAction f U) P Q) φ }
  map_act _ _ _ := OperatorSetting.operators_ext fun _ _ => rfl

variable [Smooth X.hom]

variable (X) in
/-- `D_X ⊗ ω⁻¹` as a module for the first action. -/
abbrev firstDualityTarget : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (SheafOfModules.restrictScalars (firstFactor X)).obj (dualityTarget X)

variable (X) in
/-- The second action of the operators on `D_X ⊗ ω⁻¹`, commuting with the first. -/
def firstDualityAction : CommutingAction (differentialOperatorSheaf X) (firstDualityTarget X) :=
  (isTensorPair_biOperators X).moduleAction (φ := firstFactor X) (π := secondFactor X)
    (toE := toBiOperatorSheaf X) rfl rfl (dualityTarget X)

/-- The composites, additive in both operators. -/
def formTransferCompHom {U V : X.left.Opens} (h : U ≤ V) :
    (formSetting f).operators U →+ (dualityTarget X).val.obj (op V) →+
      (formToFunctionSetting f).operators U :=
  AddMonoidHom.mk' (fun l => AddMonoidHom.mk' (fun m => formTransferComp f h l (swappedOperator m))
      fun m m' => (congrArg (formTransferComp f h l) (map_add swappedOperator m m')).trans
        (formTransferComp_add f h l _ _))
    fun l l' => AddMonoidHom.ext fun _ => add_formTransferComp f h l l' _

/-- Composing after commutes with `f⁻¹D_Y`. -/
theorem formTransferComp_smul {U V : X.left.Opens} (h : U ≤ V)
    (s : germSubring f.left.base (differentialOperatorSheaf Y).obj U)
    (l : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    formTransferComp f h ((formRelativeAction f).smul s l) Ψ =
      (mixedRelativeAction f).smul s (formTransferComp f h l Ψ) := by
  refine (mixedRelativeAction f).ext_nhds fun x hx => ?_
  obtain ⟨W, V₀, r, hxW, hr⟩ := s.2 x hx
  refine ⟨W, homOfLE hr.1, hxW, ?_⟩
  refine (formTransferComp_res f h hr.1 _ Ψ).trans ?_
  refine Eq.trans ?_ ((mixedRelativeAction f).res_smul s _ r _ hr.2.1 hr).symm
  refine (congrArg (fun l => formTransferComp f (hr.1.trans h) l Ψ)
    ((formRelativeAction f).res_smul s l r (homOfLE hr.1) hr.2.1 hr)).trans ?_
  refine (formTransferComp_formPrecompose f _ hr.2.1 r _ Ψ).trans ?_
  exact congrArg (mixedPrecompose f hr.2.1 r) (formTransferComp_res f h hr.1 l Ψ).symm

omit [Smooth Y.hom] in
/-- The transpose over an open does not see the identity map of the space. -/
theorem transposeOn_map_id {U V : Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V)
    (r : (differentialOperatorSheaf X).obj.obj (op V)) :
    transposeOn (V := (Opens.map (𝟙 X.left.toTopCat)).obj V) h r =
      transposeOn (Y := X) (V := V) h r :=
  rfl

/-- The right action on the transfer module of forms. -/
theorem transferBimoduleLeft_act_apply {U V : Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V)
    (r : (differentialOperatorSheaf X).obj.obj (op V))
    (l : (transferBimoduleLeft f).carrier.obj (op U)) :
    (transferBimoduleLeft f).act h (MulOpposite.op r) l =
      formPostcompose f (transposeOn (V := V) h r) l :=
  Eq.trans (show (transferBimoduleLeft f).act h (MulOpposite.op r) l =
    formPostcompose f (transposeOn (V := (Opens.map (𝟙 X.left.toTopCat)).obj V) h r) l from rfl)
    (congrArg (fun q => formPostcompose f q l) (transposeOn_map_id h r))

omit [Smooth Y.hom] in
/-- The second action on a section of `D_X ⊗ ω⁻¹` becomes composition after. -/
theorem formTransferComp_secondFactor {U V W : X.left.Opens} (hW : U ≤ W) (hV : U ≤ V)
    (h : U ≤ W ⊓ V) (Q : differentialOperatorsOn X V) (l : (formSetting f).operators U)
    (m : (dualityTarget X).val.obj (op W)) :
    formTransferComp f h l (swappedOperator ((secondFactor X).hom.app (op (W ⊓ V))
        (restrictOperators X inf_le_right Q) •
          (dualityTarget X).val.map (homOfLE inf_le_left).op m)) =
      mixedPostcompose f (restrictOperators X hV Q)
        (formTransferComp f hW l (swappedOperator m)) := by
  refine (congrArg (formTransferComp f h l)
    ((swappedOperator_secondFactor (W := W ⊓ V) (restrictOperators X inf_le_right Q) _).trans
      (congrArg _ (swappedOperator_map inf_le_left m)))).trans ?_
  refine (formTransferComp_postcomp f h _ l _).trans ?_
  exact congrArg₂ (fun Q z => mixedPostcompose f Q z)
    (Subtype.ext rfl)
    (formTransferComp_restrictFormHoms f hW inf_le_left h l _)

omit [Smooth Y.hom] in
/-- In a chart of the source composing with the generator of `D_X ⊗ ω⁻¹` is bijective. -/
theorem bijective_formTransferComp_dualityGenerator {n : ℕ} {T : X.left.Opens}
    (hT : IsAffineOpen T) (c : CoordinateSystem k Γ(X.left, T) (Fin n))
    (hn : T ≤ dimensionLocus X n) {U : X.left.Opens} (h : U ≤ T) :
    Function.Bijective fun l : (formSetting f).operators U =>
      formTransferComp f h l (swappedOperator (dualityGenerator hT c hn)) := by
  have e : swappedOperator (dualityGenerator hT c hn) = coordinateFormHom hT c hn :=
    (swappedOperator_section _).trans (swapFormHom_coordinateFormHom hT c _)
  rw [e]
  exact bijective_formTransferComp_coordinate f hT c hn h

/-- `D_{Y←X}` tensored with `D_X ⊗ ω⁻¹` for the first action is the operators `f⁻¹ω_Y → O_X`, and
the second action becomes composition after. -/
theorem exists_formTargetIso :
    ∃ e : (transferBimoduleLeft f).sheafTensorOnSheaves.obj (firstDualityTarget X) ≅
        mixedTargetInverse f,
      ((firstDualityAction X).map
        (transferBimoduleLeft f).isLocalAlong_sheafTensorOnSheaves).IsHom
          (mixedInverseAction f) e.hom := by
  refine (transferBimoduleLeft f).exists_iso_isHom_map_of_balanced (M := firstDualityTarget X)
    (N := mixedTargetInverse f)
    (fun U W l m => formTransferComp (V := W.1) f W.2 l (swappedOperator m))
    (fun U W => formTransferCompHom (V := W.1) f W.2)
    (fun _ _ _ _ => rfl)
    (fun _ W s l m => formTransferComp_smul (V := W.1) f W.2 s l (swappedOperator (W := W.1) m))
    (fun _ W r l m => ?_)
    (fun _ W W' j l m => ((congrArg (formTransferComp (V := W'.1) f W'.2 l)
      (swappedOperator_map j.le m)).trans
        (formTransferComp_restrictFormHoms (V := W.1) f W.2 j.le W'.2 l _)).symm)
    (fun _ _ i W l m => formTransferComp_res (V := W.1) f W.2 i.le l (swappedOperator (W := W.1) m))
    (fun x => ?_) (firstDualityAction X) _ (mixedInverseAction f)
    fun _ _ i Q W l m =>
      formTransferComp_secondFactor f W.2 i (fun _ hx => ⟨W.2 hx, i hx⟩) Q l m
  · refine (congrArg (fun l => formTransferComp (V := W.1) f W.2 l (swappedOperator m))
      (transferBimoduleLeft_act_apply f W.2 r l)).trans ?_
    exact (formTransferComp_formPostcompose (V := W.1) f W.2 r l
      (swappedOperator (Y := X) (W := W.1) m)).trans
        (congrArg (formTransferComp (V := W.1) f W.2 l)
          (swappedOperator_firstFactor (Y := X) (W := W.1) r m).symm)
  · obtain ⟨n, T, hT, hxT, haff, ⟨c⟩⟩ :=
      exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    exact ⟨T, hxT, fun U hU => ⟨⟨T, hU⟩, dualityGenerator haff c (hT.trans inf_le_right),
      fun V hV m => (bijective_smul_dualityGenerator haff c (hT.trans inf_le_right) hV).2 m,
      bijective_formTransferComp_dualityGenerator f haff c (hT.trans inf_le_right) hU⟩⟩

/-- `D_{Y←X}` tensored with `D_X ⊗ ω⁻¹` for the first action is the operators `f⁻¹ω_Y → O_X`. -/
def formTargetIso :
    (transferBimoduleLeft f).sheafTensorOnSheaves.obj (firstDualityTarget X) ≅
      mixedTargetInverse f :=
  (exists_formTargetIso f).choose

/-- The isomorphism carries the second action to composition after. -/
theorem isHom_formTargetIso :
    ((firstDualityAction X).map
        (transferBimoduleLeft f).isLocalAlong_sheafTensorOnSheaves).IsHom
      (mixedInverseAction f) (formTargetIso f).hom :=
  (exists_formTargetIso f).choose_spec

end SatakePackage.ClassicalLanglands

end
