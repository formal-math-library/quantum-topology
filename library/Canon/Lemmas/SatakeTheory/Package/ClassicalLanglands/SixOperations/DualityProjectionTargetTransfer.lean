import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SwapTarget
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTargetSections
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPairFunctor
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorSectionAction

/-!
# The transfer module tensored with `D ⊗ ω⁻¹` of the target

An operator `f⁻¹O_Y → O_X` and an operator from forms to functions on `Y` compose to an operator
`f⁻¹ω_Y → O_X`, and this identifies `D_{X→Y} ⊗ (D_Y ⊗ ω⁻¹)`, formed for the second action, with
these operators. The first action then becomes composition before with transposes.

## Main definitions

* `ClassicalLanglands.transferTargetIso`: the isomorphism.

## Main results

* `ClassicalLanglands.isHom_transferTargetIso`: it commutes with the actions of `f⁻¹D_Y`.
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

section TensorMaps

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  {M : SheafOfModules.{u} R} {N : SheafOfModules.{u} S}

/-- A balanced family that is bijective at local generators and takes one action to the other gives
an isomorphism commuting with the actions. -/
theorem RelativeBimodule.exists_iso_isHom_of_balanced
    (φ : ∀ (U : Opens X) (W : RelativeBimodule.Nhds f U),
      T.carrier.obj (op U) → M.val.obj (op W.1) → N.val.obj (op U))
    (F : ∀ (U : Opens X) (W : RelativeBimodule.Nhds f U),
      T.carrier.obj (op U) →+ M.val.obj (op W.1) →+ N.val.obj (op U))
    (hF : ∀ U W t m, F U W t m = φ U W t m)
    (hS : ∀ U W (s : S.obj.obj (op U)) t m, φ U W (s • t) m = s • φ U W t m)
    (hR : ∀ U W r t m, φ U W (T.act W.2 (MulOpposite.op r) t) m = φ U W t (r • m))
    (hV : ∀ U (W W' : RelativeBimodule.Nhds f U) (j : W'.1 ⟶ W.1) t m,
      φ U W t m = φ U W' t (M.val.map j.op m))
    (hres : ∀ (U U' : Opens X) (i : U' ⟶ U) W t m,
      N.val.map i.op (φ U W t m) = φ U' (RelativeBimodule.nhdsMap i W) (T.res i t) m)
    (hb : ∀ x : X, ∃ U₀ : Opens X, x ∈ U₀ ∧ ∀ U ≤ U₀,
      ∃ (W₀ : RelativeBimodule.Nhds f U) (m₀ : M.val.obj (op W₀.1)),
        (∀ (V : Opens Y) (hV : V ≤ W₀.1),
          Function.Surjective fun r : R.obj.obj (op V) => r • resHom M hV m₀) ∧
        Function.Bijective fun t => φ U W₀ t m₀)
    (a : CommutingAction P M) (hΘ : IsLocalAlong f T.sheafTensorOnSheaves)
    (b : CommutingAction (inverseImageRing f P.obj) N)
    (hact : ∀ (U : Opens X) (V : Opens Y) (h : U ≤ (Opens.map f).obj V) (p : P.obj.obj (op V))
      (W : RelativeBimodule.Nhds f U) (t : T.carrier.obj (op U)) (m : M.val.obj (op W.1)),
      φ U ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, h hx⟩⟩ t
        (a.act (W.1 ⊓ V) (P.obj.map (homOfLE inf_le_right).op p) (resHom M inf_le_left m)) =
      b.act U (toGerms h p) (φ U W t m)) :
    ∃ e : T.sheafTensorOnSheaves.obj M ≅ N, (a.pullback hΘ).IsHom b e.hom := by
  obtain rfl : φ = fun U W t m => F U W t m :=
    funext fun U => funext fun W => funext fun t => funext fun m => (hF U W t m).symm
  have := T.isIso_sheafTensorDesc (M := M) F hS hR hV hres hb
  let g : T.sheafTensorOnSheaves.obj M ⟶ N := T.sheafTensorDesc M F hS hR hV hres
  have hg : ∀ {U : Opens X} (W : RelativeBimodule.Nhds f U) (t : T.carrier.obj (op U))
      (m : M.val.obj (op W.1)),
      g.val.app (op U) (T.tensorSection M U (T.tmul W t m)) = F U W t m :=
    fun W t m => T.sheafTensorDesc_tmul M F hS hR hV hres W t m
  refine ⟨asIso g, CommutingAction.isHom_of_toGerms g fun U V h p y => ?_⟩
  refine (congrArg (g.val.app (op U)) (a.pullback_act_toGerms hΘ h p y)).trans ?_
  refine T.sheafTensor_hom_ext_sections (N := N) (U := U)
    (fun U' i => (g.val.app (op U')).hom.toAddMonoidHom.comp
      (a.mapEnd hΘ (i.trans h) p).toAddMonoidHom)
    (fun U' i => (b.act U' (toGerms (i.trans h) p)).toAddMonoidHom.comp
      (g.val.app (op U')).hom.toAddMonoidHom) ?_ ?_ ?_ y
  · intro U' U'' i j z
    exact (PresheafOfModules.naturality_apply g.val (homOfLE j).op _).symm.trans
      (congrArg (g.val.app (op U'')) (a.resHom_mapEnd hΘ (i.trans h) j p z))
  · intro U' U'' i j z
    exact (b.map_act j (toGerms (i.trans h) p) _).trans
      (congrArg (b.act U'' (toGerms (j.trans (i.trans h)) p))
        (PresheafOfModules.naturality_apply g.val (homOfLE j).op z).symm)
  · intro U' i W t m
    refine (congrArg (g.val.app (op U'))
      (a.mapEnd_sheafTmul T hΘ (i.trans h) p W t m)).trans ((hg _ t _).trans ?_)
    exact (hact U' V (i.trans h) p W t m).trans
      (congrArg (b.act U' (toGerms (i.trans h) p)) (hg W t m).symm)

end TensorMaps

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

section Target

variable (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]

/-- `D_Y ⊗ ω⁻¹` as a module for the second action. -/
abbrev secondDualityTarget : SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  (SheafOfModules.restrictScalars (secondFactor Y)).obj (dualityTarget Y)

variable {Y} {W : Y.left.Opens}

/-- The transposed operator of a section of `D_Y ⊗ ω⁻¹`. -/
def swappedOperator : (dualityTarget Y).val.obj (op W) →+ formHomsOn Y W :=
  AddMonoidHom.mk' (fun m => swapFormHom ((dualityTargetEquiv Y W).symm m)) fun m m' =>
    (congrArg swapFormHom ((dualityTargetEquiv Y W).symm.map_add m m')).trans (swapFormHom_add _ _)

theorem swappedOperator_section (Ψ : formHomsOn Y W) :
    swappedOperator (dualityTargetSection Y W Ψ) = swapFormHom Ψ :=
  congrArg swapFormHom ((dualityTargetEquiv Y W).symm_apply_apply Ψ)

theorem swappedOperator_secondFactor (P : differentialOperatorsOn Y W)
    (m : (dualityTarget Y).val.obj (op W)) :
    swappedOperator ((secondFactor Y).hom.app (op W) P • m) =
      formHomPostcomp P (swappedOperator m) := by
  obtain ⟨Ψ, rfl⟩ := (dualityTargetSection_bijective Y W).2 m
  have e : (secondFactor Y).hom.app (op W) P • dualityTargetSection Y W Ψ =
      dualityTargetSection Y W (formHomPrecomp Y P Ψ) := by
    refine (dualityTargetSection_action Y ((1 : differentialOperatorsOn Y W) ⊗ₜ[k] P)
      Ψ).symm.trans (congrArg (dualityTargetSection Y W) ?_)
    exact congrArg (fun F : Module.End k (formHomsOn Y W) => F Ψ)
      ((congrArg (· * formHomPrecomp Y P) (map_one formHomPostcomp)).trans (one_mul _))
  exact (congrArg swappedOperator e).trans ((swappedOperator_section _).trans
    ((swapFormHom_precomp P Ψ).trans
      (congrArg (fun Φ => formHomPostcomp P Φ) (swappedOperator_section Ψ).symm)))

theorem swappedOperator_firstFactor (P : differentialOperatorsOn Y W)
    (m : (dualityTarget Y).val.obj (op W)) :
    swappedOperator ((firstFactor Y).hom.app (op W) P • m) =
      formHomPrecomp Y P (swappedOperator m) := by
  obtain ⟨Ψ, rfl⟩ := (dualityTargetSection_bijective Y W).2 m
  have e : (firstFactor Y).hom.app (op W) P • dualityTargetSection Y W Ψ =
      dualityTargetSection Y W (formHomPostcomp P Ψ) := by
    refine (dualityTargetSection_action Y (P ⊗ₜ[k] (1 : differentialOperatorsOn Y W))
      Ψ).symm.trans (congrArg (dualityTargetSection Y W) ?_)
    exact congrArg (fun F : Module.End k (formHomsOn Y W) => F Ψ)
      ((congrArg (formHomPostcomp P * ·) (map_one (formHomPrecomp Y))).trans (mul_one _))
  exact (congrArg swappedOperator e).trans ((swappedOperator_section _).trans
    ((swapFormHom_postcomp P Ψ).trans
      (congrArg (fun Φ => formHomPrecomp Y P Φ) (swappedOperator_section Ψ).symm)))

theorem swappedOperator_map {W' : Y.left.Opens} (i : W' ≤ W)
    (m : (dualityTarget Y).val.obj (op W)) :
    swappedOperator ((dualityTarget Y).val.map (homOfLE i).op m) =
      restrictFormHoms i (swappedOperator m) := by
  obtain ⟨Ψ, rfl⟩ := (dualityTargetSection_bijective Y W).2 m
  rw [swappedOperator_section, ← swapFormHom_restrict i Ψ]
  exact (congrArg swappedOperator (restrictSection_dualityTargetSection Y i Ψ)).trans
    (swappedOperator_section _)

/-- In a chart the second action generates `D_Y ⊗ ω⁻¹` from the coordinate value. -/
theorem surjective_secondFactor_smul_dualityGenerator {n : ℕ} {T : Y.left.Opens}
    (hT : IsAffineOpen T) (c : CoordinateSystem k Γ(Y.left, T) (Fin n))
    (hn : T ≤ dimensionLocus Y n) (h : W ≤ T) :
    Function.Surjective fun r : differentialOperatorsOn Y W =>
      ((secondFactor Y).hom.app (op W) r •
        resHom (dualityTarget Y) h (dualityGenerator hT c hn) :
          (dualityTarget Y).val.obj (op W)) := fun m => by
  obtain ⟨P, hP⟩ := (bijective_postcomp_coordinateFormHom hT c hn h).2 (swappedOperator m)
  refine ⟨P, (dualityTargetEquiv Y W).symm.injective ?_⟩
  refine Function.LeftInverse.injective swapFormHom_swapFormHom ?_
  change swappedOperator _ = swappedOperator m
  refine (swappedOperator_secondFactor P _).trans (Eq.trans ?_ hP)
  refine congrArg (formHomPostcomp P) ((swappedOperator_map h _).trans ?_)
  exact congrArg (restrictFormHoms h)
    ((swappedOperator_section _).trans (swapFormHom_coordinateFormHom hT c hn))

end Target

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (f : X ⟶ Y)

variable (Y) in
/-- The first action of the operators on `D_Y ⊗ ω⁻¹`, commuting with the second. -/
def secondDualityAction : CommutingAction (differentialOperatorSheaf Y) (secondDualityTarget Y) :=
  (isTensorPair_biOperators Y).symm.moduleAction (φ := secondFactor Y) (π := firstFactor Y)
    (toE := toBiOperatorSheaf Y) rfl rfl (dualityTarget Y)

omit [CharZero k] [Smooth Y.hom] in
/-- The tensor product with `D_{X→Y}` is local along `f`. -/
theorem isLocalAlong_transferTensor :
    IsLocalAlong f.left.base (transferBimodule f).sheafTensorOnSheaves :=
  (isStalkLocalAlong_sheafTensor (S := differentialOperatorSheaf X)
    (R := differentialOperatorSheaf Y) (transferBimodule f)).isLocalAlong

/-- The composites, additive in both operators. -/
def transferFormCompHom {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) :
    (functionSetting f).operators U →+ (dualityTarget Y).val.obj (op V) →+
      (formToFunctionSetting f).operators U :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun m => transferFormComp f h t (swappedOperator m))
      fun m m' => (congrArg (transferFormComp f h t) (map_add swappedOperator m m')).trans
        (transferFormComp_add f h t _ _))
    fun t t' => AddMonoidHom.ext fun _ => add_transferFormComp f h t t' _

theorem bijective_transferFormComp_dualityGenerator {n : ℕ} {T : Y.left.Opens}
    (hT : IsAffineOpen T) (c : CoordinateSystem k Γ(Y.left, T) (Fin n))
    (hn : T ≤ dimensionLocus Y n) {U : X.left.Opens} (h : U ≤ f.left ⁻¹ᵁ T) :
    Function.Bijective fun t : (functionSetting f).operators U =>
      transferFormComp f h t (swappedOperator (dualityGenerator hT c hn)) := by
  have e : swappedOperator (dualityGenerator hT c hn) = coordinateFormHom hT c hn :=
    (swappedOperator_section _).trans (swapFormHom_coordinateFormHom hT c _)
  rw [e]
  exact bijective_transferFormComp_coordinate f hT c hn h

/-- The first action on a section of `D_Y ⊗ ω⁻¹` becomes composition before. -/
theorem transferFormComp_firstFactor {U : X.left.Opens} {V W : Y.left.Opens}
    (hW : U ≤ f.left ⁻¹ᵁ W) (hV : U ≤ f.left ⁻¹ᵁ V) (h : U ≤ f.left ⁻¹ᵁ (W ⊓ V))
    (P : differentialOperatorsOn Y V) (t : (functionSetting f).operators U)
    (m : (dualityTarget Y).val.obj (op W)) :
    transferFormComp f h t (swappedOperator ((firstFactor Y).hom.app (op (W ⊓ V))
        (restrictOperators Y inf_le_right P) •
          (dualityTarget Y).val.map (homOfLE inf_le_left).op m)) =
      mixedPrecompose f hV P (transferFormComp f hW t (swappedOperator m)) := by
  refine (congrArg (transferFormComp f h t)
    ((swappedOperator_firstFactor (W := W ⊓ V) (restrictOperators Y inf_le_right P) _).trans
      (congrArg _ (swappedOperator_map inf_le_left m)))).trans ?_
  refine (transferFormComp_precomp f h _ t _).trans ?_
  refine (mixedPrecompose_map f inf_le_right h P _).trans ?_
  exact congrArg (mixedPrecompose f hV P)
    (transferFormComp_restrictFormHoms f hW inf_le_left h t _)

theorem exists_transferTargetIso :
    ∃ e : (transferBimodule f).sheafTensorOnSheaves.obj (secondDualityTarget Y) ≅ mixedTarget f,
      ((secondDualityAction Y).pullback (isLocalAlong_transferTensor f)).IsHom (mixedTargetAction f)
        e.hom := by
  refine (transferBimodule f).exists_iso_isHom_of_balanced (M := secondDualityTarget Y)
    (N := mixedTarget f)
    (fun U W t m => transferFormComp f W.2 t (swappedOperator m))
    (fun U W => transferFormCompHom f W.2)
    (fun _ _ _ _ => rfl)
    (fun _ W s t m => transferFormComp_postcompose f W.2 s t (swappedOperator (W := W.1) m))
    (fun _ W r t m => (transferFormComp_precompose f (V := W.1) W.2 r t _).trans
      (congrArg (transferFormComp f (V := W.1) W.2 t)
          (swappedOperator_secondFactor (W := W.1) r m).symm))
    (fun _ W W' j t m => ((congrArg (transferFormComp f (V := W'.1) W'.2 t)
        (swappedOperator_map j.le m)).trans
      (transferFormComp_restrictFormHoms f (V := W.1) W.2 j.le W'.2 t _)).symm)
    (fun _ _ i W t m => transferFormComp_res f W.2 i.le t (swappedOperator (W := W.1) m))
    (fun x => ?_) (secondDualityAction Y) (isLocalAlong_transferTensor f) (mixedTargetAction f) ?_
  · obtain ⟨n, T, hT, hxT, haff, ⟨c⟩⟩ :=
        exists_coordinateChart (X := Y) (U := ⊤) (x := f.left x) trivial
    exact ⟨f.left ⁻¹ᵁ T, hxT, fun U hU =>
        ⟨⟨T, hU⟩, dualityGenerator haff c (hT.trans inf_le_right),
          fun V hV => surjective_secondFactor_smul_dualityGenerator haff c _ hV,
          bijective_transferFormComp_dualityGenerator f haff c (hT.trans inf_le_right) hU⟩⟩
  · exact fun U V h P W t m =>
      (transferFormComp_firstFactor f W.2 h (fun _ hx => ⟨W.2 hx, h hx⟩) P t m).trans
      ((mixedRelativeAction f).smul_toGerms h P _).symm

/-- `D_{X→Y}` tensored with `D_Y ⊗ ω⁻¹` for the second action is the operators `f⁻¹ω_Y → O_X`. -/
def transferTargetIso :
    (transferBimodule f).sheafTensorOnSheaves.obj (secondDualityTarget Y) ≅ mixedTarget f :=
  (exists_transferTargetIso f).choose

/-- The isomorphism carries the first action to composition before with transposes. -/
theorem isHom_transferTargetIso :
    ((secondDualityAction Y).pullback (isLocalAlong_transferTensor f)).IsHom (mixedTargetAction f)
      (transferTargetIso f).hom :=
  (exists_transferTargetIso f).choose_spec

end SatakePackage.ClassicalLanglands

end
