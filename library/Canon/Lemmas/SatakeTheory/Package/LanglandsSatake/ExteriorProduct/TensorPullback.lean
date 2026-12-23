import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsSatake.InverseImage.TransferLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSection

/-!
# Inverse images of tensor products over the functions

For a map `g : Z ⟶ X` of smooth schemes over a field of characteristic zero and D-modules `M` and
`N` on `X` the inverse image of `M ⊗ N` is the tensor product of the inverse images, naturally in
both modules: `m ⊗ n ↦ (1 ⊗ m) ⊗ (1 ⊗ n)` is a map of D-modules over `g` by the chain rule and
the Leibniz rule, and on stalks base change commutes with tensor products.

## Main results

* `LanglandsSatake.operatorGerm_smul_stalkHom`: the chain rule on stalks.
* `LanglandsSatake.exists_tensorPullbackIso`
* `LanglandsSatake.tensorPullbackIso_naturality`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm ringGerm moduleStalk_map_germ)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))} (g : Z ⟶ X)

section ChainRule

variable [CharZero k] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- **The chain rule on stalks** for a map of D-modules over `g`. -/
theorem operatorGerm_smul_stalkHom (ψ : DModuleMap g M N) {V : X.left.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : CoordinateSystem k Γ(X.left, V) (Fin n))
    {W : Z.left.Opens} (h : W ≤ g.left ⁻¹ᵁ V) {v : differentialOperatorsOn Z W}
    (hv : IsVectorField v) {z : Z.left} (hz : z ∈ W)
    (y : stalkObj M.val (g.left z)) :
    operatorGerm Z z hz v • ψ.stalkHom z y =
      ∑ l, stalkCoeff Z z (Z.left.presheaf.germ W z hz
          (v.1 ⟨W, le_rfl⟩ (pullbackSections g h (c.coord l)))) •
        ψ.stalkHom z
          (operatorGerm X (g.left z) (h hz) ((differentialFrameOn X hV c).op l) • y) :=
              zeta% clean% by
  obtain ⟨V₀, hV₀, s₀, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) y
  let V' := V₀ ⊓ V
  have hV' : g.left z ∈ V' := ⟨hV₀, h hz⟩
  let s := restrictDSection M (inf_le_left : V' ≤ V₀) s₀
  have hs : moduleGerm M.val V₀ (g.left z) hV₀ s₀ = moduleGerm M.val V' (g.left z) hV' s :=
    (DerivedTensor.moduleGerm_res inf_le_left hV' s₀).symm
  rw [hs]
  let D (l : Fin n) : differentialOperatorsOn X V' :=
    restrictOperators X inf_le_right ((differentialFrameOn X hV c).op l)
  have hrep : RepresentsDerivative M V' s (fun l => restrictSections X inf_le_right (c.coord l))
      fun l => operatorSMul M (D l) s := by
    intro V'' hle w hw
    refine (congrArg (fun P => operatorSMul M P (restrictDSection M hle s))
      (vectorField_eq_sum hV c (hle.trans inf_le_right) hw)).trans ?_
    refine (Finset.sum_smul (R := (differentialOperatorSheaf X).obj.obj (op V''))).trans
      (Finset.sum_congr rfl fun l _ => ?_)
    refine (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op V'')) _ _ _).trans ?_
    refine congrArg₂ (functionSMul M) ?_ ?_
    · exact congrArg (w.1 ⟨V'', le_rfl⟩)
        (restrictSections_restrictSections X inf_le_right hle _).symm
    · exact (PresheafOfModules.map_smul M.val (homOfLE hle).op (D l) s).symm
  let W' : Z.left.Opens := g.left ⁻¹ᵁ V' ⊓ W
  have hz' : z ∈ W' := ⟨hV', hz⟩
  have h' := congrArg (moduleGerm N.val W' z hz')
    (ψ.app_derivative V' s _ _ hrep W' inf_le_left _ (hv.restrict inf_le_right))
  refine Eq.trans ?_ (h'.trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_)))
  · refine Eq.trans ?_ (DerivedTensor.moduleGerm_smul hz' _ _).symm
    exact congrArg₂ (fun (P : OperatorStalk Z z) q => P • q)
      (operatorGerm_restrict Z z hz inf_le_right hz' _).symm
      (moduleGerm_restrict_app g ψ inf_le_left hz' s).symm
  · refine (moduleGerm_functionSMul N hz' _ _).trans ?_
    refine congrArg₂ (fun (r : Z.left.presheaf.stalk z) q => stalkCoeff Z z r • q) ?_ ?_
    · refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply Z.left.presheaf
        (homOfLE (inf_le_right : W' ≤ W)) z hz' _)
      refine congrArg _ ((congrArg (v.1 ⟨W', inf_le_right⟩) ?_).trans
        (v.2.1 ⟨W, le_rfl⟩ ⟨W', inf_le_right⟩ inf_le_right _).symm)
      simp only [Scheme.Hom.app_eq_appLE]
      exact (restrict_pullbackSections g le_rfl inf_le_left _).trans
        ((pullbackSections_restrict g inf_le_left inf_le_right (c.coord l)).symm.trans
          (restrict_pullbackSections g h inf_le_right (c.coord l)).symm)
    · refine (moduleGerm_restrict_app g ψ inf_le_left hz' _).trans (congrArg (ψ.stalkHom z) ?_)
      exact (DerivedTensor.moduleGerm_smul hV' _ _).trans
        (congrArg (fun P : OperatorStalk X (g.left z) => P • moduleGerm M.val V' (g.left z) hV' s)
          (operatorGerm_restrict X (g.left z) (h hz) inf_le_right hV' _))

end ChainRule

variable (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- `a ⊗ b ↦ (1 ⊗ a) ⊗ (1 ⊗ b)` on stalks. -/
def stalkPairPullback [CharZero k] [Smooth X.hom] (z : Z.left) : StalkProduct M N (g.left z) →+
    StalkProduct (transferPullback g M) (transferPullback g N) z :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun b => (transferUnit g M).stalkHom z a ⊗ₜ (transferUnit g N).stalkHom z b)
      fun b b' => by rw [map_add, TensorProduct.tmul_add])
      fun a a' => AddMonoidHom.ext fun b => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, TensorProduct.add_tmul])
    fun r a b => by
      simp only [AddMonoidHom.mk'_apply]
      rw [show r • a = stalkCoeff X (g.left z) r • a from rfl,
        show r • b = stalkCoeff X (g.left z) r • b from rfl, DModuleMap.stalkHom_smul,
        DModuleMap.stalkHom_smul]
      exact TensorProduct.smul_tmul (R := Z.left.presheaf.stalk z) (g.left.stalkMap z r) _ _

theorem stalkPairPullback_tmul [CharZero k] [Smooth X.hom] (z : Z.left)
    (a : stalkObj M.val (g.left z)) (b : stalkObj N.val (g.left z)) :
    stalkPairPullback g M N z (a ⊗ₜ b) =
      (transferUnit g M).stalkHom z a ⊗ₜ (transferUnit g N).stalkHom z b :=
  rfl

variable [CharZero k] [Smooth X.hom]

/-- The map of stalks of the tensor products over `g`. -/
def tensorPullbackStalk (z : Z.left) :
    stalkObj (tensorOverFunctions M N).val (g.left z) →+
      stalkObj (tensorOverFunctions (transferPullback g M) (transferPullback g N)).val z :=
  ((tensorStalkMap (transferPullback g M) (transferPullback g N) z).comp
    (stalkPairPullback g M N z)).comp
      (AddEquiv.ofBijective _ (bijective_tensorStalkMap M N (g.left z))).symm.toAddMonoidHom

theorem tensorPullbackStalk_tensorStalkMap (z : Z.left) (t : StalkProduct M N (g.left z)) :
    tensorPullbackStalk g M N z (tensorStalkMap M N (g.left z) t) =
      tensorStalkMap (transferPullback g M) (transferPullback g N) z
        (stalkPairPullback g M N z t) :=
  congrArg (fun q => tensorStalkMap _ _ z (stalkPairPullback g M N z q))
    ((AddEquiv.ofBijective _ (bijective_tensorStalkMap M N (g.left z))).symm_apply_apply t)

/-- The map of stalks on the germ of a tensor of sections. -/
theorem tensorPullbackStalk_germ {U : X.left.Opens} {z : Z.left} (hz : g.left z ∈ U)
    (a : DSections M U) (b : DSections N U) :
    tensorPullbackStalk g M N z
        (moduleGerm (tensorOverFunctions M N).val U (g.left z) hz (sectionTensor M N U a b)) =
      moduleGerm (tensorOverFunctions (transferPullback g M) (transferPullback g N)).val
        (g.left ⁻¹ᵁ U) z hz (sectionTensor _ _ _ (transferUnitOn g M le_rfl a)
          (transferUnitOn g N le_rfl b)) := by
  rw [← tensorStalkMap_germ, tensorPullbackStalk_tensorStalkMap, stalkPairPullback_tmul,
    moduleGerm_sectionTensor]
  exact congrArg (tensorStalkMap _ _ z) (congrArg₂ (fun p q => p ⊗ₜ q)
    (moduleGerm_transferUnitOn g le_rfl hz a).symm (moduleGerm_transferUnitOn g le_rfl hz b).symm)

/-- The map of stalks is semilinear over the functions. -/
theorem tensorPullbackStalk_smul (z : Z.left) (r : X.left.presheaf.stalk (g.left z))
    (q : stalkObj (tensorOverFunctions M N).val (g.left z)) :
    tensorPullbackStalk g M N z (stalkCoeff X (g.left z) r • q) =
      stalkCoeff Z z (g.left.stalkMap z r) • tensorPullbackStalk g M N z q := by
  obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N (g.left z)).2 q
  rw [← tensorStalkMap_smul, tensorPullbackStalk_tensorStalkMap,
    tensorPullbackStalk_tensorStalkMap, ← tensorStalkMap_smul]
  refine congrArg _ ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | tmul a b =>
    rw [TensorProduct.smul_tmul', stalkPairPullback_tmul, stalkPairPullback_tmul,
      TensorProduct.smul_tmul', show r • a = stalkCoeff X (g.left z) r • a from rfl,
      DModuleMap.stalkHom_smul]
    rfl

/-- **The chain rule for the map of stalks.** -/
theorem operatorGerm_smul_tensorPullbackStalk {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {W : Z.left.Opens} (h : W ≤ g.left ⁻¹ᵁ V)
    {v : differentialOperatorsOn Z W} (hv : IsVectorField v) {z : Z.left} (hz : z ∈ W)
    (q : stalkObj (tensorOverFunctions M N).val (g.left z)) :
    operatorGerm Z z hz v • tensorPullbackStalk g M N z q =
      ∑ l, stalkCoeff Z z (Z.left.presheaf.germ W z hz
          (v.1 ⟨W, le_rfl⟩ (pullbackSections g h (c.coord l)))) •
        tensorPullbackStalk g M N z
          (operatorGerm X (g.left z) (h hz) ((differentialFrameOn X hV c).op l) • q) :=
              zeta% clean% by
  let M' := transferPullback g M
  let N' := transferPullback g N
  obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N (g.left z)).2 q
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero, Finset.sum_const_zero]
  | add t t' ht ht' => simp only [map_add, smul_add, ht, ht', Finset.sum_add_distrib]
  | tmul a b =>
    have e₀ : tensorPullbackStalk g M N z (tensorStalkMap M N (g.left z) (a ⊗ₜ b)) =
        tensorStalkMap M' N' z
          ((transferUnit g M).stalkHom z a ⊗ₜ (transferUnit g N).stalkHom z b) :=
      tensorPullbackStalk_tensorStalkMap g M N z (a ⊗ₜ b)
    have leibX : ∀ l, tensorPullbackStalk g M N z
        (operatorGerm X (g.left z) (h hz) ((differentialFrameOn X hV c).op l) •
          tensorStalkMap M N (g.left z) (a ⊗ₜ b)) =
        tensorStalkMap M' N' z ((transferUnit g M).stalkHom z
            (operatorGerm X (g.left z) (h hz) ((differentialFrameOn X hV c).op l) • a) ⊗ₜ
              (transferUnit g N).stalkHom z b + (transferUnit g M).stalkHom z a ⊗ₜ
          (transferUnit g N).stalkHom z
            (operatorGerm X (g.left z) (h hz) ((differentialFrameOn X hV c).op l) • b)) := fun l =>
      ((congrArg (tensorPullbackStalk g M N z) (operatorGerm_smul_tensorStalkMap M N
        (isVectorField_op hV c l) (h hz) a b)).trans
          (tensorPullbackStalk_tensorStalkMap g M N z _)).trans
            (congrArg (tensorStalkMap M' N' z) (map_add (stalkPairPullback g M N z) _ _))
    refine (congrArg (operatorGerm Z z hz v • ·) e₀).trans ?_
    refine (operatorGerm_smul_tensorStalkMap M' N' hv hz _ _).trans ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => congrArg (stalkCoeff Z z _ • ·)
      (leibX l).symm)
    rw [operatorGerm_smul_stalkHom g (transferUnit g M) hV c h hv hz a,
      operatorGerm_smul_stalkHom g (transferUnit g N) hV c h hv hz b]
    simp only [map_add, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, smul_add,
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_)
      (Finset.sum_congr rfl fun l _ => ?_)
    · exact ((congrArg (tensorStalkMap M' N' z) (TensorProduct.smul_tmul'
        (_ : Z.left.presheaf.stalk z) (_ : stalkObj M'.val z) (_ : stalkObj N'.val z))).symm.trans
        (tensorStalkMap_smul M' N' z _ _))
    · exact ((congrArg (tensorStalkMap M' N' z) (TensorProduct.tmul_smul
        (_ : Z.left.presheaf.stalk z) (_ : stalkObj M'.val z) (_ : stalkObj N'.val z))).trans
        (tensorStalkMap_smul M' N' z _ _))

/-- Near each point the map of stalks carries the germs of a section to those of a section. -/
theorem exists_section_tensorPullbackStalk (z : Z.left)
    (q : stalkObj (tensorOverFunctions M N).val (g.left z)) :
    ∃ (U : X.left.Opens) (hz : g.left z ∈ U) (a : DSections (tensorOverFunctions M N) U)
      (b : DSections (tensorOverFunctions (transferPullback g M) (transferPullback g N))
        (g.left ⁻¹ᵁ U)), moduleGerm _ U (g.left z) hz a = q ∧
      ∀ z' (hz' : g.left z' ∈ U), moduleGerm _ (g.left ⁻¹ᵁ U) z' hz' b =
        tensorPullbackStalk g M N z' (moduleGerm _ U (g.left z') hz' a) := by
  let T := tensorOverFunctions M N
  let T' := tensorOverFunctions (transferPullback g M) (transferPullback g N)
  obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N (g.left z)).2 q
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨⊤, trivial, 0, 0, (map_zero _).trans (map_zero _).symm, fun z' _ => by
      rw [map_zero, map_zero, map_zero]⟩
  | add t t' ht ht' =>
    obtain ⟨U, hU, a, b, ha, hb⟩ := ht
    obtain ⟨U', hU', a', b', ha', hb'⟩ := ht'
    have i₁ : g.left ⁻¹ᵁ (U ⊓ U') ≤ g.left ⁻¹ᵁ U := fun _ h => h.1
    have i₂ : g.left ⁻¹ᵁ (U ⊓ U') ≤ g.left ⁻¹ᵁ U' := fun _ h => h.2
    refine ⟨U ⊓ U', ⟨hU, hU'⟩,
      restrictDSection T inf_le_left a + restrictDSection T inf_le_right a',
      restrictDSection T' i₁ b + restrictDSection T' i₂ b', ?_, fun z' hz' => ?_⟩
    · rw [map_add, map_add]
      exact congrArg₂ (· + ·) ((DerivedTensor.moduleGerm_res inf_le_left _ a).trans ha)
        ((DerivedTensor.moduleGerm_res inf_le_right _ a').trans ha')
    · rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) (((DerivedTensor.moduleGerm_res i₁ _ b).trans (hb z' hz'.1)).trans
          (congrArg _ (DerivedTensor.moduleGerm_res inf_le_left hz' a).symm))
        (((DerivedTensor.moduleGerm_res i₂ _ b').trans (hb' z' hz'.2)).trans
          (congrArg _ (DerivedTensor.moduleGerm_res inf_le_right hz' a').symm))
  | tmul a b =>
    obtain ⟨U, hU, m, n, -, rfl, rfl, -⟩ := exists_two_germs M N a b 0
    exact ⟨U, hU, sectionTensor M N U m n,
      sectionTensor _ _ _ (transferUnitOn g M le_rfl m) (transferUnitOn g N le_rfl n),
      (tensorStalkMap_germ M N hU m n).symm,
      fun z' hz' => (tensorPullbackStalk_germ g M N hz' m n).symm⟩

/-- **`m ⊗ n ↦ (1 ⊗ m) ⊗ (1 ⊗ n)` is a map of D-modules over `g`.** -/
theorem exists_tensorPullbackMap :
    ∃ φ : DModuleMap g (tensorOverFunctions M N)
        (tensorOverFunctions (transferPullback g M) (transferPullback g N)),
      ∀ z q, φ.stalkHom z q = tensorPullbackStalk g M N z q := by
  let T := tensorOverFunctions M N
  let T' := tensorOverFunctions (transferPullback g M) (transferPullback g N)
  have hex : ∀ (U : X.left.Opens) (s : DSections T U), ∃ s' : DSections T' (g.left ⁻¹ᵁ U),
      ∀ z (hz : g.left z ∈ U), moduleGerm T'.val (g.left ⁻¹ᵁ U) z hz s' =
        tensorPullbackStalk g M N z (moduleGerm T.val U (g.left z) hz s) := fun U s =>
    SheafOfModules.exists_section_of_germs (N := T') (U := g.left ⁻¹ᵁ U)
      (fun z hz => tensorPullbackStalk g M N z (moduleGerm T.val U (g.left z) hz s)) fun z hz => by
      obtain ⟨V, hV, a, b, ha, hb⟩ :=
        exists_section_tensorPullbackStalk g M N z (moduleGerm T.val U (g.left z) hz s)
      obtain ⟨W, hW, iV, iU, e⟩ := TopCat.Presheaf.germ_eq T.val.presheaf (g.left z) hV hz a s ha
      have jU : g.left ⁻¹ᵁ W ≤ g.left ⁻¹ᵁ U := fun _ h => iU.le h
      have jV : g.left ⁻¹ᵁ W ≤ g.left ⁻¹ᵁ V := fun _ h => iV.le h
      refine ⟨g.left ⁻¹ᵁ W, jU, hW, restrictDSection T' jV b, fun z' hz' => ?_⟩
      refine ((DerivedTensor.moduleGerm_res jV _ b).trans (hb z' _)).trans (congrArg _ ?_)
      exact ((DerivedTensor.moduleGerm_res iV.le hz' a).symm.trans
        (congrArg (moduleGerm T.val W (g.left z') hz') e)).trans
          (DerivedTensor.moduleGerm_res iU.le hz' s)
  choose app happ using hex
  let φ₀ (U : X.left.Opens) : DSections T U →+ DSections T' (g.left ⁻¹ᵁ U) :=
    AddMonoidHom.mk' (app U) fun s t => SheafOfModules.eq_of_moduleGerm_eq fun z hz => by
      rw [map_add, happ, happ, happ, map_add, map_add]
  have hφ₀ : ∀ (U : X.left.Opens) (s : DSections T U) z (hz : g.left z ∈ U),
      moduleGerm T'.val (g.left ⁻¹ᵁ U) z hz (φ₀ U s) =
        tensorPullbackStalk g M N z (moduleGerm T.val U (g.left z) hz s) := happ
  let φ : DModuleMap g T T' :=
    { app := φ₀
      app_restrict := fun {U U'} hle s => SheafOfModules.eq_of_moduleGerm_eq fun z hz => by
        refine (hφ₀ U' _ z hz).trans ?_
        refine Eq.trans ?_ (DerivedTensor.moduleGerm_res _ hz _).symm
        exact (congrArg _ (DerivedTensor.moduleGerm_res hle _ s)).trans (hφ₀ U s z _).symm
      app_smul := fun U r s => SheafOfModules.eq_of_moduleGerm_eq fun z hz => by
        refine (hφ₀ U _ z hz).trans ?_
        rw [moduleGerm_functionSMul T hz, tensorPullbackStalk_smul,
          Scheme.Hom.germ_stalkMap_apply, moduleGerm_functionSMul T' hz, hφ₀ U s z hz]
      app_derivative := fun U m r a p hrep => by
        intro U' hle v hv
        refine SheafOfModules.eq_of_moduleGerm_eq fun z hz => ?_
        obtain ⟨V, hzV, hVU, hV, d, ⟨c⟩⟩ :=
          exists_coordinateSystem_le (Y := X) (V := U) (y := g.left z) (hle hz)
        let W : Z.left.Opens := U' ⊓ g.left ⁻¹ᵁ V
        have hW : z ∈ W := ⟨hz, hzV⟩
        have hgm : ∀ s : DSections T U, moduleGerm T'.val U' z hz
            (restrictDSection T' hle (φ₀ U s)) =
              tensorPullbackStalk g M N z (moduleGerm T.val U (g.left z) (hle hz) s) := fun s =>
          (DerivedTensor.moduleGerm_res hle hz _).trans (hφ₀ U s z _)
        refine (DerivedTensor.moduleGerm_smul hz _ _).trans ?_
        rw [map_sum]
        refine Eq.trans ((congrArg₂ (fun (P : OperatorStalk Z z) q => P • q)
          (operatorGerm_restrict Z z hz (inf_le_left : W ≤ U') hW v).symm (hgm m)).trans
            (operatorGerm_smul_tensorPullbackStalk g M N hV c inf_le_right (hv.restrict inf_le_left)
              hW _)) ?_
        have hop : ∀ l, operatorGerm X (g.left z) hzV ((differentialFrameOn X hV c).op l) •
            moduleGerm T.val U (g.left z) (hle hz) m =
              ∑ i, stalkCoeff X (g.left z) (X.left.presheaf.germ V (g.left z) hzV
                  (c.deriv l (restrictSections X hVU (a i)))) •
                moduleGerm T.val U (g.left z) (hle hz) (p i) := fun l => by
          have h' := congrArg (moduleGerm T.val V (g.left z) hzV)
            (hrep V hVU _ (isVectorField_op hV c l))
          refine Eq.trans ?_ (h'.trans ((map_sum _ _ _).trans
            (Finset.sum_congr rfl fun i _ => (moduleGerm_functionSMul T hzV _ _).trans ?_)))
          · refine Eq.trans ?_ (DerivedTensor.moduleGerm_smul hzV _ _).symm
            exact congrArg _ (DerivedTensor.moduleGerm_res hVU hzV m).symm
          · refine congrArg₂ (fun (x : X.left.presheaf.stalk (g.left z)) q =>
              stalkCoeff X (g.left z) x • q) ?_ (DerivedTensor.moduleGerm_res hVU hzV (p i))
            exact congrArg _ (differentialFrameOn_op_apply X hV c l _)
        simp only [hop, map_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine (Finset.sum_congr rfl fun l _ => (congrArg (stalkCoeff Z z _ • ·)
          (tensorPullbackStalk_smul g M N z _ _)).trans ((mul_smul _ _ _).symm.trans
            (congrArg (· • _) (map_mul (stalkCoeff Z z) _ _).symm))).trans ?_
        rw [← Finset.sum_smul, ← map_sum]
        refine Eq.trans ?_ ((moduleGerm_functionSMul T' hz _ _).trans
          (congrArg (stalkCoeff Z z _ • ·) (hgm (p i)))).symm
        refine congrArg (fun x => stalkCoeff Z z x • _) ?_
        simp only [Scheme.Hom.germ_stalkMap_apply]
        have hcr := vectorField_pullbackSections g c (inf_le_right : W ≤ g.left ⁻¹ᵁ V)
          (hv.restrict inf_le_left) (restrictSections X hVU (a i))
        refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_)
          ((map_sum (Z.left.presheaf.germ W z hW).hom _ _).symm.trans
            ((congrArg _ hcr.symm).trans ?_))
        · rw [map_mul]
          refine congrArg₂ (· * ·) rfl ?_
          exact (TopCat.Presheaf.germ_res_apply Z.left.presheaf
            (homOfLE (inf_le_right : W ≤ g.left ⁻¹ᵁ V)) z hW _).symm
        · refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply Z.left.presheaf
            (homOfLE (inf_le_left : W ≤ U')) z hW _)
          refine congrArg _ ((congrArg (v.1 ⟨W, inf_le_left⟩) ?_).trans
            (v.2.1 ⟨U', le_rfl⟩ ⟨W, inf_le_left⟩ inf_le_left _).symm)
          simp only [Scheme.Hom.app_eq_appLE]
          exact (pullbackSections_restrict g inf_le_right hVU (a i)).symm.trans
            ((congrArg (restrictSections Z inf_le_left)
              (restrict_pullbackSections g le_rfl hle (a i))).trans
                (restrict_pullbackSections g hle inf_le_left (a i))).symm }
  refine ⟨φ, fun z q => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := T.val) q
  exact (φ.stalkHom_germ z hU s).trans (hφ₀ U s z hU)

/-- The map over `g` identifies the base changes of the stalks. -/
theorem bijective_stalkBaseChange_tensorPullback (φ : DModuleMap g (tensorOverFunctions M N)
      (tensorOverFunctions (transferPullback g M) (transferPullback g N)))
    (hφ : ∀ z q, φ.stalkHom z q = tensorPullbackStalk g M N z q) [Smooth Z.hom] (z : Z.left) :
    letI := (g.left.stalkMap z).hom.toAlgebra
    Function.Bijective (φ.stalkBaseChange z) := by
  let := (g.left.stalkMap z).hom.toAlgebra
  let R := X.left.presheaf.stalk (g.left z)
  let C := Z.left.presheaf.stalk z
  let eM : C ⊗[R] ↑(TopCat.Presheaf.stalk M.val.presheaf (g.left z)) ≃ₗ[C]
      ↑(TopCat.Presheaf.stalk (transferPullback g M).val.presheaf z) :=
    (AddEquiv.ofBijective _ (bijective_stalkBaseChange_transferUnit g M z)).toLinearEquiv
      (stalkBaseChange_smul g (transferUnit g M) z)
  let eN : C ⊗[R] ↑(TopCat.Presheaf.stalk N.val.presheaf (g.left z)) ≃ₗ[C]
      ↑(TopCat.Presheaf.stalk (transferPullback g N).val.presheaf z) :=
    (AddEquiv.ofBijective _ (bijective_stalkBaseChange_transferUnit g N z)).toLinearEquiv
      (stalkBaseChange_smul g (transferUnit g N) z)
  let eX : StalkProduct M N (g.left z) ≃ₗ[R]
      ↑(TopCat.Presheaf.stalk (tensorOverFunctions M N).val.presheaf (g.left z)) :=
    (AddEquiv.ofBijective _ (bijective_tensorStalkMap M N (g.left z))).toLinearEquiv
      (tensorStalkMap_smul M N (g.left z))
  let eP := (AlgebraTensorModule.distribBaseChange R C
    ↑(TopCat.Presheaf.stalk M.val.presheaf (g.left z))
    ↑(TopCat.Presheaf.stalk N.val.presheaf (g.left z))).trans (TensorProduct.congr eM eN)
  have key : ∀ w, φ.stalkBaseChange z (eX.toLinearMap.baseChange C w) =
      tensorStalkMap (transferPullback g M) (transferPullback g N) z (eP w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul r t =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
      | tmul a b =>
        have e₁ : eM (r ⊗ₜ a) = stalkCoeff Z z r • (transferUnit g M).stalkHom z a := rfl
        have e₂ : eN (1 ⊗ₜ b) = (transferUnit g N).stalkHom z b := by
          show stalkCoeff Z z 1 • (transferUnit g N).stalkHom z b = _
          rw [map_one, one_smul]
        rw [LinearMap.baseChange_tmul, DModuleMap.stalkBaseChange_tmul, hφ]
        change stalkCoeff Z z r • tensorPullbackStalk g M N z
          (tensorStalkMap M N (g.left z) (a ⊗ₜ b)) = _
        rw [tensorPullbackStalk_tensorStalkMap, stalkPairPullback_tmul, LinearEquiv.trans_apply,
          AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, e₁, e₂,
          ← tensorStalkMap_smul]
        rfl
  have hb : Function.Bijective (eX.toLinearMap.baseChange C) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C) eX).bijective
  refine (Function.Bijective.of_comp_iff _ hb).1 ?_
  rw [show φ.stalkBaseChange z ∘ eX.toLinearMap.baseChange C =
    tensorStalkMap (transferPullback g M) (transferPullback g N) z ∘ eP from funext key]
  exact (bijective_tensorStalkMap _ _ z).comp eP.bijective

/-- Maps out of the inverse image of a tensor product agree if they agree on the sections
`1 ⊗ (m ⊗ n)`. -/
theorem tensorPullback_hom_ext {Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {f f' : transferPullback g (tensorOverFunctions M N) ⟶ Q}
    (h : ∀ (U : X.left.Opens) (m : DSections M U) (n : DSections N U),
      f.val.app (op (g.left ⁻¹ᵁ U)) (transferUnitOn g _ le_rfl (sectionTensor M N U m n)) =
        f'.val.app (op (g.left ⁻¹ᵁ U)) (transferUnitOn g _ le_rfl (sectionTensor M N U m n))) :
    f = f' := by
  let T := tensorOverFunctions M N
  refine transferPullback_hom_ext g fun V s => SheafOfModules.eq_of_moduleGerm_eq fun z hz => ?_
  let F (f : transferPullback g T ⟶ Q) : stalkObj T.val (g.left z) →+ stalkObj Q.val z :=
    ((DerivedTensor.moduleStalk (differentialOperatorSheaf Z).obj z).map f.val).hom.toAddMonoidHom
      |>.comp ((transferUnit g T).stalkHom z)
  have hF : ∀ (f : transferPullback g T ⟶ Q) {U : X.left.Opens} (hU : g.left z ∈ U)
      (s : DSections T U), F f (moduleGerm T.val U (g.left z) hU s) =
        moduleGerm Q.val (g.left ⁻¹ᵁ U) z hU
          (f.val.app (op (g.left ⁻¹ᵁ U)) (transferUnitOn g T le_rfl s)) := fun f U hU s =>
    (congrArg ((DerivedTensor.moduleStalk (differentialOperatorSheaf Z).obj z).map f.val)
      (moduleGerm_transferUnitOn g le_rfl hU s).symm).trans (moduleStalk_map_germ f.val hU _)
  rw [← hF f hz s, ← hF f' hz s]
  obtain ⟨t, ht⟩ := (bijective_tensorStalkMap M N (g.left z)).2 (moduleGerm T.val V (g.left z) hz s)
  rw [← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a b =>
    obtain ⟨U, hU, m, n, -, rfl, rfl, -⟩ := exists_two_germs M N a b 0
    rw [tensorStalkMap_germ, hF f hU, hF f' hU, h]

/-- **The inverse image of a tensor product over the functions is the tensor product of the inverse
images.** The isomorphism takes `1 ⊗ (m ⊗ n)` to `(1 ⊗ m) ⊗ (1 ⊗ n)`. -/
theorem exists_tensorPullbackIso [Smooth Z.hom] :
    ∃ e : transferPullback g (tensorOverFunctions M N) ≅
        tensorOverFunctions (transferPullback g M) (transferPullback g N),
      ∀ (U : X.left.Opens) (m : DSections M U) (n : DSections N U),
        e.hom.val.app (op (g.left ⁻¹ᵁ U)) (transferUnitOn g _ le_rfl (sectionTensor M N U m n)) =
          sectionTensor _ _ _ (transferUnitOn g M le_rfl m) (transferUnitOn g N le_rfl n) := by
  obtain ⟨φ, hφ⟩ := exists_tensorPullbackMap g M N
  obtain ⟨e, he, hiso⟩ := exists_transferLift g φ
  have := hiso (bijective_stalkBaseChange_tensorPullback g M N φ hφ)
  refine ⟨asIso e, fun U m n => SheafOfModules.eq_of_moduleGerm_eq fun z hz => ?_⟩
  rw [asIso_hom, he le_rfl, moduleGerm_restrict_app g φ le_rfl hz, hφ]
  exact tensorPullbackStalk_germ g M N hz m n

section Naturality

variable {M N} {M' N' : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] [Smooth X.hom] in
/-- A map of modules is the degree zero term of its map of complexes. -/
theorem toSingle_comp_single_map (α : M ⟶ M') :
    toSingle M ≫ ((single _ (ComplexShape.up ℤ) 0).map α).f 0 = α ≫ toSingle M' := by
  simp only [single_map_f_self, Iso.inv_hom_id_assoc]

/-- A map of tensor products over the functions from maps of the factors. -/
abbrev tensorOverFunctionsMap (α : M ⟶ M') (β : N ⟶ N') :
    tensorOverFunctions M N ⟶ tensorOverFunctions M' N' :=
  (bidifferentialBimodule X).sheafTensorOnSheaves.map
    (((externalTensor X).map (show singlePair M N ⟶
      singlePair M' N' from
        ((single _ (ComplexShape.up ℤ) 0).map α, (single _ (ComplexShape.up ℤ) 0).map β))).f 0)

omit [CharZero k] [Smooth X.hom] in
/-- A map of sheaves tensored with the bimodule on `mul ⊗ p`. -/
theorem sheafTensorOnSheaves_map_mulTensor {P P' : SheafOfModules.{u} (biOperatorSheaf X)}
    (h : P ⟶ P') {U : X.left.Opens} (p : P.val.obj (op U)) :
    ((bidifferentialBimodule X).sheafTensorOnSheaves.map h).val.app (op U)
        (mulTensor P.val (le_refl U) p) =
      mulTensor P'.val (le_refl U) (h.val.app (op U) p) :=
  (mulTensor_naturality (P := P.val) (P' := P'.val) (le_refl U) h.val p).symm

omit [CharZero k] [Smooth X.hom] in
/-- A natural pairing of the sections of pairs of complexes, on two maps of modules in degree
zero. -/
theorem single_map_pair_apply
    (Ψ : OperatorComplex X × OperatorComplex X ⥤
      CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) {U : X.left.Opens}
    (e : ∀ K L : OperatorComplex X, sectionsPair K L U →+ ((Ψ.obj (K, L)).X 0).val.obj (op U))
    (he : ∀ {K K' L L' : OperatorComplex X} (φ : K ⟶ K') (ψ : L ⟶ L') (a : DSections (K.X 0) U)
      (b : DSections (L.X 0) U),
      ((Ψ.map (show (K, L) ⟶ (K', L') from (φ, ψ))).f 0).val.app (op U)
          (e K L ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
            (show (linearSections X U).obj (L.X 0) from b))) =
        e K' L' ((show (linearSections X U).obj (K'.X 0) from (φ.f 0).val.app (op U) a) ⊗ₜ[k]
          (show (linearSections X U).obj (L'.X 0) from (ψ.f 0).val.app (op U) b)))
    (α : M ⟶ M') (β : N ⟶ N') (a : DSections M U) (b : DSections N U) :
    ((Ψ.map (show singlePair M N ⟶ singlePair M' N' from
        ((single _ (ComplexShape.up ℤ) 0).map α,
          (single _ (ComplexShape.up ℤ) 0).map β))).f 0).val.app (op U)
      (e (singlePair M N).1 (singlePair M N).2
        (singleSection M U a ⊗ₜ[k] singleSection N U b)) =
    e (singlePair M' N').1 (singlePair M' N').2
      (singleSection M' U (α.val.app (op U) a) ⊗ₜ[k]
        singleSection N' U (β.val.app (op U) b)) :=
  (he _ _ (singleSection M U a) (singleSection N U b)).trans
    (congrArg₂ (fun p q => e (singlePair M' N').1 (singlePair M' N').2
        ((show (linearSections X U).obj ((singlePair M' N').1.X 0) from p) ⊗ₜ[k]
          (show (linearSections X U).obj ((singlePair M' N').2.X 0) from q)))
      (congrArg (fun γ : M ⟶ (singlePair M' N').1.X 0 => γ.val.app (op U) a)
        (toSingle_comp_single_map α))
      (congrArg (fun γ : N ⟶ (singlePair M' N').2.X 0 => γ.val.app (op U) b)
        (toSingle_comp_single_map β)))

omit [CharZero k] [Smooth X.hom] in
/-- A map of tensor products on `mul ⊗ (a ⊗ b)`. -/
theorem tensorOverFunctionsMap_sectionTensor (α : M ⟶ M') (β : N ⟶ N') {U : X.left.Opens}
    (a : DSections M U) (b : DSections N U) :
    (tensorOverFunctionsMap α β).val.app (op U) (sectionTensor M N U a b) =
      sectionTensor M' N' U (α.val.app (op U) a) (β.val.app (op U) b) := by
  rw [sectionTensor_apply, sectionTensor_apply]
  refine (sheafTensorOnSheaves_map_mulTensor (P := externalModuleOfPair M N)
    (P' := externalModuleOfPair M' N') _ _).trans ?_
  refine congrArg (mulTensor (externalModuleOfPair M' N').val (le_refl U)) ?_
  exact single_map_pair_apply (externalTensor X) (fun K L => externalPairSection K L U)
    (fun φ ψ a b => externalPairSection_map φ ψ a b) α β a b

omit [CharZero k] [Smooth X.hom] in
/-- A map of tensor products after a map whose value is `mul ⊗ (a ⊗ b)`. -/
theorem comp_tensorOverFunctionsMap_apply {P : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : P ⟶ tensorOverFunctions M N) (α : M ⟶ M') (β : N ⟶ N') {U : X.left.Opens}
    {x : P.val.obj (op U)} {a : DSections M U} {b : DSections N U}
    (h : φ.val.app (op U) x = sectionTensor M N U a b) :
    (φ ≫ tensorOverFunctionsMap α β).val.app (op U) x =
      sectionTensor M' N' U (α.val.app (op U) a) (β.val.app (op U) b) :=
  (congrArg ((tensorOverFunctionsMap α β).val.app (op U)) h).trans
    (tensorOverFunctionsMap_sectionTensor α β a b)

/-- **The isomorphisms of `exists_tensorPullbackIso` are natural in both modules.** -/
theorem tensorPullbackIso_naturality {e : transferPullback g (tensorOverFunctions M N) ≅
      tensorOverFunctions (transferPullback g M) (transferPullback g N)}
    {e' : transferPullback g (tensorOverFunctions M' N') ≅
      tensorOverFunctions (transferPullback g M') (transferPullback g N')}
    (he : ∀ (U : X.left.Opens) (m : DSections M U) (n : DSections N U),
      e.hom.val.app (op (g.left ⁻¹ᵁ U)) (transferUnitOn g _ le_rfl (sectionTensor M N U m n)) =
        sectionTensor _ _ _ (transferUnitOn g M le_rfl m) (transferUnitOn g N le_rfl n))
    (he' : ∀ (U : X.left.Opens) (m : DSections M' U) (n : DSections N' U),
      e'.hom.val.app (op (g.left ⁻¹ᵁ U)) (transferUnitOn g _ le_rfl (sectionTensor M' N' U m n)) =
        sectionTensor _ _ _ (transferUnitOn g M' le_rfl m) (transferUnitOn g N' le_rfl n))
    (α : M ⟶ M') (β : N ⟶ N') :
    (transferBimodule g).sheafTensorOnSheaves.map (tensorOverFunctionsMap α β) ≫ e'.hom =
      e.hom ≫ tensorOverFunctionsMap ((transferBimodule g).sheafTensorOnSheaves.map α)
        ((transferBimodule g).sheafTensorOnSheaves.map β) := by
  refine tensorPullback_hom_ext g M N fun U m n => ?_
  refine ((congrArg (e'.hom.val.app (op (g.left ⁻¹ᵁ U))) ((map_transferUnitOn g _ le_rfl _).trans
    (congrArg _ (tensorOverFunctionsMap_sectionTensor α β m n)))).trans (he' U _ _)).trans ?_
  refine Eq.trans ?_ (comp_tensorOverFunctionsMap_apply (X := Z) e.hom
    ((transferBimodule g).sheafTensorOnSheaves.map α)
    ((transferBimodule g).sheafTensorOnSheaves.map β) (he U m n)).symm
  exact congrArg₂ (fun p q => sectionTensor _ _ _ p q) (map_transferUnitOn g α le_rfl m).symm
    (map_transferUnitOn g β le_rfl n).symm

end Naturality

end SatakePackage.LanglandsSatake
