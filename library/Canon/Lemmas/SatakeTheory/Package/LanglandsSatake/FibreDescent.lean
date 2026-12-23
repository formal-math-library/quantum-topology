import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartExists
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferProjection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InvariantAlong.ProjectionChart

/-!
# Descent of quasi-coherent D-modules along a connected smooth affine family

Let `p : Z → X` be the projection from the product with the spectrum of a smooth domain `K` with a
rational point. A section of the inverse image of a quasi-coherent D-module `M` that is killed by
the vector fields along the fibres comes from exactly one section of `M`, so the unit
`M ⟶ p_* Hom(D_{Z→X}, D_{Z→X} ⊗ p⁻¹M)` is invertible.

## Main results

* `LanglandsSatake.exists_one_tmul_eq_of_derivation_eq_zero`
* `LanglandsSatake.existsUnique_transferUnitOn_eq`
* `LanglandsSatake.bijective_unit_app_of_existsUnique`
* `LanglandsSatake.isIso_unit_app_of_isPullback`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace ClassicalLanglands
  SatakePackage.ClassicalLanglands

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra

/-- On a constant family over a smooth domain with a rational point the vectors killed by all
derivations of the domain are the constant ones. -/
theorem exists_one_tmul_eq_of_derivation_eq_zero {k K : Type u} [Field k] [CharZero k] [CommRing K]
    [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) {V : Type*} [AddCommGroup V]
    [Module k V] (w : K ⊗[k] V) (hw : ∀ D : Derivation k K K, D.toLinearMap.rTensor V w = 0) :
    ∃ m : V, (1 : K) ⊗ₜ[k] m = w := by
  let ev : K ⊗[k] V →ₗ[k] V :=
    (TensorProduct.lid k V).toLinearMap ∘ₗ ε.toLinearMap.rTensor V
  have hev : ∀ (a : K) (z : K ⊗[k] V), ev (a • z) = ε a • ev z := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | tmul b m => simp [ev, TensorProduct.smul_tmul', mul_smul]
  have hD : ∀ (D : Derivation k K K) (a : K) (z : K ⊗[k] V),
      D.toLinearMap.rTensor V (a • z) = D a • z + a • D.toLinearMap.rTensor V z := fun D a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
    | tmul b m =>
      simp [TensorProduct.smul_tmul', D.leibniz, TensorProduct.add_tmul, mul_comm b, add_comm]
  let w' := w - (1 : K) ⊗ₜ ev w
  have hw' : ∀ D : Derivation k K K, D.toLinearMap.rTensor V w' = 0 := fun D => by
    simp [w', hw]
  have hev' : ev w' = 0 := by simp [w', ev]
  refine ⟨ev w, (sub_eq_zero.1 ?_).symm⟩
  let S : Submodule K (K ⊗[k] V) := Submodule.span K {w'}
  have hS : S = ⊥ := by
    rw [SatakeCategory.eq_baseChange_of_derivation_mem ε S fun D z hz => ?_]
    · suffices (S.restrictScalars k).comap (TensorProduct.mk k K V 1) = ⊥ by
        rw [this, Submodule.baseChange_bot]
      refine (Submodule.eq_bot_iff _).2 fun m hm => ?_
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
      have h := congrArg ev ha
      rw [hev, hev', smul_zero] at h
      simpa [ev] using h.symm
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [hD, hw', smul_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact (Submodule.mem_bot K).1 (hS ▸ Submodule.mem_span_singleton_self w')

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (p : Z ⟶ X)
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
/-- A vector field that kills the functions pulled back from an affine open kills `1 ⊗ m`. -/
theorem operatorSMul_transferUnitOn_eq_zero {U : X.left.Opens} (hU : IsAffineOpen U)
    {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) {v : differentialOperatorsOn Z W}
    (hv : ∀ a, v.1 ⟨W, le_rfl⟩ (pullbackSections p h a) = 0) (m : DSections M U) :
    operatorSMul (transferPullback p M) v (transferUnitOn p M h m) = 0 := by
  refine (operatorSMul_transferTensorSection p M h v _ m).trans ?_
  have h0 : transferLeftAction p W v (pullbackOperator p W) = 0 :=
    functionSetting_eq_zero_of_affine p hU h _ (LinearMap.ext fun a =>
      (transferLeftAction_pullbackOperator_apply p h v a).trans (hv a))
  rw [h0, map_zero, AddMonoidHom.zero_apply]

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
/-- The unit sends `m` to the family `t ↦ t ⊗ m`. -/
theorem unit_app_apply (U : X.left.Opens) (m : DSections M U)
    (W : RelativeBimodule.Inside p.left.base U) (t : (functionSetting p).operators W.1) :
    (((transferBimodule p).sheafTensorAdjunction.unit.app M).val.app (op U) m).1 W t =
      transferTensorSection p M W.2 t m := by
  rfl

omit [Smooth Z.hom] in
/-- The unit is bijective on an affine open as soon as the sections killed along the fibres come
from exactly one section of the base. -/
theorem bijective_unit_app_of_existsUnique (d : ℕ) [SmoothOfRelativeDimension d p.left]
    {U : X.left.Opens} (hU : IsAffineOpen U)
    (hex : ∀ n : DSections (transferPullback p M) (p.left ⁻¹ᵁ U),
      (∀ (W : Z.left.Opens) (hW : W ≤ p.left ⁻¹ᵁ U) (v : differentialOperatorsOn Z W),
        IsVectorField v → (∀ a, v.1 ⟨W, le_rfl⟩ (pullbackSections p hW a) = 0) →
          operatorSMul (transferPullback p M) v
            (restrictDSection (transferPullback p M) hW n) = 0) →
        ∃! m : DSections M U, transferUnitOn p M le_rfl m = n) :
    Function.Bijective
      (((transferBimodule p).sheafTensorAdjunction.unit.app M).val.app (op U)) := by
  refine ⟨fun m m' h => ?_, fun σ => ?_⟩
  · have hm' := hex (transferUnitOn p M le_rfl m)
      fun W hW v _ hker => by
        rw [restrict_transferUnitOn p M le_rfl hW m]
        exact operatorSMul_transferUnitOn_eq_zero p M hU hW hker m
    refine hm'.unique rfl ?_
    exact (unit_app_apply p M U m' ⟨p.left ⁻¹ᵁ U, le_rfl⟩
      (pullbackOperator p (p.left ⁻¹ᵁ U))).symm.trans ((congrArg
        (fun s : ((transferBimodule p).sheafHom.obj (transferPullback p M)).val.obj (op U) =>
          s.1 ⟨p.left ⁻¹ᵁ U, le_rfl⟩ (pullbackOperator p (p.left ⁻¹ᵁ U))) h.symm).trans
            (unit_app_apply p M U m ⟨p.left ⁻¹ᵁ U, le_rfl⟩
              (pullbackOperator p (p.left ⁻¹ᵁ U))))
  let σ' : ((transferBimodule p).sheafHom.obj (transferPullback p M)).val.obj (op U) := σ
  let gen (W : Z.left.Opens) : (functionSetting p).operators W := pullbackOperator p W
  have hgen : ∀ {W W' : Z.left.Opens} (h : W' ≤ W),
      (functionSetting p).restrict h (gen W) = gen W' := fun _ =>
    OperatorSetting.operators_ext fun _ _ => rfl
  let n : DSections (transferPullback p M) (p.left ⁻¹ᵁ U) := σ'.1 ⟨_, le_rfl⟩ (gen _)
  have hn : ∀ (W : Z.left.Opens) (hW : W ≤ p.left ⁻¹ᵁ U),
      restrictDSection (transferPullback p M) hW n = σ'.1 ⟨W, hW⟩ (gen W) := fun W hW =>
    (σ'.2 ⟨_, le_rfl⟩ ⟨W, hW⟩ (homOfLE hW) (gen _)).symm.trans
      (congrArg (σ'.1 ⟨W, hW⟩) (hgen hW))
  obtain ⟨m, hm, -⟩ := hex n fun W hW v _ hker => by
    rw [hn W hW]
    refine ((σ'.1 ⟨W, hW⟩).map_smul v (gen W)).symm.trans ?_
    refine (congrArg (σ'.1 ⟨W, hW⟩) ?_).trans (map_zero (σ'.1 ⟨W, hW⟩))
    exact functionSetting_eq_zero_of_affine p hU hW _ (LinearMap.ext fun a =>
      (transferLeftAction_pullbackOperator_apply p hW v a).trans (hker a))
  refine ⟨m, (transferBimodule p).homSections_ext fun W t => ?_⟩
  refine (unit_app_apply p M U m W t).trans (dSections_ext_nhds fun x hx => ?_)
  obtain ⟨c, hxc⟩ := SixOperations.exists_fibreChart p d x
  obtain ⟨W', hW', R, hxW', hR⟩ := exists_transferLeftAction_pullbackOperator_eq p
    c.isAffineOpen_source c.isAffineOpen_target c.source_le c.targetCoord c.sourceCoord
    finSumFinEquiv c.coord_castAdd (W := W.1 ⊓ c.source) inf_le_right
    ((functionSetting p).restrict inf_le_left t) ⟨hx, hxc⟩
  have hWW : W' ≤ W.1 := hW'.trans inf_le_left
  have hWU : W' ≤ p.left ⁻¹ᵁ U := hWW.trans W.2
  refine ⟨W', hWW, hxW', ?_⟩
  have ht : (functionSetting p).restrict hWW t = transferLeftAction p W' R (gen W') :=
    (OperatorSetting.operators_ext fun _ _ => rfl).trans hR.symm
  have h1 : restrictDSection (transferPullback p M) hWW (σ'.1 W t) =
      operatorSMul (transferPullback p M) R (σ'.1 ⟨W', hWU⟩ (gen W')) :=
    ((σ'.2 W ⟨W', hWU⟩ (homOfLE hWW) t).symm.trans (congrArg (σ'.1 ⟨W', hWU⟩) ht)).trans
      ((σ'.1 ⟨W', hWU⟩).map_smul R (gen W'))
  refine Eq.trans ?_ h1.symm
  rw [← hn W' hWU, ← hm, restrict_transferUnitOn p M le_rfl hWU m]
  refine Eq.trans ?_ (operatorSMul_transferTensorSection p M hWU R _ m).symm
  refine Eq.trans ?_ (congrArg (fun φ => transferTensorSection p M hWU φ m) ht)
  exact (restrict_transferPullbackSection p M hWW _).trans
    (congrArg (transferPullbackSection p M W')
      ((transferBimodule p).restrict_tmul (M := M.val) (homOfLE hWW) ⟨U, W.2⟩ t m))

variable {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K]
  (ε : K →ₐ[k] k) (q : Z.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback p.left q X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

variable {M} (hM : isQuasicoherentDModule X M)

include hM hq ε in
/-- **Sections killed along the fibres come from the base.** Over the preimage of an affine open
`U` a section of the inverse image of a quasi-coherent module killed by every vector field that
kills the functions of `U` is `1 ⊗ m` for exactly one section `m` of the module on `U`. -/
theorem existsUnique_transferUnitOn_eq {U : X.left.Opens} (hU : IsAffineOpen U)
    (n : DSections (transferPullback p M) (p.left ⁻¹ᵁ U))
    (hn : ∀ (W : Z.left.Opens) (hW : W ≤ p.left ⁻¹ᵁ U) (v : differentialOperatorsOn Z W),
      IsVectorField v → (∀ a, v.1 ⟨W, le_rfl⟩ (pullbackSections p hW a) = 0) →
        operatorSMul (transferPullback p M) v
          (restrictDSection (transferPullback p M) hW n) = 0) :
    ∃! m : DSections M U, transferUnitOn p M le_rfl m = n := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  let Y : Over (Spec (CommRingCat.of K)) := Over.mk q
  let A := p.left ⁻¹ᵁ U
  have hA : IsAffineOpen A := isAffineOpen_preimage (Y := Y) p.left hq hU
  let B := Γ(Z.left, A)
  let R := Γ(X.left, U)
  let N := transferPullback p M
  let MU := Γ((forgetAction X).obj M, U)
  let NA := Γ((forgetAction Z).obj N, A)
  let : Algebra K B := sectionsAlgebra Y A
  let : Algebra R B := preimageAlgebra p.left U
  have hpush := isPushout_sections (k := k) (Y := Y) p.left hq hU
  have : IsScalarTower k R B :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change _ = (p.left.app U).hom (algebraMap k R c)
      rw [show (p.left.app U).hom (algebraMap k R c) =
        pullbackSections p (le_refl A) (algebraMap k R c) by rw [Scheme.Hom.app_eq_appLE]; rfl]
      exact (pullbackSections p (le_refl A)).commutes c |>.symm
  have halg : ∀ c, algebraMap k B c = algebraMap K B (algebraMap k K c) := fun c =>
    (IsScalarTower.algebraMap_apply k R B c).trans (app_algebraMap (Y := Y) p.left hq U c)
  have : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq halg
  have : Algebra.IsPushout k K R B := by
    convert hpush using 1
    all_goals first | rfl | exact Algebra.algebra_ext _ _ halg

  let : Module R NA := Module.compHom NA (algebraMap R B)
  have : IsScalarTower R B NA := .of_algebraMap_smul fun _ _ => rfl
  let : Module k MU := Module.compHom MU (algebraMap k R)
  have : IsScalarTower k R MU := .of_algebraMap_smul fun _ _ => rfl
  let : Module K NA := Module.compHom NA (algebraMap K B)
  have : IsScalarTower K B NA := .of_algebraMap_smul fun _ _ => rfl
  have hψ := isUniversal_transferUnit p hM
  have hb := hψ.isBaseChangeMap hU hA le_rfl
  have hR : algebraMap R B = (p.left.appLE U A le_rfl).hom := by
    change (p.left.app U).hom = _
    rw [Scheme.Hom.app_eq_appLE]
  let l : MU →ₗ[R] NA :=
    { toFun := (restrictDSection N (le_refl A)).comp ((transferUnit p M).app U)
      map_add' := map_add _
      map_smul' := fun r m => (hb.map_smul r m).trans
        (congrArg (fun φ : R →+* B => φ r • _) hR.symm) }
  have hl : IsBaseChange B l := hb.isBaseChange hR l fun _ => rfl
  have hl' : ∀ m, l m = transferUnitOn p M le_rfl m := fun m =>
    restrict_transferUnitOn p M le_rfl le_rfl m
  let e : K ⊗[k] MU ≃ₗ[K] NA :=
    (Algebra.IsPushout.cancelBaseChange k K R B MU).symm ≪≫ₗ hl.equiv.restrictScalars K
  have he : ∀ a m, e (a ⊗ₜ m) = algebraMap K B a • l m := fun a m => by
    simp [e, IsBaseChange.equiv_tmul]
  have he1 : ∀ m, e ((1 : K) ⊗ₜ m) = transferUnitOn p M le_rfl m := fun m => by
    rw [he, map_one, one_smul, hl']
  refine existsUnique_of_exists_of_unique ?_ fun m m' h h' => ?_
  · have hder : ∀ d : Derivation k K K, d.toLinearMap.rTensor MU (e.symm n) = 0 := by
      intro d
      obtain ⟨D, hDK, hDR⟩ := exists_derivation_of_isPushout (R := R) (B := B) d
      refine e.injective ((dSections_ext_nhds fun x hx => ?_).trans (map_zero e).symm)
      obtain ⟨W, hWA, hxW, hW, v, hv, hvD⟩ := exists_vectorField_of_derivation hA D hx
      refine ⟨W, hWA, hxW, ?_⟩
      have hker : ∀ a : R, v.1 ⟨W, le_rfl⟩ (pullbackSections p hWA a) = 0 := fun a => by
        rw [← restrict_pullbackSections p (le_refl A) hWA a, hvD,
          show D (pullbackSections p (le_refl A) a) = 0 from
            (congrArg (fun φ : R →+* B => D (φ a)) hR.symm).trans (hDR a), map_zero]
      let ρ : NA →+ DSections N W := restrictDSection N hWA
      have key : ∀ w : K ⊗[k] MU, ρ (e (d.toLinearMap.rTensor MU w)) =
          operatorSMul N v (ρ (e w)) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero]
          exact (smul_zero (A := N.val.obj (op W))
            (show (differentialOperatorSheaf Z).obj.obj (op W) from v)).symm
        | add w w' hw hw' =>
          simp only [map_add]
          exact (congrArg₂ (· + ·) hw hw').trans (smul_add (A := N.val.obj (op W))
            (show (differentialOperatorSheaf Z).obj.obj (op W) from v) _ _).symm
        | tmul a m =>
          rw [LinearMap.rTensor_tmul, he, he]
          refine (restrictDSection_operatorSMul hWA (mulOn Z A _) (l m)).trans ?_
          refine Eq.trans ?_ (congrArg (operatorSMul N v)
            (restrictDSection_operatorSMul hWA (mulOn Z A _) (l m))).symm
          rw [restrictOperators_mulOn, restrictOperators_mulOn]
          refine Eq.trans ?_ (operatorSMul_functionSMul (M := N) hv _ _).symm
          have hkill : operatorSMul N v (restrictDSection N hWA (l m)) = 0 := by
            rw [hl', restrict_transferUnitOn p M le_rfl hWA m]
            exact operatorSMul_transferUnitOn_eq_zero p M hU hWA hker m
          rw [hkill, hvD, hDK]
          exact (add_zero _).symm.trans (congrArg (_ + ·) (smul_zero (A := N.val.obj (op W))
            (show (differentialOperatorSheaf Z).obj.obj (op W) from mulOn Z W _)).symm)
      change ρ (e _) = ρ 0
      rw [key, map_zero, show e (e.symm n) = n from e.apply_symm_apply n]
      exact hn W hWA v hv hker
    obtain ⟨m, hm⟩ := exists_one_tmul_eq_of_derivation_eq_zero ε _ hder
    exact ⟨m, (he1 m).symm.trans ((congrArg e hm).trans (e.apply_symm_apply n))⟩
  · have h'' : ∀ a b : MU, transferUnitOn p M le_rfl a = transferUnitOn p M le_rfl b →
        (1 : K) ⊗ₜ[k] a = (1 : K) ⊗ₜ b := fun a b hab =>
      e.injective ((he1 a).trans (hab.trans (he1 b).symm))
    have inj : ∀ a b : MU, (1 : K) ⊗ₜ[k] a = (1 : K) ⊗ₜ b → a = b := fun a b hab => by
      simpa using congrArg ((TensorProduct.lid k MU).toLinearMap ∘ₗ ε.toLinearMap.rTensor MU) hab
    exact inj m m' (h'' m m' (h.trans h'.symm))

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
/-- A map of D-modules bijective on the sections over the affine opens is an isomorphism. -/
theorem isIso_of_bijective_app_affine {A B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : A ⟶ B)
    (h : ∀ V : X.left.Opens, IsAffineOpen V → Function.Bijective (φ.val.app (op V))) : IsIso φ := by
  have : IsIso ((SheafOfModules.toSheaf _).map φ) :=
    TopCat.Sheaf.isIso_iff_isIso_basis (B := ((↑) : X.left.affineOpens → X.left.Opens))
      (Subtype.range_coe.symm ▸ X.left.isBasis_affineOpens) fun V =>
        (ConcreteCategory.isIso_iff_bijective _).2 (h V.1 V.2)
  exact isIso_of_reflects_iso φ (SheafOfModules.toSheaf _)

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
/-- `isIso_of_bijective_app_affine`, with the space of `X` spelt as the carrier of its presheafed
space, as adjunctions of inverse and direct image spell it. -/
theorem isIso_of_bijective_app_affine_carrier
    {A B : @SheafOfModules.{u} (@Opens X.left X.left.toPresheafedSpace.carrier.str) _
      (@Opens.grothendieckTopology X.left X.left.toPresheafedSpace.carrier.str)
      (differentialOperatorSheaf X)} (φ : A ⟶ B)
    (h : ∀ V : @Opens X.left X.left.toPresheafedSpace.carrier.str, IsAffineOpen (X := X.left) V →
      Function.Bijective (φ.val.app (op V))) : IsIso φ :=
  isIso_of_bijective_app_affine φ h

include hM hq ε in
/-- **The unit of the inverse image along the projection from a connected smooth affine family is
invertible on quasi-coherent modules.** -/
theorem isIso_unit_app_of_isPullback (d : ℕ) [SmoothOfRelativeDimension d p.left] :
    IsIso ((transferBimodule p).sheafTensorAdjunction.unit.app M) :=
  isIso_of_bijective_app_affine_carrier _ fun _ hU => bijective_unit_app_of_existsUnique p M d hU
    (existsUnique_transferUnitOn_eq p ε q hq hM hU)

end SatakePackage.LanglandsSatake

end
