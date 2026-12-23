/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeLocus
import Canon.Lemmas.OblomkovRozansky.ModuleMapIso

/-!
# Maps of factorisations and maps of their free modules

A map of factorisations with trivial `G` is the same as a map of their free modules over the
invariant forms, and composition of the one is composition of the other. A map of free modules
whose cone is acyclic from every free factorisation is an isomorphism up to homotopy. So a
natural family of such maps is a natural isomorphism on the homotopy category.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.homOfModuleHom`: the map of a map of modules.
* `MatrixFactorization.EquivariantFactorization.freeMap`: the map of free modules of a map.

## Main results

* `MatrixFactorization.EquivariantFactorization.homOfModuleHom_comp`,
  `MatrixFactorization.EquivariantFactorization.homOfModuleHom_freeMap`.
* `MatrixFactorization.EquivariantFactorization.isIso_homOfModuleHom`.
-/

noncomputable section

open CategoryTheory TensorProduct OblomkovRozansky

namespace MatrixFactorization.EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y Z : MixedFactorization S F} {hX : X.LeftTrivial}
  {hY : Y.LeftTrivial} {hZ : Z.LeftTrivial}
  {f : S.InvariantForms ⊗[ℂ] X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier}
  {g : S.InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Z.carrier}

/-- The map of factorisations of a map of free modules. -/
def homOfModuleHom
    (hf : IsModuleHom (Ω := S.InvariantForms) X.freeAction Y.freeAction (freeTotal hX)
      (freeTotal hY) f) : X ⟶ Y :=
  homOfColumns hX hY (hf.isEquivariantChainMap BorelSpace.invariantAction_one)

/-- Composition of maps of modules is composition of maps of factorisations. -/
theorem homOfModuleHom_comp
    (hf : IsModuleHom (Ω := S.InvariantForms) X.freeAction Y.freeAction (freeTotal hX)
      (freeTotal hY) f)
    (hg : IsModuleHom (Ω := S.InvariantForms) Y.freeAction Z.freeAction (freeTotal hY)
      (freeTotal hZ) g) :
    homOfModuleHom (hg.comp hf) = homOfModuleHom hf ≫ homOfModuleHom hg := by
  refine Hom.ext ?_
  rw [comp_field_eq (f := homOfModuleHom hf) (g := homOfModuleHom hg) rfl rfl,
    hg.extend_generators]
  rfl

/-- The map of free modules of a map of factorisations. -/
def freeMap (hX : X.LeftTrivial) (hY : Y.LeftTrivial) (φ : X ⟶ Y) :
    S.InvariantForms ⊗[ℂ] X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier :=
  (formsInEquiv (Root n ℓ) S.leftInvariants Y.carrier).symm.toLinearMap ∘ₗ
    ({ toFun := fun x => S.act X.sign Y.sign φ.field (X.toForms x)
       map_add' := fun x y => by rw [map_add, BorelSpace.act_add]
       map_smul' := fun c x => by rw [map_smul, BorelSpace.act_smul, RingHom.id_apply] } :
      S.InvariantForms ⊗[ℂ] X.carrier →ₗ[ℂ] Finset (Root n ℓ) → S.Point → Y.carrier).codRestrict
      (S.invariantCochains Y.carrier) fun x =>
        BorelSpace.act_mem_invariantCochains φ.homogeneous X.sign_sign hX hY (X.toForms_mem x)

/-- The forms of the map of free modules are those of the map. -/
theorem toForms_freeMap (φ : X ⟶ Y) (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    Y.toForms (freeMap hX hY φ x) = S.act X.sign Y.sign φ.field (X.toForms x) :=
  congrArg Subtype.val ((formsInEquiv _ _ _).apply_symm_apply _)

/-- It is a map of modules. -/
theorem isModuleHom_freeMap (φ : X ⟶ Y) :
    IsModuleHom (Ω := S.InvariantForms) X.freeAction Y.freeAction (freeTotal hX) (freeTotal hY)
      (freeMap hX hY φ) where
  map_smul' ω x := tensorToForms_injective <| by
    show Y.toForms _ = Y.toForms _
    rw [toForms_smul, toForms_freeMap, toForms_freeMap, toForms_smul,
      BorelSpace.act_scalarMul X.sign_sign φ.homogeneous.parity, Forms.parityTwist_zero]
  comm x := tensorToForms_injective <| by
    show Y.toForms _ = Y.toForms _
    rw [toForms_freeTotal, toForms_freeMap, toForms_freeMap, toForms_freeTotal,
      φ.comm _ (X.toForms_mem_cochains x)]
  intertwines := by
    rintro ⟨s, u⟩ x
    refine tensorToForms_injective ?_
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    show Y.toForms _ = Y.toForms _
    have hX' := congrArg Subtype.val (X.intertwinesUpTo_toCochains (s, u) x)
    have hY' := congrArg Subtype.val (Y.intertwinesUpTo_toCochains (s, u) (freeMap hX hY φ x))
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at hX' hY'
    have e := BorelSpace.act_formRep (s := ((1 : G), s)) X.sign_sign φ.homogeneous (X.toForms x)
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [signedAction_one_right, cochainAction, restrictAction] at hX' hY'
      rw [toForms_freeMap]
      refine hY'.symm.trans ?_
      refine Eq.trans ?_ (congrArg _ hX')
      show formsAction S Y.rep s (Y.toForms (freeMap hX hY φ x)) =
        S.act X.sign Y.sign φ.field (formsAction S X.rep s (X.toForms x))
      rw [toForms_freeMap]
      simp only [zpow_zero, one_smul] at e
      exact e.symm
    · simp only [signedAction_neg_one, Module.End.mul_apply] at hX' hY'
      rw [toForms_freeMap]
      refine hY'.symm.trans ?_
      refine Eq.trans ?_ (congrArg _ hX')
      show formsAction S Y.rep s (Forms.totalSign Y.sign (Y.toForms (freeMap hX hY φ x))) =
        S.act X.sign Y.sign φ.field (formsAction S X.rep s (Forms.totalSign X.sign (X.toForms x)))
      have e' := BorelSpace.act_formRep (s := ((1 : G), s)) X.sign_sign φ.homogeneous
        (Forms.totalSign X.sign (X.toForms x))
      rw [toForms_freeMap, BorelSpace.totalSign_act X.sign_sign φ.homogeneous.parity, zpow_zero, one_smul]
      simp only [zpow_zero, one_smul] at e'
      exact e'.symm

/-- Every map of factorisations is that of its map of free modules. -/
theorem homOfModuleHom_freeMap (φ : X ⟶ Y) :
    homOfModuleHom (hX := hX) (hY := hY) (isModuleHom_freeMap φ) = φ :=
  Hom.ext (BorelSpace.field_ext_of_const (σ := X.sign) (σ' := Y.sign) fun v => by
    show S.act X.sign Y.sign (fieldOfColumns _) _ = _
    rw [act_fieldOfColumns_const, LinearMap.comp_apply, TensorProduct.mk_apply, toForms_freeMap,
      toForms_one_tmul])

/-- A map of free modules with acyclic cone has a right inverse up to homotopy with the same
property. -/
theorem exists_rightInverse (hF : F ∈ S.leftInvariants)
    (hf : IsModuleHom (Ω := S.InvariantForms) X.freeAction Y.freeAction (freeTotal hX)
      (freeTotal hY) f)
    (hC : ∀ (Q : MixedFactorization S F) (hQ : Q.LeftTrivial),
      IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Q.generatorAction
        (freeTotal hQ)
        (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
          (degreeCharacter n ℓ 1) Y.freeAction X.freeAction)
        (moduleConeOperator ScalarForms.parity (freeTotal hY) (freeTotal hX) f)) :
    ∃ (g : S.InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] X.carrier)
      (hg : IsModuleHom (Ω := S.InvariantForms) Y.freeAction X.freeAction (freeTotal hY)
        (freeTotal hX) g),
      homotopic (homOfModuleHom hg ≫ homOfModuleHom hf) (𝟙 Y) ∧
      ∀ (Q : MixedFactorization S F) (hQ : Q.LeftTrivial),
        IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Q.generatorAction
          (freeTotal hQ)
          (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
            (degreeCharacter n ℓ 1) X.freeAction Y.freeAction)
          (moduleConeOperator ScalarForms.parity (freeTotal hX) (freeTotal hY) g) := by
  have hid : IsModuleHom (Ω := S.InvariantForms) Y.freeAction Y.freeAction (freeTotal hY)
      (freeTotal hY) LinearMap.id := ⟨fun _ _ => rfl, fun _ => rfl, fun s x => by simp⟩
  have hu := hid.isEquivariantChainMap BorelSpace.invariantAction_one
  obtain ⟨v, hv, hhom⟩ := exists_lift ScalarForms.parity_parity (hC Y hY) hu
  have hsmul : ∀ s ω x, X.freeAction s (ω • x) =
      S.invariantAction s ω • X.freeAction s x := fun s ω x =>
    tensorAction_smul BorelSpace.invariantAction_mul s ω x
  have hg := hv.isModuleHom (isSemilinearFactor_freeTotal hX hF)
    (isSemilinearFactor_freeTotal hY hF) hsmul
  refine ⟨extend (AlgHom.id ℂ S.InvariantForms) v, hg, ?_, fun Q hQ => ?_⟩
  · refine homotopic_of_columns hY hY
      (comp_field_eq (f := homOfModuleHom hg) (g := homOfModuleHom hf) rfl rfl) (id_field_eq Y) ?_
    have h1 : extend (AlgHom.id ℂ S.InvariantForms) v ∘ₗ
        TensorProduct.mk ℂ S.InvariantForms Y.carrier 1 = v :=
      LinearMap.ext fun w => by simp
    rw [hf.extend_generators, h1]
    rw [LinearMap.id_comp] at hhom
    exact hhom.symm
  · obtain ⟨k, hk, e⟩ := hhom
    refine isTotallyAcyclicFrom_of_comp ScalarForms.parity_parity hf hg (hC Q hQ)
      (isTotallyAcyclicFrom_of_homotopic ScalarForms.parity_parity
        (f := LinearMap.id) (k := -extend (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants)) k)
        ?_ ?_ ?_
        (isTotallyAcyclicFrom_of_bijective ScalarForms.parity_parity hid Function.bijective_id))
    · intro s x
      simp [intertwinesUpTo_extend (fun s ω x => tensorAction_smul BorelSpace.invariantAction_mul
        s ω x) BorelSpace.parity_invariantAction hk s x]
    · exact fun ω x => by simp [extend_smul]
    · intro x
      have h1 := LinearMap.congr_fun (extend_homDifferential_odd (isSemilinearFactor_freeTotal hY hF)
        (isSemilinearFactor_freeTotal hY hF) ScalarForms.parity_parity
        BorelSpace.parity_invariantCe k) x
      have h2 : extend (AlgHom.id ℂ S.InvariantForms)
          (LinearMap.id ∘ₗ TensorProduct.mk ℂ S.InvariantForms Y.carrier 1 - f ∘ₗ v) =
          LinearMap.id - f ∘ₗ extend (AlgHom.id ℂ S.InvariantForms) v :=
        TensorProduct.ext' fun ω w => by
          simp [smul_sub, smul_tmul', smul_eq_mul, ← hf.map_smul']
      rw [e, h2, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, LinearMap.id_apply]
      linear_combination (norm := module) -h1

/-- A map of free modules with acyclic cone is an isomorphism up to homotopy. -/
theorem isIso_homOfModuleHom (hF : F ∈ S.leftInvariants)
    (hf : IsModuleHom (Ω := S.InvariantForms) X.freeAction Y.freeAction (freeTotal hX)
      (freeTotal hY) f)
    (hC : ∀ (Q : MixedFactorization S F) (hQ : Q.LeftTrivial),
      IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Q.generatorAction
        (freeTotal hQ)
        (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
          (degreeCharacter n ℓ 1) Y.freeAction X.freeAction)
        (moduleConeOperator ScalarForms.parity (freeTotal hY) (freeTotal hX) f)) :
    IsIso ((CategoryTheory.Quotient.functor homotopic).map (homOfModuleHom hf) :
      ((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory S F (split := false)) ⟶
          (CategoryTheory.Quotient.functor homotopic).obj Y) := by
  obtain ⟨g, hg, hgf, hCg⟩ := exists_rightInverse hF hf hC
  obtain ⟨g', hg', hg'g, -⟩ := exists_rightInverse hF hg hCg
  let Q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor homotopic
  have e1 : Q.map (homOfModuleHom hg) ≫ Q.map (homOfModuleHom hf) = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ hgf
  have e2 : Q.map (homOfModuleHom hg') ≫ Q.map (homOfModuleHom hg) = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ hg'g
  refine ⟨Q.map (homOfModuleHom hg), ?_, e1⟩
  calc Q.map (homOfModuleHom hf) ≫ Q.map (homOfModuleHom hg)
      = (Q.map (homOfModuleHom hg') ≫ Q.map (homOfModuleHom hg)) ≫
          Q.map (homOfModuleHom hf) ≫ Q.map (homOfModuleHom hg) := by rw [e2, Category.id_comp]
    _ = Q.map (homOfModuleHom hg') ≫ (Q.map (homOfModuleHom hg) ≫ Q.map (homOfModuleHom hf)) ≫
          Q.map (homOfModuleHom hg) := by simp only [Category.assoc]
    _ = 𝟙 _ := by rw [e1, Category.id_comp, e2]

end MatrixFactorization.EquivariantFactorization
