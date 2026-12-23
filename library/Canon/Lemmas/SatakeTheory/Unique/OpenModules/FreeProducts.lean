/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Universal
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.ProductOperators

/-!
# Products with the differential operators of a factor

Biadditive maps from the sections of a D-module on `X` and one on `Y` to those of a D-module on
`X × Y` are pairings as soon as they are linear over the operators of both factors. So a map of
D-modules on `Y` from `N` to a D-module `E` on `X × Y` extends to a pairing of the operators of `X`
with `N`, and the maps `𝒟_X ⊠ N ⟶ E` are the maps from `N` to `E` as a D-module on `Y`.

## Main definitions and results

* `SatakeTheory.pairingOfLinear`
* `SatakeTheory.bijective_sectionHom_comp`
* `SatakeTheory.bijective_comp_factorModule_map`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake Limits
  Opposite

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} [Smooth X.hom] [Smooth Y.hom]

section Linear

variable {A : X.left.Opens} {B : Y.left.Opens} {T : Z.left.Opens}

omit [Smooth X.hom] in
/-- The extension of a vector field on the pullback of a function of its factor. -/
theorem extendOperator_apply_restrict {V : Y.left.Opens} (hV : V ≤ B) {W : Z.left.Opens}
    (hW : W ≤ q.left ⁻¹ᵁ B) (hT : T ≤ q.left ⁻¹ᵁ V) (hTW : T ≤ W) (v : differentialOperatorsOn Y V)
    (b : Γ(Y.left, B)) :
    (extendOperator H hT v).1 ⟨T, le_rfl⟩
        (restrictSections Z hTW (restrictSections Z hW ((q.left.app B).hom b))) =
      pullbackSections q hT (v.1 ⟨V, le_rfl⟩ (restrictSections Y hV b)) := by
  rw [restrictSections_app, restrict_pullbackSections]
  exact (congrArg _ (pullbackSections_restrict q hT hV b)).trans
    ((isFactorOperator_extendOperator H hT v).apply_pullback le_rfl le_rfl hT _)

omit [Smooth X.hom] in
/-- The extension of a vector field on the pullback of a function of the other factor. -/
theorem extendOperator_apply_restrict_other {V : Y.left.Opens} {W : Z.left.Opens}
    (hW : W ≤ p.left ⁻¹ᵁ A) (hT : T ≤ q.left ⁻¹ᵁ V) (hTW : T ≤ W) {v : differentialOperatorsOn Y V}
    (hv : IsVectorField v) (a : Γ(X.left, A)) :
    (extendOperator H hT v).1 ⟨T, le_rfl⟩
        (restrictSections Z hTW (restrictSections Z hW ((p.left.app A).hom a))) = 0 := by
  rw [restrictSections_app, restrict_pullbackSections]
  exact extendOperator_apply_of_isVectorField H hT hv _ a

variable (χ : ∀ (A : X.left.Opens) (B : Y.left.Opens), DSections M A →+ DSections N B →+
    DSections E (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B))
  (hres : ∀ {A A' : X.left.Opens} {B B' : Y.left.Opens} (hA : A' ≤ A) (hB : B' ≤ B)
    (m : DSections M A) (n : DSections N B),
    restrictDSection E (inf_le_inf (p.left.preimage_mono hA) (q.left.preimage_mono hB))
      (χ A B m n) = χ A' B' (restrictDSection M hA m) (restrictDSection N hB n))
  (hl : ∀ {A : X.left.Opens} {B : Y.left.Opens} (P : differentialOperatorsOn X A)
    (m : DSections M A) (n : DSections N B),
    operatorSMul E (extendOperator H.flip inf_le_left P) (χ A B m n) =
      χ A B (operatorSMul M P m) n)
  (hr : ∀ {A : X.left.Opens} {B : Y.left.Opens} (Q : differentialOperatorsOn Y B)
    (m : DSections M A) (n : DSections N B),
    operatorSMul E (extendOperator H inf_le_right Q) (χ A B m n) =
      χ A B m (operatorSMul N Q n))

omit [Smooth Y.hom] in
include hl in
/-- Functions of the first factor act on the first argument. -/
theorem functionSMul_left (a : Γ(X.left, A)) (m : DSections M A) (n : DSections N B) :
    functionSMul E (pullbackSections p inf_le_left a) (χ A B m n) = χ A B (functionSMul M a m) n :=
  (congrArg (fun R => operatorSMul E R (χ A B m n))
    (extendOperator_mulOn H.flip inf_le_left a).symm).trans (hl (mulOn X A a) m n)

omit [Smooth X.hom] in
include hr in
/-- Functions of the second factor act on the second argument. -/
theorem functionSMul_right (b : Γ(Y.left, B)) (m : DSections M A) (n : DSections N B) :
    functionSMul E (pullbackSections q inf_le_right b) (χ A B m n) = χ A B m (functionSMul N b n) :=
  (congrArg (fun R => operatorSMul E R (χ A B m n))
    (extendOperator_mulOn H inf_le_right b).symm).trans (hr (mulOn Y B b) m n)

include hres hl hr in
/-- The Leibniz rule for biadditive maps linear over the operators of the factors. -/
theorem representsDerivative_of_linear {m : DSections M A} {n : DSections N B}
    {r s : ℕ} {a : Fin r → Γ(X.left, A)} {m' : Fin r → DSections M A}
    {b : Fin s → Γ(Y.left, B)} {n' : Fin s → DSections N B}
    (hm : RepresentsDerivative M A m a m') (hn : RepresentsDerivative N B n b n') :
    RepresentsDerivative E (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B) (χ A B m n)
      (Fin.append (fun i => restrictSections Z inf_le_left ((p.left.app A).hom (a i)))
        fun j => restrictSections Z inf_le_right ((q.left.app B).hom (b j)))
      (Fin.append (fun i => χ A B (m' i) n) fun j => χ A B m (n' j)) := by
  refine representsDerivative_of_factors H fun {A' B'} hA hB hA' hB' v hv => ?_
  have h0 (x : DSections E (p.left ⁻¹ᵁ A' ⊓ q.left ⁻¹ᵁ B')) : functionSMul E 0 x = 0 := by
    rw [functionSMul, map_zero]
    exact zero_smul ((differentialOperatorSheaf Z).obj.obj (op _)) _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hres hA hB]
  obtain ⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩ := hv
  · simp only [extendOperator_apply_restrict_other H.flip inf_le_right inf_le_left _ hu, h0,
      Finset.sum_const_zero, add_zero, hl, hm A' hA u hu, map_sum, AddMonoidHom.finsetSum_apply,
      extendOperator_apply_restrict H.flip hA inf_le_left inf_le_left]
    exact Finset.sum_congr rfl fun t _ => (functionSMul_left H χ hl _ _ _).symm
  · simp only [extendOperator_apply_restrict_other H inf_le_left inf_le_right _ hw, h0,
      Finset.sum_const_zero, zero_add, hr, hn B' hB w hw, map_sum,
      extendOperator_apply_restrict H hB inf_le_right inf_le_right]
    exact Finset.sum_congr rfl fun t _ => (functionSMul_right H χ hr _ _ _).symm

/-- **Biadditive maps linear over the operators of both factors are pairings.** -/
def pairingOfLinear : DModulePairing p q M N E where
  app := χ
  app_restrict hA hB m n := (hres hA hB m n).symm
  app_smul_left A B a m n := by
    rw [restrictSections_app]
    exact (functionSMul_left H χ hl a m n).symm
  app_smul_right A B b m n := by
    rw [restrictSections_app]
    exact (functionSMul_right H χ hr b m n).symm
  app_derivative _ _ _ _ _ _ _ _ _ _ hm hn := representsDerivative_of_linear H χ hres hl hr hm hn

end Linear

section Free

/-- The D-module of differential operators. -/
abbrev operatorModule (X : Over (Spec (CommRingCat.of k))) :
    SheafOfModules.{u} (differentialOperatorSheaf X) :=
  SheafOfModules.unit (differentialOperatorSheaf X)

/-- The operator one. -/
def operatorOne (X : Over (Spec (CommRingCat.of k))) : DSections (operatorModule X) ⊤ :=
  (1 : differentialOperatorsOn X ⊤)

variable (φ : N ⟶ (factorModule H).obj E)

/-- The values of a map `N ⟶ E_Y`, over the preimages. -/
def factorValue (B : Y.left.Opens) : DSections N B →+ DSections E (q.left ⁻¹ᵁ B) :=
  (φ.val.app (op B)).hom.toAddMonoidHom

omit [Smooth X.hom] in
/-- The values are linear over the operators. -/
theorem factorValue_operatorSMul {B : Y.left.Opens} (Q : differentialOperatorsOn Y B)
    (n : DSections N B) : factorValue H φ B (operatorSMul N Q n) =
      operatorSMul E (factorOperatorsOn H B Q) (factorValue H φ B n) :=
  (φ.val.app (op B)).hom.map_smul (show (differentialOperatorSheaf Y).obj.obj (op B) from Q) n

omit [Smooth X.hom] in
/-- The values are compatible with restriction. -/
theorem restrict_factorValue {B B' : Y.left.Opens} (h : B' ≤ B) (n : DSections N B) :
    restrictDSection E (q.left.preimage_mono h) (factorValue H φ B n) =
      factorValue H φ B' (restrictDSection N h n) :=
  (PresheafOfModules.naturality_apply φ.val (homOfLE h).op n).symm

/-- The value `P φ(n)`. -/
def operatorValue (A : X.left.Opens) (B : Y.left.Opens) : DSections (operatorModule X) A →+
    DSections N B →+ DSections E (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B) :=
  AddMonoidHom.mk' (fun P => AddMonoidHom.mk' (fun n =>
      operatorSMul E (extendOperator H.flip inf_le_left P)
        (restrictDSection E inf_le_right (factorValue H φ B n)))
    fun n n' => by
      rw [map_add, map_add]
      exact operatorSMul_add E _ _ _)
    fun P P' => AddMonoidHom.ext fun n =>
      (congrArg (fun R => operatorSMul E R _) ((extendOperator H.flip _).map_add P P')).trans
        (operatorSMul_add_left E _ _ _)

/-- These values are compatible with restriction. -/
theorem restrict_operatorValue {A A' : X.left.Opens} {B B' : Y.left.Opens} (hA : A' ≤ A)
    (hB : B' ≤ B) (P : DSections (operatorModule X) A) (n : DSections N B) :
    restrictDSection E (inf_le_inf (p.left.preimage_mono hA) (q.left.preimage_mono hB))
        (operatorValue H φ A B P n) =
      operatorValue H φ A' B' (restrictDSection _ hA P) (restrictDSection N hB n) :=
  (restrictDSection_operatorSMul _ _ _).trans (congrArg₂ (operatorSMul E)
    (extendOperator_restrictOperators H.flip _ hA P).symm
    ((restrictDSection_restrictDSection _ _ _).trans
      ((restrictDSection_restrictDSection (q.left.preimage_mono hB) inf_le_right _).symm.trans
        (congrArg (restrictDSection E inf_le_right) (restrict_factorValue H φ hB n)))))

/-- Operators of the first factor act on the operator. -/
theorem operatorSMul_operatorValue_left {A : X.left.Opens} {B : Y.left.Opens}
    (R : differentialOperatorsOn X A) (P : DSections (operatorModule X) A) (n : DSections N B) :
    operatorSMul E (extendOperator H.flip inf_le_left R) (operatorValue H φ A B P n) =
      operatorValue H φ A B (operatorSMul _ R P) n :=
  (operatorSMul_mul E _ _ _).symm.trans (congrArg (fun R => operatorSMul E R _)
    ((extendOperator H.flip _).map_mul R P).symm)

/-- Operators of the second factor act on the section. -/
theorem operatorSMul_operatorValue_right {A : X.left.Opens} {B : Y.left.Opens}
    (Q : differentialOperatorsOn Y B) (P : DSections (operatorModule X) A) (n : DSections N B) :
    operatorSMul E (extendOperator H inf_le_right Q) (operatorValue H φ A B P n) =
      operatorValue H φ A B P (operatorSMul N Q n) := by
  have key {A' : X.left.Opens} {B' : Y.left.Opens} (hA' : IsAffineOpen A') (hB' : IsAffineOpen B')
      (Q : differentialOperatorsOn Y B') (P : DSections (operatorModule X) A')
      (n : DSections N B') :
      operatorSMul E (extendOperator H inf_le_right Q) (operatorValue H φ A' B' P n) =
        operatorValue H φ A' B' P (operatorSMul N Q n) :=
    (operatorSMul_mul E _ _ _).symm.trans ((congrArg (fun R => operatorSMul E R _)
      (commute_extendOperator H hA' hB' P Q).symm).trans ((operatorSMul_mul E _ _ _).trans
        (congrArg (operatorSMul E _) ((restrictDSection_operatorSMul _ _ _).symm.trans
          (congrArg (restrictDSection E inf_le_right) (factorValue_operatorSMul H φ Q n).symm)))))
  refine dSections_ext_nhds fun z hz => ?_
  obtain ⟨A', hA', hzA, hA⟩ := exists_isAffineOpen_mem_and_subset (x := p.left z) hz.1
  obtain ⟨B', hB', hzB, hB⟩ := exists_isAffineOpen_mem_and_subset (x := q.left z) hz.2
  refine ⟨_, inf_le_inf (p.left.preimage_mono hA) (q.left.preimage_mono hB), ⟨hzA, hzB⟩, ?_⟩
  exact (restrictDSection_operatorSMul _ _ _).trans ((congrArg₂ (operatorSMul E)
    (extendOperator_restrictOperators H inf_le_right hB Q).symm
      (restrict_operatorValue H φ hA hB P n)).trans ((key hA' hB' _ _ _).trans
        ((congrArg (operatorValue H φ A' B' _) (restrictDSection_operatorSMul hB Q n).symm).trans
          (restrict_operatorValue H φ hA hB P _).symm)))

/-- The pairing `(P, n) ↦ P φ(n)`. -/
def operatorPairing : DModulePairing p q (operatorModule X) N E :=
  pairingOfLinear H (operatorValue H φ) (restrict_operatorValue H φ)
    (operatorSMul_operatorValue_left H φ) (operatorSMul_operatorValue_right H φ)

/-- A pairing of the operators with `N` is given by its values at the operator one. -/
theorem operatorPairing_sectionHom (ψ : DModulePairing p q (operatorModule X) N E) :
    operatorPairing H (sectionHom H ψ (operatorOne X)) = ψ := by
  refine DModulePairing.ext (funext fun A => funext fun B => AddMonoidHom.ext fun P =>
    AddMonoidHom.ext fun n => ?_)
  let one : DSections (operatorModule X) A := (1 : differentialOperatorsOn X A)
  have h₁ : restrictDSection E inf_le_right
      (factorValue H (sectionHom H ψ (operatorOne X)) B n) =
        ψ.app A B one n :=
    (restrictDSection_restrictDSection _ _ _).trans
      ((ψ.app_restrict le_top le_rfl (operatorOne X) n).symm.trans
        (congrArg₂ (fun P n => ψ.app A B P n) (map_one (restrictOperators X le_top))
          (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) n)))
  exact (congrArg (operatorSMul E _) h₁).trans ((operatorSMul_pairing_left H ψ P one n).trans
    (congrArg (fun P => ψ.app A B P n) (mul_one (show differentialOperatorsOn X A from P))))

/-- The map given by this pairing and the operator one. -/
theorem sectionHom_operatorPairing :
    sectionHom H (operatorPairing H φ) (operatorOne X) = φ := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun n => ?_))
  have h₁ : operatorValue H φ ⊤ V.unop (operatorOne X) n =
      restrictDSection E inf_le_right (factorValue H φ V.unop n) :=
    (congrArg (fun R => operatorSMul E R _) (extendOperator H.flip _).map_one).trans
      (operatorSMul_one E _)
  exact (congrArg (restrictDSection E _) h₁).trans ((restrictDSection_restrictDSection _ _ _).trans
    (ConcreteCategory.congr_hom (E.val.presheaf.map_id _) _))

omit φ in
/-- The map given by a pairing followed by a map. -/
theorem sectionHom_postPairing {F : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (ψ : DModulePairing p q M N F) (m : DSections M ⊤) (g : F ⟶ E) :
    sectionHom H (postPairing ψ g) m = sectionHom H ψ m ≫ (factorModule H).map g := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun n => ?_))
  exact (PresheafOfModules.naturality_apply g.val (homOfLE (le_inf le_top le_rfl :
    q.left ⁻¹ᵁ V.unop ≤ p.left ⁻¹ᵁ ⊤ ⊓ q.left ⁻¹ᵁ V.unop)).op (ψ.app ⊤ V.unop m n)).symm

/-- **Maps from the product with the operators of a factor**: the maps `D_X ⊠ N ⟶ E` are those from
`N` to `E` as a module on `Y`. -/
theorem bijective_sectionHom_comp {F : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {ψ : DModulePairing p q (operatorModule X) N F} (hψ : ψ.IsExternalProduct)
    (E : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    Function.Bijective fun g : F ⟶ E =>
      sectionHom H ψ (operatorOne X) ≫ (factorModule H).map g := by
  simp only [← sectionHom_postPairing]
  exact (Function.bijective_iff_has_inverse.2 ⟨operatorPairing H, operatorPairing_sectionHom H,
    sectionHom_operatorPairing H⟩).comp ((isExternalProduct_iff_bijective ψ).1 hψ E)

end Free

section Product

attribute [local instance] smooth_prod

variable {N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {K L : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}

/-- A map of modules on `X × Y` that is bijective on the maps from `𝒟_X ⊠ N` is so, as a map of
modules on `Y`, on the maps from a module isomorphic to `N`. -/
theorem bijective_comp_factorModule_map (a : N' ≅ N) (f : K ⟶ L) (hf : Function.Bijective
      fun g : ((externalProduct X Y).obj (operatorModule X)).obj N ⟶ K => g ≫ f) :
    Function.Bijective fun g : N' ⟶ (factorModule (isPullback_prod_left X Y)).obj K =>
      g ≫ (factorModule (isPullback_prod_left X Y)).map f := by
  have h := fun K => a.symm.homFromEquiv.bijective.comp (bijective_sectionHom_comp
    (isPullback_prod_left X Y) (isExternalProduct_externalPairing X Y (operatorModule X) N) K)
  refine (Function.Bijective.of_comp_iff _ (h K)).1
    ((congrArg Function.Bijective (funext fun g => ?_)).mp ((h L).comp hf))
  simp

end Product

end SatakeTheory

end
