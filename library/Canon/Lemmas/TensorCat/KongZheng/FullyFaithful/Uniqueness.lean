/-
Realisations of one equivalence of centres live on equivalent module categories.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.EndAlgebra
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Transversal

/-!
# Uniqueness of the module category of a realisation

A transfer between the natural transformations out of the actions on two finite semisimple module
categories makes them equivalent: it carries transversals to transversals, and the endomorphisms
out of the translates of a transversal are among those transformations.

* `TensorCat.KongZheng.transversalObj`: the sum of the simple objects of a transversal, which
  generates.
* `TensorCat.KongZheng.cornerEquiv`: the endomorphisms out of its translates as transformations
  out of the action.
* `TensorCat.KongZheng.isModuleEquivalent_of_natTransfer`,
  `TensorCat.KongZheng.Realization.isModuleEquivalent`: **uniqueness**.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.KongZheng

section Corner

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction A M] {V V' : A}

/-- A transformation out of the action of `V` multiplied by an endomorphism of the identity. -/
def cornerMul (δ : 𝟭 M ⟶ 𝟭 M) (ν : actionLeft M V ⟶ 𝟭 M) : actionLeft M V ⟶ 𝟭 M :=
  pullNat (ρ_ V).inv (mulNat ν (unitNat A δ))

/-- The components of `cornerMul`. -/
theorem natApp_cornerMul (δ : 𝟭 M ⟶ 𝟭 M) (ν : actionLeft M V ⟶ 𝟭 M) (p : M) :
    natApp (cornerMul δ ν) p = V ⊴ₗ endApp δ p ≫ natApp ν p := by
  have h : (ρ_ V).inv ⊵ₗ p ≫ (αₗ V (𝟙_ A) p).hom = V ⊴ₗ (λₗ p).inv := by
    rw [← cancel_epi ((ρ_ V).hom ⊵ₗ p), hom_inv_actionHomLeft_assoc]
    simp
  rw [cornerMul, natApp_pullNat, natApp_mulNat, natApp_unitNat, reassoc_of% h,
    ← actionHomRight_comp_assoc, Iso.inv_hom_id_assoc]
  rfl

variable (A M) in
/-- The endomorphisms of the identity as the transformations out of the action of the unit. -/
def unitNatEquiv : (𝟭 M ⟶ 𝟭 M) ≃ (actionLeft M (𝟙_ A) ⟶ 𝟭 M) where
  toFun := unitNat A
  invFun ν := (actionUnitNatIso A M).inv ≫ ν
  left_inv e := (actionUnitNatIso A M).inv_hom_id_assoc e
  right_inv ν := (actionUnitNatIso A M).hom_inv_id_assoc ν

/-- Multiplying a transformation out of the action of the unit is composing. -/
theorem cornerMul_unitNat (δ e : 𝟭 M ⟶ 𝟭 M) :
    cornerMul δ (unitNat A e) = unitNat A (δ ≫ e) := by
  refine natApp_ext fun p => ?_
  rw [natApp_cornerMul, natApp_unitNat, natApp_unitNat, unit_actionHomRight]
  simp [endApp]

/-- Multiplication commutes with restriction. -/
theorem cornerMul_pullNat (δ : 𝟭 M ⟶ 𝟭 M) (u : V ⟶ V') (ν : actionLeft M V' ⟶ 𝟭 M) :
    cornerMul δ (pullNat u ν) = pullNat u (cornerMul δ ν) := by
  refine natApp_ext fun p => ?_
  rw [natApp_cornerMul, natApp_pullNat, natApp_pullNat, natApp_cornerMul,
    action_exchange_assoc]

/-- Multiplication passes to the right factor of a product. -/
theorem cornerMul_mulNat (δ : 𝟭 M ⟶ 𝟭 M) (ν' : actionLeft M V' ⟶ 𝟭 M)
    (ν : actionLeft M V ⟶ 𝟭 M) : cornerMul δ (mulNat ν' ν) = mulNat ν' (cornerMul δ ν) := by
  refine natApp_ext fun p => ?_
  simp [natApp_cornerMul, natApp_mulNat]

end Corner

namespace NatTransfer

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [MonoidalLeftAction A M]
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [MonoidalLeftAction A N]
  (T : NatTransfer A M N)

/-- The bijection on the endomorphisms of the identity. -/
def endEquiv : (𝟭 M ⟶ 𝟭 M) ≃ (𝟭 N ⟶ 𝟭 N) :=
  (unitNatEquiv A M).trans ((T.equiv (𝟙_ A)).trans (unitNatEquiv A N).symm)

/-- The bijection on the endomorphisms of the identity, as transformations. -/
theorem unitNat_endEquiv (e : 𝟭 M ⟶ 𝟭 M) :
    unitNat A (T.endEquiv e) = T.equiv (𝟙_ A) (unitNat A e) :=
  (unitNatEquiv A N).apply_symm_apply _

/-- The transfer respects multiplication by endomorphisms of the identity. -/
theorem map_cornerMul {V : A} (δ : 𝟭 M ⟶ 𝟭 M) (ν : actionLeft M V ⟶ 𝟭 M) :
    T.equiv V (cornerMul δ ν) = cornerMul (T.endEquiv δ) (T.equiv V ν) := by
  rw [cornerMul, cornerMul, T.map_pullNat, T.map_mulNat, unitNat_endEquiv]

/-- The bijection on endomorphisms respects composition. -/
theorem endEquiv_comp (e e' : 𝟭 M ⟶ 𝟭 M) :
    T.endEquiv (e ≫ e') = T.endEquiv e ≫ T.endEquiv e' :=
  (unitNatEquiv A N).injective <| by
    change unitNat A _ = unitNat A _
    rw [unitNat_endEquiv, ← cornerMul_unitNat, map_cornerMul, ← unitNat_endEquiv,
      cornerMul_unitNat]

/-- The bijection on endomorphisms respects zero. -/
theorem endEquiv_zero : T.endEquiv 0 = 0 :=
  (unitNatEquiv A N).injective <| (T.unitNat_endEquiv 0).trans T.map_zero

/-- The bijection preserves the endomorphisms commuting with the action. -/
theorem isActionEnd_endEquiv {e : 𝟭 M ⟶ 𝟭 M} (he : IsActionEnd A e) :
    IsActionEnd A (T.endEquiv e) := by
  obtain ⟨e', he', h⟩ := T.map_isActionEnd e he
  rw [← T.unitNat_endEquiv] at h
  rwa [(unitNatEquiv A N).injective h]

/-- The inverse bijection preserves the endomorphisms commuting with the action. -/
theorem isActionEnd_endEquiv_symm {e : 𝟭 N ⟶ 𝟭 N} (he : IsActionEnd A e) :
    IsActionEnd A (T.endEquiv.symm e) := by
  obtain ⟨e', he', h⟩ := T.symm_isActionEnd e he
  rw [← T.unitNat_endEquiv] at h
  rwa [← (unitNatEquiv A N).injective h, Equiv.symm_apply_apply]

/-- **Transversals go to transversals.** -/
theorem isTransversal_endEquiv {δ : 𝟭 M ⟶ 𝟭 M} (hδ : IsTransversal A δ) :
    IsTransversal A (T.endEquiv δ) where
  idem := by rw [← endEquiv_comp, hδ.idem]
  meets e he hee h0 := by
    obtain ⟨e, rfl⟩ := T.endEquiv.surjective e
    have he' := T.isActionEnd_endEquiv_symm he
    rw [Equiv.symm_apply_apply] at he'
    rw [← endEquiv_comp] at hee h0
    rw [hδ.meets e he' (T.endEquiv.injective hee)
      (T.endEquiv.injective (h0.trans T.endEquiv_zero.symm)), endEquiv_zero]
  separates ε hεε hδε := by
    obtain ⟨ε, rfl⟩ := T.endEquiv.surjective ε
    rw [← endEquiv_comp] at hεε hδε
    obtain ⟨e, he, hee, h⟩ :=
      hδ.separates ε (T.endEquiv.injective hεε) (T.endEquiv.injective hδε)
    exact ⟨T.endEquiv e, T.isActionEnd_endEquiv he, by rw [← endEquiv_comp, hee],
      by rw [← endEquiv_comp, h]⟩

end NatTransfer

section Object

variable (k : Type w) [Field k] [IsAlgClosed k] {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [ActionLinear k A M] [IsLocallyFinite k M] [IsSemisimple M]
  [Finite (SimpleClass M)] [HasFiniteBiproducts M]

/-- The sum of the simple objects of a transversal. -/
abbrev transversalObj (δ : 𝟭 M ⟶ 𝟭 M) : M :=
  ⨁ fun a : {a : SimpleClass M // endApp δ a.out = 𝟙 _} => a.1.out

variable {δ : 𝟭 M ⟶ 𝟭 M}

omit [IsAlgClosed k] [Linear k M] [IsLocallyFinite k M] [IsSemisimple M] [ActionLinear k A M]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalLeftAction A M] in
/-- A transversal is the identity on the sum of its simple objects. -/
theorem endApp_transversalObj (δ : 𝟭 M ⟶ 𝟭 M) :
    endApp δ (transversalObj δ) = 𝟙 (transversalObj δ) := by
  refine biproduct.hom_ext' _ _ fun a => ?_
  rw [endApp_naturality, a.2, Category.id_comp]
  exact (Category.comp_id _).symm

include k in
/-- Every object splits off a translate of the sum of the simple objects of a transversal. -/
theorem exists_retract_transversalObj [RigidCategory A] [HasFiniteBiproducts A]
    (hδ : IsTransversal A δ) (p : M) : ∃ (c : A) (i : p ⟶ c ⊙ₗ transversalObj δ)
      (r : c ⊙ₗ transversalObj δ ⟶ p), i ≫ r = 𝟙 p := by
  classical
  have hsimple : ∀ q : SimpleClass M, ∃ (c : A) (i : q.out ⟶ c ⊙ₗ transversalObj δ)
      (r : c ⊙ₗ transversalObj δ ⟶ q.out), i ≫ r = 𝟙 _ := by
    intro q
    obtain ⟨a, ha, c, f, hf⟩ := hδ.exists_linked k q
    obtain ⟨s, hs⟩ := exists_section_of_hom_ne_zero k f hf
    let S : {a : SimpleClass M // endApp δ a.out = 𝟙 _} → M := fun a => a.1.out
    refine ⟨c, s ≫ c ⊴ₗ biproduct.ι S ⟨a, ha⟩, c ⊴ₗ biproduct.π S ⟨a, ha⟩ ≫ f, ?_⟩
    rw [Category.assoc, ← actionHomRight_comp_assoc, biproduct.ι_π_self, actionHomRight_id,
      Category.id_comp, hs]
  choose c i r hir using hsimple
  obtain ⟨D⟩ := nonempty_decomposition_out k p
  let n := transversalObj δ
  have : (actionRight A n).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g n⟩
  let C : Fin D.n → A := fun j => c (D.idx j)
  refine ⟨⨁ C, ∑ j, D.π j ≫ i (D.idx j) ≫ biproduct.ι C j ⊵ₗ n,
    ∑ j, biproduct.π C j ⊵ₗ n ≫ r (D.idx j) ≫ D.ι j, ?_⟩
  rw [Preadditive.sum_comp, ← D.total]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [Category.assoc, Category.assoc, ← comp_actionHomLeft_assoc, biproduct.ι_π_self,
      id_actionHomLeft, Category.id_comp, reassoc_of% hir]
  · intro l _ hl
    rw [Category.assoc, Category.assoc, ← comp_actionHomLeft_assoc,
      biproduct.ι_π_ne _ (Ne.symm hl), ActionLinear.zero_actionHomLeft k]
    simp
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [IsAlgClosed k] [Finite (SimpleClass M)] [IsLocallyFinite k M] [IsSemisimple M]
  [HasFiniteBiproducts M] in
include k in
/-- A transformation out of an action in the corner of `δ` vanishes off `δ`. -/
theorem natApp_eq_zero_of_corner {V : A} {ν : actionLeft M V ⟶ 𝟭 M}
    (hν : cornerMul δ ν = ν) {a : SimpleClass M} (ha : endApp δ a.out = 0) :
    natApp ν a.out = 0 := by
  rw [← hν, natApp_cornerMul, ha, ActionLinear.actionHomRight_zero k, zero_comp]

include k in
omit [IsAlgClosed k] in
/-- The transformations in the corner are determined by their components at the sum. -/
theorem corner_ext (hδ : δ ≫ δ = δ) {V : A} {ν ν' : actionLeft M V ⟶ 𝟭 M}
    (hν : cornerMul δ ν = ν) (hν' : cornerMul δ ν' = ν')
    (h : natApp ν (transversalObj δ) = natApp ν' (transversalObj δ)) : ν = ν' := by
  have := IsLocallyFinite.hasKernels k M
  have : (actionLeft M V).Additive :=
    ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) V f g⟩
  refine VecGModule.natTrans_ext_of_simpleClass k fun a => ?_
  change natApp ν a.out = natApp ν' a.out
  rcases app_eq_zero_or_eq_id hδ a.out with ha | ha
  · rw [natApp_eq_zero_of_corner k hν ha, natApp_eq_zero_of_corner k hν' ha]
  · let ι := biproduct.ι (fun a : {a : SimpleClass M // endApp δ a.out = 𝟙 _} => a.1.out) ⟨a, ha⟩
    have hι : ∀ μ : actionLeft M V ⟶ 𝟭 M, natApp μ a.out =
        V ⊴ₗ ι ≫ natApp μ (transversalObj δ) ≫ biproduct.π _ ⟨a, ha⟩ := fun μ => by
      rw [← Category.assoc]
      erw [natApp_naturality]
      rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
    rw [hι ν, hι ν', h]

include k in
/-- Every endomorphism out of a translate of the sum is the component of a transformation in the
corner. -/
theorem exists_corner (hδ : IsTransversal A δ) {V : A}
    (g : V ⊙ₗ transversalObj δ ⟶ transversalObj δ) :
    ∃ ν : actionLeft M V ⟶ 𝟭 M, cornerMul δ ν = ν ∧ natApp ν (transversalObj δ) = g := by
  classical
  have := IsLocallyFinite.hasKernels k M
  have : (actionLeft M V).Additive :=
    ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) V f g⟩
  have : (actionLeft M V).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r V f⟩
  let S : {a : SimpleClass M // endApp δ a.out = 𝟙 _} → M := fun a => a.1.out
  obtain ⟨ν, hν⟩ := VecGModule.exists_natTrans_of_simpleClass k (actionLeft M V) (𝟭 M)
    (fun a => if ha : endApp δ a.out = 𝟙 _ then
      V ⊴ₗ biproduct.ι S ⟨a, ha⟩ ≫ g ≫ biproduct.π S ⟨a, ha⟩ else 0)
  refine ⟨ν, VecGModule.natTrans_ext_of_simpleClass k fun a => ?_, ?_⟩
  · change natApp (cornerMul δ ν) a.out = natApp ν a.out
    rw [natApp_cornerMul]
    rcases app_eq_zero_or_eq_id hδ.idem a.out with ha | ha
    · have h0 : natApp ν a.out = 0 := (hν a).trans (dif_neg fun h =>
        SimpleClass.id_out_ne_zero a (h.symm.trans ha))
      rw [h0, comp_zero]
    · rw [show endApp δ a.out = 𝟙 _ from ha, actionHomRight_id, Category.id_comp]
  · let _ := Fintype.ofFinite {a : SimpleClass M // endApp δ a.out = 𝟙 _}
    have hepi : ∀ x y : V ⊙ₗ transversalObj δ ⟶ transversalObj δ,
        (∀ a, V ⊴ₗ biproduct.ι S a ≫ x = V ⊴ₗ biproduct.ι S a ≫ y) → x = y := by
      intro x y hxy
      have h1 : 𝟙 (V ⊙ₗ transversalObj δ) =
          ∑ a, V ⊴ₗ biproduct.π S a ≫ V ⊴ₗ biproduct.ι S a := by
        simp only [← actionHomRight_comp]
        refine Eq.trans ?_ ((actionLeft M V).map_sum _ _)
        rw [show ∑ a, biproduct.π S a ≫ biproduct.ι S a = 𝟙 (transversalObj δ) from
          IsBilimit.total (biproduct.isBilimit S)]
        exact (actionHomRight_id _ _).symm
      rw [← Category.id_comp x, ← Category.id_comp y, h1, Preadditive.sum_comp,
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Category.assoc, Category.assoc, hxy]
    refine hepi _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
    rw [natApp_naturality, Category.assoc, Category.assoc]
    by_cases hab : a = b
    · subst hab
      rw [biproduct.ι_π_self, Category.comp_id]
      exact (hν a.1).trans (dif_pos a.2)
    · rw [biproduct.ι_π_ne _ hab, comp_zero]
      by_contra hne
      exact hab (Subtype.ext (hδ.eq_of_linked k a.2 b.2
        ⟨V, V ⊴ₗ biproduct.ι S a ≫ g ≫ biproduct.π S b, Ne.symm hne⟩))

/-- The endomorphisms out of the translates of the sum are the transformations in the corner. -/
def cornerEquiv (hδ : IsTransversal A δ) (V : A) :
    {ν : actionLeft M V ⟶ 𝟭 M // cornerMul δ ν = ν} ≃
      (V ⊙ₗ transversalObj δ ⟶ transversalObj δ) :=
  Equiv.ofBijective (fun ν => natApp ν.1 (transversalObj δ))
    ⟨fun ν ν' h => Subtype.ext (corner_ext k hδ.idem ν.2 ν'.2 h), fun g =>
      (exists_corner k hδ g).elim fun ν hν => ⟨⟨ν, hν.1⟩, hν.2⟩⟩

/-- The inverse of `cornerEquiv` is characterised by the component at the sum. -/
theorem cornerEquiv_symm_eq (hδ : IsTransversal A δ) {V : A} {ν : actionLeft M V ⟶ 𝟭 M}
    (hν : cornerMul δ ν = ν) :
    (cornerEquiv k hδ V).symm (natApp ν (transversalObj δ)) = ⟨ν, hν⟩ :=
  (cornerEquiv k hδ V).symm_apply_apply ⟨ν, hν⟩

end Object

section Unique

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsMultifusion k A]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M] [IsFiniteAbelian k M] [IsSemisimple M]
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  [ActionLinear k A N] [IsFiniteAbelian k N] [IsSemisimple N]

/-- **A transfer makes the module categories equivalent.** -/
theorem isModuleEquivalent_of_natTransfer (T : NatTransfer A M N) :
    IsModuleEquivalent k A M N := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := IsLocallyFinite.hasFiniteBiproducts k M
  have := IsLocallyFinite.hasFiniteBiproducts k N
  have := SimpleClass.finite_of_isFiniteAbelian k M
  have := SimpleClass.finite_of_isFiniteAbelian k N
  obtain ⟨δ, hδ⟩ := exists_isTransversal (M := M) A k
  have hδ' := T.isTransversal_endEquiv hδ
  let e : ∀ V : A, {ν : actionLeft M V ⟶ 𝟭 M // cornerMul δ ν = ν} ≃
      {ν : actionLeft N V ⟶ 𝟭 N // cornerMul (T.endEquiv δ) ν = ν} := fun V =>
    (T.equiv V).subtypeEquiv fun ν => by
      rw [← T.map_cornerMul]
      exact (T.equiv V).apply_eq_iff_eq.symm
  let E : ∀ V : A, (V ⊙ₗ transversalObj δ ⟶ transversalObj δ) ≃
      (V ⊙ₗ transversalObj (T.endEquiv δ) ⟶ transversalObj (T.endEquiv δ)) := fun V =>
    (cornerEquiv k hδ V).symm.trans ((e V).trans (cornerEquiv k hδ' V))
  have hE : ∀ {V : A} (ν : actionLeft M V ⟶ 𝟭 M)
      (g : V ⊙ₗ transversalObj δ ⟶ transversalObj δ),
      cornerMul δ ν = ν → natApp ν (transversalObj δ) = g →
        E V g = natApp (T.equiv V ν) (transversalObj (T.endEquiv δ)) := by
    rintro V ν g hν rfl
    change natApp (e V ((cornerEquiv k hδ V).symm _)).1 _ = _
    rw [cornerEquiv_symm_eq k hδ hν]
    rfl
  refine isModuleEquivalent_of_translateEquiv k (exists_retract_transversalObj k hδ)
    (exists_retract_transversalObj k hδ')
    { equiv := E, map_precomp := fun {V W} u g => ?_, map_mul := fun {V W} g' g => ?_,
      map_one := ?_ }
  · obtain ⟨ν, hν, rfl⟩ := exists_corner k hδ g
    rw [hE (pullNat u ν) _ (by rw [cornerMul_pullNat, hν]) (natApp_pullNat u ν _),
      hE ν _ hν rfl, T.map_pullNat, natApp_pullNat]
  · obtain ⟨ν, hν, rfl⟩ := exists_corner k hδ g
    obtain ⟨ν', hν', rfl⟩ := exists_corner k hδ g'
    rw [hE (mulNat ν' ν) _ (by rw [cornerMul_mulNat, hν]) (natApp_mulNat ν' ν _),
      hE ν _ hν rfl, hE ν' _ hν' rfl, T.map_mulNat, natApp_mulNat]
  · have h := natApp_unitNat (A := A) δ (transversalObj δ)
    rw [show δ.app (transversalObj δ) = 𝟙 _ from endApp_transversalObj δ] at h
    rw [hE (unitNat A δ) _ (by rw [cornerMul_unitNat, hδ.idem])
      (h.trans (Category.comp_id _)), ← T.unitNat_endEquiv, natApp_unitNat]
    exact (congrArg (_ ≫ ·) (endApp_transversalObj (T.endEquiv δ))).trans (Category.comp_id _)

/-- **Uniqueness of the module category of a realisation.** Two finite semisimple module
categories on which one equivalence of centres is realised by fully faithful functors are
equivalent. -/
theorem Realization.isModuleEquivalent [∀ X : A, PreservesFiniteColimits (actionLeft M X)]
    [∀ X : A, PreservesFiniteColimits (actionLeft N X)]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]
    {Ψ : DrinfeldCenter D ⥤ DrinfeldCenter A} [Ψ.Braided] [Ψ.IsEquivalence]
    {F : D ⥤ (ModuleEnd k A M)ᴹᵒᵖ} [F.Monoidal] [F.Additive] [F.Full] [F.Faithful]
    {F' : D ⥤ (ModuleEnd k A N)ᴹᵒᵖ} [F'.Monoidal] [F'.Additive] [F'.Full] [F'.Faithful]
    (θ : Realization k Ψ F) (θ' : Realization k Ψ F') : IsModuleEquivalent k A M N := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := SimpleClass.finite_of_isFiniteAbelian k A
  let _ : Fintype (SimpleClass A) := Fintype.ofFinite _
  obtain ⟨T⟩ := Realization.nonempty_natTransfer (fun a : SimpleClass A => (a.outᘁ : A))
    (MoritaCentre.isSplitSemisimple_out_of_isMultifusion k A) θ θ'
  exact isModuleEquivalent_of_natTransfer k T

end Unique

end TensorCat.KongZheng
