/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.AffineSupport
import Canon.Lemmas.LanglandsSatake.Convolution.GeneratingSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.LanglandsSatake.Fibre.CutEndomorphism
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.CoordinateOperators
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.OperatorGerms

/-!
# Natural maps between functors that are tensor products on stalks

Let `T` and `T'` be functors of D-modules whose stalks at `z` are the tensor products of the stalks
at `x` with a module over the functions. A natural map between them on the quasi-coherent D-modules
is determined on the stalks at `z` by its value at the functions: a section of a D-module `M` over
an affine open is the image of the operator `1` in the extension of `M` from there, and the value at
the operators is a sum of tensors with monomials in derivations, whose coefficients are determined
by the images under the maps from the operators to the functions.

## Main results

* `SatakeTheory.stalkLinearMap_app_eq_zero`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  LanglandsSatake TensorProduct

namespace SatakeTheory

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))}

/-- A functor of D-modules is *a tensor product at* the points `x` and `z` if the stalks at `z` of
its values are the tensor products of the stalks at `x` with one module over the functions,
naturally. -/
def IsTensorAt (T : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)) (x : X.left) (z : Z.left) : Prop :=
  ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module (X.left.presheaf.stalk x) Q)
    (e : ∀ N, Q ⊗[X.left.presheaf.stalk x] dStalk N x ≃+ dStalk (T.obj N) z),
    ∀ N N' (g : N ⟶ N') (t : Q ⊗[X.left.presheaf.stalk x] dStalk N x),
      e N' ((stalkLinearMap g x).lTensor Q t) = stalkLinearMap (T.map g) z (e N t)

/-- The map from a D-module to its extension from an open is bijective on the stalks there. -/
theorem bijective_stalkLinearMap_extendFromOpenUnit {U : X.left.Opens} {x : X.left} (hx : x ∈ U)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Function.Bijective
      (stalkLinearMap ((extendFromOpenUnit U (differentialOperatorSheaf X)).app M) x) := by
  let η := (extendFromOpenUnit U (differentialOperatorSheaf X)).app M
  have := LanglandsStatement.isIso_stalkAb_map_of_bijective U η
    (fun V hV => bijective_extendFromOpenUnit_app hV) hx
  exact ConcreteCategory.bijective_of_isIso ((SheafOfModules.stalkAb _ x).map η)

/-- A section over an open is the image of the operator one in the extension from it. -/
theorem exists_operators_hom {U : X.left.Opens}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (m : DSections M U) :
    ∃ g : SheafOfModules.unit (differentialOperatorSheaf X) ⟶
        (extendFromOpen U (differentialOperatorSheaf X)).obj M,
      ∀ {x : X.left} (hx : x ∈ U) (P : differentialOperatorsOn X U),
        stalkLinearMap g x (dGerm (SheafOfModules.unit _) hx P) =
          stalkLinearMap ((extendFromOpenUnit U (differentialOperatorSheaf X)).app M) x
            (dGerm M hx (operatorSMul M P m)) := by
  let η := (extendFromOpenUnit U (differentialOperatorSheaf X)).app M
  let m' : ExtendSections U M := η.val.app (op U) m
  let g := SheafOfModules.unitHomEquiv _ |>.symm (extendGlobalSection m')
  have hg : g.val.app (op U) (1 : differentialOperatorsOn X U) = m' :=
    (congrArg (fun s => s.eval (op U)) (Equiv.apply_symm_apply (SheafOfModules.unitHomEquiv _)
      (extendGlobalSection m'))).trans (extendGlobalSection_eval m')
  refine ⟨g, fun {x} hx P => ?_⟩
  refine (stalkLinearMap_germ g hx _).trans (Eq.trans ?_ (stalkLinearMap_germ η hx _).symm)
  refine congrArg (dGerm _ hx) ?_
  let P' : (differentialOperatorSheaf X).obj.obj (op U) := P
  refine Eq.trans ?_ ((congrArg (P' • ·) hg).trans ((η.val.app (op U)).hom.map_smul P' m).symm)
  refine Eq.trans ?_ ((g.val.app (op U)).hom.map_smul P' (1 : differentialOperatorsOn X U))
  exact congrArg (g.val.app (op U)) (mul_one P).symm

variable [CharZero k] [Smooth X.hom] [X.left.IsSeparated]
  {T T' : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- The map from a quasi-coherent D-module to its extension from an affine open. -/
def toAffineExtension {U : X.left.Opens} (hU : IsAffineOpen U) (M : DModule X) : M ⟶
    (⟨(extendFromOpen U (differentialOperatorSheaf X)).obj M.obj,
      SmoothCrystals.isQuasicoherentDModule_extendFromOpen hU M.property⟩ : DModule X) :=
  ObjectProperty.homMk ((extendFromOpenUnit U (differentialOperatorSheaf X)).app M.obj)

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
/-- Natural maps are natural on stalks. -/
theorem stalkLinearMap_naturality (δ : (isQuasicoherentDModule X).ι ⋙ T ⟶
    (isQuasicoherentDModule X).ι ⋙ T') {M N : DModule X} (g : M ⟶ N) (z : Z.left)
    (t : dStalk (T.obj M.obj) z) :
    stalkLinearMap (δ.app N) z (stalkLinearMap (T.map g.hom) z t) =
      stalkLinearMap (T'.map g.hom) z (stalkLinearMap (δ.app M) z t) :=
  (stalkLinearMap_comp_apply _ _ _).symm.trans
    ((congrArg (fun h => stalkLinearMap h z t) (δ.naturality g)).trans
      (stalkLinearMap_comp_apply _ _ _))

/-- The extension of a quasi-coherent D-module from an affine open. -/
@[reducible]
def affineExtension {U : X.left.Opens} (hU : IsAffineOpen U) (M : DModule X) : DModule X :=
  ⟨(extendFromOpen U (differentialOperatorSheaf X)).obj M.obj,
    SmoothCrystals.isQuasicoherentDModule_extendFromOpen hU M.property⟩

/-- The D-module of differential operators. -/
@[reducible] def operatorsDModule (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] : DModule X :=
  ⟨SheafOfModules.unit _, isQuasicoherentDModule_unit⟩

/-- A section over an affine open is the image of the operator one in the extension from it. -/
theorem exists_operatorsDModule_hom {U : X.left.Opens} (hU : IsAffineOpen U) {x : X.left}
    (hx : x ∈ U) (M : DModule X) (m : DSections M.obj U) :
    ∃ u : operatorsDModule X ⟶ affineExtension hU M, ∀ P : differentialOperatorsOn X U,
      stalkLinearMap u.hom x (operatorDGerm U hx P) =
        stalkLinearMap (toAffineExtension hU M).hom x
          (dGerm M.obj hx (operatorSMul M.obj P m)) := by
  obtain ⟨u, hu⟩ := exists_operators_hom m
  exact ⟨ObjectProperty.homMk u, fun P => hu hx P⟩

section Value

variable {x : X.left} {z : Z.left} {Q : Type u} [AddCommGroup Q]
  [Module (X.left.presheaf.stalk x) Q]
  {e : ∀ N, Q ⊗[X.left.presheaf.stalk x] dStalk N x ≃+ dStalk (T.obj N) z}
  (he : ∀ N N' (g : N ⟶ N') (t : Q ⊗[X.left.presheaf.stalk x] dStalk N x),
      e N' ((stalkLinearMap g x).lTensor Q t) = stalkLinearMap (T.map g) z (e N t))

include he in
omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
/-- The values of a natural map on two sections with the same image. -/
theorem map_app_eq_of_stalk_eq (δ : (isQuasicoherentDModule X).ι ⋙ T ⟶
    (isQuasicoherentDModule X).ι ⋙ T') {M N L : DModule X} (g : M ⟶ L) (h : N ⟶ L)
    {m : dStalk M.obj x} {n : dStalk N.obj x}
    (hmn : stalkLinearMap g.hom x m = stalkLinearMap h.hom x n) (q : Q) :
    stalkLinearMap (T'.map g.hom) z (stalkLinearMap (δ.app M) z (e M.obj (q ⊗ₜ m))) =
      stalkLinearMap (T'.map h.hom) z (stalkLinearMap (δ.app N) z (e N.obj (q ⊗ₜ n))) := by
  have h₁ : stalkLinearMap (T.map g.hom) z (e M.obj (q ⊗ₜ m)) =
      stalkLinearMap (T.map h.hom) z (e N.obj (q ⊗ₜ n)) := by
    rw [← he, ← he, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hmn]
  exact (stalkLinearMap_naturality δ g z _).symm.trans
    ((congrArg (stalkLinearMap (δ.app L) z) h₁).trans (stalkLinearMap_naturality δ h z _))

variable {Q' : Type u} [AddCommGroup Q'] [Module (X.left.presheaf.stalk x) Q']
  {e' : ∀ N, Q' ⊗[X.left.presheaf.stalk x] dStalk N x ≃+ dStalk (T'.obj N) z}
  (he' : ∀ N N' (g : N ⟶ N') (t : Q' ⊗[X.left.presheaf.stalk x] dStalk N x),
      e' N' ((stalkLinearMap g x).lTensor Q' t) = stalkLinearMap (T'.map g) z (e' N t))

include he' in
omit [CharZero k] [Smooth X.hom] in
/-- The map to the extension from an affine open stays injective. -/
theorem injective_map_toAffineExtension {U : X.left.Opens} (hU : IsAffineOpen U) (hx : x ∈ U)
    (M : DModule X) :
    Function.Injective (stalkLinearMap (T'.map (toAffineExtension hU M).hom) z) := by
  have h : Function.Bijective ((stalkLinearMap (toAffineExtension hU M).hom x).lTensor Q') :=
    (TensorProduct.congr (LinearEquiv.refl _ Q') (LinearEquiv.ofBijective _
      (bijective_stalkLinearMap_extendFromOpenUnit hx M.obj))).bijective
  have h₁ : Function.Injective fun t : Q' ⊗[X.left.presheaf.stalk x] dStalk M.obj x =>
      stalkLinearMap (T'.map (toAffineExtension hU M).hom) z (e' M.obj t) := by
    simp only [← he']
    exact (e' _).injective.comp h.1
  intro s t hst
  obtain ⟨s, rfl⟩ := (e' M.obj).surjective s
  obtain ⟨t, rfl⟩ := (e' M.obj).surjective t
  exact congrArg _ (h₁ hst)

include he he' in
/-- The values at the operators. -/
theorem app_operators_eq_zero (δ : (isQuasicoherentDModule X).ι ⋙ T ⟶
      (isQuasicoherentDModule X).ι ⋙ T')
    (h₀ : ∀ t, stalkLinearMap (δ.app (DModule.structureSheaf X)) z t = 0) (q : Q) :
    stalkLinearMap (δ.app (operatorsDModule X)) z
      (e (operatorsDModule X).obj (q ⊗ₜ operatorDGerm ⊤ trivial 1)) = 0 := by
  let s := stalkLinearMap (δ.app (operatorsDModule X)) z
      (e (operatorsDModule X).obj (q ⊗ₜ operatorDGerm ⊤ trivial 1))
  obtain ⟨V, hxV, hV⟩ := exists_mem_range_sumTmul ((e' (operatorsDModule X).obj).symm s)
  obtain ⟨U, hxU, hUV, hU, n, ⟨c⟩⟩ := exists_coordinateSystem_le hxV
  obtain ⟨p, hp⟩ := hV hU hxU hUV c
  have hs : e' (operatorsDModule X).obj (sumTmul _ p) = s :=
    (congrArg (e' _) hp).trans (Equiv.apply_symm_apply _ _)
  let : Module Γ(X.left, U) Q' := Module.compHom Q' (X.left.presheaf.germ U x hxU).hom
  let O : DModule X := DModule.structureSheaf X
  have hz := c.eq_zero_of_sum_derivMonomial_smul p.support p fun a => by
    obtain ⟨u, hu⟩ := exists_operatorsDModule_hom hU hxU O a
    have hu' (m : Fin n →₀ ℕ) : stalkLinearMap u.hom x (operatorDGerm U hxU
        ((differentialFrameOn X hU c).opMonomial m)) = stalkLinearMap (toAffineExtension hU O).hom x
          (dGerm O.obj hxU (c.derivMonomial m a)) :=
      (hu _).trans (congrArg (fun b => stalkLinearMap (toAffineExtension hU O).hom x
        (dGerm O.obj hxU b)) (opMonomial_functions hU c m a))
    have h₂ : stalkLinearMap (T'.map u.hom) z s = 0 :=
      (map_app_eq_of_stalk_eq he δ u (toAffineExtension hU O) (n := dGerm O.obj hxU a)
        ((congrArg (stalkLinearMap u.hom x) (operatorDGerm_one_eq hxU)).trans ((hu 1).trans
          (congrArg (fun b => stalkLinearMap (toAffineExtension hU O).hom x (dGerm O.obj hxU b))
            (one_smul _ (show DSections O.obj U from a))))) q).trans
        ((congrArg (stalkLinearMap (T'.map (toAffineExtension hU O).hom) z) (h₀ _)).trans
          (map_zero _))
    have h₃ : stalkLinearMap (T'.map (toAffineExtension hU O).hom) z (e' O.obj (sumTmul
        (fun m => dGerm O.obj hxU (c.derivMonomial m a)) p)) = 0 := by
      rw [← he', lTensor_sumTmul, ← h₂, ← hs, ← he', lTensor_sumTmul]
      exact congrArg (e' _) (congrArg (fun f => sumTmul f p) (funext fun m => (hu' m).symm))
    exact sum_germ_smul_eq_zero hxU _ p ((map_eq_zero_iff (e' O.obj) (e' O.obj).injective).1
      (injective_map_toAffineExtension he' hU hxU O (h₃.trans (map_zero _).symm)))
  have hp0 : p = 0 := Finsupp.ext fun m => by
    by_cases hm : m ∈ p.support
    · exact hz m hm
    · exact Finsupp.notMem_support_iff.1 hm
  rw [hp0, map_zero, map_zero] at hs
  exact hs.symm

end Value

/-- **A natural map between two functors that are tensor products at a point** vanishes on the
stalks there if it does for the D-module of functions. -/
theorem stalkLinearMap_app_eq_zero {x : X.left} {z : Z.left}
    (hT : IsTensorAt T x z) (hT' : IsTensorAt T' x z)
    (δ : (isQuasicoherentDModule X).ι ⋙ T ⟶ (isQuasicoherentDModule X).ι ⋙ T')
    (h₀ : ∀ t, stalkLinearMap (δ.app (DModule.structureSheaf X)) z t = 0) (M : DModule X)
    (t : dStalk (T.obj M.obj) z) : stalkLinearMap (δ.app M) z t = 0 := by
  obtain ⟨Q, _, _, e, he⟩ := hT
  obtain ⟨Q', _, _, e', he'⟩ := hT'
  obtain ⟨t, rfl⟩ := (e M.obj).surjective t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add t t' h h' => rw [map_add, map_add, h, h', add_zero]
  | tmul q s =>
    obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.obj.val.presheaf s
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hV
    obtain ⟨u, hu⟩ := exists_operatorsDModule_hom hU hxU M (restrictDSection M.obj hUV m)
    refine injective_map_toAffineExtension he' hU hxU M (Eq.trans ?_ (map_zero _).symm)
    refine (map_app_eq_of_stalk_eq he δ (toAffineExtension hU M) u (n := operatorDGerm ⊤ trivial 1)
      ?_ q).trans ((congrArg _ (app_operators_eq_zero he he' δ h₀ q)).trans (map_zero _))
    refine Eq.trans ?_ ((congrArg (stalkLinearMap u.hom x) (operatorDGerm_one_eq hxU)).trans
      ((hu 1).trans (congrArg (fun b => stalkLinearMap (toAffineExtension hU M).hom x
        (dGerm M.obj hxU b)) (one_smul _ _)))).symm
    exact congrArg (stalkLinearMap (toAffineExtension hU M).hom x)
      (TopCat.Presheaf.germ_res_apply M.obj.val.presheaf (homOfLE hUV) x hxU m).symm

end SatakeTheory