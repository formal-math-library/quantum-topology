import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsBimodule
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechAcyclic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing

/-!
# Modules determined on an affine open

A sheaf of D-modules whose sections are those over the traces on an affine open `U` is the same
as a module over the operators on `U`: every linear map of sections on `U` extends uniquely to a
map of sheaves, and every finitely presented module occurs as the sections of a quasi-coherent
one.

## Main results

* `LanglandsSatake.exists_hom_app_eq_of_determined`, `LanglandsSatake.hom_ext_of_determined`.
* `LanglandsSatake.bijective_restriction_extendFromOpen`: extensions from `U` are determined.
* `LanglandsSatake.isQuasicoherentDModule_extendFromOpen_of_quasiCompact`: they are
  quasi-coherent.
* `LanglandsSatake.exists_determined_linearEquiv`: finitely presented modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  TopologicalSpace

namespace SatakePackage.LanglandsSatake

section Presentation

/-- Linear maps compose. -/
theorem isLinearMap_comp {D A B C : Type*} [Semiring D] [AddCommMonoid A] [Module D A]
    [AddCommMonoid B] [Module D B] [AddCommMonoid C] [Module D C] {f : A → B} {g : B → C}
    (hg : IsLinearMap D g) (hf : IsLinearMap D f) : IsLinearMap D fun x => g (f x) :=
  ((hg.mk' g).comp (hf.mk' f)).isLinear

/-- A finitely presented module is the cokernel of a matrix. -/
theorem exists_matrix_presentation (D P : Type*) [Ring D] [AddCommGroup P] [Module D P]
    [Module.FinitePresentation D P] : ∃ (n m : ℕ) (b : (Fin n → D) → P)
      (a : (Fin m → D) → Fin n → D), IsLinearMap D b ∧ IsLinearMap D a ∧
        Function.Surjective b ∧ ∀ c, b c = 0 ↔ ∃ d, a d = c := by
  obtain ⟨n, m, b, a, hb, hab⟩ := Module.FinitePresentation.exists_fin' D P
  exact ⟨n, m, b, a, b.isLinear, a.isLinear, hb, hab⟩

/-- Two quotients of a free module with the same kernel. -/
theorem nonempty_linearEquiv_of_ker {D P L : Type*} [Ring D] [AddCommGroup P] [Module D P]
    [AddCommGroup L] [Module D L] {n : ℕ} {b : (Fin n → D) → P} (hb : IsLinearMap D b)
    (hb' : Function.Surjective b) {q : (Fin n → D) → L} (hq : IsLinearMap D q)
    (hq' : Function.Surjective q) (h : ∀ c, b c = 0 ↔ q c = 0) : Nonempty (P ≃ₗ[D] L) :=
  ⟨((hb.mk' b).quotKerEquivOfSurjective hb').symm ≪≫ₗ
    Submodule.quotEquivOfEq (hb.mk' b).ker (hq.mk' q).ker (Submodule.ext h) ≪≫ₗ
      (hq.mk' q).quotKerEquivOfSurjective hq'⟩

end Presentation

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing Abelian.hasFiniteBiproducts

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

/-- Extensions from an open are determined there. -/
theorem bijective_restriction_extendFromOpen {X : AlgebraicGeometry.Scheme.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {M : SheafOfModules.{u} R}
    (D V : X.Opens) : Function.Bijective
      (((extendFromOpen D R).obj M).val.map (homOfLE (inf_le_left : V ⊓ D ≤ V)).op) := by
  have hle : D ⊓ V ≤ D ⊓ (V ⊓ D) := le_inf inf_le_left (le_inf inf_le_right inf_le_left)
  have h1 : ∀ {V₁ V₂ : X.Opens} (h : V₁ ≤ V₂) (h' : V₂ ≤ V₁) (z : M.val.obj (op V₂)),
      resHom M h' (resHom M h z) = z := fun h h' z =>
    (resHom_resHom M h' h z).trans ((ConcreteCategory.congr_hom (congrArg M.val.presheaf.map
      (Subsingleton.elim _ (𝟙 (op _)))) z).trans
        (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) z))
  exact ⟨fun a b hab => (h1 (inf_le_inf_left D inf_le_left) hle a).symm.trans
      ((congrArg (resHom M hle) hab).trans (h1 (inf_le_inf_left D inf_le_left) hle b)),
    fun y => ⟨resHom M hle y, h1 hle (inf_le_inf_left D inf_le_left) y⟩⟩

omit [CharZero k] in
/-- The extension of a quasi-coherent D-module from a quasi-compact open is quasi-coherent. -/
theorem isQuasicoherentDModule_extendFromOpen_of_quasiCompact (W : X.left.Opens) [QuasiCompact W.ι]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule X ((extendFromOpen W (differentialOperatorSheaf X)).obj M) :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (toModulesExtendIso (structureToDifferentialOperatorSheaf X) W M).symm
    (Scheme.Modules.isQuasicoherent_extendOpen W ((forgetAction X).obj M))

omit [CharZero k] in
/-- An affine open of a separated scheme has quasi-compact inclusion. -/
theorem quasiCompact_ι_of_isAffineOpen [X.left.IsSeparated] (hU : IsAffineOpen U) :
    QuasiCompact U.ι := by
  have : IsAffine U := hU
  have : IsAffineHom U.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) U.ι (terminal.from X.left) inferInstance inferInstance
  infer_instance

variable [Smooth X.hom]

/-- A linear map of sections on an affine open extends to a map into a module determined there. -/
theorem exists_hom_app_eq_of_determined (hU : IsAffineOpen U)
    (hM : isQuasicoherentDModule X M)
    (hN : ∀ V : X.left.Opens,
      Function.Bijective (N.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    {φ : sectionsModule X M U → sectionsModule X N U}
    (hφ : IsLinearMap (differentialOperatorsOn X U) φ) :
    ∃ f : M ⟶ N, ∀ m, f.val.app (op U) m = φ m := by
  obtain ⟨s, hs⟩ := exists_overApp_eq hU hM (hφ.mk' φ)
  obtain ⟨f, rfl⟩ := SheafOfModules.exists_over_map_eq hN s
  exact ⟨f, hs⟩

omit [CharZero k] [Smooth X.hom] in
/-- Maps into a module determined on an affine open are told by the sections there. -/
theorem hom_ext_of_determined [CharZero k] [Smooth X.hom] (hU : IsAffineOpen U)
    (hM : isQuasicoherentDModule X M)
    (hN : ∀ V : X.left.Opens,
      Function.Bijective (N.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    {f g : M ⟶ N} (h : ∀ m, f.val.app (op U) m = g.val.app (op U) m) : f = g :=
  (SheafOfModules.bijective_overFunctor_map hN).1 (hom_over_ext hU hM h)

omit [CharZero k] [Smooth X.hom] in
/-- Maps of modules are linear on sections. -/
theorem isLinearMap_app (f : M ⟶ N) (U : X.left.Opens) :
    IsLinearMap (M := sectionsModule X M U) (M₂ := sectionsModule X N U)
      (differentialOperatorsOn X U) (f.val.app (op U)) :=
  ⟨(f.val.app (op U)).hom.map_add, (f.val.app (op U)).hom.map_smul⟩

/-- **Finitely presented modules over the operators on an affine open** are the sections of
quasi-coherent modules determined there. -/
theorem exists_determined_linearEquiv [IsSeparated X.hom] (hU : IsAffineOpen U) (P : Type u)
    [AddCommGroup P] [Module (differentialOperatorsOn X U) P]
    [Module.FinitePresentation (differentialOperatorsOn X U) P] :
    ∃ L : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X L ∧
      (∀ V : X.left.Opens, Function.Bijective (L.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) ∧
      Nonempty (P ≃ₗ[differentialOperatorsOn X U] sectionsModule X L U) := by
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  obtain ⟨n, m, b, a, hb, ha, hb', hab⟩ :=
    exists_matrix_presentation (differentialOperatorsOn X U) P
  have := quasiCompact_ι_of_isAffineOpen hU
  let E := extendFromOpen U (differentialOperatorSheaf X)
  let η := extendFromOpenUnit U (differentialOperatorSheaf X)
  let F := E.obj (freeModule X n)
  have hη : ∀ M, Function.Bijective ((η.app M).val.app (op U)) := fun M =>
    bijective_extendFromOpenUnit_app le_rfl
  have hF : isQuasicoherentDModule X F :=
    isQuasicoherentDModule_extendFromOpen_of_quasiCompact U (isQuasicoherentDModule_freeModule n)
  let eₙ := freeSections X n U
  let eₘ := freeSections X m U
  have hₙ := isLinearMap_comp (isLinearMap_app (η.app (freeModule X n)) U)
    (IsLinearMap.mk (R := differentialOperatorsOn X U) (f := eₙ) eₙ.map_add eₙ.map_smul)
  obtain ⟨ψ, hψ⟩ := exists_hom_app_eq_of_determined hU (isQuasicoherentDModule_freeModule m)
    (fun V => bijective_restriction_extendFromOpen U V) (isLinearMap_comp hₙ
      (isLinearMap_comp ha (.mk (f := eₘ.symm) eₘ.symm.map_add eₘ.symm.map_smul)))
  have hL : isQuasicoherentDModule X (cokernel ψ) :=
    isQuasicoherentDModule_cokernel ψ (isQuasicoherentDModule_freeModule m) hF
  refine ⟨E.obj (cokernel ψ), isQuasicoherentDModule_extendFromOpen_of_quasiCompact U hL,
    fun V => bijective_restriction_extendFromOpen U V, nonempty_linearEquiv_of_ker hb hb'
      (isLinearMap_comp (isLinearMap_app (cokernel.π ψ ≫ η.app (cokernel ψ)) U) hₙ) ?_
        fun c => (hab c).trans ?_⟩
  · exact (hη _).2.comp ((app_surjective_of_epi hU (cokernel.π ψ) hF hL).comp
      ((hη _).2.comp eₙ.surjective))
  · refine Iff.trans ?_ (((hη (cokernel ψ)).1.eq_iff' (map_zero _)).trans
      (app_cokernel_π_eq_zero_iff hU ψ (isQuasicoherentDModule_freeModule m) hF _)).symm
    refine ⟨fun ⟨d, hd⟩ => ⟨eₘ d, (hψ _).trans (congrArg _ (congrArg eₙ ?_))⟩,
      fun ⟨y, hy⟩ => ⟨eₘ.symm y, eₙ.injective ((hη _).1 ((hψ y).symm.trans hy))⟩⟩
    exact (congrArg a (eₘ.symm_apply_apply d)).trans hd

end SatakePackage.LanglandsSatake

end
