import Canon.Lemmas.LanglandsSatake.Weight.DualExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.AffineExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.DeltaOnChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.OpenExtension

/-!
# Extensions by delta modules on the boundary of a self-dual open extension

Let a holonomic module `A` be self-dual and determined on an open `W`. The modules vanishing on
`W` have no extensions by `A`, so by duality `A` has no extensions by the holonomic ones. Hence on
an affine chart every extension of the sections of `A` by the delta module of a zero locus missing
`W` splits.

## Main results

* `LanglandsSatake.subsingleton_ext_one_of_forall_retraction`
* `LanglandsSatake.subsingleton_ext_one_of_selfDual`
* `LanglandsSatake.exists_rightInverse_of_delta_kernel`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  TopologicalSpace Abelian LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing SheafOfModules.hasExt

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- An object has no extensions by another when all such extensions split. -/
theorem subsingleton_ext_one_of_forall_retraction {C : Type*} [Category C] [Abelian C]
    [HasExt.{w} C] [EnoughInjectives C] {M Q : C}
    (h : ∀ (E : C) (i : M ⟶ E) (q : E ⟶ Q) (hw : i ≫ q = 0),
      (ShortComplex.mk i q hw).ShortExact → ∃ r : E ⟶ M, i ≫ r = 𝟙 M) :
    Subsingleton (Ext.{w} Q M 1) := by
  have hS : (ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  refine subsingleton_of_forall_eq 0 fun α => ?_
  obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ Q hS α (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
  let i : M ⟶ pullback (cokernel.π (Injective.ι M)) g :=
    pullback.lift (Injective.ι M) 0 (by simp)
  have hi : i ≫ pullback.snd (cokernel.π (Injective.ι M)) g = 0 := pullback.lift_snd _ _ _
  have hmono : Mono i := mono_of_mono_fac (pullback.lift_fst _ _ _ :
    i ≫ pullback.fst (cokernel.π (Injective.ι M)) g = Injective.ι M)
  have hE : (ShortComplex.mk i (pullback.snd (cokernel.π (Injective.ι M)) g) hi).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' i hi fun {T} x hx =>
        ⟨hS.exact.lift (x ≫ pullback.fst _ _)
          (show (x ≫ pullback.fst _ _) ≫ cokernel.π (Injective.ι M) = 0 by
            rw [Category.assoc, pullback.condition, ← Category.assoc, hx, zero_comp]),
          pullback.hom_ext (by
            rw [Category.assoc, pullback.lift_fst]
            exact hS.exact.lift_f _ _) (by rw [Category.assoc, hi, comp_zero, hx])⟩) }
  obtain ⟨r, hr⟩ := h _ _ _ hi hE
  let σ := (ShortComplex.Splitting.ofExactOfRetraction _ hE.exact r hr hE.epi_g)
  have hs : (σ.s ≫ pullback.fst (cokernel.π (Injective.ι M)) g) ≫
      cokernel.π (Injective.ι M) = g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      show σ.s ≫ pullback.snd (cokernel.π (Injective.ι M)) g = 𝟙 Q from σ.s_g, Category.id_comp]
  rw [← hs, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega),
    hS.comp_extClass, Ext.comp_zero]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **No extensions of a self-dual open extension by modules on the boundary.** -/
theorem subsingleton_ext_one_of_selfDual
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {A Q : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : IsHolonomicDModule A)
    (e : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj A)) ≅
      (DerivedCategory.singleFunctor _ 0).obj A)
    {W : X.left.Opens} (hAW : ∀ V : X.left.Opens,
      Function.Bijective (A.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hQ : IsHolonomicDModule Q) (hQW : IsZeroOn Q W) : Subsingleton (Ext.{u} A Q 1) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  refine subsingleton_ext_one_of_dual hA hQ ?_
  let a : (DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj A))) ≅ A :=
    (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app A
  have := subsingleton_ext_one_of_forall_retraction.{u} (M := A)
    fun E i q hw hS => exists_retraction_of_bijective_restriction hAW hS
      ((SheafOfModules.isZero_over_iff _).2 (isZeroOn_dual hQ hQW))
  have hx := fun z : Ext.{u} ((DerivedCategory.homologyFunctor _ 0).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj Q))))
      ((DerivedCategory.homologyFunctor _ 0).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj A)))) 1 =>
    show z = (z.comp (Ext.mk₀ a.hom) (add_zero 1)).comp (Ext.mk₀ a.inv) (add_zero 1) by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, a.hom_inv_id, Ext.comp_mk₀_id]
  exact ⟨fun x y => by rw [hx x, hx y, this.elim (x.comp _ _) (y.comp _ _)]⟩

/-- **Extensions by delta modules on the boundary split.** If `A` has no extensions by holonomic
modules vanishing on `W`, then on an affine chart a surjection onto its sections whose kernel is
the delta module of a zero locus missing `W` has a section. -/
theorem exists_rightInverse_of_delta_kernel [IsSeparated X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (S : Set (Fin n))
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : IsHolonomicDModule A)
    {W : X.left.Opens} (hW : ∀ y ∈ U, y ∈ W → ∃ i ∈ S, y ∈ X.left.basicOpen (c.coord i))
    (hext : ∀ Q : SheafOfModules.{u} (differentialOperatorSheaf X),
      IsHolonomicDModule Q → IsZeroOn Q W → Subsingleton (Ext.{u} A Q 1))
    {E : Type u} [AddCommGroup E] [Module (differentialOperatorsOn X U) E]
    (q : E →ₗ[differentialOperatorsOn X U] sectionsModule X A U) (hq : Function.Surjective q)
    (e : LinearMap.ker q ≃ₗ[differentialOperatorsOn X U]
      differentialOperatorsOn X U ⧸ deltaRelations hU c S) :
    ∃ s : sectionsModule X A U →ₗ[differentialOperatorsOn X U] E, q ∘ₗ s = LinearMap.id :=
        zeta% clean% by
  obtain ⟨Q, hQ, hQd, hQW, ⟨eQ⟩⟩ := exists_holonomic_delta hU c S
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  have := LanglandsStatement.isNoetherianRing_differentialOperatorsOn U hU c
  have : Module.Finite (differentialOperatorsOn X U) (sectionsModule X A U) :=
    (isHolonomicDModule_iff.1 hA).1.finite hU
  have : Module.Finite (differentialOperatorsOn X U) (LinearMap.ker q) := Module.Finite.equiv e.symm
  have : Module.Finite (differentialOperatorsOn X U) E := Module.Finite.of_exact
    (LinearMap.exact_subtype_ker_map q) hq
  have : Module.FinitePresentation (differentialOperatorsOn X U) E :=
    Module.finitePresentation_of_finite _ _
  refine exists_rightInverse_of_subsingleton_ext hU hA.isQuasicoherent
    hQ.isQuasicoherent hQd (hext Q hQ (hQW W hW))
    ((LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap ∘ₗ eQ.symm.toLinearMap) q
    ((Submodule.injective_subtype _).comp (e.symm.injective.comp eQ.symm.injective)) hq
    fun y => (LinearMap.exact_subtype_ker_map q y).trans ?_
  exact iff_of_eq (congrArg (y ∈ ·)
    ((e.symm.surjective.comp eQ.symm.surjective).range_comp (LinearMap.ker q).subtype).symm)

end SatakePackage.LanglandsSatake

end
