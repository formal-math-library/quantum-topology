import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.TensorHomGenerator

/-!
# Tensoring the dual of a coherent complex

Let `T` be flat from the right and `b : T ⊗ I ⟶ J` a quasi-isomorphism of complexes with two
actions, K-injective for the first. The complexes `L` where `T ⊗ Hom(L, I) ⟶ Hom(L, J)` is a
quasi-isomorphism over an open `U` form a triangulated class with the free module on `U` and the
modules vanishing there. On the chart of a smooth variety these give the coherent modules, so for
`I = I_X` the map is a quasi-isomorphism at bounded complexes with coherent cohomology.

The class is built for arbitrary functors into complexes, and the comparison treated over an
arbitrary space.

## Main results

* `LanglandsSatake.exists_quasiIso_locus`
* `LanglandsSatake.exists_tensorHom_locus`
* `LanglandsSatake.quasiIso_tensorHomPostcomp_of_locus`
* `LanglandsSatake.exists_opens_mem_of_boundedCoherent`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules

namespace SatakePackage.LanglandsSatake

open SatakePackage

open ClassicalLanglands _root_.ClassicalLanglands ClassicalLanglands.RelativeBimodule
  _root_.ClassicalLanglands.RelativeBimodule

/-- Let `Φ` and `Ψ` be contravariant functors into complexes keeping quasi-isomorphisms and
degreewise splittings, and `T`, `Γ` exact. The complexes at which a natural map `T ∘ Φ ⟶ Ψ`,
followed by `Γ`, is a quasi-isomorphism form a class of the derived category, triangulated and
closed under retracts. -/
theorem exists_quasiIso_locus {Z : TopCat.{u}}
    {A B S S' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    [HasDerivedCategory.{w} (SheafOfModules.{u} A)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S')]
    {Φ : Opposite.{u + 2} (CochainComplex (SheafOfModules.{u} A) ℤ) ⥤
      CochainComplex (SheafOfModules.{u} B) ℤ}
    {Ψ : Opposite.{u + 2} (CochainComplex (SheafOfModules.{u} A) ℤ) ⥤
      CochainComplex (SheafOfModules.{u} S) ℤ}
    {T : SheafOfModules.{u} B ⥤ SheafOfModules.{u} S} [T.Additive]
    [T.PreservesZeroMorphisms] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (τ : Φ ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ Ψ)
    (Γ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [Γ.Additive]
    [Γ.PreservesZeroMorphisms] [PreservesFiniteLimits Γ] [PreservesFiniteColimits Γ]
    [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]
    (hΦ : ∀ {K L : CochainComplex (SheafOfModules.{u} A) ℤ} (g : K ⟶ L), QuasiIso g →
      QuasiIso (Φ.map g.op))
    (hΨ : ∀ {K L : CochainComplex (SheafOfModules.{u} A) ℤ} (g : K ⟶ L), QuasiIso g →
      QuasiIso (Ψ.map g.op))
    (σΦ : ∀ S₁ : ShortComplex (CochainComplex (SheafOfModules.{u} A) ℤ),
      (∀ p, (S₁.map (HomologicalComplex.eval _ _ p)).Splitting) → ∀ n,
        ((S₁.op.map Φ).map (HomologicalComplex.eval _ _ n)).Splitting)
    (σΨ : ∀ S₁ : ShortComplex (CochainComplex (SheafOfModules.{u} A) ℤ),
      (∀ p, (S₁.map (HomologicalComplex.eval _ _ p)).Splitting) → ∀ n,
        ((S₁.op.map Ψ).map (HomologicalComplex.eval _ _ n)).Splitting) :
    ∃ P : ObjectProperty (DerivedCategory (SheafOfModules.{u} A)),
      P.IsClosedUnderIsomorphisms ∧ P.IsStableUnderRetracts ∧ P.IsTriangulated ∧
      (∀ K N, K = (CochainComplex.singleFunctor _ 0).obj N →
        QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map (τ.app (op K))) →
          P ((DerivedCategory.singleFunctor _ 0).obj N)) ∧
      ∀ L, P (DerivedCategory.Q.obj L) ↔
        QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map (τ.app (op L))) := by
  let F₁ := (Φ ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
    Γ.mapHomologicalComplex (ComplexShape.up ℤ)
  let F₂ := Ψ ⋙ Γ.mapHomologicalComplex (ComplexShape.up ℤ)
  have hF : (HomologicalComplex.quasiIso (SheafOfModules.{u} A)
      (ComplexShape.up ℤ)).op.IsInvertedBy (F₁ ⋙ DerivedCategory.Q) := fun K L g hg => by
    have : QuasiIso (Φ.map g) := hΦ g.unop hg
    have := HomologicalComplex.quasiIso_map_of_preservesHomology (Φ.map g) T
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (HomologicalComplex.quasiIso_map_of_preservesHomology
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map (Φ.map g)) Γ)
  have hG : (HomologicalComplex.quasiIso (SheafOfModules.{u} A)
      (ComplexShape.up ℤ)).op.IsInvertedBy (F₂ ⋙ DerivedCategory.Q) := fun K L g hg => by
    have : QuasiIso (Ψ.map g) := hΨ g.unop hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (HomologicalComplex.quasiIso_map_of_preservesHomology (Ψ.map g) Γ)
  let P := DerivedCategory.quasiIsoLocus hF hG
    (Functor.whiskerRight τ (Γ.mapHomologicalComplex (ComplexShape.up ℤ)))
  have hQ : ∀ L, P (DerivedCategory.Q.obj L) ↔
      QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map (τ.app (op L))) := fun L =>
    DerivedCategory.quasiIsoLocus_Q_iff hF hG _ L
  exact ⟨P, inferInstance, inferInstance,
    DerivedCategory.isTriangulated_quasiIsoLocus _ _ _
      (fun S₁ σ => HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
        (((σΦ S₁ σ n).map T).map Γ).shortExact)
      (fun S₁ σ => HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
        ((σΨ S₁ σ n).map Γ).shortExact),
    fun _ N e hN => P.prop_of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N).symm
      ((hQ _).2 (by rwa [e] at hN)), hQ⟩

/-- Maps into a K-injective complex keep quasi-isomorphisms. -/
theorem quasiIso_functor_map {Z : TopCat.{u}}
    {A E S : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} {φ : A ⟶ E} {ψ : S ⟶ E}
    (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
    (I : CochainComplex (SheafOfModules.{u} E) ℤ) [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    {K L : CochainComplex (SheafOfModules.{u} A) ℤ} (g : K ⟶ L) (_ : QuasiIso g) :
    QuasiIso ((SheafHomComplex.functor hcomm I).map g.op) :=
  SheafHomComplex.quasiIso_complexMap I hcomm g

/-- A module vanishing on the open is a complex acyclic there. -/
theorem acyclic_supported_single {Z : TopCat.{u}}
    {A' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} {V : Opens Z}
    (N : SheafOfModules.{u} A') (hN : ∀ x ∈ V, IsZero ((stalkAb A' x).obj N)) :
    (((sectionsSupportedInFunctor V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor _ 0).obj N)).Acyclic := by
  have hΓ : IsZero (sectionsSupportedIn N V) := isZero_of_stalkAb _ fun x => by
    by_cases hx : x ∈ V
    · have := isIso_stalkAb_sectionsSupportedInι N hx
      exact (hN x hx).of_iso (asIso ((stalkAb _ x).map (sectionsSupportedInι N V)))
    · exact isZero_stalkAb_sectionsSupportedIn N hx
  exact HomologicalComplex.acyclic_of_isZero _ ((Functor.map_isZero
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) hΓ).of_iso
      ((HomologicalComplex.singleMapHomologicalComplex (sectionsSupportedInFunctor V)
        (ComplexShape.up ℤ) 0).app N))

section Comparison

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ π₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {I : CochainComplex (SheafOfModules.{u} E) ℤ}
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
  (b : ((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
  [HasDerivedCategory.{w} (SheafOfModules.{u} A)]
  [CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
  [CochainComplex.IsKInjective (((SheafOfModules.restrictScalars
    (pairFirst γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)]
  [PreservesFiniteLimits T.sheafTensorOnSheaves] [PreservesFiniteColimits T.sheafTensorOnSheaves]

/-- **The class of complexes at which the comparison is invertible over `U`** is triangulated,
closed under retracts, and has the free module on `U` and the modules vanishing there. -/
theorem exists_tensorHom_locus
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (inverseImageRing f R.obj))]
    [QuasiIso b] (U : Opens X) :
    ∃ P : ObjectProperty (DerivedCategory (SheafOfModules.{u} A)),
      P.IsClosedUnderIsomorphisms ∧ P.IsStableUnderRetracts ∧ P.IsTriangulated ∧
      (∀ N, (∀ x ∈ U, IsZero ((stalkAb A x).obj N)) →
        P ((DerivedCategory.singleFunctor _ 0).obj N)) ∧
      P ((DerivedCategory.singleFunctor _ 0).obj (freeOn A U)) ∧
      ∀ L, P (DerivedCategory.Q.obj L) ↔
        QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((tensorHomComparison @hT h hφ hπ I ≫
            SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app
              (op L))) := by
  obtain ⟨P, h₁, h₂, h₃, hsingle, hQ⟩ := exists_quasiIso_locus.{w, w'}
    (tensorHomComparison @hT h hφ hπ I ≫
      SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b)
    (sectionsSupportedInFunctor U)
    (quasiIso_functor_map _ I) (quasiIso_functor_map _ J)
    (SheafHomComplex.splitting_map_op (fun V => h.map_mul_comm hφ hπ V.unop) I)
    (SheafHomComplex.splitting_map_op (pairFirst_mul_pairSecond γ (α.pullback f)) J)
  refine ⟨P, h₁, h₂, h₃, fun N hN => hsingle _ N rfl ?_,
    hsingle (SheafHomComplex.generatorComplex A U 0) (freeOn A U) rfl
    (quasiIso_supported_tensorHomComparison_postcomp_generator @hT h hφ hπ b U
      (quasiIso_map_congr
        (@SheafHomComplex.quasiIso_restrictScalars _ _ _ (pairSecond γ (α.pullback f)) _ _ b
          (quasiIso_congr ‹QuasiIso b› rfl rfl HEq.rfl HEq.rfl HEq.rfl))
        rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)), hQ⟩
  exact HomologicalComplex.quasiIso_of_acyclic _
    (acyclic_supported_map_sheafTensor T _ (acyclic_obj_congr
      (SheafHomComplex.acyclic_supported_complex (fun V => h.map_mul_comm hφ hπ V.unop) I _
        (acyclic_obj_congr (acyclic_supported_single N hN) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl))
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl))
    (acyclic_obj_congr (SheafHomComplex.acyclic_supported_complex
      (pairFirst_mul_pairSecond γ (α.pullback f)) J _
        (acyclic_obj_congr (acyclic_supported_single N hN) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl))
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl)

/-- **The comparison is a quasi-isomorphism at a complex** that lies, for small opens `U`, in every
triangulated class with the free module on `U` and the modules vanishing there. -/
theorem quasiIso_tensorHomPostcomp_of_locus [QuasiIso b]
    (L : CochainComplex (SheafOfModules.{u} A) ℤ)
    (hL : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∀ P : ObjectProperty (DerivedCategory (SheafOfModules.{u} A)),
        P.IsClosedUnderIsomorphisms → P.IsStableUnderRetracts → P.IsTriangulated →
          (∀ N, (∀ x ∈ U, IsZero ((stalkAb A x).obj N)) →
            P ((DerivedCategory.singleFunctor _ 0).obj N)) →
          P ((DerivedCategory.singleFunctor _ 0).obj (freeOn A U)) → P (DerivedCategory.Q.obj L)) :
    QuasiIso ((tensorHomComparison @hT h hφ hπ I ≫
      SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b).app (op L)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (inverseImageRing f R.obj))
  refine quasiIso_congr (quasiIso_of_forall_supported _ fun x => ?_) rfl rfl HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨U, hx, hU⟩ := hL x
  obtain ⟨P, h₁, h₂, h₃, hnull, hgen, hQ⟩ := exists_tensorHom_locus @hT h hφ hπ b U
  exact ⟨U, hx, quasiIso_map_congr ((hQ L).1 (hU P h₁ h₂ h₃ hnull hgen)) rfl rfl rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl⟩

end Comparison

section Coherent

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **A bounded complex with coherent cohomology is built, on small opens `U`, from the free module
on `U` and modules vanishing there**: it lies in each triangulated class with these. -/
theorem exists_opens_mem_of_boundedCoherent
    (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hL : DerivedCategory.boundedHomologyIn IsCoherentDModule (DerivedCategory.Q.obj L))
    (x : X.left.toTopCat) : ∃ U : Opens X.left.toTopCat, x ∈ U ∧
      ∀ P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))),
        P.IsClosedUnderIsomorphisms → P.IsStableUnderRetracts → P.IsTriangulated →
          (∀ N, (∀ x ∈ U, IsZero ((stalkAb (differentialOperatorSheaf X) x).obj N)) →
            P ((DerivedCategory.singleFunctor _ 0).obj N)) →
          P ((DerivedCategory.singleFunctor _ 0).obj (freeOn (differentialOperatorSheaf X) U)) →
            P (DerivedCategory.Q.obj L) := by
  have : (IsCoherentDModule (X := X)).IsClosedUnderIsomorphisms := inferInstance
  obtain ⟨⟨⟨a, ha⟩, c, hc⟩, hH⟩ := hL
  obtain ⟨m, U, -, hxU, hU, ⟨co⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  refine ⟨U, hxU, fun P _ _ _ hnull hgen => DerivedCategory.prop_of_homology_mem P
    (IsCoherentDModule (X := X)) (fun n M hM => ?_) _ a c fun i _ _ => hH i⟩
  exact P.prop_of_iso (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
    (P.le_shift (-n) _ (prop_single_of_isCoherentDModule P hnull hgen hU co hM))

end Coherent

end SatakePackage.LanglandsSatake

end
