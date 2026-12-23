import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffineClass
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.SectionsModel
import Canon.Lemmas.StatementNotions.GromovWitten.CurveFamily

/-!
# The pull back of the first cohomology of a family of curves

Let `M` be an invertible module on a flat proper family over a Noetherian ring whose closed fibres
have dimension at most one and carry no section of `M`. The pull back of its first cohomology along
a change of base is a change of base.

## Main results

* `AlgebraicGeometry.Scheme.Modules.HasCurveFibresWithoutSections.isBaseChange_cohomologyPullback`
-/

universe w₁ w₂ u

open CategoryTheory Limits ModuleCat TensorProduct

/-- A linear map whose image spans a finite module that is isomorphic to the base change of its
source is a base change. -/
theorem IsBaseChange.of_span_range_of_equiv {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] [Module.Finite S N] (f : M →ₗ[R] N)
    (hf : Submodule.span S (Set.range f) = ⊤) (e : S ⊗[R] M ≃ₗ[S] N) : IsBaseChange S f := by
  have hl : Function.Surjective (f.liftBaseChange S) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.coe_range, hf]
  have hi : Function.Injective (f.liftBaseChange S ∘ e.symm) :=
    OrzechProperty.injective_of_surjective_endomorphism
      (f.liftBaseChange S ∘ₗ e.symm.toLinearMap) (hl.comp e.symm.surjective)
  exact .of_equiv (.ofBijective _ ⟨(Function.Injective.of_comp_iff' _ e.symm.bijective).1 hi, hl⟩)
    (LinearMap.liftBaseChange_one_tmul S f)

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

/-- If `P` becomes quasi-isomorphic to `K` over `S` in a degree after which it ends, the classes
of the cycles that come from `P` span the cohomology of `K`. -/
theorem CochainComplex.mem_span_homologyπ_of_quasiIsoAt {R S : CommRingCat.{u}} (σ : R ⟶ S)
    {P : CochainComplex (ModuleCat.{u} R) ℤ} {K : CochainComplex (ModuleCat.{u} S) ℤ}
    (θ : P ⟶ ((restrictScalars.{u} σ.hom).mapHomologicalComplex _).obj K) {j l : ℤ}
    (hjl : j + 1 = l) (h : IsZero (P.X l))
    [QuasiIsoAt ((extendRestrictScalarsAdj σ.hom).transposeComplexHom θ) j]
    (y : K.homology j) :
    y ∈ Submodule.span S {y | ∃ (z : P.cycles j) (w : K.cycles j),
      K.iCycles j w = θ.f j (P.iCycles j z) ∧ K.homologyπ j w = y} := by
  let adj := extendRestrictScalarsAdj.{u, u, u} σ.hom
  let E : CochainComplex (ModuleCat.{u} S) ℤ :=
    ((extendScalars.{u, u, u} σ.hom).mapHomologicalComplex _).obj P
  let t : E ⟶ K := adj.transposeComplexHom θ
  have hE : E.d j l = 0 := ((extendScalars.{u, u, u} σ.hom).map_isZero h).eq_of_tgt _ _
  have hP : P.d j l = 0 := h.eq_of_tgt _ _
  let γ : E.X j ⟶ E.cycles j := E.liftCycles (𝟙 _) l (by simp; omega) (by rw [hE, comp_zero])
  let γP : P.X j ⟶ P.cycles j := P.liftCycles (𝟙 _) l (by simp; omega) (by rw [hP, comp_zero])
  have hγ (v : E.X j) : E.iCycles j (γ v) = v :=
    ConcreteCategory.congr_hom (E.liftCycles_i _ _ _ _) v
  have hγP (v : P.X j) : P.iCycles j (γP v) = v :=
    ConcreteCategory.congr_hom (P.liftCycles_i _ _ _ _) v
  let q : E.X j ⟶ K.homology j := γ ≫ E.homologyπ j ≫ HomologicalComplex.homologyMap t j
  have hq (v : E.X j) : q v = K.homologyπ j (HomologicalComplex.cyclesMap t j (γ v)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality t j) (γ v)
  have : QuasiIsoAt t j := ‹_›
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap t j)).surjective y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (E.homologyπ j)).1 inferInstance x
  have hz : γ (E.iCycles j z) = z :=
    (ModuleCat.mono_iff_injective (E.iCycles j)).1 inferInstance (hγ _)
  let := σ.hom.toAlgebra
  let p : S ⊗[R] P.X j →ₗ[S] K.homology j := q.hom
  suffices H : ∀ v, p v ∈ Submodule.span S {y | ∃ (z : P.cycles j) (w : K.cycles j),
      K.iCycles j w = θ.f j (P.iCycles j z) ∧ K.homologyπ j w = y} from
    (congrArg (fun z ↦ HomologicalComplex.homologyMap t j (E.homologyπ j z)) hz) ▸
      H (E.iCycles j z)
  intro v
  induction v with
  | zero => exact (map_zero p).symm ▸ Submodule.zero_mem _
  | add v w hv hw => exact (map_add p v w).symm ▸ Submodule.add_mem _ hv hw
  | tmul a x =>
    have hax : p (a ⊗ₜ x) = a • p (1 ⊗ₜ x) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hax]
    refine Submodule.smul_mem _ a (Submodule.subset_span ⟨γP x, HomologicalComplex.cyclesMap t j
      (γ ((1 : S) ⊗ₜ[R] x : S ⊗[R] P.X j)), ?_, (hq _).symm⟩)
    rw [hγP]
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i t j) _).trans ?_
    refine (congrArg (t.f j) (hγ _)).trans ?_
    have h := adj.homEquiv_unit _ _ (t.f j)
    exact congr($(((adj.homEquiv _ _).apply_symm_apply (θ.f j)).symm.trans h).hom x).symm

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {f : X ⟶ Spec A} [IsProper f] [Flat f]
  [IsNoetherianRing A] {M : X.Modules} [HasDerivedCategory.{w₁} X.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] {A' : CommRingCat.{u}} {φ : A ⟶ A'}
  {X' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ Spec A'} [HasDerivedCategory.{w₁} X'.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} A')]

/-- **The first cohomology after a change of base is spanned by pull backs.** -/
theorem HasCurveFibresWithoutSections.mem_span_range_cohomologyPullback
    (h : HasCurveFibresWithoutSections f M) (hM : M.IsInvertible)
    (hsq : IsPullback g f' f (Spec.map φ)) (y : cohomologyModule f' ((pullback g).obj M) 1) :
    y ∈ Submodule.span A' (Set.range (α := cohomologyModule f' ((pullback g).obj M) 1)
      (cohomologyPullback f f' g hsq.w M 1)) := by
  obtain ⟨n, U, hU, haff, P, ψ, _, _, hP, _, -⟩ := exists_degree_one_model hM h
  have : X.IsSeparated := isSeparated_of_spec f
  have := hM.isQuasicoherent
  have : IsAffineHom g := MorphismProperty.of_isPullback hsq.flip (isAffineHom_of_isAffine _)
  have : IsSeparated f' := MorphismProperty.of_isPullback hsq inferInstance
  have := isSeparated_of_spec f'
  have := (hM.pullback g).isQuasicoherent
  have hU' : ⨆ i, preimageCover g U i = ⊤ := by
    refine Eq.trans ?_ (Scheme.Hom.preimage_top (f := g))
    rw [← hU, Scheme.Hom.preimage_iSup]
  have haff' (i : Fin n) : IsAffineOpen (preimageCover g U i) := (haff i).preimage g
  let adj := extendRestrictScalarsAdj.{u, u, u} φ.hom
  let c := cechModuleComplexMap f f' g hsq.w (cechPullbackComplex g M U)
  let θ := ψ ≫ c
  have hθ : QuasiIso (adj.transposeComplexHom θ) := by
    have h1 := quasiIso_extendScalars_comp_cechModuleComplexMap f hsq (hM.isFlatOverSpec f) haff ψ 1
      fun i ↦ have := (hP i).2; inferInstance
    have h2 : adj.transposeComplexHom θ = ((extendScalars.{u, u, u} φ.hom).mapHomologicalComplex
        _).map ψ ≫ adj.transposeComplexHom c := by
      ext i : 1
      exact adj.homEquiv_naturality_left_symm _ _
    exact h2 ▸ h1
  let e' := derivedSectionsObjCechIso f' ((pullback g).obj M) hU' haff'
  have key := cohomologyIsoOfIso_hom_comp_cohomologyPullback f f' g hsq.w
    (asIso (DerivedCategory.Q.map ψ) ≪≫ derivedSectionsObjCechIso f M hU haff) e' θ (by
      rw [Iso.trans_hom, asIso_hom, Category.assoc,
        derivedSectionsObjCechIso_hom_comp_pullbackSectionsHom f f' g hsq.w hU haff hU' haff',
        Functor.map_comp, Category.assoc]) 1
  obtain ⟨x, rfl⟩ := (cohomologyIsoOfIso f' e' 1).toLinearEquiv.surjective y
  have hx := CochainComplex.mem_span_homologyπ_of_quasiIsoAt φ θ one_add_one_eq_two
    (P.isZero_of_isStrictlyLE 1 2 (by omega)) x
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
    (cohomologyIsoOfIso f' e' 1).toLinearEquiv.toLinearMap hx)
  rintro - ⟨-, ⟨z, w, hzw, rfl⟩, rfl⟩
  refine ⟨(cohomologyIsoOfIso f (asIso (DerivedCategory.Q.map ψ) ≪≫
    derivedSectionsObjCechIso f M hU haff) 1).hom (P.homologyπ 1 z), ?_⟩
  refine (ConcreteCategory.congr_hom key (P.homologyπ 1 z)).trans ?_
  exact HomologicalComplex.homologyMap_comp_restrictScalars_homologyπ φ.hom θ 1 z w hzw _

/-- **The pull back of the first cohomology along a change of base is a change of base.** -/
theorem HasCurveFibresWithoutSections.isBaseChange_cohomologyPullback
    (h : HasCurveFibresWithoutSections f M) (hM : M.IsInvertible)
    (hsq : IsPullback g f' f (Spec.map φ)) :
    letI := φ.hom.toAlgebra
    haveI : IsScalarTower A A' ((restrictScalars.{u} φ.hom).obj
      (cohomologyModule f' ((pullback g).obj M) 1)) := ⟨fun a b ↦ mul_smul (φ.hom a) b⟩
    IsBaseChange A' (cohomologyPullback f f' g hsq.w M 1).hom := by
  let := φ.hom.toAlgebra
  let N := (restrictScalars.{u} φ.hom).obj (cohomologyModule f' ((pullback g).obj M) 1)
  have : IsScalarTower A A' N := ⟨fun a b ↦ mul_smul (φ.hom a) b⟩
  obtain ⟨e⟩ := h.nonempty_baseChange_equiv hM φ.hom hsq
  have := (h.finite_projective hM).1
  have : Module.Finite A' N := Module.Finite.equiv (M := A' ⊗[A] cohomologyModule f M 1) e
  exact .of_span_range_of_equiv _
    (eq_top_iff.2 fun y _ ↦ h.mem_span_range_cohomologyPullback hM hsq y) e

end AlgebraicGeometry.Scheme.Modules
