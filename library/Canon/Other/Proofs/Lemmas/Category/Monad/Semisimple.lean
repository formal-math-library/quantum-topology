import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Adjoint
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.OfGenerators
import Canon.Other.Proofs.Lemmas.Category.Split.Abelian
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Algebras

/-!
# Algebras over separable monads on ind-completions of finite semisimple categories

Let `T` be a cocontinuous linear compact-preserving monad on the ind-completion of a finite
semisimple category such that the counit of the free algebra adjunction has a natural section
(`T` is separable). Then the category of algebras is again the ind-completion of a finite
semisimple category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.5.5.
-/

universe w v u

namespace Canon

open CategoryTheory Limits

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M] (T : Monad M) [(T : M ⥤ M).Additive] [(T : M ⥤ M).Linear k]
  [PreservesColimitsOfSize.{v, v} (T : M ⥤ M)]

variable (k) in
omit [(T : M ⥤ M).Additive] [(T : M ⥤ M).Linear k] [PreservesColimitsOfSize.{v, v} (T : M ⥤ M)] in
include k in
/-- With a natural section of the counit, every morphism of algebras has a generalised inverse. -/
theorem exists_generalisedInverse_algebra (σ : 𝟭 T.Algebra ⟶ T.forget ⋙ T.free)
    (hσ : σ ≫ T.adj.counit = 𝟙 _) {X Y : T.Algebra} (f : X ⟶ Y) : ∃ g, f ≫ g ≫ f = f := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Y.A ⟶ X.A, f.f ≫ g₀ ≫ f.f = f.f := by
    have hP : ∀ Z : M, Projective Z := IsIndFiniteSemisimple.projective k
    let p := Abelian.factorThruImage f.f
    let ι := Abelian.image.ι f.f
    have := hP (Abelian.image f.f)
    have := hP (cokernel ι)
    let s : Abelian.image f.f ⟶ X.A := Projective.factorThru (𝟙 _) p
    let t : cokernel ι ⟶ Y.A := Projective.factorThru (𝟙 _) (cokernel.π ι)
    let r : Y.A ⟶ Abelian.image f.f := Abelian.monoLift ι (𝟙 _ - cokernel.π ι ≫ t)
      (by simp [t, Preadditive.sub_comp])
    have hr : r ≫ ι = 𝟙 _ - cokernel.π ι ≫ t := Abelian.monoLift_comp _ _ _
    have hfac : p ≫ ι = f.f := Abelian.image.fac f.f
    have hs : s ≫ f.f = ι :=
      (congrArg (s ≫ ·) hfac.symm).trans (by simp [s])
    have hk : f.f ≫ cokernel.π ι = 0 :=
      (congrArg (· ≫ cokernel.π ι) hfac.symm).trans (by simp)
    refine ⟨r ≫ s, ?_⟩
    rw [Category.assoc, hs, hr, Preadditive.comp_sub, Category.comp_id, reassoc_of% hk, zero_comp,
      sub_zero]
  let F := T.forget ⋙ T.free
  let g₁ : T.forget.obj Y ⟶ T.forget.obj X := g₀
  have hid : σ.app X ≫ T.adj.counit.app X = 𝟙 X := NatTrans.congr_app hσ X
  have hFf : T.free.map (T.forget.map f) ≫ T.free.map g₁ ≫ T.free.map (T.forget.map f) =
      T.free.map (T.forget.map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg T.free.map hg₀
  refine ⟨σ.app Y ≫ T.free.map g₁ ≫ T.adj.counit.app X, ?_⟩
  calc f ≫ (σ.app Y ≫ T.free.map g₁ ≫ T.adj.counit.app X) ≫ f
      = (f ≫ σ.app Y) ≫ T.free.map g₁ ≫ T.adj.counit.app X ≫ f := by
        simp only [Category.assoc]
    _ = (σ.app X ≫ F.map f) ≫ T.free.map g₁ ≫ T.free.map (T.forget.map f) ≫
          T.adj.counit.app Y := by
      rw [show f ≫ σ.app Y = σ.app X ≫ F.map f from σ.naturality f,
        show T.free.map (T.forget.map f) ≫ T.adj.counit.app Y = T.adj.counit.app X ≫ f from
          T.adj.counit.naturality f]
    _ = σ.app X ≫ T.free.map (T.forget.map f) ≫ T.adj.counit.app Y := by
      simp only [F, Functor.comp_map, Category.assoc]
      rw [reassoc_of% hFf]
    _ = σ.app X ≫ T.adj.counit.app X ≫ f := congrArg _ (T.adj.counit.naturality f)
    _ = f := by rw [reassoc_of% hid]

attribute [local instance] InternalEnd.algebraLinear

variable (k) in
/-- The algebras over a separable cocontinuous compact-preserving linear monad on the
ind-completion of a finite semisimple category form one again. -/
theorem exists_isIndFiniteSemisimple_monadAlgebra (hT : IsCompactPreserving (T : M ⥤ M))
    (σ : 𝟭 T.Algebra ⟶ T.forget ⋙ T.free) (hσ : σ ≫ T.adj.counit = 𝟙 _) :
    ∃ h : IsAbelianCategory T.Algebra,
      letI := h.abelian
      IsIndFiniteSemisimple k T.Algebra := by
  have := IsIndFiniteSemisimple.hasColimits k (M := M)
  have hP : HasColimitsOfSize.{v, v} T.Algebra :=
    hasColimits_of_hasColimits_createsColimits T.forget
  have : HasColimitsOfSize.{0, 0} T.Algebra := hasSmallestColimitsOfHasColimits T.Algebra
  have : HasFiniteBiproducts T.Algebra := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : HasFiniteProducts T.Algebra := inferInstance
  have : HasEqualizers T.Algebra :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape T.forget
  have : IsIdempotentComplete T.Algebra :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
      fun _ _ _ ↦ inferInstance
  let A : Abelian T.Algebra :=
    abelianOfGeneralisedInverse _ (exists_generalisedInverse_algebra k T σ hσ)
  have h : IsAbelianCategory T.Algebra :=
    { toIsNormalMonoCategory := A.toIsNormalMonoCategory
      toIsNormalEpiCategory := A.toIsNormalEpiCategory
      hasFiniteProducts := inferInstance
      hasKernels := inferInstance
      hasCokernels := inferInstance }
  refine ⟨h, ?_⟩
  let _ := h.abelian
  obtain ⟨m, r, hr, hrep⟩ := IsIndFiniteSemisimple.exists_finite_simple_family k (M := M)
  have hrc := fun s ↦ IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hr s)
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : T.forget.IsCardinalAccessible Cardinal.aleph0.{v} := ⟨fun J _ _ ↦ inferInstance⟩
  refine isIndFiniteSemisimple_of_generators k (fun s ↦ T.free.obj (r s))
    (fun s ↦ have := hrc s; T.adj.isCardinalPresentable_leftAdjoint_obj _ _) (fun s t ↦ ?_)
    (fun {X Y} f hf ↦ ?_) (exists_generalisedInverse_algebra k T σ hσ)
  · have := hrc s
    have := hT _ (hrc t)
    have : Module.Finite k (r s ⟶ (T.free.obj (r t)).A) :=
      IsIndFiniteSemisimple.finite_hom k (r s) ((T : M ⥤ M).obj (r t))
    exact Module.Finite.of_injective
      ({ toFun := T.adj.homEquiv _ _
         map_add' := fun x y ↦ Preadditive.comp_add _ _ _ _ _ _
         map_smul' := fun c x ↦ Linear.comp_smul _ _ _ _ _ _ } :
        (T.free.obj (r s) ⟶ T.free.obj (r t)) →ₗ[k] (r s ⟶ (T.free.obj (r t)).A))
      (T.adj.homEquiv _ _).injective
  · obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) X.A
    obtain ⟨i, hi⟩ : ∃ i, c.inj i ≫ a.hom ≫ f.f ≠ 0 := by
      by_contra! hall
      refine hf (Monad.Algebra.Hom.ext ((cancel_epi a.hom).1 ?_))
      exact (Cofan.IsColimit.hom_ext hc _ _ fun i ↦ (hall i).trans comp_zero.symm).trans
        comp_zero.symm
    obtain ⟨s, ⟨e⟩⟩ := hrep _ (hS i)
    refine ⟨s, (T.adj.homEquiv _ _).symm (e.hom ≫ c.inj i ≫ a.hom), fun h0 ↦ hi ?_⟩
    rw [← Adjunction.homEquiv_naturality_right_symm] at h0
    have h1 := congrArg (T.adj.homEquiv _ _) h0
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at h1
    refine (cancel_epi e.hom).1 (Eq.trans ?_ comp_zero.symm)
    exact ((Category.assoc _ _ _).trans
      (congrArg (e.hom ≫ ·) (Category.assoc _ _ _))).symm.trans h1

end Canon
