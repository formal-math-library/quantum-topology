import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks

/-!
# The eigenvalues on the stalks of Weil sheaves

## Main results

* `WebsterWilliamson.not_withEigenvalue_frobeniusStalk`: there are no eigenvalues on a stalk that
  vanishes.
* `WebsterWilliamson.withEigenvalue_frobeniusStalk_of_mono`: the eigenvalues on the stalks of a
  subobject.
* `WebsterWilliamson.withEigenvalue_frobeniusStalk_of_shortExact`: the eigenvalues on the stalks of
  an extension.
-/

open CategoryTheory Limits

namespace WebsterWilliamson

open QuotientStack

/-- The eigenvalues of a submodule. -/
theorem withEigenvalue_of_mono {O K : Type} [CommRing O] [Field K] [Algebra O K] [Module.Flat O K]
    {α : K} {X Y : Endofunctor.Algebra (𝟭 (ModuleCat.{0} O))} (i : X ⟶ Y) (hi : Mono i.f)
    (hα : withEigenvalue α X) : withEigenvalue α Y := by
  obtain ⟨x, hx⟩ := hα.exists_hasEigenvector
  have h₁ : Y.str.hom ∘ₗ i.f.hom = i.f.hom ∘ₗ X.str.hom := congrArg ModuleCat.Hom.hom i.h
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := i.f.hom.baseChange K x)
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h₀ ↦ hx.2 ?_⟩)
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h₁, LinearMap.baseChange_comp,
      LinearMap.comp_apply, hx.apply_eq_smul, map_smul]
  · exact Module.Flat.lTensor_preserves_injective_linearMap i.f.hom
      ((ModuleCat.mono_iff_injective _).1 hi) (h₀.trans (map_zero _).symm)

/-- An eigenvalue of a module is one of a submodule or of the quotient. -/
theorem withEigenvalue_or_of_exact {O K : Type} [CommRing O] [Field K] [Algebra O K]
    [Module.Flat O K] {α : K} {X Y Z : Endofunctor.Algebra (𝟭 (ModuleCat.{0} O))} (i : X ⟶ Y)
    (p : Y ⟶ Z) (hi : Mono i.f) (h : Function.Exact i.f.hom p.f.hom) (hα : withEigenvalue α Y) :
    withEigenvalue α X ∨ withEigenvalue α Z := by
  obtain ⟨y, hy⟩ := hα.exists_hasEigenvector
  by_cases h₀ : p.f.hom.baseChange K y = 0
  · left
    obtain ⟨x, hx⟩ := (Module.Flat.lTensor_exact K h y).1 h₀
    replace hx : i.f.hom.baseChange K x = y := hx
    have hi' : Function.Injective (i.f.hom.baseChange K) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ ((ModuleCat.mono_iff_injective _).1 hi)
    have h₁ : Y.str.hom ∘ₗ i.f.hom = i.f.hom ∘ₗ X.str.hom := congrArg ModuleCat.Hom.hom i.h
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.2 (hi' ?_), fun h ↦ hy.2 (by rw [← hx, h, map_zero])⟩
    rw [map_smul, hx, ← hy.apply_eq_smul, ← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, h₁]
  · right
    have h₁ : Z.str.hom ∘ₗ p.f.hom = p.f.hom ∘ₗ Y.str.hom := congrArg ModuleCat.Hom.hom p.h
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := p.f.hom.baseChange K y)
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, h₀⟩)
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h₁, LinearMap.baseChange_comp,
      LinearMap.comp_apply, hy.apply_eq_smul, map_smul]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

instance [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (P : (lisseEtaleTopology S F).Point) :
    PreservesFiniteLimits (stalkLimit P : WeilSystem S F R ⥤ ModuleCat.{0} R) := by
  have h₁ : PreservesFiniteLimits (forgetSystem S F R) := inferInstance
  have h₂ : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      (P.sheafFiber : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ _)) :=
    ⟨fun J _ _ ↦ whiskeringRight_preservesLimitsOfShape _⟩
  have h₃ : PreservesFiniteLimits (lim : (ℕᵒᵖ ⥤ ModuleCat.{0} R) ⥤ _) := inferInstance
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h₁
    (@comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h₂ h₃)

variable [IsAlgClosure k F] {R A : Type} [CommRing R] [Field A] [Algebra R A] {α : A}
  {V W : WeilSystem S F R} {P : (lisseEtaleTopology S F).Point} {n : ℕ}
  (f : frobeniusPoint^[n] P ≅ P)

/-- There are no eigenvalues on the stalk at a point where the stalks of the members vanish. -/
theorem not_withEigenvalue_frobeniusStalk (h : ∀ m, IsZero ((memberStalk P m).obj V)) :
    ¬ withEigenvalue α ((frobeniusStalk f).obj V) := fun hα ↦ by
  have h₀ : IsZero ((frobeniusStalk f).obj V).a :=
    (lim : (ℕᵒᵖ ⥤ ModuleCat.{0} R) ⥤ _).map_isZero (Functor.isZero _ h)
  have := ModuleCat.subsingleton_of_isZero h₀
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  exact hv.2 (Subsingleton.elim _ _)

/-- The eigenvalues on the stalks of a subobject. -/
theorem withEigenvalue_frobeniusStalk_of_mono [Module.Flat R A] (g : V ⟶ W) [Mono g]
    (hα : withEigenvalue α ((frobeniusStalk f).obj V)) :
    withEigenvalue α ((frobeniusStalk f).obj W) := by
  have h (m : ℕᵒᵖ) : Mono ((stalkHom g P).app m) := inferInstanceAs (Mono ((memberStalk P m).map g))
  have := NatTrans.mono_of_mono_app (stalkHom g P)
  exact withEigenvalue_of_mono ((frobeniusStalk f).map g)
    (inferInstanceAs (Mono (lim.map (stalkHom g P)))) hα

/-- The eigenvalues on the stalks of an extension. -/
theorem withEigenvalue_frobeniusStalk_of_shortExact [Module.Flat R A]
    {T : ShortComplex (WeilSystem S F R)} (hT : T.ShortExact)
    (hα : withEigenvalue α ((frobeniusStalk f).obj T.X₂)) :
    withEigenvalue α ((frobeniusStalk f).obj T.X₁) ∨
      withEigenvalue α ((frobeniusStalk f).obj T.X₃) := by
  have := hT.mono_f
  have : (stalkLimit P : WeilSystem S F R ⥤ _).PreservesZeroMorphisms := inferInstance
  exact withEigenvalue_or_of_exact ((frobeniusStalk f).map T.f) ((frobeniusStalk f).map T.g)
    (inferInstanceAs (Mono ((stalkLimit P).map T.f)))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (hT.exact.map_of_mono_of_preservesKernel (stalkLimit P) inferInstance inferInstance)) hα

end WebsterWilliamson
