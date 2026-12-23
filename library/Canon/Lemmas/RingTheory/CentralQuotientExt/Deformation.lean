import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Modules that deform along a central regular element

Let `X` be a module over the quotient `A/fA` by a central regular element.  If `X` deforms to first
order, then its projective dimension over `A/fA` is smaller than that over `A`.

## Main results

* `IsCentralQuotient.hasProjectiveDimensionLT_of_deformation`
-/

universe u

open CategoryTheory Abelian

/-- **A module that deforms**: if `X` is a module over the quotient by a central regular element `f`
and some extension `Y` of `X` by `X` over the ring is such that `f` acts on it by `Y → X → Y`, then
the projective dimension of `X` over the quotient is smaller than that over the ring. -/
theorem IsCentralQuotient.hasProjectiveDimensionLT_of_deformation {A B : Type u} [Ring A] [Ring B]
    {π : A →+* B} {f : A} (h : IsCentralQuotient π f) {X : ModuleCat.{u} B} {Y : ModuleCat.{u} A}
    (j : (ModuleCat.restrictScalars π).obj X ⟶ Y) (p : Y ⟶ (ModuleCat.restrictScalars π).obj X)
    (hj : Function.Injective j) (hp : Function.Surjective p) (hjp : Function.Exact j p)
    (hf : ∀ y : Y, f • y = j (p y)) {n : ℕ}
    (hX : HasProjectiveDimensionLT ((ModuleCat.restrictScalars π).obj X) (n + 2)) :
    HasProjectiveDimensionLT X (n + 1) := by
  let M := (ModuleCat.restrictScalars π).obj X
  let g : (M →₀ A) →ₗ[A] M := Finsupp.linearCombination A id
  have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective A M
  let K := ModuleCat.of A (LinearMap.ker g)
  have hP : Projective (ModuleCat.of A (M →₀ A)) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A (M →₀ A))
  have h₁ : HasProjectiveDimensionLT K (n + 1) :=
    (LinearMap.shortExact_shortComplexKer hg).hasProjectiveDimensionLT_X₁ (n + 1) inferInstance hX
  have hK (x : K) (hx : f • x = 0) : x = 0 := Subtype.ext (Finsupp.ext fun i =>
    h.regular _ (DFunLike.congr_fun (congrArg Subtype.val hx) i))
  have h₂ : HasProjectiveDimensionLT (h.reduce.obj K) (n + 1) :=
    .mk fun i hi W e => (h.reduceExt_bijective W _ hK i).1
      ((Ext.eq_zero_of_hasProjectiveDimensionLT _ (n + 1) hi).trans (map_zero _).symm)
  obtain ⟨G, hG⟩ := Module.projective_lifting_property p.hom g hp
  have hG' (x : M →₀ A) : p (G x) = g x := DFunLike.congr_fun hG x
  let r : K →ₗ[A] M := (LinearEquiv.ofInjective j.hom hj).symm.toLinearMap ∘ₗ
    (G.domRestrict (LinearMap.ker g)).codRestrict (LinearMap.range j.hom) fun x =>
      (hjp _).1 ((hG' x).trans x.2)
  have hr (x : K) : j (r x) = G x.1 :=
    congrArg Subtype.val ((LinearEquiv.ofInjective j.hom hj).apply_symm_apply _)
  let s : (M →₀ A) →ₗ[A] (ModuleCat.restrictScalars π).obj (h.reduce.obj K) :=
    (h.reduceMk K).hom ∘ₗ (h.smulHom (ModuleCat.of A (M →₀ A))).codRestrict (LinearMap.ker g)
      (h.map_smul_eq_zero (K := .of A (M →₀ A)) (ModuleCat.ofHom (Y := M) g))
  let i₀ : M →ₗ[A] (ModuleCat.restrictScalars π).obj (h.reduce.obj K) :=
    (LinearMap.ker g).liftQ s (fun x hx => h.mkClass_eq_zero_iff.2 ⟨⟨x, hx⟩, rfl⟩) ∘ₗ
      (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have hi (x : M →₀ A) : i₀ (g x) = s x :=
    congrArg _ (g.quotKerEquivOfSurjective_symm_apply hg x)
  have hi' (a : A) (x : M) : i₀ (a • x) = a • i₀ x := i₀.map_smul a x
  let i : X ⟶ h.reduce.obj K := ModuleCat.ofHom
    { toFun := i₀
      map_add' := i₀.map_add
      map_smul' := fun b x => by
        obtain ⟨a, rfl⟩ := h.surjective b
        exact hi' a x }
  refine Retract.hasProjectiveDimensionLT ⟨i, h.reduceDesc (ModuleCat.ofHom (Y := M) r), ?_⟩ (n + 1)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := hg x
  refine (congrArg (h.reduceDesc (ModuleCat.ofHom (Y := M) r)) (hi x)).trans (hj ((hr _).trans ?_))
  exact (G.map_smul f x).trans ((hf _).trans (congrArg j (hG' x)))
