/-
Bimodule functors out of a finite bimodule category on which projective objects act, from
both sides, by projective objects are exact and have left adjoints.
-/
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain

/-!
# Bimodule functors out of a bimodule category with projective two-sided actions

Let `M` and `N` be finite bimodule categories between finite tensor categories `C` and `D`,
and suppose that `(P ⊙ₗ m) ⊙ᵣ Q` is a projective object of `M` for every object `m` and all
projective objects `P` of `C` and `Q` of `D`. Then every 2-morphism `f : M ⟶ N` of the
3-category of finite tensor categories, a right exact bimodule functor, is exact, and so has a
left adjoint 2-morphism. This is the argument of Theorem 3.3.1 of Douglas, Schommer-Pries and
Snyder, *Dualizable tensor categories*, for one functor: no semisimplicity is assumed.

Let `P ⟶ 𝟙` and `Q ⟶ 𝟙` be epimorphisms from projective objects of `C` and of `D`. Acting
with `P` and `Q` is exact, so it takes a monomorphism `i` of `M` to a monomorphism with a
projective cokernel, that is to a split monomorphism; `f` keeps it split, and `f` commutes
with the two actions, so acting with `P` and `Q` on `f i` gives a monomorphism. But acting
with `P` and `Q` on `N` is faithful, every object `x` being a quotient of `(P ⊙ₗ x) ⊙ᵣ Q`;
hence `f i` is a monomorphism.

## Main results

* `TensorCat.FinBimodCat.preservesFiniteLimits_actionRight`: acting on the right with an
  object of a finite tensor category preserves finite limits.
* `TensorCat.FinBimodCat.exists_retraction_action`: acting with objects that act by
  projective objects splits monomorphisms.
* `TensorCat.FinBimodCat.eq_zero_of_action_eq_zero`: acting with covers of the two unit
  objects is faithful.
* `TensorCat.FinBimodCat.mono_map_of_projective_action`,
  `TensorCat.FinBimodCat.preservesFiniteLimits_of_projective_action`: the exactness.
* `TensorCat.IsFiniteAbelian.exists_leftAdjoint_of_preservesFiniteLimits`: an exact linear
  functor between finite linear abelian categories has a right exact linear left adjoint.
* `TensorCat.FinBimodCat.exists_leftAdjoint_of_projective`: the left adjoint
  2-morphism.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe v u

/-- An additive, linear functor between finite linear abelian categories that preserves
finite limits and finite colimits has a left adjoint that is right exact linear. -/
theorem IsFiniteAbelian.exists_leftAdjoint_of_preservesFiniteLimits {k : Type v} [Field k]
    {M N : Type u} [Category.{v} M] [Preadditive M] [Category.{v} N] [Preadditive N]
    [Linear k M] [Linear k N] [IsFiniteAbelian k M] [IsFiniteAbelian k N] {F : M ⥤ N}
    (hF : IsRightExactLinear k F) [PreservesFiniteLimits F] :
    ∃ L : N ⥤ M, Nonempty (L ⊣ F) ∧ IsRightExactLinear k L := by
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haM haN
  have hN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨hadd, hlin, -⟩ := hF
  have hadj : F.IsRightAdjoint := IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits F hN
  let adj := Adjunction.ofIsRightAdjoint F
  have hLadd : F.leftAdjoint.Additive := adj.left_adjoint_additive
  have hLcolim : PreservesColimitsOfSize.{0, 0} F.leftAdjoint :=
    adj.leftAdjoint_preservesColimits
  exact ⟨F.leftAdjoint, ⟨adj⟩, hLadd, linear_leftAdjoint adj,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩

namespace FinBimodCat

variable {k : Type v} [Field k] {C D : FinTensorCat.{v, v, u} k}

/-- Acting on the right with an object of a finite tensor category on a finite bimodule
category preserves finite limits: the object has a left dual, so the functor is a right
adjoint. -/
theorem preservesFiniteLimits_actionRight (M : FinBimodCat k C D) (Q : D.carrier) :
    PreservesFiniteLimits (MonoidalRightAction.actionRight M.carrier Q) := by
  obtain ⟨_⟩ := D.rigid
  let _ := MonoidalLeftAction.monoidalOppositeLeftAction D.carrier M.carrier
  let _ : RigidCategory D.carrierᴹᵒᵖ :=
    { toRightRigidCategory := rightRigidCategoryMop D.carrier
      toLeftRigidCategory := leftRigidCategoryMop D.carrier }
  exact TensorCat.preservesFiniteLimits_actionLeft M.carrier (mop Q)

/-- If `(P ⊙ₗ m) ⊙ᵣ Q` is projective for every object `m` of a finite bimodule category,
then acting with `P` on the left and `Q` on the right turns a monomorphism into a split
monomorphism: the two actions are exact, and the cokernel is projective. -/
theorem exists_retraction_action (M : FinBimodCat k C D) (P : C.carrier) (Q : D.carrier)
    (hPQ : ∀ m : M.carrier, Projective ((P ⊙ₗ m) ⊙ᵣ Q)) {m m' : M.carrier} (i : m ⟶ m')
    [Mono i] :
    ∃ r : (P ⊙ₗ m') ⊙ᵣ Q ⟶ (P ⊙ₗ m) ⊙ᵣ Q, (P ⊴ₗ i) ⊵ᵣ Q ≫ r = 𝟙 ((P ⊙ₗ m) ⊙ᵣ Q) := by
  let _ := IsLocallyFinite.toAbelian k M.carrier
  obtain ⟨_⟩ := C.rigid
  let F₁ : M.carrier ⥤ M.carrier := MonoidalLeftAction.actionLeft M.carrier P
  let F₂ : M.carrier ⥤ M.carrier := MonoidalRightAction.actionRight M.carrier Q
  have h₁ : IsRightExactLinear k F₁ := M.leftAction_bilinear.1 P
  have h₂ : IsRightExactLinear k F₂ := M.rightAction_bilinear.1 Q
  have := h₁.1
  have := h₁.2.2
  have := h₂.1
  have := h₂.2.2
  have : PreservesFiniteLimits F₁ := TensorCat.preservesFiniteLimits_actionLeft M.carrier P
  have : PreservesFiniteLimits F₂ := M.preservesFiniteLimits_actionRight Q
  have := comp_preservesFiniteLimits F₁ F₂
  have := comp_preservesFiniteColimits F₁ F₂
  let S : ShortComplex M.carrier := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel i)
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  have hS' : (S.map (F₁ ⋙ F₂)).ShortExact := hS.map_of_exact (F₁ ⋙ F₂)
  have hproj : Projective (S.map (F₁ ⋙ F₂)).X₃ := hPQ (cokernel i)
  exact ⟨(hS'.splittingOfProjective).r, (hS'.splittingOfProjective).f_r⟩

/-- Acting on a finite bimodule category with objects `P` and `Q` that cover the unit
objects of the two tensor categories is faithful: every object `x` is a quotient of
`(P ⊙ₗ x) ⊙ᵣ Q`, naturally in `x`. -/
theorem eq_zero_of_action_eq_zero (N : FinBimodCat k C D) {P : C.carrier}
    (π : P ⟶ 𝟙_ C.carrier) [Epi π] {Q : D.carrier} (π' : Q ⟶ 𝟙_ D.carrier) [Epi π']
    {x y : N.carrier} (g : x ⟶ y) (h : (P ⊴ₗ g) ⊵ᵣ Q = 0) : g = 0 := by
  have hr : P ⊴ₗ g = 0 := by
    have := (N.rightAction_bilinear.2 (P ⊙ₗ x)).2.2
    have e : Epi ((P ⊙ₗ x) ⊴ᵣ π') := inferInstanceAs
      (Epi (((MonoidalRightAction.curriedAction D.carrier N.carrier).flip.obj (P ⊙ₗ x)).map π'))
    have nat : ((P ⊙ₗ x) ⊴ᵣ π' ≫ (ρᵣ (P ⊙ₗ x)).hom) ≫ P ⊴ₗ g =
        (P ⊴ₗ g) ⊵ᵣ Q ≫ (P ⊙ₗ y) ⊴ᵣ π' ≫ (ρᵣ (P ⊙ₗ y)).hom := by
      rw [Category.assoc, MonoidalRightAction.actionUnitIso_hom_naturality,
        ← MonoidalRightAction.action_exchange_assoc]
    rw [h, zero_comp] at nat
    exact zero_of_epi_comp _ nat
  have := (N.leftAction_bilinear.2 x).2.2
  have e : Epi (π ⊵ₗ x) := inferInstanceAs
    (Epi (((MonoidalLeftAction.curriedAction C.carrier N.carrier).flip.obj x).map π))
  have nat : (π ⊵ₗ x ≫ (λₗ x).hom) ≫ g = P ⊴ₗ g ≫ π ⊵ₗ y ≫ (λₗ y).hom := by
    rw [Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality,
      ← MonoidalLeftAction.action_exchange_assoc]
  rw [hr, zero_comp] at nat
  exact zero_of_epi_comp _ nat

variable {M N : FinBimodCat k C D}

/-- A 2-morphism out of a finite bimodule category `M` on which projective objects act, from
both sides, by projective objects preserves monomorphisms. -/
theorem mono_map_of_projective_action (f : M ⟶ N)
    (hM : ∀ (P : C.carrier) (Q : D.carrier) (m : M.carrier), Projective P → Projective Q →
      Projective ((P ⊙ₗ m) ⊙ᵣ Q)) {m m' : M.carrier} (i : m ⟶ m') [Mono i] :
    Mono (f.toFunctor.map i) := by
  have := C.isFiniteAbelian.enoughProjectives
  have := D.isFiniteAbelian.enoughProjectives
  let _ := IsLocallyFinite.toAbelian k C.carrier
  let _ := IsLocallyFinite.toAbelian k D.carrier
  obtain ⟨pP⟩ := EnoughProjectives.presentation (𝟙_ C.carrier)
  obtain ⟨pQ⟩ := EnoughProjectives.presentation (𝟙_ D.carrier)
  have := pP.epi
  have := pQ.epi
  obtain ⟨r, hr⟩ := M.exists_retraction_action pP.p pQ.p
    (fun m => hM pP.p pQ.p m pP.projective pQ.projective) i
  have sq : (δᵣ f.toFunctor (pP.p ⊙ₗ m) pQ.p ≫ δₗ f.toFunctor pP.p m ⊵ᵣ pQ.p) ≫
      (pP.p ⊴ₗ f.toFunctor.map i) ⊵ᵣ pQ.p =
      f.toFunctor.map ((pP.p ⊴ₗ i) ⊵ᵣ pQ.p) ≫ δᵣ f.toFunctor (pP.p ⊙ₗ m') pQ.p ≫
        δₗ f.toFunctor pP.p m' ⊵ᵣ pQ.p := by
    rw [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
      ← δₗ_naturality_right, MonoidalRightAction.comp_actionHomLeft,
      δᵣ_naturality_left_assoc]
  have hmono : Mono ((pP.p ⊴ₗ f.toFunctor.map i) ⊵ᵣ pQ.p) := by
    have h1 : Mono (f.toFunctor.map ((pP.p ⊴ₗ i) ⊵ᵣ pQ.p)) :=
      (SplitMono.mk r hr).map f.toFunctor |>.mono
    have h2 : Mono ((δᵣ f.toFunctor (pP.p ⊙ₗ m) pQ.p ≫
        δₗ f.toFunctor pP.p m ⊵ᵣ pQ.p) ≫ (pP.p ⊴ₗ f.toFunctor.map i) ⊵ᵣ pQ.p) := by
      rw [sq]
      infer_instance
    exact (mono_comp_iff_of_isIso _ _).1 h2
  have := f.isRightExactLinear.1
  refine Preadditive.mono_of_cancel_zero _ fun {W} g hg => ?_
  refine N.eq_zero_of_action_eq_zero pP.f pQ.f g ?_
  rw [← cancel_mono ((pP.p ⊴ₗ f.toFunctor.map i) ⊵ᵣ pQ.p), zero_comp,
    ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalLeftAction.actionHomRight_comp, hg]
  have := (N.leftAction_bilinear.1 pP.p).1
  have := (N.rightAction_bilinear.1 pQ.p).1
  exact (congrArg (fun t => t ⊵ᵣ pQ.p)
    ((MonoidalLeftAction.actionLeft N.carrier pP.p).map_zero _ _)).trans
      ((MonoidalRightAction.actionRight N.carrier pQ.p).map_zero _ _)

/-- A 2-morphism out of a finite bimodule category `M` on which projective objects act, from
both sides, by projective objects is exact: being right exact, it preserves finite limits as
soon as it preserves monomorphisms. -/
theorem preservesFiniteLimits_of_projective_action (f : M ⟶ N)
    (hM : ∀ (P : C.carrier) (Q : D.carrier) (m : M.carrier), Projective P → Projective Q →
      Projective ((P ⊙ₗ m) ⊙ᵣ Q)) : PreservesFiniteLimits f.toFunctor := by
  have := f.isRightExactLinear.1
  have := f.isRightExactLinear.2.2
  have : f.toFunctor.PreservesMonomorphisms :=
    ⟨fun i _ => mono_map_of_projective_action f hM i⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms M.isFiniteAbelian.abelian
    N.isFiniteAbelian.abelian _

/-- A 2-morphism out of a finite bimodule category `M` on which projective objects act, from
both sides, by projective objects has a left adjoint 2-morphism: it is exact, so its
underlying functor has a right exact linear left adjoint, which is a bimodule functor. -/
theorem exists_leftAdjoint_of_projective (f : M ⟶ N)
    (hM : ∀ (P : C.carrier) (Q : D.carrier) (m : M.carrier), Projective P → Projective Q →
      Projective ((P ⊙ₗ m) ⊙ᵣ Q)) : ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction g f) := by
  have := preservesFiniteLimits_of_projective_action f hM
  obtain ⟨L, ⟨adj⟩, hL⟩ :=
    IsFiniteAbelian.exists_leftAdjoint_of_preservesFiniteLimits f.isRightExactLinear
  obtain ⟨g, -, h⟩ := exists_leftAdjoint_of_adjunction f adj hL
  exact ⟨g, h⟩

end FinBimodCat

end TensorCat
