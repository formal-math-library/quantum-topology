/-
Modules over the dual numbers: a module that is not projective, the action of vector spaces
on them, and the failure of exactness of their tensor product.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.Vec
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finitely generated modules over the dual numbers

The dual numbers `k[ε]`, `ε² = 0`, over a field `k` give the smallest linear abelian category
that is not semisimple. This file collects the facts about it that serve as counterexamples
for module categories. Nothing here mentions module categories: the statements are about
Mathlib's actions of monoidal categories.

* `TensorCat.fullSubcategoryLeftAction`: an action restricts to a full subcategory stable
  under it.
* `TensorCat.preservesFiniteLimits_of_forall_projective`,
  `TensorCat.preservesFiniteColimits_of_forall_projective`: an additive functor out of an
  abelian category all of whose objects are projective is exact.
* `TensorCat.fgModuleCat_monoidalLinear_of_commRing`: the tensor product of modules over a
  commutative `k`-algebra is `k`-bilinear on morphisms.
* `TensorCat.preservesFiniteColimits_tensorRight_fgModuleCat`: the tensor product of finitely
  generated modules over a commutative Noetherian ring is right exact.
* `TensorCat.epsObj`, `TensorCat.not_projective_epsObj`: the module `(ε)` is not projective,
  while the unit object is (`TensorCat.projective_unit_fgModuleCat`).
* `TensorCat.epsIncl`, `TensorCat.not_mono_epsIncl_whiskerRight`: tensoring with `(ε)` does not
  preserve the monomorphism `(ε) ⟶ k[ε]`.
* `TensorCat.vecAction`: finite-dimensional vector spaces act on finitely generated modules
  over the dual numbers, by `V, m ↦ (k[ε] ⊗ₖ V) ⊗ m`; the action is bilinear on morphisms
  (`vecAction_add_actionHomLeft` and the three lemmas after it) and exact in the first
  variable (`vecAction_preservesFiniteLimits`, `vecAction_preservesFiniteColimits`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open scoped TensorProduct ChangeOfRings

universe v₁ u₁ v₂ u₂ u

section Restrict

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalLeftAction C D] (P : ObjectProperty D) (hP : ∀ (c : C) (d : D), P d → P (c ⊙ₗ d))

/-- The restriction of an action of a monoidal category to a full subcategory of the acted
category that is stable under the action. -/
@[instance_reducible]
def fullSubcategoryLeftAction : MonoidalLeftAction C P.FullSubcategory where
  actionObj c d := ⟨c ⊙ₗ d.obj, hP c d.obj d.property⟩
  actionHomLeft f d := ObjectProperty.homMk (f ⊵ₗ d.obj)
  actionHomRight c _ _ g := ObjectProperty.homMk (c ⊴ₗ g.hom)
  actionHom f g := ObjectProperty.homMk (f ⊙ₗₘ g.hom)
  actionAssocIso c c' d := P.isoMk (αₗ c c' d.obj)
  actionUnitIso d := P.isoMk (λₗ d.obj)
  actionHom_def f g := P.hom_ext (actionHom_def f g.hom)
  actionHomRight_id c d := P.hom_ext (actionHomRight_id c d.obj)
  id_actionHomLeft c d := P.hom_ext (id_actionHomLeft c d.obj)
  actionHom_comp f₁ f₂ g₁ g₂ := P.hom_ext (actionHom_comp f₁ f₂ g₁.hom g₂.hom)
  actionAssocIso_hom_naturality f g h := P.hom_ext (actionAssocIso_hom_naturality f g h.hom)
  actionUnitIso_hom_naturality f := P.hom_ext (actionUnitIso_hom_naturality f.hom)
  whiskerLeft_actionHomLeft c _ _ f d := P.hom_ext (whiskerLeft_actionHomLeft c f d.obj)
  whiskerRight_actionHomLeft c'' f d := P.hom_ext (whiskerRight_actionHomLeft c'' f d.obj)
  associator_actionHom c₁ c₂ c₃ d := P.hom_ext (associator_actionHom c₁ c₂ c₃ d.obj)
  leftUnitor_actionHom c d := P.hom_ext (leftUnitor_actionHom c d.obj)
  rightUnitor_actionHom c d := P.hom_ext (rightUnitor_actionHom c d.obj)

end Restrict

section Exact

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- An additive functor between abelian categories sends short exact sequences to short exact
sequences when every object of the source is projective: every short exact sequence of the
source splits. -/
theorem map_shortExact_of_forall_projective (h : ∀ X : C, Projective X) (S : ShortComplex C)
    (hS : S.ShortExact) : (S.map F).ShortExact := by
  have := h S.X₃
  exact (hS.splittingOfProjective.map F).shortExact

/-- An additive functor out of an abelian category all of whose objects are projective
preserves finite limits. -/
theorem preservesFiniteLimits_of_forall_projective (h : ∀ X : C, Projective X) :
    PreservesFiniteLimits F := by
  have h03 := (Functor.exact_tfae F).out 0 3
  exact (h03.1 (map_shortExact_of_forall_projective F h)).1

/-- An additive functor out of an abelian category all of whose objects are projective
preserves finite colimits. -/
theorem preservesFiniteColimits_of_forall_projective (h : ∀ X : C, Projective X) :
    PreservesFiniteColimits F := by
  have h03 := (Functor.exact_tfae F).out 0 3
  exact (h03.1 (map_shortExact_of_forall_projective F h)).2

end Exact

section Scalars

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]

open ModuleCat.MonoidalCategory in
/-- Tensoring a morphism of modules over a commutative `k`-algebra on the left with a module
commutes with multiplication by scalars of `k`. -/
theorem moduleCat_whiskerLeft_smul (r : k) (X : ModuleCat.{u} A) {M N : ModuleCat.{u} A}
    (g : M ⟶ N) : X ◁ (r • g) = r • (X ◁ g) := by
  apply tensor_ext
  intro x y
  change x ⊗ₜ[A] (algebraMap k A r • g.hom y) = algebraMap k A r • (x ⊗ₜ[A] g.hom y)
  rw [TensorProduct.tmul_smul]

open ModuleCat.MonoidalCategory in
/-- Tensoring a morphism of modules over a commutative `k`-algebra on the right with a module
commutes with multiplication by scalars of `k`. -/
theorem moduleCat_smul_whiskerRight (r : k) {X Y : ModuleCat.{u} A} (h : X ⟶ Y)
    (M : ModuleCat.{u} A) : (r • h) ▷ M = r • (h ▷ M) := by
  apply tensor_ext
  intro x y
  change (algebraMap k A r • h.hom x) ⊗ₜ[A] y = algebraMap k A r • (h.hom x ⊗ₜ[A] y)
  rw [TensorProduct.smul_tmul']

variable (A) in
/-- The tensor product of finitely generated modules over a commutative `k`-algebra is
`k`-bilinear on morphisms. -/
theorem fgModuleCat_monoidalLinear_of_commRing : MonoidalLinear k (FGModuleCat.{u} A) where
  whiskerLeft_smul X _ _ r f :=
    ObjectProperty.hom_ext _ (moduleCat_whiskerLeft_smul k r X.obj f.hom)
  smul_whiskerRight r _ _ f X :=
    ObjectProperty.hom_ext _ (moduleCat_smul_whiskerRight k r f.hom X.obj)

/-- Tensoring on the right with a finitely generated module over a commutative Noetherian
ring preserves finite colimits of finitely generated modules: the tensor product is right
exact. -/
theorem preservesFiniteColimits_tensorRight_fgModuleCat {R : Type u} [CommRing R]
    [IsNoetherianRing R] (m : FGModuleCat.{u} R) :
    PreservesFiniteColimits (tensorRight m) := by
  apply FiniteModules.preservesFiniteColimits_of_exact
  intro X Y Z r p hex hsurj
  exact ⟨rTensor_exact m hex hsurj, LinearMap.rTensor_surjective m hsurj⟩

/-- Extension of scalars from `k` to a commutative `k`-algebra commutes with multiplication of
morphisms by scalars of `k`. -/
theorem extendScalars_map_smul (r : k) {M N : ModuleCat.{u} k} (f : M ⟶ N) :
    (ModuleCat.extendScalars (algebraMap k A)).map (r • f) =
      r • (ModuleCat.extendScalars (algebraMap k A)).map f := by
  apply ((ModuleCat.extendRestrictScalarsAdj (algebraMap k A)).homEquiv _ _).injective
  ext m
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  have h1 : (ModuleCat.extendScalars (algebraMap k A)).map (r • f)
      ((1 : A) ⊗ₜ[k, algebraMap k A] m) = (1 : A) ⊗ₜ[k, algebraMap k A] (r • f.hom m) := rfl
  have h2 : (r • (ModuleCat.extendScalars (algebraMap k A)).map f).hom
      ((1 : A) ⊗ₜ[k, algebraMap k A] m) =
      (algebraMap k A r * 1) ⊗ₜ[k, algebraMap k A] (f.hom m) := rfl
  have h3 : (1 : A) ⊗ₜ[k, algebraMap k A] (r • f.hom m) =
      (algebraMap k A r * 1) ⊗ₜ[k, algebraMap k A] (f.hom m) := by
    let _ : Module k A := Module.compHom A (algebraMap k A)
    exact (TensorProduct.smul_tmul r (1 : A) (f.hom m)).symm
  exact h1.trans (h3.trans h2.symm)

/-- Extension of scalars of a finitely generated module is finitely generated. -/
theorem finite_extendScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    Module.Finite S ((ModuleCat.extendScalars f).obj M) := by
  let _ := f.toAlgebra
  exact Module.Finite.base_change R S M

end Scalars

section DualNumber

variable (k : Type u) [Field k]

open DualNumber

/-- The ideal of the dual numbers generated by `ε`, as a finitely generated module. -/
noncomputable def epsObj : FGModuleCat.{u} (DualNumber k) :=
  FGModuleCat.of (DualNumber k) (Submodule.span (DualNumber k) {(ε : DualNumber k)})

/-- The generator `ε` of the ideal `(ε)`. -/
noncomputable def epsGen : epsObj k :=
  ⟨ε, Submodule.mem_span_singleton_self _⟩

/-- The generator of `(ε)` is killed by `ε`. -/
theorem eps_smul_epsGen : (ε : DualNumber k) • epsGen k = 0 := by
  apply Subtype.ext
  change (ε : DualNumber k) * ε = 0
  exact eps_mul_eps

/-- The generator of `(ε)` is not zero. -/
theorem epsGen_ne_zero : epsGen k ≠ 0 := by
  intro h
  have h1 := congrArg Subtype.val h
  have h2 : TrivSqZeroExt.snd (ε : DualNumber k) = 0 := by
    change (ε : DualNumber k) = 0 at h1
    rw [h1]
    rfl
  rw [snd_eps] at h2
  exact one_ne_zero h2

/-- The object `(ε)` of the category of finitely generated modules over the dual numbers is not
projective: the map `a ↦ a • ε` from the ring onto it has no section, since a section would
send `ε` to some `a` with `a * ε = ε` and `ε * a = 0`. -/
theorem not_projective_epsObj : ¬ Projective (epsObj k) := by
  intro hproj
  let π : FGModuleCat.of (DualNumber k) (DualNumber k) ⟶ epsObj k :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton (DualNumber k) _ (epsGen k))
  have hπ : Function.Surjective π.hom.hom := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨a, rfl⟩
  have : Epi π := FiniteModules.epi_of_surjective π hπ
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 (epsObj k)) π
  have h1 : π.hom.hom (s.hom.hom (epsGen k)) = epsGen k :=
    congrArg (fun f : epsObj k ⟶ epsObj k => f.hom.hom (epsGen k)) hs
  have h2 : (ε : DualNumber k) * s.hom.hom (epsGen k) = 0 := by
    have h3 : s.hom.hom ((ε : DualNumber k) • epsGen k) =
        (ε : DualNumber k) • s.hom.hom (epsGen k) := map_smul _ _ _
    rw [eps_smul_epsGen, map_zero] at h3
    exact h3.symm
  have h4 : π.hom.hom (s.hom.hom (epsGen k)) = s.hom.hom (epsGen k) • epsGen k := rfl
  rw [h4] at h1
  have h5 : s.hom.hom (epsGen k) * (ε : DualNumber k) = ε := congrArg Subtype.val h1
  rw [mul_comm, h2] at h5
  exact epsGen_ne_zero k (Subtype.ext h5.symm)

/-- The unit object of the category of finitely generated modules over a commutative ring,
the ring itself, is projective. -/
theorem projective_unit_fgModuleCat (R : Type u) [CommRing R] :
    Projective (𝟙_ (FGModuleCat.{u} R)) := by
  have : Module.Projective R (𝟙_ (FGModuleCat.{u} R) : FGModuleCat.{u} R) :=
    inferInstanceAs (Module.Projective R R)
  exact FiniteModules.projective_of_module_projective _

/-- The dual numbers over a field form a Noetherian ring. -/
theorem isNoetherianRing_dualNumber : IsNoetherianRing (DualNumber k) := by
  have := FiniteModules.finite_dualNumber k
  exact IsNoetherianRing.of_finite k (DualNumber k)

/-- Finitely generated modules over the dual numbers form a locally finite linear abelian
category. -/
theorem isLocallyFinite_dualNumber : IsLocallyFinite k (FGModuleCat.{u} (DualNumber k)) := by
  have := FiniteModules.finite_dualNumber k
  exact FiniteModules.isLocallyFinite k (DualNumber k)

/-- The inclusion of the ideal `(ε)` into the dual numbers, the unit object. -/
noncomputable def epsIncl : epsObj k ⟶ 𝟙_ (FGModuleCat.{u} (DualNumber k)) :=
  FGModuleCat.ofHom (Submodule.subtype (Submodule.span (DualNumber k) {(ε : DualNumber k)}))

/-- The inclusion of `(ε)` into the dual numbers is a monomorphism. -/
theorem mono_epsIncl : Mono (epsIncl k) :=
  FiniteModules.mono_of_injective _ (Submodule.injective_subtype _)

/-- Every element of the ideal `(ε)` has first component zero. -/
theorem fst_eq_zero_of_mem_span_eps (x : DualNumber k)
    (hx : x ∈ Submodule.span (DualNumber k) {(ε : DualNumber k)}) : TrivSqZeroExt.fst x = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp

/-- The pairing `(a ε, b ε) ↦ a b ε` on the ideal `(ε)`; it is bilinear over the dual
numbers. -/
noncomputable def epsPairing :
    Submodule.span (DualNumber k) {(ε : DualNumber k)} →ₗ[DualNumber k]
      Submodule.span (DualNumber k) {(ε : DualNumber k)} →ₗ[DualNumber k] DualNumber k :=
  LinearMap.mk₂ (DualNumber k)
    (fun x y => TrivSqZeroExt.inr (TrivSqZeroExt.snd x.1 * TrivSqZeroExt.snd y.1))
    (fun x x' y => by
      ext <;> simp [add_mul])
    (fun a x y => by
      have hx := fst_eq_zero_of_mem_span_eps k x.1 x.2
      ext
      · simp
      · simp [hx]
        ring)
    (fun x y y' => by
      ext <;> simp [mul_add])
    (fun a x y => by
      have hy := fst_eq_zero_of_mem_span_eps k y.1 y.2
      ext
      · simp
      · simp [hy]
        ring)

/-- The pairing on `(ε)` takes the value `ε` on the pair of generators. -/
theorem epsPairing_epsGen :
    epsPairing k (epsGen k) (epsGen k) = (ε : DualNumber k) := by
  change TrivSqZeroExt.inr (TrivSqZeroExt.snd (ε : DualNumber k) *
    TrivSqZeroExt.snd (ε : DualNumber k)) = _
  rw [snd_eps, mul_one]
  rfl

/-- Tensoring with the module `(ε)` over the dual numbers does not preserve monomorphisms:
the inclusion `(ε) ⟶ k[ε]` tensored with `(ε)` sends `ε ⊗ ε ≠ 0` to `ε ⊗ ε = 1 ⊗ ε² = 0`. -/
theorem not_mono_epsIncl_whiskerRight : ¬ Mono (epsIncl k ▷ epsObj k) := by
  intro hmono
  have := isNoetherianRing_dualNumber k
  have hinj := FiniteModules.injective_of_mono (epsIncl k ▷ epsObj k)
  let t : Submodule.span (DualNumber k) {(ε : DualNumber k)} ⊗[DualNumber k]
      Submodule.span (DualNumber k) {(ε : DualNumber k)} :=
    (epsGen k) ⊗ₜ[DualNumber k] (epsGen k)
  have h1 : (epsIncl k ▷ epsObj k).hom.hom t =
      (ε : DualNumber k) ⊗ₜ[DualNumber k] (epsGen k) := rfl
  have h2 : (ε : DualNumber k) ⊗ₜ[DualNumber k] (epsGen k) =
      (1 : DualNumber k) ⊗ₜ[DualNumber k] ((ε : DualNumber k) • epsGen k) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have h3 : t = 0 := by
    apply hinj
    rw [h1, h2, eps_smul_epsGen, TensorProduct.tmul_zero]
    exact (map_zero (epsIncl k ▷ epsObj k).hom.hom).symm
  have h4 : TensorProduct.lift (epsPairing k) t = (ε : DualNumber k) :=
    (TensorProduct.lift.tmul _ _).trans (epsPairing_epsGen k)
  rw [h3, map_zero] at h4
  have h5 : TrivSqZeroExt.snd (ε : DualNumber k) = 0 := by rw [← h4]; rfl
  rw [snd_eps] at h5
  exact one_ne_zero h5

end DualNumber

section VecAction

variable (k : Type u) [Field k]

/-- Extension of scalars from a field to its dual numbers, on finite-dimensional spaces. -/
noncomputable def vecToDual : FGModuleCat.{u} k ⥤ ModuleCat.{u} (DualNumber k) :=
  (ModuleCat.isFG k).ι ⋙ ModuleCat.extendScalars (algebraMap k (DualNumber k))

/-- Extension of scalars from a field to its dual numbers is monoidal. -/
noncomputable instance vecToDualMonoidal : (vecToDual k).Monoidal :=
  inferInstanceAs (((ModuleCat.isFG k).ι ⋙
    ModuleCat.extendScalars (algebraMap k (DualNumber k))).Monoidal)

/-- The action of finite-dimensional vector spaces over `k` on all modules over the dual
numbers: `V, m ↦ (k[ε] ⊗ₖ V) ⊗ m`. -/
@[instance_reducible]
noncomputable def vecActionModuleCat :
    MonoidalLeftAction (FGModuleCat.{u} k) (ModuleCat.{u} (DualNumber k)) :=
  actionOfMonoidalFunctorToEndofunctorMop
    (vecToDual k ⋙ curriedActionMop (ModuleCat.{u} (DualNumber k)) (ModuleCat.{u} (DualNumber k)))

/-- Acting by a finite-dimensional vector space on a finitely generated module over the dual
numbers gives a finitely generated module. -/
theorem isFG_vecAction (V : FGModuleCat.{u} k) (m : ModuleCat.{u} (DualNumber k))
    (hm : ModuleCat.isFG (DualNumber k) m) :
    ModuleCat.isFG (DualNumber k) ((vecActionModuleCat k).actionObj V m) := by
  have hm' : Module.Finite (DualNumber k) m := hm
  have hV : Module.Finite k V.obj := V.property
  have h1 : Module.Finite (DualNumber k)
      ((ModuleCat.extendScalars (algebraMap k (DualNumber k))).obj V.obj) :=
    finite_extendScalars _ _
  exact Module.Finite.tensorProduct (DualNumber k)
    ((ModuleCat.extendScalars (algebraMap k (DualNumber k))).obj V.obj) m

/-- The action of finite-dimensional vector spaces over `k` on finitely generated modules over
the dual numbers: `V, m ↦ (k[ε] ⊗ₖ V) ⊗ m`. It is a definition and not an instance. -/
@[instance_reducible]
noncomputable def vecAction :
    MonoidalLeftAction (FGModuleCat.{u} k) (FGModuleCat.{u} (DualNumber k)) :=
  letI := vecActionModuleCat k
  fullSubcategoryLeftAction (ModuleCat.isFG (DualNumber k)) (isFG_vecAction k)

/-- Acting by a morphism of vector spaces is extension of scalars followed by tensoring. -/
theorem vecAction_actionHomLeft_hom {V W : FGModuleCat.{u} k} (f : V ⟶ W)
    (m : FGModuleCat.{u} (DualNumber k)) :
    ((vecAction k).actionHomLeft f m).hom =
      (ModuleCat.extendScalars (algebraMap k (DualNumber k))).map f.hom ▷ m.obj := rfl

/-- Acting by a vector space on a morphism of modules is tensoring with the extended space. -/
theorem vecAction_actionHomRight_hom (V : FGModuleCat.{u} k)
    {m m' : FGModuleCat.{u} (DualNumber k)} (g : m ⟶ m') :
    ((vecAction k).actionHomRight V g).hom =
      (ModuleCat.extendScalars (algebraMap k (DualNumber k))).obj V.obj ◁ g.hom := rfl

/-- The action of vector spaces on modules over the dual numbers is additive in the morphism
of vector spaces. -/
theorem vecAction_add_actionHomLeft {V W : FGModuleCat.{u} k} (f g : V ⟶ W)
    (m : FGModuleCat.{u} (DualNumber k)) :
    (vecAction k).actionHomLeft (f + g) m =
      (vecAction k).actionHomLeft f m + (vecAction k).actionHomLeft g m := by
  apply ObjectProperty.hom_ext
  have h1 : (f + g).hom = f.hom + g.hom := rfl
  have h2 : ((vecAction k).actionHomLeft f m + (vecAction k).actionHomLeft g m).hom =
      ((vecAction k).actionHomLeft f m).hom + ((vecAction k).actionHomLeft g m).hom := rfl
  have : (ModuleCat.extendScalars (algebraMap k (DualNumber k))).Additive :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap k (DualNumber k))).left_adjoint_additive
  rw [h2, vecAction_actionHomLeft_hom, vecAction_actionHomLeft_hom, vecAction_actionHomLeft_hom,
    h1, Functor.map_add, MonoidalPreadditive.add_whiskerRight]
  rfl

/-- The action of vector spaces on modules over the dual numbers is additive in the morphism
of modules. -/
theorem vecAction_actionHomRight_add (V : FGModuleCat.{u} k)
    {m m' : FGModuleCat.{u} (DualNumber k)} (f g : m ⟶ m') :
    (vecAction k).actionHomRight V (f + g) =
      (vecAction k).actionHomRight V f + (vecAction k).actionHomRight V g := by
  apply ObjectProperty.hom_ext
  have h1 : (f + g).hom = f.hom + g.hom := rfl
  have h2 : ((vecAction k).actionHomRight V f + (vecAction k).actionHomRight V g).hom =
      ((vecAction k).actionHomRight V f).hom + ((vecAction k).actionHomRight V g).hom := rfl
  rw [h2, vecAction_actionHomRight_hom, vecAction_actionHomRight_hom,
    vecAction_actionHomRight_hom, h1, MonoidalPreadditive.whiskerLeft_add]
  rfl

/-- The action of vector spaces on modules over the dual numbers is `k`-linear in the morphism
of vector spaces. -/
theorem vecAction_smul_actionHomLeft (r : k) {V W : FGModuleCat.{u} k} (f : V ⟶ W)
    (m : FGModuleCat.{u} (DualNumber k)) :
    (vecAction k).actionHomLeft (r • f) m = r • (vecAction k).actionHomLeft f m := by
  apply ObjectProperty.hom_ext
  have h1 : (r • f).hom = r • f.hom := rfl
  have h2 : (r • (vecAction k).actionHomLeft f m).hom =
      r • ((vecAction k).actionHomLeft f m).hom := rfl
  rw [h2, vecAction_actionHomLeft_hom, vecAction_actionHomLeft_hom, h1, extendScalars_map_smul,
    moduleCat_smul_whiskerRight]
  rfl

/-- The action of vector spaces on modules over the dual numbers is `k`-linear in the morphism
of modules. -/
theorem vecAction_actionHomRight_smul (r : k) (V : FGModuleCat.{u} k)
    {m m' : FGModuleCat.{u} (DualNumber k)} (f : m ⟶ m') :
    (vecAction k).actionHomRight V (r • f) = r • (vecAction k).actionHomRight V f := by
  apply ObjectProperty.hom_ext
  have h1 : (r • f).hom = r • f.hom := rfl
  have h2 : (r • (vecAction k).actionHomRight V f).hom =
      r • ((vecAction k).actionHomRight V f).hom := rfl
  rw [h2, vecAction_actionHomRight_hom, vecAction_actionHomRight_hom, h1,
    moduleCat_whiskerLeft_smul]
  rfl

/-- For the action of vector spaces on modules over the dual numbers, acting on a fixed module
is an additive functor of the vector space. -/
theorem vecAction_actionRight_additive (m : FGModuleCat.{u} (DualNumber k)) :
    letI := vecAction k
    (actionRight (FGModuleCat.{u} k) m).Additive := by
  let _ := vecAction k
  exact ⟨fun {V W f g} => vecAction_add_actionHomLeft k f g m⟩

/-- The action of vector spaces on modules over the dual numbers is exact in the first
variable: acting on a fixed module preserves finite limits. -/
theorem vecAction_preservesFiniteLimits (m : FGModuleCat.{u} (DualNumber k)) :
    letI := vecAction k
    PreservesFiniteLimits (actionRight (FGModuleCat.{u} k) m) := by
  let _ := vecAction k
  have := isNoetherianRing_dualNumber k
  have := vecAction_actionRight_additive k m
  exact preservesFiniteLimits_of_forall_projective _ fun V => fgModuleCat_projective V

/-- The action of vector spaces on modules over the dual numbers is exact in the first
variable: acting on a fixed module preserves finite colimits. -/
theorem vecAction_preservesFiniteColimits (m : FGModuleCat.{u} (DualNumber k)) :
    letI := vecAction k
    PreservesFiniteColimits (actionRight (FGModuleCat.{u} k) m) := by
  let _ := vecAction k
  have := isNoetherianRing_dualNumber k
  have := vecAction_actionRight_additive k m
  exact preservesFiniteColimits_of_forall_projective _ fun V => fgModuleCat_projective V

end VecAction

end TensorCat
