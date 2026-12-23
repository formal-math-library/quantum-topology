/-
Sheaves with natural retractions have no higher cohomology.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.CoverFunctor
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Acyclic sheaves

A sheaf of modules with natural retractions for enough cover functors has no higher cohomology on
any object.

## Main definitions

* `EtaleCohomology.EnoughCovers`: enough cover functors.
* `EtaleCohomology.HasRetractions`: presheaves with natural retractions.

## Main results

* `EtaleCohomology.ext_eq_zero`: the vanishing of extensions.
-/

universe w v u

open CategoryTheory Limits Opposite Abelian

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]

variable (J R) in
/-- There are enough cover functors: they give covers, and sections of a quotient sheaf lift after
restriction along one of them. -/
structure EnoughCovers (𝒯 : ∀ X : C, Set (CoverFunctor X)) : Prop where
  generate_mem {X : C} {T : CoverFunctor X} (hT : T ∈ 𝒯 X) (E : Over X) :
    Sieve.generate (Presieve.ofArrows _ fun a => T.π a E) ∈ J E.left
  exists_lift {G H : Sheaf J (ModuleCat.{v} R)} (g : G ⟶ H) [Epi g] {X : C} (s : H.obj.obj (op X)) :
    ∃ T ∈ 𝒯 X, ∀ a, ∃ t, g.hom.app _ t = H.obj.map (T.π a (Over.mk (𝟙 X))).op s

/-- A presheaf has natural retractions for the given cover functors. -/
def HasRetractions (𝒯 : ∀ X : C, Set (CoverFunctor X)) (F : Cᵒᵖ ⥤ ModuleCat.{v} R) : Prop :=
  ∀ X, ∀ T ∈ 𝒯 X, Nonempty (T.Retraction F)

/-- The sets of sections of a sheaf of modules form a sheaf. -/
lemma hasSheafCompose_forget : J.HasSheafCompose (forget (ModuleCat.{v} R)) :=
  have : PreservesLimitsOfSize.{v, max u v} (forget (ModuleCat.{v} R)) :=
    (ModuleCat.adj R).rightAdjoint_preservesLimits
  hasSheafCompose_of_preservesLimitsOfSize J

attribute [local instance] hasSheafCompose_forget

/-- Sections of a sheaf are determined by their restrictions to a cover. -/
lemma eq_of_map_eq (F : Sheaf J (ModuleCat.{v} R)) {X : C} {A : Type*} {Y : A → C}
    {f : ∀ a, Y a ⟶ X} (hf : Sieve.generate (Presieve.ofArrows Y f) ∈ J X)
    {x y : F.obj.obj (op X)} (h : ∀ a, F.obj.map (f a).op x = F.obj.map (f a).op y) : x = y := by
  have hF := (isSheaf_iff_isSheaf_of_type J _).1 (GrothendieckTopology.HasSheafCompose.isSheaf
    (F := forget (ModuleCat.{v} R)) F.obj F.property)
  refine (hF.isSeparated _ hf).ext ?_
  rintro Z _ ⟨W, g, _, ⟨a⟩, rfl⟩
  simp only [op_comp, Functor.map_comp]
  exact congrArg (F.obj.map g.op) (h a)

variable {S : ShortComplex (Sheaf J (ModuleCat.{v} R))}

lemma app_g_app_f (E : Cᵒᵖ) (x : S.X₁.obj.obj E) : S.g.hom.app E (S.f.hom.app E x) = 0 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) S.zero) E) x

variable [HasSheafify J (ModuleCat.{v} R)] (hS : S.ShortExact)

include hS

lemma app_f_injective (E : Cᵒᵖ) : Function.Injective (S.f.hom.app E) := by
  have := hS.mono_f
  have := (sheafToPresheaf J (ModuleCat.{v} R) ⋙ (evaluation _ _).obj E).map_mono S.f
  exact (ModuleCat.mono_iff_injective _).1 this

lemma exists_app_f_eq (E : Cᵒᵖ) (x : S.X₂.obj.obj E) (hx : S.g.hom.app E x = 0) :
    ∃ y, S.f.hom.app E y = x := by
  let G := sheafToPresheaf J (ModuleCat.{v} R) ⋙ (evaluation _ _).obj E
  have := hS.mono_f
  have h : (S.map G).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (isLimitForkMapOfIsLimit' G S.zero hS.fIsKernel)
  exact (ShortComplex.moduleCat_exact_iff _).1 h x hx

variable {𝒯 : ∀ X : C, Set (CoverFunctor X)} (h𝒯 : EnoughCovers J R 𝒯)
  (hF : HasRetractions 𝒯 S.X₁.obj) [Injective S.X₂]

include h𝒯 hF

lemma exists_retraction_extend {X : C} {T : CoverFunctor X} (hT : T ∈ 𝒯 X) :
    ∃ (r : T.Retraction S.X₁.obj) (s : T.Retraction S.X₂.obj),
      ∀ (E : Over X) (x : ∀ a, S.X₁.obj.obj (op (T.obj a E))),
        s.toLinearMap E (fun a => S.f.hom.app _ (x a)) = S.f.hom.app _ (r.toLinearMap E x) := by
  obtain ⟨r⟩ := hF X T hT
  have : Injective S.X₂.obj :=
    Injective.injective_of_adjoint (sheafificationAdjunction J (ModuleCat.{v} R)) S.X₂
  exact ⟨r, r.exists_extend app_g_app_f (exists_app_f_eq hS)
    (fun E _ _ => eq_of_map_eq _ (h𝒯.generate_mem hT E)) (app_f_injective hS)⟩

/-- Sections of the quotient of an injective sheaf by a sheaf with natural retractions lift. -/
theorem app_g_surjective (E : Cᵒᵖ) : Function.Surjective (S.g.hom.app E) := fun q => by
  have := hS.epi_g
  obtain ⟨T, hT, h⟩ := h𝒯.exists_lift S.g q
  choose x hx using h
  obtain ⟨r, s, hs⟩ := exists_retraction_extend hS h𝒯 hF hT
  exact CoverFunctor.Retraction.exists_app_eq app_g_app_f (exists_app_f_eq hS)
    (fun E _ _ => eq_of_map_eq _ (h𝒯.generate_mem hT E)) hs hx

/-- The quotient of an injective sheaf by a sheaf with natural retractions has them too. -/
theorem HasRetractions.quotient : HasRetractions 𝒯 S.X₃.obj := fun X T hT => by
  obtain ⟨r, s, hs⟩ := exists_retraction_extend hS h𝒯 hF hT
  exact CoverFunctor.Retraction.nonempty_quotient app_g_app_f (exists_app_f_eq hS) hs
    (app_g_surjective hS h𝒯 hF)

omit hS hF [Injective S.X₂]

/-- **Cartan's criterion**: let `F` be a sheaf with natural retractions for enough covers, and `U`
an exact functor to an abelian category that preserves injective objects. Then `U F` has no higher
extensions by an object `P` whose maps lift along `U g`, if `g` is surjective on sections. For `U`
the identity, `P` may be the free sheaf of an object. -/
theorem ext_eq_zero [EnoughInjectives (Sheaf J (ModuleCat.{v} R))] {B : Type*} [Category* B]
    [Abelian B] [HasExt.{w} B] (U : Sheaf J (ModuleCat.{v} R) ⥤ B) [U.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] [U.PreservesInjectiveObjects] {P : B}
    (hP : ∀ {G H : Sheaf J (ModuleCat.{v} R)} (g : G ⟶ H),
      (∀ E, Function.Surjective (g.hom.app E)) → ∀ f : P ⟶ U.obj H, ∃ f', f' ≫ U.map g = f)
    {F : Sheaf J (ModuleCat.{v} R)} (hF : HasRetractions 𝒯 F.obj) {n : ℕ}
    (x : Ext P (U.obj F) (n + 1)) : x = 0 := by
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  let I : InjectivePresentation F := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have hS' := hS.map_of_exact U
  have : Injective S.X₂ := I.injective
  have : Injective (S.map U).X₂ := U.injective_obj _
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ P hS' x (Ext.eq_zero_of_injective _) rfl
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨f, rfl⟩ : ∃ f', f' ≫ (S.map U).g = f := hP S.g (app_g_surjective hS h𝒯 hF) f
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS'.comp_extClass, Ext.comp_zero]
    rfl
  | succ n =>
    have : y = 0 := ih n n.lt_succ_self (HasRetractions.quotient hS h𝒯 hF) y
    rw [this, Ext.zero_comp]
    rfl

end StatementNotions.EtaleCohomology
