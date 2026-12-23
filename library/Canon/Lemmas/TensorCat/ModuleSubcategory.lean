import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.RingTheory.FiniteLength

/-!
# Full subcategories of module categories closed under submodules and quotients

For a ring `A` and a property `P` of `A`-modules that holds for a zero module and passes to
submodules and quotient modules, the full subcategory of `ModuleCat A` on `P` is a convenient
source of small linear categories: finite-dimensional vector spaces, finitely generated modules
over a finite-dimensional algebra, modules of dimension at most one, and so on.  This file
translates the categorical notions in such a subcategory (zero objects, monomorphisms,
epimorphisms, cokernels, simple objects, projective objects, chains with simple quotients) into
the language of modules.  Everything is stated over Mathlib alone.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace TensorCat.ModuleSub

variable {A : Type u} [Ring A]

/-- A property of `A`-modules that holds for the zero module `PUnit` and passes to submodules
and to quotient modules. -/
structure IsSubquotientClosed (P : ObjectProperty (ModuleCat.{v} A)) : Prop where
  zero : P (ModuleCat.of A PUnit)
  sub : ∀ M : ModuleCat.{v} A, P M → ∀ N : Submodule A M, P (ModuleCat.of A N)
  quot : ∀ M : ModuleCat.{v} A, P M → ∀ N : Submodule A M, P (ModuleCat.of A (M ⧸ N))

variable {P : ObjectProperty (ModuleCat.{v} A)}

/-- The object of the full subcategory given by a submodule of one of its objects. -/
abbrev subObj (hP : IsSubquotientClosed P) (X : P.FullSubcategory) (N : Submodule A X.obj) :
    P.FullSubcategory :=
  ⟨ModuleCat.of A N, hP.sub X.obj X.property N⟩

/-- The object of the full subcategory given by a quotient of one of its objects. -/
abbrev quotObj (hP : IsSubquotientClosed P) (X : P.FullSubcategory) (N : Submodule A X.obj) :
    P.FullSubcategory :=
  ⟨ModuleCat.of A (X.obj ⧸ N), hP.quot X.obj X.property N⟩

/-- The inclusion of a submodule, as a morphism of the full subcategory. -/
abbrev subι (hP : IsSubquotientClosed P) (X : P.FullSubcategory) (N : Submodule A X.obj) :
    subObj hP X N ⟶ X :=
  ObjectProperty.homMk (ModuleCat.ofHom N.subtype)

/-- The projection to a quotient module, as a morphism of the full subcategory. -/
abbrev quotπ (hP : IsSubquotientClosed P) (X : P.FullSubcategory) (N : Submodule A X.obj) :
    X ⟶ quotObj hP X N :=
  ObjectProperty.homMk (ModuleCat.ofHom N.mkQ)

/-- A morphism of the full subcategory is zero exactly when its linear map is zero. -/
theorem hom_eq_zero_iff {X Y : P.FullSubcategory} (f : X ⟶ Y) : f = 0 ↔ f.hom.hom = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext h)

/-- An object of the full subcategory is a zero object exactly when its module is trivial. -/
theorem isZero_iff_subsingleton (X : P.FullSubcategory) : IsZero X ↔ Subsingleton X.obj := by
  rw [IsZero.iff_id_eq_zero, hom_eq_zero_iff]
  constructor
  · intro h
    have h0 : ∀ x : X.obj, x = 0 := fun x => LinearMap.congr_fun h x
    exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  · intro h
    exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- A morphism of the full subcategory is a monomorphism exactly when it is injective. -/
theorem mono_iff_injective (hP : IsSubquotientClosed P) {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom.hom := by
  constructor
  · intro hf
    have h := (cancel_mono f).1 (show subι hP X (LinearMap.ker f.hom.hom) ≫ f = 0 ≫ f from by
      rw [zero_comp]
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext ⟨x, hx⟩
      exact hx)
    have h' := (hom_eq_zero_iff _).1 h
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact LinearMap.congr_fun h' ⟨m, hm⟩
  · intro hf
    refine ⟨fun {Z} g h w => ?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext x
    apply hf
    have := congrArg (fun t : Z ⟶ Y => t.hom.hom x) w
    exact this

/-- A morphism of the full subcategory is an epimorphism exactly when it is surjective. -/
theorem epi_iff_surjective (hP : IsSubquotientClosed P) {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom.hom := by
  constructor
  · intro hf
    have h := (cancel_epi f).1 (show f ≫ quotπ hP Y (LinearMap.range f.hom.hom) = f ≫ 0 from by
      rw [comp_zero]
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)
    have h' := (hom_eq_zero_iff _).1 h
    intro y
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h' y)
  · intro hf
    refine ⟨fun {Z} g h w => ?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext y
    obtain ⟨x, rfl⟩ := hf y
    have := congrArg (fun t : X ⟶ Z => t.hom.hom x) w
    exact this


/-- The inclusion of a submodule followed by the projection to the quotient is zero. -/
theorem subι_quotπ (hP : IsSubquotientClosed P) (X : P.FullSubcategory)
    (N : Submodule A X.obj) : subι hP X N ≫ quotπ hP X N = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).2 x.2

/-- The projection to a quotient module is a cokernel, in the full subcategory, of the
inclusion of the submodule. -/
noncomputable def isColimitQuot (hP : IsSubquotientClosed P) (X : P.FullSubcategory)
    (N : Submodule A X.obj) :
    IsColimit (CokernelCofork.ofπ (quotπ hP X N) (subι_quotπ hP X N)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg => ObjectProperty.homMk (ModuleCat.ofHom (N.liftQ g.hom.hom (by
      intro x hx
      have := congrArg (fun t : subObj hP X N ⟶ Z => t.hom.hom ⟨x, hx⟩) hg
      exact this))))
    (fun g hg => by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext x
      rfl)
    (fun {Z} g hg m hm => by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      have := congrArg (fun t : X ⟶ Z => t.hom.hom x) hm
      exact this)

/-- A cokernel in the full subcategory is surjective, and its kernel is the range of the
morphism of which it is the cokernel. -/
theorem surjective_and_ker_eq_range_of_isColimit (hP : IsSubquotientClosed P)
    {X Y Z : P.FullSubcategory} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p w)) :
    Function.Surjective p.hom.hom ∧ LinearMap.ker p.hom.hom = LinearMap.range i.hom.hom := by
  refine ⟨(epi_iff_surjective hP p).1 (epi_of_isColimit_cofork hp), le_antisymm ?_ ?_⟩
  · intro y hy
    have hq : i ≫ quotπ hP Y (LinearMap.range i.hom.hom) = 0 := by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    have hd := hp.fac (CokernelCofork.ofπ _ hq) WalkingParallelPair.one
    have hd' := congrArg (fun t : Y ⟶ quotObj hP Y (LinearMap.range i.hom.hom) => t.hom.hom y) hd
    have hy' : p.hom.hom y = 0 := hy
    simp only [Cofork.ofπ_pt, Cofork.ofπ_ι_app] at hd'
    have h3 : (LinearMap.range i.hom.hom).mkQ y = 0 := by
      refine Eq.trans hd'.symm ?_
      show (hp.desc (CokernelCofork.ofπ _ hq)).hom.hom (p.hom.hom y) = 0
      rw [hy', map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).1 h3
  · rintro _ ⟨x, rfl⟩
    have := congrArg (fun t : X ⟶ Z => t.hom.hom x) w
    exact this

/-- The inclusion of the full subcategory into all modules preserves monomorphisms. -/
theorem preservesMonomorphisms_ι (hP : IsSubquotientClosed P) : P.ι.PreservesMonomorphisms :=
  ⟨fun {_ _} f hf => (ModuleCat.mono_iff_injective _).2 ((mono_iff_injective hP f).1 hf)⟩

/-- An object of the full subcategory whose module is simple is a simple object. -/
theorem simple_of_isSimpleModule (hP : IsSubquotientClosed P) (X : P.FullSubcategory)
    [IsSimpleModule A X.obj] : Simple X := by
  have := preservesMonomorphisms_ι hP
  have : Simple (P.ι.obj X) := (simple_iff_isSimpleModule' X.obj).2 inferInstance
  exact Functor.simple_of_simple_obj P.ι X

/-- The module of a simple object of the full subcategory is a simple module. -/
theorem isSimpleModule_of_simple (hP : IsSubquotientClosed P) (X : P.FullSubcategory)
    [Simple X] : IsSimpleModule A X.obj := by
  have hnt : Nontrivial X.obj := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact Simple.not_isZero X ((isZero_iff_subsingleton X).2 h)
  rw [isSimpleModule_iff]
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top := fun N => ?_ }
  have : Mono (subι hP X N) := (mono_iff_injective hP _).2 N.subtype_injective
  by_cases h0 : subι hP X N = 0
  · left
    rw [eq_bot_iff]
    intro x hx
    have := LinearMap.congr_fun ((hom_eq_zero_iff _).1 h0) ⟨x, hx⟩
    exact this
  · right
    have hiso : IsIso (subι hP X N) := isIso_of_mono_of_nonzero h0
    rw [eq_top_iff]
    intro x _
    have hsurj := (epi_iff_surjective hP (subι hP X N)).1 inferInstance
    obtain ⟨y, rfl⟩ := hsurj x
    exact y.2

/-- Simple objects of the full subcategory are the objects whose module is simple. -/
theorem simple_iff_isSimpleModule (hP : IsSubquotientClosed P) (X : P.FullSubcategory) :
    Simple X ↔ IsSimpleModule A X.obj :=
  ⟨fun _ => isSimpleModule_of_simple hP X, fun _ => simple_of_isSimpleModule hP X⟩

/-- Induction along a chain with simple quotients: a predicate on the objects of the full
subcategory that holds for zero objects, and passes from the source `X` of a monomorphism
`i : X ⟶ Y` with simple cokernel to `Y`, holds for every object whose module has finite
length. -/
theorem induction_of_isFiniteLength (hP : IsSubquotientClosed P)
    (motive : P.FullSubcategory → Prop) (zero : ∀ X, IsZero X → motive X)
    (step : ∀ {X Y Z : P.FullSubcategory} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → motive X → Simple Z → motive Y)
    (X : P.FullSubcategory) (hX : IsFiniteLength A X.obj) : motive X := by
  suffices h : ∀ (M : Type v) [AddCommGroup M] [Module A M], IsFiniteLength A M →
      ∀ hM : P (ModuleCat.of A M), motive ⟨ModuleCat.of A M, hM⟩ from
    h X.obj hX X.property
  intro M _ _ hM
  induction hM with
  | of_subsingleton =>
    intro hM
    exact zero _ ((isZero_iff_subsingleton _).2 ‹_›)
  | @of_simple_quotient M _ _ N hs hN ih =>
    intro hM
    let Y : P.FullSubcategory := ⟨ModuleCat.of A M, hM⟩
    have hZ : Simple (quotObj hP Y N) := by
      have : IsSimpleModule A (quotObj hP Y N).obj := hs
      exact simple_of_isSimpleModule hP _
    exact step (subι hP Y N) (quotπ hP Y N) (subι_quotπ hP Y N)
      ((mono_iff_injective hP _).2 N.subtype_injective) ⟨isColimitQuot hP Y N⟩
      (ih (hP.sub _ hM N)) hZ

/-- Zero objects of the full subcategory have modules of finite length. -/
theorem isFiniteLength_of_isZero (X : P.FullSubcategory) (h : IsZero X) :
    IsFiniteLength A X.obj := by
  have := (isZero_iff_subsingleton X).1 h
  exact IsFiniteLength.of_subsingleton

/-- If `i : X ⟶ Y` is a monomorphism of the full subcategory with a simple cokernel and the
module of `X` has finite length, then so has the module of `Y`. -/
theorem isFiniteLength_of_step (hP : IsSubquotientClosed P) {X Y Z : P.FullSubcategory}
    (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0) (hi : Mono i)
    (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (hX : IsFiniteLength A X.obj)
    (hZ : Simple Z) : IsFiniteLength A Y.obj := by
  obtain ⟨hp⟩ := hp
  obtain ⟨hsurj, hker⟩ := surjective_and_ker_eq_range_of_isColimit hP i p w hp
  have hinj := (mono_iff_injective hP i).1 hi
  have hZ' : IsSimpleModule A Z.obj := isSimpleModule_of_simple hP Z
  let e : (Y.obj ⧸ LinearMap.range i.hom.hom) ≃ₗ[A] Z.obj :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (p.hom.hom.quotKerEquivOfSurjective hsurj)
  have : IsSimpleModule A (Y.obj ⧸ LinearMap.range i.hom.hom) := IsSimpleModule.congr e
  exact IsFiniteLength.of_simple_quotient
    ((LinearEquiv.ofInjective i.hom.hom hinj).isFiniteLength hX)

/-- An object of the full subcategory whose module is projective is a projective object. -/
theorem projective_of_moduleProjective (hP : IsSubquotientClosed P) (X : P.FullSubcategory)
    [Module.Projective A X.obj] : Projective X := by
  refine ⟨fun {E E'} f e he => ?_⟩
  have hsurj := (epi_iff_surjective hP e).1 he
  obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom hsurj
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom g), ?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact hg

section Linear

open ModuleCat

/-- Linear maps over a `k`-algebra between modules that are finite-dimensional over the field
`k` form a finite-dimensional space. -/
theorem finite_linearMap_of_finite (k : Type w) [Field k] [Algebra k A] (M N : ModuleCat.{v} A)
    [Module.Finite k M] [Module.Finite k N] : Module.Finite k (M →ₗ[A] N) := by
  have : Module.Finite k (M →ₗ[k] N) := inferInstance
  exact Module.Finite.of_injective (LinearMap.restrictScalarsₗ k A M N k)
    (LinearMap.restrictScalars_injective k)

/-- In the full subcategory of modules over a `k`-algebra, the morphisms between two objects
that are finite-dimensional over the field `k` form a finite-dimensional space. -/
theorem finite_hom (k : Type w) [Field k] [Algebra k A] (X Y : P.FullSubcategory)
    [Module.Finite k X.obj] [Module.Finite k Y.obj] : Module.Finite k (X ⟶ Y) := by
  have h1 : Module.Finite k (X.obj →ₗ[A] Y.obj) := finite_linearMap_of_finite k X.obj Y.obj
  have h2 : Module.Finite k (X.obj ⟶ Y.obj) := h1.equiv ModuleCat.homLinearEquiv.symm
  exact h2.equiv InducedCategory.homLinearEquiv.symm

end Linear

end TensorCat.ModuleSub
