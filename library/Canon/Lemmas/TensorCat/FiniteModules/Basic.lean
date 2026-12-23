/-
Finitely generated modules over a ring or a finite-dimensional algebra, as a category.
-/
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Module.Shrink
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.FiniteLength

/-!
# Finitely generated modules as a finite linear category

For a ring `R`, Mathlib's `FGModuleCat R` is the category of finitely generated `R`-modules.
This file relates its categorical notions to the module-theoretic ones, in Mathlib's terms
only, and collects what makes it, over a finite-dimensional algebra `A` over a field `k`, a
finite `k`-linear abelian category; `Canon.Lemmas.TensorCat.FiniteModules.Semisimple` draws
that conclusion (`TensorCat.FiniteModules.isFiniteAbelian`).

* `hom_eq_zero_iff`, `mono_of_injective`, `injective_of_mono`, `epi_of_surjective`,
  `surjective_of_epi`, `isIso_of_bijective`, `bijective_of_isIso`, `isZero_iff_subsingleton`:
  morphisms and zero objects are what they are for modules.
* `simple_iff_isSimpleModule`: over a Noetherian ring the simple objects are the simple
  modules.
* `induction_of_isFiniteLength`: a module of finite length is reached from a zero object by
  finitely many extensions by simple objects of the category (an induction principle).
* `enoughProjectives`: free modules of finite rank are projective objects and cover.
* `finite_simples`: over an Artinian ring there are finitely many simple objects, the
  composition factors of the ring.
* `finite_hom`, `isFiniteLength_of_fgModuleCat`: over a finite-dimensional algebra the
  morphism spaces are finite dimensional and every object has finite length.
-/

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace TensorCat.FiniteModules

section Ring

variable {R : Type u} [Ring R]

/-- A morphism of finitely generated modules is zero exactly when its linear map is. -/
theorem hom_eq_zero_iff {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) : f = 0 ↔ f.hom.hom = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    ext x
    rw [h]
    rfl

/-- The linear map of a finite sum of morphisms of finitely generated modules is the sum
of their linear maps, evaluated pointwise. -/
theorem sum_hom_apply {X Y : FGModuleCat.{v} R} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y))
    (x : X) : (∑ i ∈ s, f i).hom.hom x = ∑ i ∈ s, (f i).hom.hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- A morphism of finitely generated modules whose linear map is injective is a
monomorphism. -/
theorem mono_of_injective {X Y : FGModuleCat.{v} R} (f : X ⟶ Y)
    (hf : Function.Injective f.hom.hom) : Mono f := by
  have : Mono ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f) :=
    (ModuleCat.mono_iff_injective _).2 hf
  exact (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mono_of_mono_map this

/-- A morphism of finitely generated modules whose linear map is surjective is an
epimorphism. -/
theorem epi_of_surjective {X Y : FGModuleCat.{v} R} (f : X ⟶ Y)
    (hf : Function.Surjective f.hom.hom) : Epi f := by
  have : Epi ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f) :=
    (ModuleCat.epi_iff_surjective _).2 hf
  exact (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).epi_of_epi_map this

/-- A morphism of finitely generated modules whose linear map is bijective is an
isomorphism. -/
theorem isIso_of_bijective {X Y : FGModuleCat.{v} R} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom.hom) : IsIso f := by
  have : f = (LinearEquiv.ofBijective f.hom.hom hf).toFGModuleCatIso.hom := by
    ext x
    rfl
  rw [this]
  infer_instance

/-- The linear map of an isomorphism of finitely generated modules is bijective. -/
theorem bijective_of_isIso {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.hom.hom :=
  (FGModuleCat.isoToLinearEquiv (asIso f)).bijective

/-- A finitely generated module is a zero object of the category of finitely generated
modules exactly when it has at most one element. -/
theorem isZero_iff_subsingleton (X : FGModuleCat.{v} R) : IsZero X ↔ Subsingleton X := by
  rw [IsZero.iff_id_eq_zero, hom_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx := LinearMap.congr_fun h x
    have hy := LinearMap.congr_fun h y
    simp only [FGModuleCat.hom_hom_id, LinearMap.id_coe, id_eq, LinearMap.zero_apply] at hx hy
    rw [hx, hy]
  · intro h
    ext x
    exact Subsingleton.elim _ _

/-- The linear map of an epimorphism of finitely generated modules is surjective. -/
theorem surjective_of_epi {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom :=
  (ModuleCat.epi_iff_surjective _).1
    (inferInstanceAs (Epi ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f)))

variable [IsNoetherianRing R]

/-- Over a Noetherian ring, the linear map of a monomorphism of finitely generated modules
is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f)))

/-- Over a Noetherian ring, an object of the category of finitely generated modules is
simple exactly when the module is simple. -/
theorem simple_iff_isSimpleModule (X : FGModuleCat.{v} R) :
    Simple X ↔ IsSimpleModule R X := by
  constructor
  · intro hX
    have hnt : Nontrivial X := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact Simple.not_isZero X ((isZero_iff_subsingleton X).2 h)
    rw [isSimpleModule_iff]
    refine { eq_bot_or_eq_top := fun N => ?_ }
    have : Module.Finite R N := Module.Finite.iff_fg.2 (IsNoetherian.noetherian N)
    let i : FGModuleCat.of R N ⟶ X := FGModuleCat.ofHom N.subtype
    have : Mono i := mono_of_injective i N.injective_subtype
    by_cases h0 : i = 0
    · left
      rw [hom_eq_zero_iff] at h0
      rw [eq_bot_iff]
      intro x hx
      exact LinearMap.congr_fun h0 ⟨x, hx⟩
    · right
      have : IsIso i := (Simple.mono_isIso_iff_nonzero i).2 h0
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := (bijective_of_isIso i).2 x
      exact y.2
  · intro hX
    refine ⟨fun {Y} f hf => ?_⟩
    constructor
    · intro hiso h0
      have := IsSimpleModule.nontrivial R X
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      obtain ⟨y, rfl⟩ := (bijective_of_isIso f).2 x
      apply hx
      rw [hom_eq_zero_iff] at h0
      rw [h0]
      rfl
    · intro h0
      apply isIso_of_bijective
      refine ⟨injective_of_mono f, ?_⟩
      rw [← LinearMap.range_eq_top]
      refine (eq_bot_or_eq_top (LinearMap.range f.hom.hom)).resolve_left fun hbot => h0 ?_
      rw [hom_eq_zero_iff]
      exact LinearMap.range_eq_bot.1 hbot


end Ring

section FiniteLength

variable {R : Type u} [Ring R]

/-- A linear map out of a finitely generated module `M` that vanishes on a submodule `N`
factors uniquely through the quotient map, also as a morphism of finitely generated
modules: the quotient map `M ⟶ M ⧸ N` is a cokernel of the inclusion `N ⟶ M`. -/
theorem nonempty_isColimit_mkQ {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M) [Module.Finite R N]
    (w : FGModuleCat.ofHom N.subtype ≫ FGModuleCat.ofHom N.mkQ = 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ (FGModuleCat.ofHom N.mkQ) w)) := by
  have key : ∀ {Z : FGModuleCat.{v} R} (g : FGModuleCat.of R M ⟶ Z),
      FGModuleCat.ofHom N.subtype ≫ g = 0 → N ≤ LinearMap.ker g.hom.hom := by
    intro Z g hg x hx
    rw [hom_eq_zero_iff] at hg
    exact LinearMap.congr_fun hg ⟨x, hx⟩
  refine ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg => FGModuleCat.ofHom (N.liftQ g.hom.hom (key g hg))) ?_ ?_⟩
  · intro Z g hg
    ext x
    rfl
  · intro Z g hg m hm
    subst hm
    ext x
    rfl

variable [IsNoetherianRing R]

/-- Over a Noetherian ring, a module of finite length in the sense of Mathlib is reached, in
the category of finitely generated modules, from a zero object by finitely many steps that
pass from a subobject to an object with simple quotient: it has every property of objects
that holds for zero objects and is inherited along such steps. -/
theorem induction_of_isFiniteLength {P : FGModuleCat.{v} R → Prop}
    (zero : ∀ X : FGModuleCat.{v} R, IsZero X → P X)
    (step : ∀ {X Y Z : FGModuleCat.{v} R} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    (X : FGModuleCat.{v} R) (h : IsFiniteLength R X) : P X := by
  suffices aux : ∀ (M : Type v) [AddCommGroup M] [Module R M], IsFiniteLength R M →
      ∀ hfin : Module.Finite R M, P (@FGModuleCat.of R _ M _ _ hfin) from
    aux X h inferInstance
  intro M _ _ hM
  induction hM with
  | of_subsingleton =>
    intro hfin
    exact zero _ ((isZero_iff_subsingleton _).2 ‹_›)
  | @of_simple_quotient M _ _ N hs hN ih =>
    intro hfin
    have hnoeth : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
    have hfinN : Module.Finite R N := Module.Finite.iff_fg.2 (IsNoetherian.noetherian N)
    have w : FGModuleCat.ofHom N.subtype ≫ FGModuleCat.ofHom N.mkQ = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero N).2 x.2
    exact step (FGModuleCat.ofHom N.subtype) (FGModuleCat.ofHom N.mkQ) w
      (mono_of_injective _ N.injective_subtype) (nonempty_isColimit_mkQ N w) (ih hfinN)
      ((simple_iff_isSimpleModule (FGModuleCat.of R (M ⧸ N))).2 hs)

end FiniteLength

section Projective

variable {R : Type u} [Ring R]

/-- A finitely generated module that is projective as a module is a projective object of
the category of finitely generated modules. -/
theorem projective_of_module_projective (P : FGModuleCat.{v} R) [Module.Projective R P] :
    Projective P := by
  refine ⟨fun {E X} f e _ => ?_⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom (surjective_of_epi e)
  exact ⟨FGModuleCat.ofHom g, FGModuleCat.hom_ext hg⟩

/-- The category of finitely generated modules over a ring has enough projectives: every
finitely generated module is a quotient of a free module of finite rank. -/
theorem enoughProjectives [Small.{v} R] : EnoughProjectives (FGModuleCat.{v} R) := by
  refine ⟨fun X => ?_⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R X
  let e : (Fin n → Shrink.{v} R) ≃ₗ[R] (Fin n → R) :=
    LinearEquiv.piCongrRight fun _ => Shrink.linearEquiv R R
  have hfin : Module.Finite R (Fin n → Shrink.{v} R) := Module.Finite.equiv e.symm
  have hproj : Module.Projective R (Fin n → Shrink.{v} R) := Module.Projective.of_equiv e.symm
  have hP : Projective (FGModuleCat.of R (Fin n → Shrink.{v} R)) :=
    projective_of_module_projective _
  exact ⟨{ p := FGModuleCat.of R (Fin n → Shrink.{v} R)
           projective := hP
           f := FGModuleCat.ofHom (f ∘ₗ e.toLinearMap)
           epi := epi_of_surjective _ (hf.comp e.surjective) }⟩

end Projective

section Simples

variable {R : Type u} [Ring R]

/-- For a module `M` of finite length there is a finite list of simple modules such that
every simple module receiving a nonzero linear map from `M` is isomorphic to a member of
the list. (The members are the composition factors of `M`.) -/
theorem exists_list_simple_of_isFiniteLength {M : Type v} [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) :
    ∃ L : List (FGModuleCat.{v} R), (∀ T ∈ L, IsSimpleModule R T) ∧
      ∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] (f : M →ₗ[R] S),
        f ≠ 0 → ∃ T ∈ L, Nonempty (S ≃ₗ[R] T) := by
  induction h with
  | of_subsingleton =>
    refine ⟨[], by simp, fun S _ _ _ f hf => (hf ?_).elim⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  | @of_simple_quotient M _ _ N hs hN ih =>
    obtain ⟨L, hL, hL'⟩ := ih
    have hfin : Module.Finite R (M ⧸ N) := by
      have := (isFiniteLength_iff_isNoetherian_isArtinian.1
        (IsFiniteLength.of_simple_quotient hN : IsFiniteLength R M)).1
      infer_instance
    refine ⟨FGModuleCat.of R (M ⧸ N) :: L, ?_, ?_⟩
    · intro T hT
      rcases List.mem_cons.1 hT with rfl | hT
      · exact hs
      · exact hL T hT
    · intro S _ _ _ f hf
      by_cases hfN : f ∘ₗ N.subtype = 0
      · have hle : N ≤ LinearMap.ker f := fun x hx => LinearMap.congr_fun hfN ⟨x, hx⟩
        have hne : N.liftQ f hle ≠ 0 := by
          intro h0
          apply hf
          ext x
          exact LinearMap.congr_fun h0 (N.mkQ x)
        exact ⟨FGModuleCat.of R (M ⧸ N), List.mem_cons_self,
          ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hne)).symm⟩⟩
      · obtain ⟨T, hT, hST⟩ := hL' S (f ∘ₗ N.subtype) hfN
        exact ⟨T, List.mem_cons_of_mem _ hT, hST⟩

/-- Over a ring that has finite length as a module over itself (an Artinian ring), the
category of finitely generated modules has finitely many simple objects up to
isomorphism. -/
theorem finite_simples [Small.{v} R] [IsNoetherianRing R] [IsArtinianRing R] :
    ∃ (n : ℕ) (S : Fin n → FGModuleCat.{v} R),
      (∀ i, Simple (S i)) ∧ ∀ X : FGModuleCat.{v} R, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  have hR : IsFiniteLength R (Shrink.{v} R) :=
    (Shrink.linearEquiv R R).symm.isFiniteLength
      (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
  obtain ⟨L, hL, hL'⟩ := exists_list_simple_of_isFiniteLength hR
  refine ⟨L.length, fun i => L.get i, fun i => ?_, fun X hX => ?_⟩
  · exact (simple_iff_isSimpleModule _).2 (hL _ (List.get_mem L i))
  · have hXs : IsSimpleModule R X := (simple_iff_isSimpleModule X).1 hX
    have := IsSimpleModule.nontrivial R X
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    let f : Shrink.{v} R →ₗ[R] X :=
      (LinearMap.toSpanSingleton R X x) ∘ₗ (Shrink.linearEquiv R R).toLinearMap
    have hf : f ≠ 0 := by
      intro h0
      apply hx
      have := LinearMap.congr_fun h0 ((Shrink.linearEquiv R R).symm 1)
      simpa [f] using this
    obtain ⟨T, hT, ⟨e⟩⟩ := hL' X f hf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hT
    exact ⟨i, ⟨e.toFGModuleCatIso⟩⟩

end Simples

section Algebra

open ModuleCat

variable (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- Scalars of the ground field act on morphisms of finitely generated modules over an
algebra through the values of their linear maps. -/
theorem smul_hom_apply {X Y : FGModuleCat.{v} A} (r : k) (f : X ⟶ Y) (x : X) :
    (r • f).hom.hom x = r • f.hom.hom x := rfl

/-- A finitely generated module over a finite-dimensional algebra is finite dimensional
over the ground field. -/
theorem finite_of_fgModuleCat [Module.Finite k A] (X : FGModuleCat.{v} A) : Module.Finite k X :=
  Module.Finite.trans A X

/-- Over a finite-dimensional algebra, the space of morphisms between two finitely generated
modules is finite dimensional over the ground field. -/
theorem finite_hom [Module.Finite k A] (X Y : FGModuleCat.{v} A) :
    Module.Finite k (X ⟶ Y) := by
  have hX : Module.Finite k X := finite_of_fgModuleCat k A X
  have hY : Module.Finite k Y := finite_of_fgModuleCat k A Y
  let φ : (X ⟶ Y) →ₗ[k] (X →ₗ[k] Y) :=
    { toFun := fun f => f.hom.hom.restrictScalars k
      map_add' := fun f g => rfl
      map_smul' := fun r f => rfl }
  refine Module.Finite.of_injective φ ?_
  intro f g hfg
  ext x
  exact LinearMap.congr_fun hfg x

/-- A finitely generated module over a finite-dimensional algebra has finite length. -/
theorem isFiniteLength_of_fgModuleCat [Module.Finite k A] (X : FGModuleCat.{v} A) :
    IsFiniteLength A X := by
  have hX : Module.Finite k X := finite_of_fgModuleCat k A X
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

end Algebra

end TensorCat.FiniteModules
