/-
Finite-dimensional vector spaces: the facts behind their being a fusion category.
-/
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite-dimensional vector spaces as a category

Facts about Mathlib's category `FGModuleCat k` of finite-dimensional vector spaces over a
field `k`, stated in Mathlib's terms alone:

* monomorphisms, epimorphisms and isomorphisms are the injective, surjective and bijective
  linear maps; the zero objects are the spaces of dimension zero;
* the simple objects are the one-dimensional spaces, all isomorphic to `k`;
* a space of positive dimension maps onto `k` with a kernel of smaller dimension, which
  gives an induction principle along extensions by simple objects;
* a basis exhibits a space as a direct sum of copies of `k`;
* every object is projective;
* the endomorphisms of the unit object `k` are the scalars;
* the category is rigid: Mathlib gives right duals, and the symmetric braiding turns them
  into left duals.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

variable {k : Type u} [Field k]

section Morphisms

/-- A morphism of finite-dimensional vector spaces is a monomorphism exactly when its linear
map is injective. -/
theorem fgModuleCat_mono_iff_injective {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    Mono f ↔ Function.Injective f.hom.hom := by
  rw [← ModuleCat.mono_iff_injective]
  constructor
  · intro h
    exact (forget₂ (FGModuleCat k) (ModuleCat.{u} k)).map_mono f
  · intro h
    exact (forget₂ (FGModuleCat k) (ModuleCat.{u} k)).mono_of_mono_map h

/-- A morphism of finite-dimensional vector spaces is an epimorphism exactly when its linear
map is surjective. -/
theorem fgModuleCat_epi_iff_surjective {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    Epi f ↔ Function.Surjective f.hom.hom := by
  rw [← ModuleCat.epi_iff_surjective]
  constructor
  · intro h
    exact (forget₂ (FGModuleCat k) (ModuleCat.{u} k)).map_epi f
  · intro h
    exact (forget₂ (FGModuleCat k) (ModuleCat.{u} k)).epi_of_epi_map h

/-- A morphism of finite-dimensional vector spaces is an isomorphism exactly when its linear
map is bijective. -/
theorem fgModuleCat_isIso_iff_bijective {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    IsIso f ↔ Function.Bijective f.hom.hom := by
  constructor
  · intro h
    exact (FGModuleCat.isoToLinearEquiv (asIso f)).bijective
  · intro h
    have : f = (LinearEquiv.ofBijective f.hom.hom h).toFGModuleCatIso.hom := by
      ext x
      rfl
    rw [this]
    infer_instance

/-- A morphism of finite-dimensional vector spaces is zero exactly when its linear map is. -/
theorem fgModuleCat_hom_eq_zero_iff {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    f = 0 ↔ f.hom.hom = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    ext x
    rw [h]
    rfl

/-- A finite-dimensional vector space is a zero object exactly when its dimension is zero. -/
theorem fgModuleCat_isZero_iff_finrank (V : FGModuleCat.{u} k) :
    IsZero V ↔ finrank k V = 0 := by
  rw [IsZero.iff_id_eq_zero, fgModuleCat_hom_eq_zero_iff, finrank_zero_iff]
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

end Morphisms

section Simple

/-- A one-dimensional vector space is a simple object of the category of finite-dimensional
vector spaces. -/
theorem fgModuleCat_simple_of_finrank_eq_one {V : FGModuleCat.{u} k} (h : finrank k V = 1) :
    Simple V := by
  refine ⟨fun {Y} f hf => ?_⟩
  rw [fgModuleCat_isIso_iff_bijective, Ne, fgModuleCat_hom_eq_zero_iff]
  have hinj := (fgModuleCat_mono_iff_injective f).1 hf
  constructor
  · intro hb h0
    have h1 : finrank k Y = 1 := (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hb)).trans h
    have hY : finrank k Y = 0 := by
      rw [finrank_zero_iff]
      refine ⟨fun x y => hinj ?_⟩
      rw [h0]
      rfl
    exact one_ne_zero (h1.symm.trans hY)
  · intro h0
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 : finrank k (LinearMap.range f.hom.hom) ≤ 1 := h ▸ Submodule.finrank_le _
    have h2 : finrank k (LinearMap.range f.hom.hom) ≠ 0 := by
      intro h3
      apply h0
      rw [Submodule.finrank_eq_zero] at h3
      exact LinearMap.range_eq_bot.1 h3
    exact (le_antisymm h1 (Nat.one_le_iff_ne_zero.2 h2)).trans h.symm

/-- The ground field is a simple object of the category of finite-dimensional vector
spaces. -/
theorem fgModuleCat_simple_field : Simple (FGModuleCat.of k k) :=
  fgModuleCat_simple_of_finrank_eq_one (finrank_self k)

/-- The dimension of a simple object of the category of finite-dimensional vector spaces
is one. -/
theorem fgModuleCat_finrank_eq_one_of_simple (V : FGModuleCat.{u} k) [Simple V] :
    finrank k V = 1 := by
  have hV : ¬ IsZero V := Simple.not_isZero V
  rw [fgModuleCat_isZero_iff_finrank] at hV
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hV
    rw [finrank_zero_iff]
    exact ⟨fun x y => by rw [hcon x, hcon y]⟩
  let f : FGModuleCat.of k k ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
  have hinj : Function.Injective (LinearMap.toSpanSingleton k V v) := by
    intro a b hab
    simp only [LinearMap.toSpanSingleton_apply] at hab
    exact smul_left_injective k hv hab
  have hmono : Mono f := (fgModuleCat_mono_iff_injective f).2 hinj
  have hne : f ≠ 0 := by
    rw [Ne, fgModuleCat_hom_eq_zero_iff]
    intro h0
    have h1 : (LinearMap.toSpanSingleton k V v) 1 = 0 := LinearMap.congr_fun h0 (1 : k)
    apply hv
    simpa using h1
  have hiso : IsIso f := (Simple.mono_isIso_iff_nonzero f).2 hne
  have hb := (fgModuleCat_isIso_iff_bijective f).1 hiso
  have := LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hb)
  rw [← this]
  exact finrank_self k

/-- The simple objects of the category of finite-dimensional vector spaces are the
one-dimensional spaces. -/
theorem fgModuleCat_simple_iff_finrank_eq_one (V : FGModuleCat.{u} k) :
    Simple V ↔ finrank k V = 1 :=
  ⟨fun _ => fgModuleCat_finrank_eq_one_of_simple V, fgModuleCat_simple_of_finrank_eq_one⟩

/-- Every simple finite-dimensional vector space is isomorphic to the ground field. -/
theorem fgModuleCat_simple_iso (V : FGModuleCat.{u} k) [Simple V] :
    Nonempty (V ≅ FGModuleCat.of k k) :=
  ⟨(LinearEquiv.ofFinrankEq V k
    ((fgModuleCat_finrank_eq_one_of_simple V).trans (finrank_self k).symm)).toFGModuleCatIso⟩

end Simple

section FiniteLength

/-- A finite-dimensional vector space of positive dimension has an epimorphism onto the ground
field whose kernel has smaller dimension: a coordinate functional of a basis. -/
theorem fgModuleCat_exists_epi_field {V : FGModuleCat.{u} k} (hV : 0 < finrank k V) :
    ∃ p : V ⟶ FGModuleCat.of k k,
      Epi p ∧ finrank k (kernel p : FGModuleCat.{u} k) < finrank k V := by
  let bas : Basis (Fin (finrank k V)) k V := Module.finBasis k V
  let i0 : Fin (finrank k V) := ⟨0, hV⟩
  let p : V ⟶ FGModuleCat.of k k := FGModuleCat.ofHom (bas.coord i0)
  have hsurj : Function.Surjective (bas.coord i0) := by
    intro c
    refine ⟨c • bas i0, ?_⟩
    simp
  have hp : p ≠ 0 := by
    rw [Ne, fgModuleCat_hom_eq_zero_iff]
    intro h0
    obtain ⟨x, hx⟩ := hsurj 1
    have h1 : (bas.coord i0) x = 0 := LinearMap.congr_fun h0 x
    rw [hx] at h1
    exact one_ne_zero h1
  have hinj := (fgModuleCat_mono_iff_injective (kernel.ι p)).1 inferInstance
  have hle : finrank k (kernel p : FGModuleCat.{u} k) ≤ finrank k V :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hne : finrank k (kernel p : FGModuleCat.{u} k) ≠ finrank k V := by
    intro heq
    apply hp
    have hb : Function.Bijective (kernel.ι p).hom.hom :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
    have hiso : IsIso (kernel.ι p) := (fgModuleCat_isIso_iff_bijective _).2 hb
    rw [← cancel_epi (kernel.ι p), kernel.condition, comp_zero]
  exact ⟨p, (fgModuleCat_epi_iff_surjective p).2 hsurj, lt_of_le_of_ne hle hne⟩

/-- Induction over finite-dimensional vector spaces along extensions by simple objects: a
property that holds for zero objects, and for `Y` whenever it holds for `X` and `Y / X` is
simple (given as a monomorphism `i : X ⟶ Y` with a cokernel `p : Y ⟶ Z`, `Z` simple), holds for
every finite-dimensional vector space. -/
theorem fgModuleCat_induction_simple_extension {P : FGModuleCat.{u} k → Prop}
    (zero : ∀ X : FGModuleCat.{u} k, IsZero X → P X)
    (step : ∀ {X Y Z : FGModuleCat.{u} k} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    (V : FGModuleCat.{u} k) : P V := by
  suffices H : ∀ (n : ℕ) (V : FGModuleCat.{u} k), finrank k V = n → P V from H _ V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hV
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact zero V ((fgModuleCat_isZero_iff_finrank V).2 (hV.trans h0))
    · obtain ⟨p, hp, hlt⟩ := fgModuleCat_exists_epi_field (hV ▸ hpos)
      exact step (kernel.ι p) p (kernel.condition p) inferInstance
        ⟨Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
          (kernelIsKernel p)⟩
        (ih _ (lt_of_lt_of_eq hlt hV) _ rfl) fgModuleCat_simple_field

end FiniteLength

section Semisimple

/-- The bicone that exhibits a finite-dimensional vector space `V` as the direct sum of
`finrank k V` copies of the ground field: the inclusions send `1` to the vectors of a basis
and the projections are the coordinate functionals. -/
noncomputable def fgModuleCatBasisBicone (V : FGModuleCat.{u} k) :
    Bicone (fun _ : Fin (finrank k V) => FGModuleCat.of k k) where
  pt := V
  π i := FGModuleCat.ofHom ((Module.finBasis k V).coord i)
  ι i := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (Module.finBasis k V i))
  ι_π i j := by
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl]
      ext
      change (Module.finBasis k V).coord i
        (LinearMap.toSpanSingleton k V (Module.finBasis k V i) 1) = 1
      simp
    · rw [dif_neg h]
      ext
      change (Module.finBasis k V).coord j
        (LinearMap.toSpanSingleton k V (Module.finBasis k V i) 1) = 0
      simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The projections of the basis bicone followed by its inclusions sum to the identity: a
vector is the sum of its coordinates times the basis vectors. -/
theorem fgModuleCatBasisBicone_total (V : FGModuleCat.{u} k) :
    ∑ j, (fgModuleCatBasisBicone V).π j ≫ (fgModuleCatBasisBicone V).ι j = 𝟙 V := by
  apply (forget₂ (FGModuleCat k) (ModuleCat.{u} k)).map_injective
  rw [Functor.map_sum]
  ext x
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact (Module.finBasis k V).sum_repr x

/-- The basis bicone is a biproduct: a finite-dimensional vector space is the direct sum of
`finrank k V` copies of the ground field. -/
noncomputable def fgModuleCatBasisBiconeIsBilimit (V : FGModuleCat.{u} k) :
    (fgModuleCatBasisBicone V).IsBilimit :=
  isBilimitOfTotal _ (fgModuleCatBasisBicone_total V)

/-- Every finite-dimensional vector space is isomorphic to the direct sum of a finite family
of simple objects. -/
theorem fgModuleCat_exists_bicone_simple (V : FGModuleCat.{u} k) :
    ∃ (n : ℕ) (S : Fin n → FGModuleCat.{u} k) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (V ≅ b.pt) :=
  ⟨finrank k V, fun _ => FGModuleCat.of k k, fgModuleCatBasisBicone V,
    fun _ => fgModuleCat_simple_field, ⟨fgModuleCatBasisBiconeIsBilimit V⟩, ⟨Iso.refl _⟩⟩

/-- Up to isomorphism the ground field is the only simple finite-dimensional vector space:
a list of length one contains a copy of every simple object. -/
theorem fgModuleCat_finite_simples :
    ∃ (n : ℕ) (S : Fin n → FGModuleCat.{u} k),
      (∀ i, Simple (S i)) ∧ ∀ X : FGModuleCat.{u} k, Simple X → ∃ i, Nonempty (X ≅ S i) :=
  ⟨1, fun _ => FGModuleCat.of k k, fun _ => fgModuleCat_simple_field,
    fun X _ => ⟨0, fgModuleCat_simple_iso X⟩⟩

end Semisimple

section Projective

/-- Every finite-dimensional vector space is a projective object: an epimorphism is a
surjective linear map, which has a linear section. -/
theorem fgModuleCat_projective (V : FGModuleCat.{u} k) : Projective V := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hsurj := (fgModuleCat_epi_iff_surjective e).1 he
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective e.hom.hom
    (LinearMap.range_eq_top.2 hsurj)
  refine ⟨f ≫ FGModuleCat.ofHom s, ?_⟩
  ext x
  exact LinearMap.congr_fun hs (f.hom.hom x)

/-- The category of finite-dimensional vector spaces has enough projectives. -/
theorem fgModuleCat_enoughProjectives : EnoughProjectives (FGModuleCat.{u} k) :=
  ⟨fun V => ⟨{ p := V, projective := fgModuleCat_projective V, f := 𝟙 V }⟩⟩

end Projective

section Tensor

/-- The endomorphisms of the unit object of the category of finite-dimensional vector spaces
are the scalars. -/
theorem fgModuleCat_unit_end :
    Function.Bijective (algebraMap k (End (𝟙_ (FGModuleCat.{u} k)))) := by
  have key : ∀ a : k,
      (algebraMap k (End (𝟙_ (FGModuleCat.{u} k))) a).hom.hom (1 : k) = a := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one]
    change a • (1 : k) = a
    simp
  constructor
  · intro a b hab
    rw [← key a, ← key b, hab]
  · intro f
    refine ⟨f.hom.hom (1 : k), ?_⟩
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact key _

/-- The category of finite-dimensional vector spaces is rigid: the right duals of Mathlib,
and left duals obtained from them through the symmetric braiding. -/
theorem fgModuleCat_nonempty_rigidCategory : Nonempty (RigidCategory (FGModuleCat.{u} k)) :=
  ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

end Tensor

end TensorCat
