/-
Finite-dimensional modules over a polynomial ring on which the variable acts nilpotently.
-/
import Canon.Lemmas.TensorCat.ModuleSubcategory
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Finite-dimensional modules with a nilpotent endomorphism

For a field `k`, the modules over `k[X]` that are finite dimensional over `k` and on which
`X` acts nilpotently form a full subcategory of all modules that is closed under submodules,
quotients and finite products, hence an abelian category
(`TensorCat.ModuleSub.nilpotent_abelian`). Its morphism spaces are finite dimensional, its
objects have finite length, and the line `k[X] / (X)` is its only simple object up to
isomorphism (`TensorCat.ModuleSub.nilpotent_finite_simples`). But it does not have enough
projectives (`TensorCat.ModuleSub.nilpotent_not_enoughProjectives`): a projective object
mapping onto the line would map onto `k[X] / (X ^ n)` for every `n`, although some power of
`X` kills it.

Everything is stated over Mathlib alone.
-/

universe u

open CategoryTheory CategoryTheory.Limits Polynomial

namespace TensorCat.ModuleSub

open ModuleCat

variable (k : Type u) [Field k]

/-- The property of modules over the polynomial ring `k[X]` of being finite dimensional over
`k` with `X` acting nilpotently. -/
def nilpotent : ObjectProperty (ModuleCat.{u} k[X]) :=
  fun M => Module.Finite k M ∧ ∃ n : ℕ, ∀ m : M, (X ^ n : k[X]) • m = 0

variable {k}

/-- The property passes to the source of an injective linear map. -/
theorem nilpotent_of_injective {M N : ModuleCat.{u} k[X]} (f : M →ₗ[k[X]] N)
    (hf : Function.Injective f) (hN : nilpotent k N) : nilpotent k M := by
  obtain ⟨hfin, n, hn⟩ := hN
  refine ⟨Module.Finite.of_injective (f.restrictScalars k) hf, n, fun m => hf ?_⟩
  rw [map_smul, hn, map_zero]

/-- The property passes to the target of a surjective linear map. -/
theorem nilpotent_of_surjective {M N : ModuleCat.{u} k[X]} (f : M →ₗ[k[X]] N)
    (hf : Function.Surjective f) (hM : nilpotent k M) : nilpotent k N := by
  obtain ⟨hfin, n, hn⟩ := hM
  refine ⟨Module.Finite.of_surjective (f.restrictScalars k) hf, n, fun y => ?_⟩
  obtain ⟨m, rfl⟩ := hf y
  rw [← map_smul, hn, map_zero]

variable (k)

theorem nilpotent_isSubquotientClosed : IsSubquotientClosed (nilpotent k) where
  zero := ⟨inferInstanceAs (Module.Finite k PUnit), 0, fun _ => Subsingleton.elim _ _⟩
  sub := fun _ hM N =>
    nilpotent_of_injective (M := ModuleCat.of k[X] N) N.subtype N.subtype_injective hM
  quot := fun M hM N =>
    nilpotent_of_surjective (N := ModuleCat.of k[X] (M ⧸ N)) N.mkQ N.mkQ_surjective hM

instance nilpotent_isClosedUnderSubobjects : (nilpotent k).IsClosedUnderSubobjects where
  prop_of_mono f _ hY :=
    nilpotent_of_injective f.hom ((ModuleCat.mono_iff_injective f).1 inferInstance) hY

instance nilpotent_isClosedUnderQuotients : (nilpotent k).IsClosedUnderQuotients where
  prop_of_epi f _ hX :=
    nilpotent_of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 inferInstance) hX

instance nilpotent_containsZero : (nilpotent k).ContainsZero where
  exists_zero := ⟨ModuleCat.of k[X] PUnit, ModuleCat.isZero_of_subsingleton _,
    (nilpotent_isSubquotientClosed k).zero⟩

variable {k} in
/-- The property passes to the product of two modules. -/
theorem nilpotent_prod {M N : ModuleCat.{u} k[X]} (hM : nilpotent k M) (hN : nilpotent k N) :
    nilpotent k (ModuleCat.of k[X] (M × N)) := by
  obtain ⟨hfM, a, ha⟩ := hM
  obtain ⟨hfN, b, hb⟩ := hN
  refine ⟨inferInstanceAs (Module.Finite k (M × N)), a + b, fun m => ?_⟩
  refine Prod.ext ?_ ?_
  · change (X ^ (a + b) : k[X]) • m.1 = 0
    rw [pow_add, mul_comm, mul_smul, ha, smul_zero]
  · change (X ^ (a + b) : k[X]) • m.2 = 0
    rw [pow_add, mul_smul, hb, smul_zero]

instance nilpotent_isClosedUnderBinaryProducts : (nilpotent k).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro Y ⟨h⟩
    let A := h.diag.obj ⟨WalkingPair.left⟩
    let B := h.diag.obj ⟨WalkingPair.right⟩
    let φ : Y →ₗ[k[X]] (A × B) :=
      LinearMap.prod (h.π.app ⟨WalkingPair.left⟩).hom (h.π.app ⟨WalkingPair.right⟩).hom
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      have hy1 : (h.π.app ⟨WalkingPair.left⟩).hom y = 0 := congrArg Prod.fst hy
      have hy2 : (h.π.app ⟨WalkingPair.right⟩).hom y = 0 := congrArg Prod.snd hy
      let g : ModuleCat.of k[X] k[X] ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton k[X] Y y)
      have hg : g = 0 := by
        refine h.isLimit.hom_ext fun j => ?_
        rcases j with ⟨_ | _⟩
        · apply ModuleCat.hom_ext
          refine LinearMap.ext_ring ?_
          simpa [g] using hy1
        · apply ModuleCat.hom_ext
          refine LinearMap.ext_ring ?_
          simpa [g] using hy2
      have := congrArg (fun t : ModuleCat.of k[X] k[X] ⟶ Y => t.hom 1) hg
      simpa [g] using this
    exact nilpotent_of_injective (N := ModuleCat.of k[X] (A × B)) φ hφ
      (nilpotent_prod (h.prop_diag_obj _) (h.prop_diag_obj _))

instance nilpotent_isClosedUnderFiniteProducts : (nilpotent k).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The finite-dimensional modules over `k[X]` on which `X` acts nilpotently form an abelian
category, with the additive structure that they have as a full subcategory of all modules. -/
theorem nilpotent_abelian :
    ∃ a : Abelian (nilpotent k).FullSubcategory,
      a.toPreadditive = (inferInstance : Preadditive (nilpotent k).FullSubcategory) :=
  ⟨inferInstance, rfl⟩

/-- Morphism spaces between finite-dimensional modules are finite dimensional. -/
theorem nilpotent_finite_hom (X Y : (nilpotent k).FullSubcategory) :
    Module.Finite k (X ⟶ Y) := by
  have := X.property.1
  have := Y.property.1
  exact finite_hom k X Y

/-- A module over `k[X]` that is finite dimensional over `k` has finite length. -/
theorem nilpotent_isFiniteLength (X : (nilpotent k).FullSubcategory) :
    IsFiniteLength k[X] X.obj := by
  have := X.property.1
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

variable {k} in
/-- A quotient of `k[X]` on which `X ^ n` acts by zero is finite dimensional over `k`: it is
spanned by the images of the polynomials of degree less than `n`. -/
theorem finite_of_surjective_of_pow {M : ModuleCat.{u} k[X]} (g : k[X] →ₗ[k[X]] M)
    (hg : Function.Surjective g) (n : ℕ) (hn : g (X ^ n) = 0) : Module.Finite k M := by
  let f : degreeLT k n →ₗ[k] M := (g.restrictScalars k) ∘ₗ (degreeLT k n).subtype
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨q, rfl⟩ := hg y
    refine ⟨⟨q %ₘ X ^ n, ?_⟩, ?_⟩
    · rw [mem_degreeLT]
      exact (degree_modByMonic_lt q (monic_X_pow n)).trans_le (by rw [degree_X_pow])
    · change g (q %ₘ X ^ n) = g q
      conv_rhs => rw [← modByMonic_add_div q (X ^ n)]
      rw [map_add, mul_comm, ← smul_eq_mul, map_smul, hn, smul_zero, add_zero]
  have : Module.Finite k (degreeLT k n) := Module.Finite.equiv (degreeLTEquiv k n).symm
  exact Module.Finite.of_surjective f hf

/-- The module `k[X] / (X ^ n)` is finite dimensional over `k`, and `X ^ n` acts on it by
zero. -/
theorem nilpotent_quotient (n : ℕ) :
    nilpotent k (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X]) ^ n})) := by
  have h0 : (Ideal.span {(X : k[X]) ^ n}).mkQ (X ^ n) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self _
  refine ⟨finite_of_surjective_of_pow (M := ModuleCat.of k[X] _)
    (Ideal.span {(X : k[X]) ^ n}).mkQ (Submodule.mkQ_surjective _) n h0, n, fun m => ?_⟩
  obtain ⟨q, rfl⟩ := (Ideal.span {(X : k[X]) ^ n}).mkQ_surjective m
  rw [← map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul, h0, smul_zero]

/-- The module `k[X] / (X ^ n)`, as an object of the category of finite-dimensional modules on
which `X` acts nilpotently. -/
noncomputable def nilpotentQuotient (n : ℕ) : (nilpotent k).FullSubcategory :=
  ⟨ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}), nilpotent_quotient k n⟩

/-- The module `k[X] / (X)`, the line on which `X` acts by zero, is a simple object. -/
theorem nilpotentQuotient_one_simple : Simple (nilpotentQuotient k 1) := by
  have hmax : IsCoatom (Ideal.span {(X : k[X]) ^ 1}) := by
    rw [pow_one]
    exact Ideal.isMaximal_def.1 (PrincipalIdealRing.isMaximal_of_irreducible irreducible_X)
  have : IsSimpleModule k[X] (nilpotentQuotient k 1).obj := isSimpleModule_iff_isCoatom.2 hmax
  exact simple_of_isSimpleModule (nilpotent_isSubquotientClosed k) _

/-- On a simple module on which `X` acts nilpotently, `X` acts by zero. -/
theorem X_smul_eq_zero_of_simple (T : (nilpotent k).FullSubcategory) [Simple T] (t : T.obj) :
    (X : k[X]) • t = 0 := by
  have hs : IsSimpleModule k[X] T.obj := isSimpleModule_of_simple (nilpotent_isSubquotientClosed k) T
  obtain ⟨n, hn⟩ := T.property.2
  let φ : T.obj →ₗ[k[X]] T.obj := (X : k[X]) • LinearMap.id
  rcases LinearMap.injective_or_eq_zero φ with h | h
  · exfalso
    have hpow : ∀ (j : ℕ) (x : T.obj), (φ ^ j) x = (X ^ j : k[X]) • x := by
      intro j
      induction j with
      | zero => intro x; simp
      | succ j ih =>
        intro x
        rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_smul]
        rfl
    have hinj : Function.Injective (φ ^ n) := by
      rw [Module.End.coe_pow]
      exact Function.Injective.iterate h n
    have := IsSimpleModule.nontrivial k[X] T.obj
    obtain ⟨x, hx⟩ := exists_ne (0 : T.obj)
    exact hx (hinj (by rw [hpow, hn, map_zero]))
  · exact LinearMap.congr_fun h t

/-- Every simple finite-dimensional module on which `X` acts nilpotently is isomorphic to
the line `k[X] / (X)`. -/
theorem nilpotent_simple_iso (T : (nilpotent k).FullSubcategory) [Simple T] :
    Nonempty (T ≅ nilpotentQuotient k 1) := by
  have hs : IsSimpleModule k[X] T.obj := isSimpleModule_of_simple (nilpotent_isSubquotientClosed k) T
  have := IsSimpleModule.nontrivial k[X] T.obj
  obtain ⟨t, ht⟩ := exists_ne (0 : T.obj)
  let g : (k[X] ⧸ Ideal.span {(X : k[X]) ^ 1}) →ₗ[k[X]] T.obj :=
    Submodule.liftQ _ (LinearMap.toSpanSingleton k[X] T.obj t) (by
      intro p hp
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hp
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, pow_one, mul_comm, mul_smul,
        X_smul_eq_zero_of_simple, smul_zero])
  let f : nilpotentQuotient k 1 ⟶ T := ObjectProperty.homMk (ModuleCat.ofHom g)
  have hf : f ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun ((hom_eq_zero_iff f).1 h0)
      ((Ideal.span {(X : k[X]) ^ 1}).mkQ 1)
    have h2 : g ((Ideal.span {(X : k[X]) ^ 1}).mkQ 1) = t :=
      (Submodule.liftQ_apply _ _ _).trans (one_smul _ t)
    exact ht (h2.symm.trans h1)
  have := nilpotentQuotient_one_simple k
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

/-- Up to isomorphism, the line `k[X] / (X)` is the only simple object of the category of
finite-dimensional modules on which `X` acts nilpotently. -/
theorem nilpotent_finite_simples :
    ∃ (n : ℕ) (S : Fin n → (nilpotent k).FullSubcategory),
      (∀ i, Simple (S i)) ∧ ∀ T : (nilpotent k).FullSubcategory, Simple T →
        ∃ i, Nonempty (T ≅ S i) :=
  ⟨1, fun _ => nilpotentQuotient k 1, fun _ => nilpotentQuotient_one_simple k,
    fun T _ => ⟨0, nilpotent_simple_iso k T⟩⟩

/-- The line `k[X] / (X)` is not a quotient of a projective object: a morphism onto it from
an object on which `X ^ n` acts by zero does not lift to `k[X] / (X ^ (n + 1))`, because a
lift of a generator of the line would be a generator there, which `X ^ n` does not kill. -/
theorem nilpotent_not_projective_epi (P : (nilpotent k).FullSubcategory) [Projective P]
    (π : P ⟶ nilpotentQuotient k 1) [Epi π] : False := by
  have hP := nilpotent_isSubquotientClosed k
  obtain ⟨n, hn⟩ := P.property.2
  have hle : Ideal.span {(X : k[X]) ^ (n + 1)} ≤ Ideal.span {(X : k[X]) ^ 1} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow X (Nat.succ_le_succ (Nat.zero_le n))
  let ε : nilpotentQuotient k (n + 1) ⟶ nilpotentQuotient k 1 :=
    ObjectProperty.homMk (ModuleCat.ofHom (Submodule.factor hle))
  have hε : Epi ε := (epi_iff_surjective hP ε).2 (Submodule.factor_surjective hle)
  let g : P.obj →ₗ[k[X]] (k[X] ⧸ Ideal.span {(X : k[X]) ^ (n + 1)}) :=
    (Projective.factorThru π ε).hom.hom
  have hg : ∀ x : P.obj, Submodule.factor hle (g x) = π.hom.hom x := fun x =>
    congrArg (fun t : P ⟶ nilpotentQuotient k 1 => t.hom.hom x) (Projective.factorThru_comp π ε)
  obtain ⟨x, hx⟩ := (epi_iff_surjective hP π).1 inferInstance
    ((Ideal.span {(X : k[X]) ^ 1}).mkQ 1)
  obtain ⟨q, hq⟩ := (Ideal.span {(X : k[X]) ^ (n + 1)}).mkQ_surjective (g x)
  have h1 : (X : k[X]) ∣ q - 1 := by
    have h := hg x
    rw [← hq, Submodule.factor_mk, hx] at h
    have h' : q - 1 ∈ Ideal.span {(X : k[X]) ^ 1} :=
      (Submodule.Quotient.eq _).1 h
    rw [pow_one] at h'
    exact Ideal.mem_span_singleton.1 h'
  have h2 : (X : k[X]) ∣ q := by
    have h : (X ^ n : k[X]) • g x = 0 := by rw [← map_smul, hn, map_zero]
    rw [← hq, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      Ideal.mem_span_singleton, pow_succ] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero)).1 h
  have h3 : (X : k[X]) ∣ 1 := by
    have := dvd_sub h2 h1
    rwa [sub_sub_cancel] at this
  exact not_isUnit_X (isUnit_of_dvd_one h3)

/-- The category of finite-dimensional modules over `k[X]` on which `X` acts nilpotently does
not have enough projectives. -/
theorem nilpotent_not_enoughProjectives :
    ¬ EnoughProjectives (nilpotent k).FullSubcategory := by
  intro h
  obtain ⟨pr⟩ := h.presentation (nilpotentQuotient k 1)
  exact nilpotent_not_projective_epi k pr.p pr.f

end TensorCat.ModuleSub
