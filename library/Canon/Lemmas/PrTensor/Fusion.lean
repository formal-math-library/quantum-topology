/-
Lemmas on simple vector spaces, direct sums of simple objects, and the categories of vector
spaces over a field and of modules over a commutative algebra as cp-rigid tensor categories.
-/
import Canon.PrTensor.Basic
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.SemisimpleRing
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Fusion categories in the presentable setting: supporting lemmas

## Vector spaces

The category of vector spaces over a field `k` is a cp-rigid tensor category. Its simple
objects are the one-dimensional spaces, all isomorphic to `k`; a finite coproduct of
finite-dimensional spaces is finite-dimensional; no finite list of spaces contains every
space up to isomorphism.

## Abelian groups

The group of integers is not a coproduct of simple abelian groups.

## Coproducts of simple objects

In a linear category over a field, a coproduct of simple objects whose endomorphisms are the
scalars is simple.

## Modules over a commutative algebra and over an extension field

Modules over a commutative algebra `R` over a field `k`, with the tensor product over `R`,
form a cp-rigid tensor category in the presentable setting over `k`. The field of rational
functions is not finite-dimensional over `k`.

## Local rings, dual numbers, products

Over a commutative local ring every simple module is isomorphic to the residue field. The dual
numbers over a field are finite-dimensional, and the diagonal of a field in its square is not
a bijection.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-! ### Vector spaces -/

section VectSimple

variable (k : Type u) [Field k]

/-- Vector spaces form a cp-rigid tensor category. -/
theorem isCpRigid_moduleCat : PrTensor.IsCpRigid k (ModuleCat.{u} k) where
  locallyPresentable := isLocallyPresentable_moduleCat k
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft := preservesColimits_tensorLeft_moduleCat k
  preservesColimits_tensorRight := preservesColimits_tensorRight_moduleCat k
  hasEnoughCompactProjectives :=
    ⟨inferInstance, PUnit.{u + 1}, fun _ => ModuleCat.of k k,
      fun _ => preservesColimits_linearCoyoneda_of_finite k (ModuleCat.of k k),
      colimitsClosure_ofObj_unit_eq_top k⟩
  hasRightDual_of_isCompactProjective V hV := by
    have := finite_of_preservesColimits_linearCoyoneda k V hV
    exact nonempty_hasRightDual_of_finite k V
  hasLeftDual_of_isCompactProjective V hV := by
    have := finite_of_preservesColimits_linearCoyoneda k V hV
    exact nonempty_hasLeftDual_of_finite k V

/-- The ground field is a simple object of the category of vector spaces. -/
theorem simple_moduleCat_unit : Simple (ModuleCat.of k k) :=
  simple_of_finrank_eq_one (k := k) (Module.finrank_self k)

/-- A simple object of the category of vector spaces is one-dimensional. -/
theorem finrank_eq_one_of_simple (V : ModuleCat.{u} k) [Simple V] : Module.finrank k V = 1 :=
  isSimpleModule_iff_finrank_eq_one.1 inferInstance

/-- A simple object of the category of vector spaces is finite-dimensional. -/
theorem finite_of_simple (V : ModuleCat.{u} k) [Simple V] : Module.Finite k V :=
  Module.finite_of_finrank_eq_succ (finrank_eq_one_of_simple k V)

/-- Every simple object of the category of vector spaces is isomorphic to the ground
field. -/
theorem nonempty_iso_unit_of_simple (V : ModuleCat.{u} k) [Simple V] :
    Nonempty (V ≅ ModuleCat.of k k) := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one (finrank_eq_one_of_simple k V)
  exact ⟨e.symm.toModuleIso⟩

/-- A finite coproduct of finite-dimensional vector spaces is finite-dimensional. -/
theorem finite_of_isColimit_cofan_fin {n : ℕ} (S : Fin n → ModuleCat.{u} k)
    [∀ i, Module.Finite k (S i)] (c : Cofan S) (hc : IsColimit c) : Module.Finite k c.pt := by
  have htop := iSup_range_ι_eq_top c hc
  have hle : (⊤ : Submodule k c.pt) ≤ ⨆ i : Fin n, LinearMap.range (c.inj i).hom := by
    rw [← htop]
    exact iSup_le (fun j => le_iSup (fun i : Fin n => LinearMap.range (c.inj i).hom) j.as)
  have hfin : ∀ i : Fin n, Module.Finite k (LinearMap.range (c.inj i).hom) := fun i =>
    Module.Finite.range (c.inj i).hom
  have : Module.Finite k (⨆ i : Fin n, LinearMap.range (c.inj i).hom : Submodule k c.pt) :=
    Submodule.finite_iSup _
  rw [top_unique hle] at this
  exact Module.Finite.equiv (Submodule.topEquiv : _ ≃ₗ[k] c.pt)

/-- No finite list of vector spaces contains an isomorphic copy of every vector space: the
spaces `kᵐ` are pairwise non-isomorphic. -/
theorem not_exists_fin_forall_iso :
    ¬ ∃ (n : ℕ) (S : Fin n → ModuleCat.{u} k),
      ∀ X : ModuleCat.{u} k, ∃ i, Nonempty (X ≅ S i) := by
  rintro ⟨n, S, h⟩
  choose g hg using fun m : ℕ => h (ModuleCat.of k (Fin m → k))
  have hinj : Function.Injective g := by
    intro m m' hmm
    obtain ⟨e⟩ := hg m
    obtain ⟨e'⟩ := hg m'
    have e'' : (Fin m → k) ≃ₗ[k] (Fin m' → k) :=
      (e ≪≫ eqToIso (by rw [hmm]) ≪≫ e'.symm).toLinearEquiv
    simpa using e''.finrank_eq
  exact not_injective_infinite_finite g hinj

/-- The endomorphisms of the ground field, the unit object of the category of vector
spaces, form a finite-dimensional space. -/
theorem finite_end_unit_moduleCat : Module.Finite k (End (𝟙_ (ModuleCat.{u} k))) :=
  (finite_end_unit_iff k k).2 inferInstance

/-- The endomorphisms of the ground field, the unit object of the category of vector
spaces, are the scalars. -/
theorem bijective_algebraMap_end_unit_moduleCat :
    Function.Bijective (algebraMap k (End (𝟙_ (ModuleCat.{u} k)))) :=
  (bijective_algebraMap_end_unit_iff k k).2 Function.bijective_id

end VectSimple

/-! ### Abelian groups -/

section IntModules

/-- The abelian group of integers is not a coproduct of simple abelian groups: a summand
would be a simple group that embeds in the integers. -/
theorem not_exists_cofan_simple_int :
    ¬ ∃ (ι : Type) (S : ι → ModuleCat.{0} ℤ) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (ModuleCat.of ℤ ℤ ≅ c.pt) := by
  classical
  rintro ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h0 : (𝟙 c.pt : c.pt ⟶ c.pt) = 0 := hc.hom_ext (fun j => isEmptyElim j.as)
    have h1 : (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := by
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0]
      simp
    have := congrArg (fun f => f.hom (1 : ℤ)) h1
    simp at this
  · have := hS i
    let r : c.pt ⟶ S i :=
      Cofan.IsColimit.desc hc (fun j => if h : j = i then eqToHom (by rw [h]) else 0)
    have hr : c.inj i ≫ r = 𝟙 (S i) := by
      rw [Cofan.IsColimit.fac hc]
      simp
    let f : S i →ₗ[ℤ] (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ) := (c.inj i ≫ e.inv).hom
    have hf : Function.Injective f := by
      intro x y hxy
      have h2 : ∀ z, r.hom (e.hom.hom (f z)) = z := by
        intro z
        have h3 : (c.inj i ≫ e.inv) ≫ e.hom ≫ r = 𝟙 (S i) := by simp [hr]
        exact congrArg (fun g => g.hom z) h3
      rw [← h2 x, ← h2 y, hxy]
    have hsimple : IsSimpleModule ℤ (S i) := inferInstance
    have : Nontrivial (S i) := IsSimpleModule.nontrivial ℤ (S i)
    obtain ⟨x, hx⟩ := exists_ne (0 : S i)
    have hzero : ∀ n : ℤ, f x = n → n = 0 → False := fun n h1 h2 =>
      hx (hf (by rw [h1, h2, map_zero]))
    have hdouble : ∀ n : ℤ, n + n = 0 → n = 0 := fun n h => by omega
    rcases eq_bot_or_eq_top (Submodule.span ℤ {x + x}) with hbot | htop
    · rw [Submodule.span_singleton_eq_bot] at hbot
      have h4 : f (x + x) = 0 := by rw [hbot, map_zero]
      rw [map_add] at h4
      exact hzero (f x) rfl (hdouble _ h4)
    · have hmem : x ∈ Submodule.span ℤ {x + x} := by rw [htop]; trivial
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
      have h4 := congrArg f ha
      rw [LinearMap.map_smul, map_add] at h4
      have hodd : ∀ n : ℤ, a * (n + n) = n → n = 0 := fun n h => by
        have h6 : n * (2 * a - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h6 with h | h
        · exact h
        · omega
      exact hzero (f x) rfl (hodd _ h4)

end IntModules

/-! ### Coproducts of simple objects -/

section SimpleCoproduct

/-- In a linear category over a field, a coproduct of simple objects whose endomorphisms are
the scalars is simple: the projection onto one summand is a scalar, hence the identity, so
there is only one summand. -/
theorem simple_of_bijective_algebraMap_end (k : Type*) [Field k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] {ι : Type*} {S : ι → C} (c : Cofan S) (hc : IsColimit c)
    (hS : ∀ i, Simple (S i)) (h : Function.Bijective (algebraMap k (End c.pt))) :
    Simple c.pt := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exfalso
    have h0 : (𝟙 c.pt : c.pt ⟶ c.pt) = 0 := hc.hom_ext (fun j => isEmptyElim j.as)
    have h1 : algebraMap k (End c.pt) 1 = algebraMap k (End c.pt) 0 := by
      rw [map_one, map_zero]
      exact h0
    exact one_ne_zero (h.1 h1)
  · have hne : ∀ i, c.inj i ≠ 0 := by
      intro i hi
      have := hS i
      let r : c.pt ⟶ S i :=
        Cofan.IsColimit.desc hc (fun j => if hj : j = i then eqToHom (by rw [hj]) else 0)
      have hr : c.inj i ≫ r = 𝟙 (S i) := by
        rw [Cofan.IsColimit.fac hc]
        simp
      rw [hi, zero_comp] at hr
      exact id_nonzero (S i) hr.symm
    let e : c.pt ⟶ c.pt := Cofan.IsColimit.desc hc (fun j => if j = i₀ then c.inj j else 0)
    have he : ∀ j, c.inj j ≫ e = if j = i₀ then c.inj j else 0 := fun j =>
      Cofan.IsColimit.fac hc _ j
    obtain ⟨a, ha⟩ := h.2 e
    have ha' : a • 𝟙 c.pt = e := by
      rw [← ha, Algebra.algebraMap_eq_smul_one]
      rfl
    have ha1 : a = 1 := by
      have h2 : c.inj i₀ ≫ (a • 𝟙 c.pt) = c.inj i₀ := by
        rw [ha', he, if_pos rfl]
      rw [Linear.comp_smul, Category.comp_id] at h2
      by_contra hne1
      have h3 : (a - 1) • c.inj i₀ = 0 := by rw [sub_smul, h2, one_smul, sub_self]
      exact hne i₀ ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne1))
    have hid : e = 𝟙 c.pt := by rw [← ha', ha1, one_smul]
    have hι : ∀ j, j = i₀ := by
      intro j
      by_contra hj
      have h2 := he j
      rw [if_neg hj, hid, Category.comp_id] at h2
      exact hne j h2
    have := hS i₀
    let r : c.pt ⟶ S i₀ := Cofan.IsColimit.desc hc (fun j => eqToHom (by rw [hι j]))
    have hr : c.inj i₀ ≫ r = 𝟙 (S i₀) := by
      rw [Cofan.IsColimit.fac hc]
      simp
    have hr' : r ≫ c.inj i₀ = 𝟙 c.pt := by
      refine Cofan.IsColimit.hom_ext hc _ _ (fun j => ?_)
      obtain rfl := hι j
      rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
    exact Simple.of_iso (Iso.mk r (c.inj i₀) hr' hr)

/-- If the endomorphisms of an object of a linear category are the scalars, the same holds
for every isomorphic object. -/
theorem bijective_algebraMap_end_of_iso (k : Type*) [Field k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] {X Y : C} (e : X ≅ Y)
    (h : Function.Bijective (algebraMap k (End X))) :
    Function.Bijective (algebraMap k (End Y)) := by
  have key : ∀ a : k,
      (algebraMap k (End Y) a : Y ⟶ Y) = e.inv ≫ (algebraMap k (End X) a) ≫ e.hom := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change a • 𝟙 Y = e.inv ≫ (a • 𝟙 X) ≫ e.hom
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  constructor
  · intro a b hab
    apply h.1
    have h1 : e.inv ≫ (algebraMap k (End X) a) ≫ e.hom =
        e.inv ≫ (algebraMap k (End X) b) ≫ e.hom := by
      rw [← key a, ← key b]
      exact hab
    have h2 := congrArg (fun f => e.hom ≫ f ≫ e.inv) h1
    simpa using h2
  · intro g
    obtain ⟨a, ha⟩ := h.2 (e.hom ≫ g ≫ e.inv)
    refine ⟨a, ?_⟩
    rw [key a, ha]
    simp

end SimpleCoproduct

/-! ### Modules over a commutative algebra and over an extension field -/

section CommAlgebra

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- Modules over a commutative `k`-algebra `R`, with the tensor product over `R`, form a
tensor category in the presentable setting over `k`. -/
theorem isPrTensor_moduleCat_algebra : PrTensor.IsPrTensor k (ModuleCat.{u} R) where
  locallyPresentable := isLocallyPresentable_moduleCat_algebra k R
  monoidalPreadditiveB := inferInstance
  monoidalLinear := monoidalLinear_moduleCat_algebra k R
  preservesColimits_tensorLeft := preservesColimits_tensorLeft_moduleCat_commRing
  preservesColimits_tensorRight := preservesColimits_tensorRight_moduleCat_commRing

/-- Modules over a commutative `k`-algebra `R`, with the tensor product over `R`, form a
cp-rigid tensor category over `k`: the compact projective objects are finitely generated
projective modules, which have duals. -/
theorem isCpRigid_moduleCat_algebra : PrTensor.IsCpRigid k (ModuleCat.{u} R) :=
  { isPrTensor_moduleCat_algebra k R with
    hasEnoughCompactProjectives :=
      ⟨inferInstance, PUnit.{u + 1}, fun _ => ModuleCat.of R R,
        fun _ => preservesColimits_linearCoyoneda_regular k R,
        colimitsClosure_ofObj_regular_eq_top R⟩
    hasRightDual_of_isCompactProjective :=
      nonempty_hasRightDual_of_preservesColimits_linearCoyoneda_algebra k
    hasLeftDual_of_isCompactProjective :=
      nonempty_hasLeftDual_of_preservesColimits_linearCoyoneda_algebra k }

end CommAlgebra

section FieldExtension

variable (k : Type u) [Field k]

/-- The field of rational functions over `k` is not finite-dimensional over `k`: it contains
the polynomials. -/
theorem not_finite_ratFunc : ¬ Module.Finite k (RatFunc k) := by
  intro h
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap :=
    IsFractionRing.injective (Polynomial k) (RatFunc k)
  exact Polynomial.not_finite (Module.Finite.of_injective _ hinj)

end FieldExtension

/-! ### Local rings, dual numbers, products -/

/-- Over a commutative local ring, every simple module is isomorphic to the residue field. -/
theorem exists_fin_simple_of_isLocalRing (R : Type u) [CommRing R] [IsLocalRing R] :
    ∃ (n : ℕ) (S : Fin n → ModuleCat.{u} R),
      (∀ i, Simple (S i)) ∧ ∀ X : ModuleCat.{u} R, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  have hs : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
    isSimpleModule_iff_quot_maximal.2 ⟨_, IsLocalRing.maximalIdeal.isMaximal R,
      ⟨LinearEquiv.refl R _⟩⟩
  refine ⟨1, fun _ => ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R),
    fun _ => simple_of_isSimpleModule, fun X hX => ⟨0, ?_⟩⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (simple_iff_isSimpleModule.1 hX)
  obtain rfl := IsLocalRing.eq_maximalIdeal hI
  exact ⟨e.toModuleIso⟩

/-- The dual numbers over a field `k` are finite-dimensional over `k`. -/
theorem finite_dualNumber (k : Type u) [Field k] : Module.Finite k (DualNumber k) :=
  inferInstanceAs (Module.Finite k (k × k))

/-- The diagonal map from a field `k` to `k × k` is not a bijection. -/
theorem not_bijective_algebraMap_prod (k : Type u) [Field k] :
    ¬ Function.Bijective (algebraMap k (k × k)) := by
  intro h
  obtain ⟨a, ha⟩ := h.2 ((1 : k), (0 : k))
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg Prod.snd ha
  simp at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

end PrTensorLemmas
