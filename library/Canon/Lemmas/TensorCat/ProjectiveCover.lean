/-
Projective covers in linear categories with finite-dimensional morphism spaces.
-/
import Canon.Lemmas.TensorCat.JordanHolder
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Projective covers

Let `C` be a category that is linear over a field `k`, with finite-dimensional morphism
spaces, in which idempotents split (for instance an abelian category). A projective cover of
an object `X` is an epimorphism `p : P ⟶ X` from a projective object that is essential: a
morphism `q` to `P` is an epimorphism as soon as `q ≫ p` is one. Everything is in Mathlib's
terms; no notion is defined here.

## Main results

* `TensorCat.exists_projectiveCover`: every quotient of a projective object has a projective
  cover. The cover is a projective object mapping onto `X` whose endomorphism algebra has the
  least possible dimension.
* `TensorCat.exists_epi_fac_of_essential`, `TensorCat.essential_of_exists_epi_fac`: for an
  epimorphism `p : P ⟶ X` from a projective object, being essential is the same as the
  property that every epimorphism `g : Q ⟶ X` from a projective object is `h ≫ p` for an
  epimorphism `h : Q ⟶ P`.
* `TensorCat.exists_iso_of_projectiveCover`: two projective covers of an object are
  isomorphic, by an isomorphism that commutes with the covering maps.
* `TensorCat.enoughProjectives_iff_forall_simple_exists_projectiveCover`: if moreover `C` is
  abelian and every object has a Jordan–Hölder series, then `C` has enough projectives if and
  only if every simple object has a projective cover.
* `TensorCat.isIso_of_epi_of_finite_end`, `TensorCat.isIso_of_mono_of_finite_end`: an
  epimorphism or a monomorphism from an object to itself is an isomorphism.

The tool is the Fitting decomposition of an endomorphism `u` of an object `P`
(`TensorCat.exists_idempotent_of_finite_end`): an idempotent `e` of `P`, a polynomial in
`u`, such that a power of `u` vanishes on the image of `e` and `u` is invertible on the image
of `𝟙 P - e`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section Algebra

open Polynomial

/-- **Fitting decomposition of an algebraic element.** Let `u` be an element of an algebra
over a field `k` that is a root of a nonzero polynomial over `k`. Then there is an idempotent
`e` commuting with `u` such that a power of `u` is killed by `e`, while `1 - e = w * u` for
an element `w` commuting with `u`. Write the minimal polynomial of `u` as `X ^ a * q` with
`q` prime to `X`; then `e` is the value at `u` of a multiple of `q` that is congruent to `1`
modulo `X ^ (a + 1)`. -/
theorem exists_idempotent_of_isIntegral {k A : Type*} [Field k] [Ring A] [Algebra k A] (u : A)
    (hu : IsIntegral k u) :
    ∃ (e w : A) (n : ℕ), e * e = e ∧ Commute e u ∧ e * u ^ n = 0 ∧ Commute w u ∧
      1 - e = w * u := by
  have hm : minpoly k u ≠ 0 := minpoly.ne_zero hu
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k u) hm 0
  rw [C_0, sub_zero] at hq hdvd
  set a := (minpoly k u).rootMultiplicity 0 with ha
  have hcop : IsCoprime (X ^ (a + 1) : k[X]) q :=
    ((irreducible_X (R := k)).coprime_iff_not_dvd.2 hdvd).pow_left
  obtain ⟨s, t, hst⟩ := hcop
  have hcomm : ∀ f : k[X], Commute (aeval u f) u := fun f => by
    have h := (Commute.all f X).map (aeval u)
    rwa [aeval_X] at h
  have hzero : aeval u (X ^ a * q) = 0 := by rw [← hq, minpoly.aeval]
  have h2 : (1 : A) - aeval u (t * q) = aeval u (s * X ^ (a + 1)) := by
    have h := congrArg (aeval u) hst
    rw [map_add, map_one] at h
    rw [← h, add_sub_cancel_right]
  refine ⟨aeval u (t * q), aeval u (s * X ^ a), a, ?_, hcomm _, ?_, hcomm _, ?_⟩
  · have h1 : aeval u (t * q) * (1 - aeval u (t * q)) = 0 := by
      rw [h2, ← map_mul]
      have h3 : t * q * (s * X ^ (a + 1)) = t * s * X * (X ^ a * q) := by ring
      rw [h3, map_mul, hzero, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    exact h1.symm
  · have h3 : aeval u (t * q) * u ^ a = aeval u (t * (X ^ a * q)) := by
      rw [map_mul, map_mul, map_mul, map_pow, aeval_X]
      rw [mul_assoc, ((hcomm q).pow_right a).eq]
    rw [h3, map_mul, hzero, mul_zero]
  · rw [h2, pow_succ, ← mul_assoc, map_mul, aeval_X]

end Algebra

section Essential

variable {C : Type u} [Category.{v} C]

/-- An essential epimorphism `p : P ⟶ X` receives an epimorphism from every projective
object that maps onto `X`: if `g : Q ⟶ X` is an epimorphism and `Q` is projective, there is
an epimorphism `h : Q ⟶ P` with `h ≫ p = g`. -/
theorem exists_epi_fac_of_essential {X P : C} (p : P ⟶ X) [Epi p]
    (hp : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q) {Q : C} [Projective Q] (g : Q ⟶ X)
    [Epi g] : ∃ h : Q ⟶ P, Epi h ∧ h ≫ p = g :=
  ⟨Projective.factorThru g p,
    hp Q _ (by rw [Projective.factorThru_comp]; infer_instance),
    Projective.factorThru_comp g p⟩

end Essential

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- **Fitting decomposition of an endomorphism.** Let `u` be an endomorphism of an object
`P` whose endomorphisms form a finite-dimensional algebra. Then there are an idempotent
endomorphism `e` and an endomorphism `w` of `P`, commuting with `u`, with `𝟙 P - e = u ≫ w`,
such that `e ≫ p = 0` for every morphism `p` out of `P` with `u ≫ p = p`, and such that
`e = 0` if `u` is an epimorphism or a monomorphism. -/
theorem exists_idempotent_of_finite_end {P : C} [Module.Finite k (End P)] (u : P ⟶ P) :
    ∃ (e w : P ⟶ P), e ≫ e = e ∧ (∀ {X : C} (p : P ⟶ X), u ≫ p = p → e ≫ p = 0) ∧
      (Epi u → e = 0) ∧ (Mono u → e = 0) ∧ w ≫ u = u ≫ w ∧ 𝟙 P - e = u ≫ w := by
  obtain ⟨e, w, n, hee, hcomm, hen, hwcomm, h1⟩ :=
    exists_idempotent_of_isIntegral (k := k) (A := End P) u (IsIntegral.of_finite k _)
  let v : End P := u
  have hen' : v ^ n * e = 0 := by rw [← (hcomm.pow_right n).eq, hen]
  have h3 : e ≫ (v ^ n) = 0 := hen'
  have h4 : (v ^ n) ≫ e = 0 := hen
  refine ⟨e, w, hee, ?_, ?_, ?_, hwcomm.eq.symm, h1⟩
  · intro X p hp
    have hpow : ∀ m : ℕ, (v ^ m) ≫ p = p := by
      intro m
      induction m with
      | zero => exact Category.id_comp p
      | succ m ih =>
        rw [pow_succ, End.mul_def, Category.assoc, ih]
        exact hp
    rw [← hpow n, ← Category.assoc, h3, zero_comp]
  · intro hu
    have hpow : ∀ m : ℕ, Epi (v ^ m) := by
      intro m
      induction m with
      | zero => exact (inferInstance : Epi (𝟙 P))
      | succ m ih =>
        rw [pow_succ, End.mul_def]
        exact epi_comp (C := C) (X := P) (Y := P) (Z := P) u (v ^ m)
    have := hpow n
    rw [← cancel_epi (v ^ n), h4, comp_zero]
  · intro hu
    have hpow : ∀ m : ℕ, Mono (v ^ m) := by
      intro m
      induction m with
      | zero => exact (inferInstance : Mono (𝟙 P))
      | succ m ih =>
        rw [pow_succ, End.mul_def]
        exact mono_comp (C := C) (X := P) (Y := P) (Z := P) u (v ^ m)
    have := hpow n
    rw [← cancel_mono (v ^ n), h3, zero_comp]

/-- An epimorphism from an object to itself is an isomorphism when the endomorphisms of the
object form a finite-dimensional algebra. -/
theorem isIso_of_epi_of_finite_end {P : C} [Module.Finite k (End P)] (u : P ⟶ P) [Epi u] :
    IsIso u := by
  obtain ⟨e, w, -, -, he, -, hw, h1⟩ := exists_idempotent_of_finite_end k u
  rw [he inferInstance, sub_zero] at h1
  exact ⟨w, h1.symm, by rw [hw, ← h1]⟩

/-- A monomorphism from an object to itself is an isomorphism when the endomorphisms of the
object form a finite-dimensional algebra. -/
theorem isIso_of_mono_of_finite_end {P : C} [Module.Finite k (End P)] (u : P ⟶ P) [Mono u] :
    IsIso u := by
  obtain ⟨e, w, -, -, -, he, hw, h1⟩ := exists_idempotent_of_finite_end k u
  rw [he inferInstance, sub_zero] at h1
  exact ⟨w, h1.symm, by rw [hw, ← h1]⟩

/-- Let `p : P ⟶ X` be an epimorphism from a projective object whose endomorphism algebra has
the least dimension among the projective objects mapping onto `X`. Then every endomorphism
`u` of `P` with `u ≫ p = p` is an isomorphism. -/
theorem isIso_of_comp_eq_of_minimal [IsIdempotentComplete C]
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X P : C} (p : P ⟶ X) [Projective P] [Epi p]
    (hmin : ∀ (Q : C) (q : Q ⟶ X), Projective Q → Epi q →
      Module.finrank k (End P) ≤ Module.finrank k (End Q))
    (u : P ⟶ P) (hu : u ≫ p = p) : IsIso u := by
  have hP : Module.Finite k (End P) := hfin P P
  obtain ⟨e, w, hee, hep, -, -, hw, h1⟩ := exists_idempotent_of_finite_end k u
  have hidem : (𝟙 P - e) ≫ (𝟙 P - e) = 𝟙 P - e := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub, hee]
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split P (𝟙 P - e) hidem
  have hY : Projective Y := Retract.projective (Y := P) ⟨i, r, hir⟩
  have hrp : r ≫ i ≫ p = p := by
    rw [← Category.assoc, hri, Preadditive.sub_comp, hep p hu, sub_zero, Category.id_comp]
  have hip : Epi (i ≫ p) := epi_of_epi_fac hrp
  have hle := hmin Y (i ≫ p) hY hip
  have hY' : Module.Finite k (End Y) := hfin Y Y
  let φ : End Y →ₗ[k] End P := (Linear.leftComp k P r).comp (Linear.rightComp k Y i)
  have hφ : ∀ f : End Y, φ f = r ≫ f ≫ i := fun f => rfl
  have hinj : Function.Injective φ := by
    intro f g hfg
    have h2 : i ≫ (r ≫ f ≫ i) ≫ r = i ≫ (r ≫ g ≫ i) ≫ r := by
      rw [← hφ f, ← hφ g, hfg]
    simpa [reassoc_of% hir, hir] using h2
  have hle' := LinearMap.finrank_le_finrank_of_injective hinj
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle' hle)).1 hinj
  obtain ⟨f, hf⟩ := hsurj (𝟙 P)
  have he : e = 0 := by
    have h2 : (𝟙 P - e) ≫ 𝟙 P = 𝟙 P := by
      have h3 : (𝟙 P - e) ≫ (r ≫ f ≫ i) = r ≫ f ≫ i := by
        rw [← hri]
        simp [reassoc_of% hir]
      rw [← hφ f, hf] at h3
      exact h3
    rw [Category.comp_id] at h2
    exact sub_eq_self.1 h2
  rw [he, sub_zero] at h1
  exact ⟨w, h1.symm, by rw [hw, ← h1]⟩

/-- **Existence of projective covers.** In a `k`-linear category with finite-dimensional
morphism spaces in which idempotents split (an abelian category, say), every object `X`
that is a quotient of a projective object has a projective cover: an epimorphism `p : P ⟶ X`
from a projective object that is essential, that is, a morphism `q` to `P` is an epimorphism
as soon as `q ≫ p` is one. -/
theorem exists_projectiveCover [IsIdempotentComplete C]
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X : C}
    (hX : ∃ (Q : C) (q : Q ⟶ X), Projective Q ∧ Epi q) :
    ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := by
  classical
  have hex : ∃ n : ℕ, ∃ (Q : C) (q : Q ⟶ X), Projective Q ∧ Epi q ∧
      Module.finrank k (End Q) = n := by
    obtain ⟨Q, q, hQ, hq⟩ := hX
    exact ⟨_, Q, q, hQ, hq, rfl⟩
  obtain ⟨P, p, hP, hp, hn⟩ := Nat.find_spec hex
  have hmin : ∀ (Q : C) (q : Q ⟶ X), Projective Q → Epi q →
      Module.finrank k (End P) ≤ Module.finrank k (End Q) := by
    intro Q q hQ hq
    rw [hn]
    exact Nat.find_min' hex ⟨Q, q, hQ, hq, rfl⟩
  refine ⟨P, p, hP, hp, fun Q q hq => ?_⟩
  have hu : (Projective.factorThru p (q ≫ p) ≫ q) ≫ p = p := by
    rw [Category.assoc, Projective.factorThru_comp]
  have := isIso_of_comp_eq_of_minimal k hfin p hmin _ hu
  exact epi_of_epi (Projective.factorThru p (q ≫ p)) q

/-- **Uniqueness of projective covers.** Two projective covers of an object, each of which
receives an epimorphism from every projective object mapping onto the object, are isomorphic
by an isomorphism that commutes with the two covering maps. -/
theorem exists_iso_of_projectiveCover (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X P P' : C}
    (p : P ⟶ X) (p' : P' ⟶ X) [Projective P] [Projective P'] [Epi p] [Epi p']
    (hp : ∀ (Q : C) (g : Q ⟶ X), Projective Q → Epi g → ∃ h : Q ⟶ P, Epi h ∧ h ≫ p = g)
    (hp' : ∀ (Q : C) (g : Q ⟶ X), Projective Q → Epi g → ∃ h : Q ⟶ P', Epi h ∧ h ≫ p' = g) :
    ∃ e : P ≅ P', e.hom ≫ p' = p := by
  obtain ⟨h, hh, hhp⟩ := hp' P p inferInstance inferInstance
  obtain ⟨h', hh', hhp'⟩ := hp P' p' inferInstance inferInstance
  have hP : Module.Finite k (End P) := hfin P P
  have : Epi (h ≫ h') := epi_comp h h'
  have hiso : IsIso (h ≫ h') := isIso_of_epi_of_finite_end k (h ≫ h')
  have : IsSplitMono h := IsSplitMono.mk' ⟨h' ≫ inv (h ≫ h'), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsIso h := isIso_of_epi_of_isSplitMono h
  exact ⟨asIso h, hhp⟩

/-- Conversely to `TensorCat.exists_epi_fac_of_essential`: an epimorphism `p : P ⟶ X` from a
projective object that receives an epimorphism from every projective object mapping onto `X`
is essential. So the two descriptions of a projective cover agree. -/
theorem essential_of_exists_epi_fac [IsIdempotentComplete C]
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X P : C} (p : P ⟶ X) [Projective P] [Epi p]
    (hp : ∀ (Q : C) (g : Q ⟶ X), Projective Q → Epi g → ∃ h : Q ⟶ P, Epi h ∧ h ≫ p = g)
    (Q : C) (q : Q ⟶ P) (hq : Epi (q ≫ p)) : Epi q := by
  obtain ⟨P₀, p₀, hP₀, hp₀, hess⟩ :=
    exists_projectiveCover k hfin (X := X) ⟨P, p, inferInstance, inferInstance⟩
  obtain ⟨e, he⟩ := exists_iso_of_projectiveCover k hfin p p₀ hp
    (fun Q g hQ hg => exists_epi_fac_of_essential p₀ hess g)
  have h1 : Epi ((q ≫ e.hom) ≫ p₀) := by
    rw [Category.assoc, he]
    exact hq
  have h2 : Epi (q ≫ e.hom) := hess Q _ h1
  have h3 : q = (q ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [h3]
  exact epi_comp _ _

end Linear

section Abelian

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- **Enough projectives and projective covers.** In a `k`-linear abelian category with
finite-dimensional morphism spaces in which every object is reached from zero by finitely
many extensions by simple objects (stated as an induction principle), there are enough
projectives if and only if every simple object `S` has a projective cover: a projective
object `P` with an epimorphism `p : P ⟶ S` such that every epimorphism `g : Q ⟶ S` from a
projective object is `h ≫ p` for an epimorphism `h : Q ⟶ P`. -/
theorem enoughProjectives_iff_forall_simple_exists_projectiveCover
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hC : ∀ P : C → Prop, (∀ X : C, IsZero X → P X) →
      (∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
        Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y) →
      ∀ X : C, P X) :
    EnoughProjectives C ↔ ∀ S : C, Simple S → ∃ (P : C) (p : P ⟶ S), Projective P ∧ Epi p ∧
      ∀ (Q : C) (g : Q ⟶ S), Projective Q → Epi g → ∃ h : Q ⟶ P, Epi h ∧ h ≫ p = g := by
  constructor
  · intro hproj S _
    obtain ⟨P, p, hP, hp, hess⟩ := exists_projectiveCover k hfin (X := S)
      ⟨Projective.over S, Projective.π S, inferInstance, inferInstance⟩
    exact ⟨P, p, hP, hp, fun Q g hQ hg => exists_epi_fac_of_essential p hess g⟩
  · intro h
    exact enoughProjectives_of_simple hC fun S hS => by
      obtain ⟨P, p, hP, hp, -⟩ := h S hS
      exact ⟨P, p, hP, hp⟩

end Abelian

end TensorCat
