import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# The operators are not finitely generated over the functions

In characteristic zero the powers of an operator `θ` with `[θ, f] = 1` have unbounded order, so on
a quasi-compact open with such an operator `D_X(U)` is not finitely generated over `O(U)`, although
it is over itself.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DerivedGeometry

/-- The powers of an operator `T` with `[T, f] = 1` have unbounded order. -/
theorem not_isDifferentialOperatorLE_pow {k A : Type*} [Field k] [CharZero k] [CommRing A]
    [Nontrivial A] [Algebra k A] {T : Module.End k A} {f : A}
    (hT : ∀ a, T (f * a) = f * T a + a) (n : ℕ) : ¬ IsDifferentialOperatorLE A n (T ^ (n + 1)) := by
  have hpow : ∀ m : ℕ, ∀ a,
      (T ^ (m + 1)) (f * a) = f * (T ^ (m + 1)) a + ((m : k) + 1) • (T ^ m) a := by
    intro m
    induction m with
    | zero => intro a; simpa using hT a
    | succ m ih =>
      intro a
      rw [pow_succ' T (m + 1), Module.End.mul_apply, ih, map_add, hT, map_smul,
        Module.End.mul_apply, pow_succ' T m, Module.End.mul_apply]
      push_cast
      module
  induction n with
  | zero =>
    intro h
    have h1 := h f 1
    rw [zero_add, pow_one, smul_eq_mul, smul_eq_mul, hT] at h1
    exact one_ne_zero (add_eq_left.1 h1)
  | succ n ih =>
    intro h
    have hn : ((n + 1 : ℕ) : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    have e : T ^ (n + 1) = (((n + 1 : ℕ) : k) + 1)⁻¹ • scalarCommutator (T ^ (n + 1 + 1)) f := by
      refine LinearMap.ext fun a => ?_
      rw [LinearMap.smul_apply, scalarCommutator_apply, smul_eq_mul, smul_eq_mul, hpow,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hn, one_smul]
    exact ih (e ▸ (h f).smul _)

attribute [local instance] sectionsAlgebra

/-- **`D_X(U)` is not finitely generated over `O(U)`** on a quasi-compact open with an operator `θ`
and a function `f` such that `[θ, f] = 1`. -/
theorem not_finite_differentialOperatorsOn {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens} (hU : IsCompact (U : Set X.left))
    [Nontrivial Γ(X.left, U)] {θ : differentialOperatorsOn X U} {f : Γ(X.left, U)}
    (h : ∀ a, θ.1 ⟨U, le_rfl⟩ (f * a) = f * θ.1 ⟨U, le_rfl⟩ a + a) :
    letI : Module Γ(X.left, U) (differentialOperatorsOn X U) := Module.compHom _ (mulOn X U)
    ¬ Module.Finite Γ(X.left, U) (differentialOperatorsOn X U) := by
  let : Module Γ(X.left, U) (differentialOperatorsOn X U) := Module.compHom _ (mulOn X U)
  rintro ⟨s, hs⟩
  choose n hn using fun P : differentialOperatorsOn X U =>
    exists_isDifferentialOperatorLE_of_isCompact X P ⟨U, le_rfl⟩ hU
  have key : ∀ P : differentialOperatorsOn X U, P ∈ Submodule.span Γ(X.left, U) (s : Set _) →
      IsDifferentialOperatorLE Γ(X.left, U) (s.sup n) (P.1 ⟨U, le_rfl⟩) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP => exact (hn P).mono (Finset.le_sup hP)
    | zero => exact .zero _
    | add P Q _ _ hP hQ => exact hP.add hQ
    | smul a P _ hP =>
      have := (IsDifferentialOperatorLE.lsmul (k := k) (M := Γ(X.left, U))
        (restrictSections X le_rfl a)).comp hP
      rwa [zero_add] at this
  exact not_isDifferentialOperatorLE_pow h _ (key (θ ^ (s.sup n + 1)) (hs ▸ trivial))

open DifferentialOperatorSheafTests Polynomial

/-- A derivation satisfies the product rule on every open of the spectrum. -/
theorem derivationOperator_mul {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (V : {V : (specOver k A).left.Opens // V ≤ ⊤})
    (a b : Γ((specOver k A).left, V.1)) : (derivationOperator D).1 V (a * b) =
      a * (derivationOperator D).1 V b + b * (derivationOperator D).1 V a :=
  germ_injective fun x => localDerivation_mul D (germ a x) (germ b x)

/-- **On the affine line `D(U)` is finitely generated over itself and not over `O(U)`**, for every
non-empty open `U`. -/
theorem not_finite_differentialOperatorsOn_affineLine {k : Type u} [Field k] [CharZero k]
    {U : (specOver k k[X]).left.Opens} (hU : U ≠ ⊥) :
    letI : Module Γ((specOver k k[X]).left, U) (differentialOperatorsOn (specOver k k[X]) U) :=
      Module.compHom _ (mulOn (specOver k k[X]) U)
    ¬ Module.Finite Γ((specOver k k[X]).left, U)
      (differentialOperatorsOn (specOver k k[X]) U) := by
  have : Nonempty U := by
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 hU
    exact ⟨⟨x, hx⟩⟩
  have : Nontrivial Γ((specOver k k[X]).left, U) := Scheme.component_nontrivial _ U
  have hc : IsCompact (U : Set (specOver k k[X]).left) :=
    TopologicalSpace.NoetherianSpace.isCompact (α := PrimeSpectrum k[X]) _
  let x : Γ((specOver k k[X]).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k[X])).inv.hom X
  have hx : (derivationOperator (k := k) derivative').1 ⟨⊤, le_rfl⟩ x = 1 := by
    refine (derivationOperator_apply _ _).trans ?_
    rw [show derivative' (X : k[X]) = 1 from derivative_X]
    exact map_one _
  refine not_finite_differentialOperatorsOn hc
    (θ := restrictOperators (specOver k k[X]) le_top (derivationOperator derivative'))
    (f := restrictSections (specOver k k[X]) le_top x) fun a => ?_
  have h1 : (derivationOperator (k := k) derivative').1 ⟨U, le_top⟩
      (restrictSections (specOver k k[X]) le_top x) = 1 :=
    ((derivationOperator derivative').2.1 ⟨⊤, le_rfl⟩ ⟨U, le_top⟩ le_top x).symm.trans
      ((congrArg _ hx).trans (map_one _))
  refine (derivationOperator_mul _ ⟨U, le_top⟩ _ a).trans ?_
  rw [h1, mul_one]
  rfl

end DerivedGeometry
