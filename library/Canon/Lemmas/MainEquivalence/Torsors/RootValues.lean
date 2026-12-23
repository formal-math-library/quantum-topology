import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Points of a torus with given values at the simple roots

The simple roots of a root datum are linearly independent, so each map from them to a divisible
group extends to a homomorphism from the characters. Power series with constant term one are a
divisible group in characteristic zero. So arcs in a torus have any given values at the simple roots
after an extension of the parameters.

## Main results

* `PowerSeries.exists_pow_eq_of_isUnit`: roots of power series with constant term one.
* `RootPairing.Base.exists_hom_units_root`: points of a torus with given values at the simple roots.
* `RootPairing.Base.exists_hom_powerSeries`: arcs in a torus.
-/

universe u

open PowerSeries
open Multiplicative (ofAdd)

/-- **Roots** of power series with constant coefficient one. -/
theorem PowerSeries.exists_pow_eq_of_isUnit {R : Type*} [CommRing R] {n : ℕ} (hn : IsUnit (n : R))
    {p : R⟦X⟧} (hp : constantCoeff p = 1) : ∃ w : R⟦X⟧, w ^ n = p ∧ constantCoeff w = 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨1, Subsingleton.elim _ _, map_one _⟩
  have hX (q : R⟦X⟧) : q ∈ Ideal.span {(X : R⟦X⟧)} ↔ constantCoeff q = 0 := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
  obtain ⟨w, hw, hw'⟩ := HenselianRing.is_henselian (I := Ideal.span {(X : R⟦X⟧)})
    (Polynomial.X ^ n - Polynomial.C p)
    (Polynomial.monic_X_pow_sub_C p (by rintro rfl; simp at hn)) 1 (by simp [hX, hp])
    (IsUnit.map _ (by simpa [Polynomial.derivative_X_pow] using hn.map (C (R := R))))
  refine ⟨w, by simpa [sub_eq_zero] using hw, ?_⟩
  rwa [hX, map_sub, map_one, sub_eq_zero] at hw'

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base)

/-- **Homomorphisms to a divisible group with given values at the simple roots.** -/
theorem exists_hom_root {G : Type*} [CommGroup G] (hG : ∀ n : ℕ, n ≠ 0 → ∀ g : G, ∃ h, h ^ n = g)
    (a : b.support → G) :
    ∃ z : Multiplicative X →* G, ∀ i : b.support, z (ofAdd (P.root i)) = a i := by
  classical
  let _ : DivisibleBy (Additive G) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn z ↦
    (hG n hn z.toMul).imp' Additive.ofMul fun _ h ↦ congrArg Additive.ofMul h
  let _ : DivisibleBy (Additive G) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let φ : (b.support →₀ ℤ) →+ X :=
    (Finsupp.linearCombination ℤ fun i : b.support ↦ P.root i).toAddMonoidHom
  have hφ : Function.Injective φ :=
    LinearIndependent.finsuppLinearCombination_injective b.linearIndepOn_root
  let g : (b.support →₀ ℤ) →+ Additive G :=
    Finsupp.liftAddHom fun i ↦ zmultiplesHom _ (.ofMul (a i))
  obtain ⟨z, hz⟩ := (Module.Baer.of_divisible (Additive G)).extension_property_addMonoidHom φ hφ g
  refine ⟨AddMonoidHom.toMultiplicativeLeft z, fun i ↦ ?_⟩
  have h := DFunLike.congr_fun hz (Finsupp.single i 1)
  simpa [φ, g] using congrArg Additive.toMul h

/-- **Points of a torus with given values at the simple roots.** -/
theorem exists_hom_units_root {k : Type*} [Field k] [IsAlgClosed k] (a : b.support → kˣ) :
    ∃ z : Multiplicative X →* kˣ, ∀ i : b.support, z (ofAdd (P.root i)) = a i :=
  b.exists_hom_root (fun n hn z ↦ by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : k) (Nat.pos_of_ne_zero hn)
    have hw0 : w ≠ 0 := fun h ↦ z.ne_zero (by rw [← hw, h, zero_pow hn])
    exact ⟨Units.mk0 w hw0, Units.ext hw⟩) a

/-- **Arcs in a torus with given values at the simple roots** exist after an extension of the
parameters. -/
theorem exists_hom_powerSeries [Module.Finite ℤ X] {k : Type u} [Field k] [CharZero k]
    {S : CommAlgCat.{u} k} [Algebra.FiniteType k S] [IsDomain S] {J : Type*} [Finite J]
    (u : J → b.support → S⟦X⟧ˣ) :
    ∃ (S' : CommAlgCat.{u} k) (f : S ⟶ S') (θ : J → Multiplicative X →* S'⟦X⟧),
      Algebra.Smooth k S' ∧ IsDomain S' ∧ Function.Injective f.hom ∧
        ∀ (j) (i : b.support), θ j (ofAdd (P.root i)) = mapAlgHom f.hom (u j i : S⟦X⟧) := by
  classical
  let K := AlgebraicClosure (FractionRing S)
  have hK : Function.Injective (algebraMap S K) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) K]
    exact (algebraMap (FractionRing S) K).injective.comp (IsFractionRing.injective S _)
  -- the constant terms
  choose z hz using fun j ↦ b.exists_hom_units_root fun i ↦
    Units.map (algebraMap S K : S →* K) (Units.map (constantCoeff (R := S) : S⟦X⟧ →* S) (u j i))
  -- the series with constant term one
  let U : Subgroup S⟦X⟧ˣ := (Units.map (constantCoeff (R := S) : S⟦X⟧ →* S)).ker
  have hU (n : ℕ) (hn : n ≠ 0) (g : U) : ∃ h, h ^ n = g := by
    obtain ⟨w, hw, hw'⟩ := exists_pow_eq_of_isUnit (R := S) (n := n)
      (map_natCast (algebraMap k S) n ▸ (IsUnit.mk0 (n : k) (by exact_mod_cast hn)).map _)
      (congrArg Units.val (MonoidHom.mem_ker.1 g.2))
    have h : IsUnit w := (isUnit_pow_iff hn).1 (hw ▸ g.1.isUnit)
    exact ⟨⟨h.unit, Units.ext hw'⟩, Subtype.ext (Units.ext hw)⟩
  choose θ hθ using fun j ↦ b.exists_hom_root hU fun i ↦
    ⟨u j i * (Units.map (C (R := S) : S →* S⟦X⟧)
      (Units.map (constantCoeff (R := S) : S⟦X⟧ →* S) (u j i)))⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
        exact Units.ext (constantCoeff_C _).symm⟩
  have : AddMonoid.FG X :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  obtain ⟨T, hT⟩ := AddMonoid.FG.fg_top (M := X)
  let B : Subalgebra S K := Algebra.adjoin S (Set.image2 (fun j m ↦ (z j (ofAdd m) : K)) .univ T)
  have hB (j) (m : X) : (z j (ofAdd m) : K) ∈ B := by
    refine AddSubmonoid.closure_induction (motive := fun m _ ↦ (z j (ofAdd m) : K) ∈ B)
      (fun m hm ↦ Algebra.subset_adjoin ⟨j, trivial, m, hm, rfl⟩) ?_ (fun x y _ _ hx hy ↦ ?_)
      (hT ▸ AddSubmonoid.mem_top m)
    · rw [ofAdd_zero, map_one]
      exact one_mem B
    · rw [ofAdd_add, map_mul]
      exact mul_mem hx hy
  have : Algebra.FiniteType S B := (Subalgebra.fg_iff_finiteType B).1
    (Subalgebra.fg_def.2 ⟨_, Set.finite_univ.image2 _ T.finite_toSet, rfl⟩)
  have : Algebra.FiniteType k B := .trans (S := S) inferInstance inferInstance
  obtain ⟨g, hg, hg'⟩ := LanglandsTheory.exists_ne_zero_and_smooth_away (k := k) B
  let L := Localization.Away (g * 1)
  have hL : Submonoid.powers (g * 1) ≤ nonZeroDivisors B :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by rwa [mul_one])
  let f : S →ₐ[k] L := (IsScalarTower.toAlgHom k B L).comp (IsScalarTower.toAlgHom k S B)
  let z' (j) : Multiplicative X →* B :=
    { toFun m := ⟨z j m, hB j m.toAdd⟩
      map_one' := Subtype.ext (congrArg Units.val (map_one (z j)))
      map_mul' x y := Subtype.ext (congrArg Units.val (map_mul (z j) x y)) }
  refine ⟨.of k L, CommAlgCat.ofHom f,
    fun j ↦ (C (R := L) : L →* L⟦X⟧).comp ((algebraMap B L : B →* L).comp (z' j)) *
      (PowerSeries.map (f : S →+* L) : S⟦X⟧ →* L⟦X⟧).comp
        ((Units.coeHom _).comp (U.subtype.comp (θ j))), hg' 1,
    IsLocalization.isDomain_localization hL, ?_, fun j i ↦ ?_⟩
  · exact (IsLocalization.injective L hL).comp fun x y h ↦ hK (congrArg Subtype.val h)
  · let c := Units.map (C (R := S) : S →* S⟦X⟧)
      (Units.map (constantCoeff (R := S) : S⟦X⟧ →* S) (u j i))
    have h₁ : z' j (ofAdd (P.root i)) = algebraMap S B (constantCoeff (u j i : S⟦X⟧)) :=
      Subtype.ext (congrArg Units.val (hz j i))
    have h₂ : (θ j (ofAdd (P.root i)) : S⟦X⟧ˣ) = u j i * c⁻¹ := congrArg Subtype.val (hθ j i)
    change C (algebraMap B L (z' j _)) * PowerSeries.map (f : S →+* L) (θ j _ : S⟦X⟧ˣ) = _
    rw [h₁, h₂]
    refine ((congrArg (· * _) (PowerSeries.map_C (f : S →+* L) _).symm).trans
      (map_mul (PowerSeries.map (f : S →+* L)) _ _).symm).trans
        (congrArg (PowerSeries.map (f : S →+* L)) ?_)
    exact congrArg Units.val (mul_inv_cancel_comm_assoc c (u j i))

end RootPairing.Base
