/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Covectors.Modules
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCriterion

/-!
# Directions in which a module is finite

An operator whose powers take each element of a module into a finite module over functions has a
symbol that vanishes on the characteristic variety. So a module that is finite in the direction of
a coordinate field has only covectors whose value on this field is zero.

## Main results

* `DifferentialFrame.symbol_mem_of_mem_characteristicPrimes`: operators and primes.
* `DifferentialFrame.IsCharacteristic.eq_zero`: coordinate fields and covectors.
* `DerivedGeometry.CoordinateSystem.IsCharacteristic.eq_zero`: modules on which an algebra acts.
-/

noncomputable section

universe u

open Finset MvPolynomial

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type*} [AddCommGroup M] [Module D M]

/-- The order and the symbol of a power of an operator. -/
theorem symbol_pow {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT (d + 1)) (q : ℕ) :
    P ^ q ∈ Φ.orderLT (d * q + 1) ∧ Φ.symbol (d * q) (P ^ q) = Φ.symbol d P ^ q := by
  induction q with
  | zero =>
    refine ⟨by simpa using Φ.one_mem_orderLT, ?_⟩
    rw [Nat.mul_zero, pow_zero, pow_zero, ← Φ.nf_one, Φ.symbol_nf (isHomogeneous_one _ _)]
  | succ q ih =>
    rw [pow_succ, Nat.mul_succ, pow_succ, ← ih.2, add_assoc]
    exact ⟨Φ.mul_mem_orderLT ih.1 hP, Φ.symbol_mul ih.1 hP⟩

/-- **Operators with finite orbits**: if the powers of an operator take each element of a module
into a finite module over a noetherian ring of functions, then its symbol vanishes on the
characteristic variety. -/
theorem symbol_mem_of_mem_characteristicPrimes {S : Type*} [CommRing S] [IsNoetherianRing S]
    [Module S M] (f : S →+* R) (hf : ∀ (a : S) (x : M), a • x = Φ.coeff (f a) • x)
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)} (hθ : θ ∈ Φ.characteristicPrimes M) {d : ℕ}
    {P : D} (hP : P ∈ Φ.orderLT (d + 2))
    (h : ∀ x : M, ∃ N : Submodule S M, N.FG ∧ ∀ i : ℕ, P ^ i • x ∈ N) :
    Φ.symbol (d + 1) P ∈ θ.asIdeal := by
  by_contra h0
  refine notMem_characteristicPrimes_iff.2 (fun x => ?_) hθ
  obtain ⟨N, hN, hx⟩ := h x
  have : IsNoetherian S N := isNoetherian_of_fg_of_noetherian N hN
  let v : ℕ → N := fun i => ⟨P ^ i • x, hx i⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 this
    ⟨fun j => Submodule.span S (v '' range j), fun i j hij =>
      Submodule.span_mono (Set.image_mono (by simpa using hij))⟩
  have h1 : v m ∈ Submodule.span S (v '' range m) := by
    have h2 := hm (m + 1) m.le_succ
    change Submodule.span S (v '' range m) = Submodule.span S (v '' range (m + 1)) at h2
    rw [h2]
    exact Submodule.subset_span ⟨m, by simp, rfl⟩
  rw [Submodule.mem_span_image_finset_iff_exists_fun] at h1
  obtain ⟨a, ha⟩ := h1
  have h2 : ∑ i : range m, Φ.coeff (f (a i)) * P ^ (i : ℕ) ∈ Φ.orderLT ((d + 1) * m) :=
    sum_mem fun i _ => by
      have h3 := Φ.mul_mem_orderLT (Φ.coeff_mem_orderLT (f (a i))) (symbol_pow hP i).1
      refine Φ.orderLT_mono ?_ h3
      have h4 := Nat.mul_le_mul_left (d + 1) (mem_range.1 i.2)
      rw [Nat.succ_eq_add_one, Nat.mul_succ] at h4
      omega
  refine ⟨_, P ^ m - ∑ i : range m, Φ.coeff (f (a i)) * P ^ (i : ℕ),
    sub_mem (symbol_pow hP m).1 (Φ.orderLT_mono (Nat.le_succ _) h2), ?_, ?_⟩
  · rw [map_sub, Φ.symbol_eq_zero h2, sub_zero, (symbol_pow hP m).2]
    exact fun h3 => h0 (θ.2.mem_of_pow_mem _ h3)
  · rw [sub_smul, sub_eq_zero, sum_smul]
    refine (congrArg Subtype.val ha).symm.trans ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_congr rfl fun i _ => (hf _ _).trans (mul_smul _ _ _).symm

/-- **Coordinate fields with finite orbits**: a covector in the characteristic variety vanishes on
the fields whose powers take each element into a finite module over functions. -/
theorem IsCharacteristic.eq_zero {S : Type*} [CommRing S] [IsNoetherianRing S] [Module S M]
    (f : S →+* R) (hf : ∀ (a : S) (x : M), a • x = Φ.coeff (f a) • x) {K : Type*} [CommRing K]
    [IsDomain K] {q : R →+* K} {η : Fin n → K} (hη : Φ.IsCharacteristic M q η) {l : Fin n}
    (h : ∀ x : M, ∃ N : Submodule S M, N.FG ∧ ∀ i : ℕ, Φ.op l ^ i • x ∈ N) : η l = 0 := by
  have h1 := symbol_mem_of_mem_characteristicPrimes f hf hη (Φ.op_mem_orderLT l) h
  rw [← Φ.nf_X, zero_add, Φ.symbol_nf (isHomogeneous_X R l)] at h1
  simpa using h1

end DifferentialFrame

namespace DerivedGeometry

open TensorProduct

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] {N : ModuleCat.{u} (differentialOperators k R)} {β : A →ₐ[k] CategoryTheory.End N}

open ModuleCat in
/-- **Modules that are finite in the direction of a coordinate**: if the powers of the coordinate
field take each element into a finite module over some functions, with coefficients in the algebra
that acts, then all covectors of the module vanish on this field. -/
theorem CoordinateSystem.IsCharacteristic.eq_zero {n : ℕ} {c : CoordinateSystem k R (Fin n)}
    {K : Type*} [CommRing K] [IsDomain K] {q : A ⊗[k] R →+* K} {η : Fin n → K}
    (hη : c.IsCharacteristic β q η) {l : Fin n} {S : Type*} [CommRing S] [Algebra k S]
    [IsNoetherianRing (A ⊗[k] S)] (f : S →ₐ[k] R)
    (h : ∀ x : N, ∃ s : Finset N, ∀ i : ℕ, c.derivOperator l ^ i • x ∈ AddSubgroup.closure
      {z | ∃ a b, ∃ y ∈ s, z = (β a).hom (mulOperator (k := k) (f b) • y)}) : η l = 0 := by
  let _ := actionModule β
  have : IsScalarTower k A N := ⟨fun a b x => by
    change (β (a • b)).hom x = a • (β b).hom x
    rw [map_smul]
    rfl⟩
  have : SMulCommClass A (differentialOperators k R) N :=
    ⟨fun a P x => (β a).hom.map_smul P x⟩
  let _ : Module (A ⊗[k] differentialOperators k R) N := TensorProduct.Algebra.module
  let Φ := c.differentialFrame.withCoefficients (fun a => (mulOperator (k := k)).commutes a) A
  let g : A ⊗[k] S →+* A ⊗[k] R := (Algebra.TensorProduct.map (AlgHom.id k A) f).toRingHom
  let _ : Module (A ⊗[k] S) N := Module.compHom N (Φ.coeff.comp g)
  refine DifferentialFrame.IsCharacteristic.eq_zero g (fun _ _ => rfl) hη fun x => ?_
  obtain ⟨s, hs⟩ := h x
  refine ⟨Submodule.span (A ⊗[k] S) s, Submodule.fg_span s.finite_toSet, fun i => ?_⟩
  have h1 : Φ.op l ^ i • x = c.derivOperator l ^ i • x := by
    change ((1 : A) ⊗ₜ[k] c.derivOperator l) ^ i • x = _
    rw [Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.Algebra.smul_def, one_smul]
  rw [h1]
  refine (AddSubgroup.closure_le (K := (Submodule.span (A ⊗[k] S) (s : Set N)).toAddSubgroup)).2
    ?_ (hs i)
  rintro _ ⟨a, b, y, hy, rfl⟩
  have h2 : (β a).hom (mulOperator (k := k) (f b) • y) = (a ⊗ₜ[k] b) • y :=
    (TensorProduct.Algebra.smul_def a (mulOperator (k := k) (f b)) y).symm
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hy)

end DerivedGeometry
