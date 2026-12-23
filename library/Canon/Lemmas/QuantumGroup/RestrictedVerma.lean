/-
The Verma modules of the restricted quantum group: generator and universal property.
-/
import Canon.QuantumGroup.RestrictedVerma
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Lemmas on the Verma modules of the restricted quantum group

Let `M = RestrictedUq.VermaModule C B ζ x` be the Verma module of highest weight `x` of the
restricted quantum group `U` at a unit `ζ` of a commutative ring `B`.

* `VermaModule.mk`: the quotient map `U → M`.  The highest weight vector `VermaModule.vector`,
  the class of `1`, is killed by the divided powers `E_i^(r)`, `r ≠ 0`, the element `K_μ`
  multiplies it by `ζ ^ (μ, x)` and the binomial element `[K_i; c choose t]` by the Gaussian
  binomial coefficient `[x i + c choose t]`; it generates `M`.
* `VermaModule.lift`: the universal property of the induced module: a vector `v` of a
  `U`-module with these three properties is the image of the highest weight vector under a
  homomorphism from `M`, which is unique (`VermaModule.hom_ext`).
-/

namespace QuantumGroup

namespace RestrictedUq

namespace VermaModule

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)

/-- The quotient map from the restricted quantum group to its Verma module. -/
noncomputable def mk :
    RestrictedUq (RootDatum.rootLattice C) B ζ →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
      VermaModule C B ζ x :=
  @Submodule.mkQ (RestrictedUq (RootDatum.rootLattice C) B ζ)
    (RestrictedUq (RootDatum.rootLattice C) B ζ) _ _ Semiring.toModule (vermaIdeal C B ζ x)

/-- The quotient map `mk C B ζ x` sends `1` to the highest weight vector `vector C B ζ x`. -/
theorem mk_one : mk C B ζ x 1 = vector C B ζ x :=
  rfl

/-- The quotient map `mk C B ζ x` onto the Verma module is surjective. -/
theorem mk_surjective : Function.Surjective (mk C B ζ x) :=
  @Submodule.mkQ_surjective (RestrictedUq (RootDatum.rootLattice C) B ζ)
    (RestrictedUq (RootDatum.rootLattice C) B ζ) _ _ Semiring.toModule (vermaIdeal C B ζ x)

/-- The quotient map `mk C B ζ x` kills an element `u` exactly when `u` lies in `vermaIdeal C B ζ
x`. -/
theorem mk_eq_zero_iff {u : RestrictedUq (RootDatum.rootLattice C) B ζ} :
    mk C B ζ x u = 0 ↔ u ∈ vermaIdeal C B ζ x :=
  @Submodule.Quotient.mk_eq_zero (RestrictedUq (RootDatum.rootLattice C) B ζ)
    (RestrictedUq (RootDatum.rootLattice C) B ζ) u _ _ Semiring.toModule (vermaIdeal C B ζ x)

/-- The class of `u` is `u` applied to the highest weight vector. -/
theorem mk_eq_smul_vector (u : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    mk C B ζ x u = u • vector C B ζ x := by
  rw [← mk_one, ← map_smul, smul_eq_mul, mul_one]

/-- The scalars act on the Verma module through the algebra. -/
theorem algebraMap_smul_eq (b : B) (m : VermaModule C B ζ x) :
    algebraMap B (RestrictedUq (RootDatum.rootLattice C) B ζ) b • m = b • m :=
  rfl

/-- The divided powers `E_i^(r)`, `r ≠ 0`, kill the highest weight vector. -/
theorem E_smul_vector (i : I) {r : ℕ} (hr : r ≠ 0) :
    E (RootDatum.rootLattice C) B ζ i r • vector C B ζ x = 0 := by
  rw [← mk_eq_smul_vector, mk_eq_zero_iff]
  exact Submodule.subset_span (Or.inl (Or.inl ⟨i, r, hr, rfl⟩))

/-- The element `K_μ` multiplies the highest weight vector by `ζ ^ (μ, x)`. -/
theorem K_smul_vector (μ : I →₀ ℤ) :
    K (RootDatum.rootLattice C) B ζ μ • vector C B ζ x =
      ((ζ ^ C.weight x μ : Bˣ) : B) • vector C B ζ x := by
  rw [← sub_eq_zero, ← algebraMap_smul_eq, ← sub_smul, ← mk_eq_smul_vector, mk_eq_zero_iff]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨μ, rfl⟩))

/-- The binomial element `[K_i; c choose t]` multiplies the highest weight vector by the
Gaussian binomial coefficient `[x i + c choose t]` at `ζ ^ d i`. -/
theorem kBinomial_smul_vector (i : I) (c : ℤ) (t : ℕ) :
    kBinomial (RootDatum.rootLattice C) B ζ i c t • vector C B ζ x =
      qBinomialInt (ζ ^ C.d i) (x i + c) t • vector C B ζ x := by
  rw [← sub_eq_zero, ← algebraMap_smul_eq, ← sub_smul, ← mk_eq_smul_vector, mk_eq_zero_iff]
  exact Submodule.subset_span (Or.inr ⟨i, c, t, rfl⟩)

/-- Every element of the Verma module is a multiple of the highest weight vector. -/
theorem exists_smul_vector_eq (m : VermaModule C B ζ x) :
    ∃ u : RestrictedUq (RootDatum.rootLattice C) B ζ, u • vector C B ζ x = m := by
  obtain ⟨u, rfl⟩ := mk_surjective C B ζ x m
  exact ⟨u, (mk_eq_smul_vector C B ζ x u).symm⟩

/-- The highest weight vector generates the Verma module. -/
theorem span_vector :
    Submodule.span (RestrictedUq (RootDatum.rootLattice C) B ζ) {vector C B ζ x} = ⊤ := by
  refine eq_top_iff.mpr fun m _ => ?_
  obtain ⟨u, rfl⟩ := exists_smul_vector_eq C B ζ x m
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

section Lift

variable {C B ζ x}
variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- Two homomorphisms out of the Verma module that agree on the highest weight vector are
equal. -/
theorem hom_ext {f g : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V}
    (h : f (vector C B ζ x) = g (vector C B ζ x)) : f = g := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨u, rfl⟩ := exists_smul_vector_eq C B ζ x m
  rw [map_smul, map_smul, h]

variable [Module B V] [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- The defining ideal of the Verma module kills every vector `v` that the divided powers
`E_i^(r)`, `r ≠ 0`, kill and on which the `K_μ` and the binomial elements act by the scalars of
the weight `x`. -/
theorem smul_eq_zero_of_mem_vermaIdeal {v : V}
    (hE : ∀ (i : I) (r : ℕ), r ≠ 0 → E (RootDatum.rootLattice C) B ζ i r • v = 0)
    (hK : ∀ μ : I →₀ ℤ, K (RootDatum.rootLattice C) B ζ μ • v = ((ζ ^ C.weight x μ : Bˣ) : B) • v)
    (hb : ∀ (i : I) (c : ℤ) (t : ℕ), kBinomial (RootDatum.rootLattice C) B ζ i c t • v =
      qBinomialInt (ζ ^ C.d i) (x i + c) t • v)
    {u : RestrictedUq (RootDatum.rootLattice C) B ζ} (hu : u ∈ vermaIdeal C B ζ x) :
    u • v = 0 := by
  have h : vermaIdeal C B ζ x ≤ LinearMap.ker
      (LinearMap.toSpanSingleton (RestrictedUq (RootDatum.rootLattice C) B ζ) V v) := by
    refine Submodule.span_le.2 ?_
    rintro g ((⟨i, r, hr, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, c, t, rfl⟩)
    · exact hE i r hr
    · change (K (RootDatum.rootLattice C) B ζ μ - algebraMap B _ ((ζ ^ C.weight x μ : Bˣ) : B)) •
        v = 0
      rw [sub_smul, algebraMap_smul, hK, sub_self]
    · change (kBinomial (RootDatum.rootLattice C) B ζ i c t -
        algebraMap B _ (qBinomialInt (ζ ^ C.d i) (x i + c) t)) • v = 0
      rw [sub_smul, algebraMap_smul, hb, sub_self]
  exact h hu

/-- The universal property of the Verma module: the homomorphism to a module `V` that sends
the highest weight vector to a vector `v` killed by the divided powers `E_i^(r)`, `r ≠ 0`, on
which the `K_μ` and the binomial elements act by the scalars of the weight `x`. -/
noncomputable def lift (v : V)
    (hE : ∀ (i : I) (r : ℕ), r ≠ 0 → E (RootDatum.rootLattice C) B ζ i r • v = 0)
    (hK : ∀ μ : I →₀ ℤ, K (RootDatum.rootLattice C) B ζ μ • v = ((ζ ^ C.weight x μ : Bˣ) : B) • v)
    (hb : ∀ (i : I) (c : ℤ) (t : ℕ), kBinomial (RootDatum.rootLattice C) B ζ i c t • v =
      qBinomialInt (ζ ^ C.d i) (x i + c) t • v) :
    VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V :=
  @Submodule.liftQ (RestrictedUq (RootDatum.rootLattice C) B ζ)
    (RestrictedUq (RootDatum.rootLattice C) B ζ) _ _ Semiring.toModule (vermaIdeal C B ζ x)
    (RestrictedUq (RootDatum.rootLattice C) B ζ) V _ _ _ (RingHom.id _)
    (LinearMap.toSpanSingleton (RestrictedUq (RootDatum.rootLattice C) B ζ) V v)
    (fun _ hu => smul_eq_zero_of_mem_vermaIdeal hE hK hb hu)

/-- The homomorphism `lift v hE hK hb` sends the class `mk C B ζ x u` of `u` to `u • v`. -/
theorem lift_mk (v : V)
    (hE : ∀ (i : I) (r : ℕ), r ≠ 0 → E (RootDatum.rootLattice C) B ζ i r • v = 0)
    (hK : ∀ μ : I →₀ ℤ, K (RootDatum.rootLattice C) B ζ μ • v = ((ζ ^ C.weight x μ : Bˣ) : B) • v)
    (hb : ∀ (i : I) (c : ℤ) (t : ℕ), kBinomial (RootDatum.rootLattice C) B ζ i c t • v =
      qBinomialInt (ζ ^ C.d i) (x i + c) t • v)
    (u : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    lift v hE hK hb (mk C B ζ x u) = u • v :=
  rfl

/-- The homomorphism given by the universal property sends the highest weight vector to the
given vector. -/
theorem lift_vector (v : V)
    (hE : ∀ (i : I) (r : ℕ), r ≠ 0 → E (RootDatum.rootLattice C) B ζ i r • v = 0)
    (hK : ∀ μ : I →₀ ℤ, K (RootDatum.rootLattice C) B ζ μ • v = ((ζ ^ C.weight x μ : Bˣ) : B) • v)
    (hb : ∀ (i : I) (c : ℤ) (t : ℕ), kBinomial (RootDatum.rootLattice C) B ζ i c t • v =
      qBinomialInt (ζ ^ C.d i) (x i + c) t • v) :
    lift v hE hK hb (vector C B ζ x) = v := by
  rw [← mk_one, lift_mk, one_smul]

end Lift

end VermaModule

end RestrictedUq

end QuantumGroup
