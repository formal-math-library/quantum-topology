import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Cohomology
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.RootsOfUnity
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionEquiv

/-!
# Algebras without torsion cohomology

If the cohomology of the `N`-th roots of unity of two algebras vanishes in positive degrees, then a
homomorphism between them is an equivalence as soon as it is bijective on `N`-th roots of unity.

## Main results

* `EtaleCohomology.UnitsResolution.isTorsionEquiv_of_isTorsionAcyclic`: the criterion.
* `EtaleCohomology.UnitsResolution.isTorsionEquiv_tensorProduct`: integral algebras over a strictly
  local ring and their base change to a field that is integral over the ring.
-/

universe u v

open TensorProduct

namespace StatementNotions

/-- Roots of unity in a domain are determined by their images in a non-zero algebra, if their order
is invertible. -/
theorem eq_one_of_pow_eq_one_of_map_eq_one {D E : Type*} [CommRing D] [IsDomain D] [CommRing E]
    [Nontrivial E] (f : D →+* E) {N : ℕ} (hN : IsUnit (N : D)) {x : D} (hx : x ^ N = 1)
    (h : f x = 1) : x = 1 := by
  by_contra hx1
  have hsum : ∑ i ∈ Finset.range N, x ^ i = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hx1)
    rw [geom_sum_mul, hx, sub_self]
  have h0 := congr_arg f hsum
  simp only [map_sum, map_pow, h, one_pow, Finset.sum_const, Finset.card_range, nsmul_one,
    map_zero] at h0
  have := hN.map f
  rw [map_natCast, h0] at this
  exact not_isUnit_zero this

namespace EtaleCohomology

variable {k : Type u} [CommRing k]

/-- The cohomology of the elements killed by `N` vanishes in positive degrees. -/
def FlasqueComplex.IsTorsionAcyclic (J : FlasqueComplex.{u, v} k) (N : ℕ) (R : Type u) [CommRing R]
    [Algebra k R] : Prop :=
  ∀ (n : ℕ) (x : J.obj (n + 1) R), N • x = 0 → J.d (n + 1) R x = 0 →
    J.IsTorsionBoundary N (n + 1) x

namespace UnitsResolution

variable (J : UnitsResolution.{u, v} k) {N : ℕ} {R S : Type u} [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]

/-- Torsion cocycles of degree zero are roots of unity. -/
theorem exists_ε_eq_of_nsmul_eq_zero {x : J.obj 0 R} (hNx : N • x = 0) (hx : J.d 0 R x = 0) :
    ∃ a : Rˣ, a ^ N = 1 ∧ J.ε R (.ofMul a) = x := by
  obtain ⟨a, rfl⟩ := (J.d_eq_zero_iff _).1 hx
  rw [← map_nsmul, ← map_zero (J.ε R)] at hNx
  exact ⟨a.toMul, congr_arg Additive.toMul (J.ε_injective R hNx), rfl⟩

section

variable {J} {f : R →ₐ[k] S}

/-- A homomorphism that is injective on roots of unity is injective on torsion cocycles of degree
zero. -/
theorem eq_zero_of_map_eq_zero (hinj : ∀ x : R, x ^ N = 1 → f x = 1 → x = 1) {x : J.obj 0 R}
    (hNx : N • x = 0) (hx : J.d 0 R x = 0) (h : J.map 0 f x = 0) : x = 0 := by
  obtain ⟨a, ha, rfl⟩ := J.exists_ε_eq_of_nsmul_eq_zero hNx hx
  have h' : J.ε S (.ofMul (Units.map (f : R →* S) a)) = J.ε S 0 := by
    rw [← J.map_ε, map_zero]
    exact h
  have h1 := congr_arg (fun u : Additive Sˣ => (u.toMul : S)) (J.ε_injective S h')
  have h2 : a = 1 := Units.ext (hinj a (by rw [← Units.val_pow_eq_pow_val, ha, Units.val_one]) h1)
  rw [h2]
  exact map_zero (J.ε R)

/-- A homomorphism that is surjective on roots of unity is surjective on torsion cocycles of degree
zero. -/
theorem exists_map_eq_of_nsmul_eq_zero (hN0 : N ≠ 0)
    (hsurj : ∀ y : S, y ^ N = 1 → ∃ x : R, x ^ N = 1 ∧ f x = y) {y : J.obj 0 S} (hNy : N • y = 0)
    (hy : J.d 0 S y = 0) : ∃ x : J.obj 0 R, N • x = 0 ∧ J.d 0 R x = 0 ∧ J.map 0 f x = y := by
  obtain ⟨b, hb, rfl⟩ := J.exists_ε_eq_of_nsmul_eq_zero hNy hy
  obtain ⟨x, hx, hxb⟩ := hsurj b (by rw [← Units.val_pow_eq_pow_val, hb, Units.val_one])
  obtain ⟨a, rfl⟩ := IsUnit.of_pow_eq_one hx hN0
  have ha : N • Additive.ofMul a = 0 := congr_arg Additive.ofMul (Units.ext hx : a ^ N = 1)
  refine ⟨J.ε R (.ofMul a), by rw [← map_nsmul, ha, map_zero], (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, ?_⟩
  rw [J.map_ε, show Units.map (f : R →* S) a = b from Units.ext hxb]

/-- A homomorphism between algebras without torsion cohomology is an equivalence if it is bijective
on roots of unity. -/
theorem isTorsionEquiv_of_isTorsionAcyclic (hN0 : N ≠ 0) (hR : J.IsTorsionAcyclic N R)
    (hS : J.IsTorsionAcyclic N S) (hinj : ∀ x : R, x ^ N = 1 → f x = 1 → x = 1)
    (hsurj : ∀ y : S, y ^ N = 1 → ∃ x : R, x ^ N = 1 ∧ f x = y) : J.IsTorsionEquiv N f where
  injective n x hNx hx h := by
    cases n with
    | zero => exact eq_zero_of_map_eq_zero hinj hNx hx h
    | succ n => exact hR n x hNx hx
  surjective n y hNy hy := by
    cases n with
    | zero =>
      obtain ⟨x, hNx, hx, rfl⟩ := exists_map_eq_of_nsmul_eq_zero hN0 hsurj hNy hy
      exact ⟨x, hNx, hx, by rw [sub_self]; exact .zero⟩
    | succ n =>
      refine ⟨0, smul_zero N, map_zero _, ?_⟩
      rw [map_zero, sub_zero]
      exact hS n y hNy hy

end

/-- Algebras with étale sections have no torsion cohomology. -/
theorem isTorsionAcyclic_of_hasEtaleSections [HasEtaleSections R] (hN0 : N ≠ 0)
    (hN : IsUnit (N : R)) : J.IsTorsionAcyclic N R :=
  fun _ _ hNx hx => J.exists_nsmul_eq_zero_and_d_eq_of_hasEtaleSections hN0 hN hx hNx

/-- Integral algebras over a strictly local ring have the same torsion cohomology as their base
change to a field that is integral over the ring. -/
theorem isTorsionEquiv_tensorProduct (C K E : Type u) [CommRing C] [IsLocalRing C]
    [HasEtaleSections C] [Field K] [Algebra C K] [Algebra.IsIntegral C K] [CommRing E] [Algebra k E]
    [Algebra C E] [Algebra.IsIntegral C E] (hN0 : N ≠ 0) (hN : IsUnit (N : C)) :
    J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[C] K) := by
  have : Algebra.IsIntegral C (E ⊗[C] K) := .trans E
  have := HasEtaleSections.of_isIntegral C E
  have := HasEtaleSections.of_isIntegral C (E ⊗[C] K)
  refine isTorsionEquiv_of_isTorsionAcyclic hN0
    (J.isTorsionAcyclic_of_hasEtaleSections hN0 (by simpa using hN.map (algebraMap C E)))
    (J.isTorsionAcyclic_of_hasEtaleSections hN0 (by simpa using hN.map (algebraMap C (E ⊗[C] K))))
    (fun x hx h => HasEtaleSections.eq_of_pow_eq_one_of_tmul_eq C K E hN0 hN hx (one_pow N) h)
    fun y hy => HasEtaleSections.exists_pow_eq_one_tmul_eq C K E hN0 hN hy

section

variable (V : Type u) [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
  [IsAlgClosed (FractionRing V)] [Algebra k V]

variable {V}

end

end UnitsResolution

end EtaleCohomology

end StatementNotions
