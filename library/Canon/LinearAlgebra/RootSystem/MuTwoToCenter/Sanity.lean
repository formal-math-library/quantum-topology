/-
Tests of the canonical morphism from the square roots of unity to the centre of the dual group.
-/
import Canon.LinearAlgebra.RootSystem.MuTwoToCenter
import Canon.LinearAlgebra.RootSystem.ParityMap.Sanity

/-!
# Tests of the canonical morphism `α : μ₂ → Z`

* General properties: `α(t)` sends the class of a cocharacter `μ` to `t ^ (2ρ, μ)`, and it is the
  only homomorphism on `N ⧸ Q^∨` that does; the homomorphism `μ ↦ t ^ (2ρ, μ)` on `N` is trivial
  on every coroot when `t ^ 2 = 1`; `α` is natural in the ring.
* Independence of the base: two systems of positive roots give the same morphism `α`.
* The dual morphism: a character `x` of `Z` is trivial on `α(-1)`, over `ℤ`, exactly when the
  parity of `x` is even, so that `α^∨ : π₁(G) → ℤ/2` is the parity map on `π₁(G)`; and `α` is
  trivial on `ℤ`-points exactly when that parity map is zero.
* Examples, on the root data of `Canon.Lemmas.RootSystem.ReductiveExamples`: for `PGL₂`, whose
  dual group `SL₂` has centre `μ₂`, the morphism `α` is bijective on the points in every ring;
  for `GL₂`, whose dual group `GL₂` has centre `𝔾ₘ`, it is injective, and `α(t)` is the scalar
  `t`; for `SL₂`, for a torus and for `PGL₃`, whose dual group `SL₃` has centre `μ₃`, it is
  trivial.
-/

namespace MuTwoToCenterSanity

open RootPairing IntegralRootDatum ParityMapSanity

section General

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum ι M N} [P.IsReduced] (b : P.Base) {R : Type*} [CommRing R]

/-- The value of `α(t)` at `x` is `t` or `1`, according to the parity of `x`. -/
theorem muTwoToCenter_apply (t : rootsOfUnity 2 R) (x : Multiplicative (N ⧸ P.corootSpan ℤ)) :
    b.muTwoToCenter R t x = (t : Rˣ) ^ (b.parityMap.2 x.toAdd).val := rfl

/-- An integer power of a square root of unity depends only on the exponent modulo `2`. -/
theorem zpow_eq_pow_val (t : rootsOfUnity 2 R) (n : ℤ) :
    (t : Rˣ) ^ n = (t : Rˣ) ^ (n : ZMod 2).val := by
  have ht : (t : Rˣ) ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat]
    exact (mem_rootsOfUnity 2 _).1 t.2
  have hval : ((n : ZMod 2).val : ℤ) = n % 2 := ZMod.val_intCast n
  calc (t : Rˣ) ^ n = (t : Rˣ) ^ (n % 2 + 2 * (n / 2)) := by rw [Int.emod_add_mul_ediv]
    _ = (t : Rˣ) ^ (n % 2) := by rw [zpow_add, zpow_mul, ht, one_zpow, mul_one]
    _ = (t : Rˣ) ^ (n : ZMod 2).val := by rw [← hval, zpow_natCast]

open Classical in
/-- The morphism `α` sends `t` to the homomorphism `[μ] ↦ t ^ (2ρ, μ)`: it is the restriction to
the square roots of unity of the cocharacter `2ρ` of the maximal torus of the dual group. -/
theorem muTwoToCenter_apply_mk (t : rootsOfUnity 2 R) (μ : N) :
    b.muTwoToCenter R t (Multiplicative.ofAdd (Submodule.Quotient.mk μ)) =
      (t : Rˣ) ^ (P.toLinearMap (∑ i with b.IsPos i, P.root i) μ) := by
  rw [zpow_eq_pow_val]
  rfl

open Classical in
/-- The homomorphism `μ ↦ t ^ (2ρ, μ)` on the characters of the dual torus is trivial on every
coroot when `t ^ 2 = 1`: the value at `t` of the cocharacter `2ρ` lies in the centre of the dual
group. -/
theorem zpow_toLinearMap_coroot (t : rootsOfUnity 2 R) (i : ι) :
    (t : Rˣ) ^ (P.toLinearMap (∑ j with b.IsPos j, P.root j) (P.coroot i)) = 1 := by
  rw [← muTwoToCenter_apply_mk,
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Set.mem_range_self i)),
    ofAdd_zero, map_one]

open Classical in
/-- The homomorphism `α(t)` is the only one on `N ⧸ Q^∨` that sends the class of every
cocharacter `μ` to `t ^ (2ρ, μ)`. -/
theorem muTwoToCenter_unique (t : rootsOfUnity 2 R)
    (φ : Multiplicative (N ⧸ P.corootSpan ℤ) →* Rˣ)
    (h : ∀ μ : N, φ (Multiplicative.ofAdd (Submodule.Quotient.mk μ)) =
      (t : Rˣ) ^ (P.toLinearMap (∑ i with b.IsPos i, P.root i) μ)) :
    φ = b.muTwoToCenter R t := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨μ, hμ⟩ := Submodule.Quotient.mk_surjective _ (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd (Submodule.Quotient.mk μ) := by
    rw [hμ, ofAdd_toAdd]
  rw [hx, h, muTwoToCenter_apply_mk]

/-- The morphism `α` is natural in the ring. -/
theorem muTwoToCenter_map {S : Type*} [CommRing S] (f : R →+* S) (t : rootsOfUnity 2 R)
    (x : Multiplicative (N ⧸ P.corootSpan ℤ)) :
    b.muTwoToCenter S (restrictRootsOfUnity f 2 t) x = Units.map f (b.muTwoToCenter R t x) := by
  rw [muTwoToCenter_apply, muTwoToCenter_apply, map_pow]
  rfl

/-- If the parity map on `π₁(G)` is zero, then `α` is trivial. -/
theorem muTwoToCenter_eq_one_of_parityMap_snd_eq_zero (h : b.parityMap.2 = 0) :
    b.muTwoToCenter R = 1 := by
  refine MonoidHom.ext fun t => MonoidHom.ext fun x => ?_
  rw [muTwoToCenter_apply, h, LinearMap.zero_apply, ZMod.val_zero, pow_zero]
  rfl

/-- The element `-1` of `μ₂(R)`. -/
def negOne (R : Type*) [CommRing R] : rootsOfUnity 2 R :=
  ⟨-1, (mem_rootsOfUnity 2 _).2 (by simp)⟩

theorem coe_negOne : ((negOne R : rootsOfUnity 2 R) : Rˣ) = -1 := rfl

open Classical in
/-- The value of a character `[μ]` of `Z` on `α(-1)` is `(-1) ^ (2ρ, μ)`. -/
theorem muTwoToCenter_negOne_apply_mk (μ : N) :
    b.muTwoToCenter R (negOne R) (Multiplicative.ofAdd (Submodule.Quotient.mk μ)) =
      (-1 : Rˣ) ^ (P.toLinearMap (∑ i with b.IsPos i, P.root i) μ) :=
  muTwoToCenter_apply_mk b (negOne R) μ

/-- The dual morphism `α^∨`, from the characters `π₁(G)` of `Z` to the characters `ℤ/2` of `μ₂`,
is the parity map on `π₁(G)`: over `ℤ`, a character `x` of `Z` is trivial on `α(-1)` exactly
when the parity of `x` is even. -/
theorem muTwoToCenter_negOne_eq_one_iff (x : Multiplicative (N ⧸ P.corootSpan ℤ)) :
    b.muTwoToCenter ℤ (negOne ℤ) x = 1 ↔ b.parityMap.2 x.toAdd = 0 := by
  rw [muTwoToCenter_apply, coe_negOne]
  generalize b.parityMap.2 x.toAdd = k
  revert k
  decide

/-- The morphism `α` is trivial on `ℤ`-points exactly when the parity map on `π₁(G)` is zero. -/
theorem muTwoToCenter_int_eq_one_iff : b.muTwoToCenter ℤ = 1 ↔ b.parityMap.2 = 0 := by
  refine ⟨fun h => ?_, muTwoToCenter_eq_one_of_parityMap_snd_eq_zero b⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply, ← toAdd_ofAdd x, ← muTwoToCenter_negOne_eq_one_iff, h]
  rfl

end General

section Independence

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum ι M N} [P.IsReduced]

/-- The morphism `α` does not depend on the base: two systems of positive roots give the same
morphism, as their sums `2ρ` differ by twice an element of the root lattice and `t ^ 2 = 1`. -/
theorem muTwoToCenter_eq_of_base (b b' : P.Base) (R : Type*) [CommRing R] :
    b.muTwoToCenter R = b'.muTwoToCenter R := by
  refine MonoidHom.ext fun t => MonoidHom.ext fun x => ?_
  rw [muTwoToCenter_apply, muTwoToCenter_apply, parityMap_eq_of_base b b']

end Independence

section Examples

variable (R : Type*) [CommRing R]

/-- For `SL₂`, whose dual group `PGL₂` has trivial centre, `α` is trivial. -/
theorem muTwoToCenter_sl2 : sl2Base.muTwoToCenter R = 1 :=
  muTwoToCenter_eq_one_of_parityMap_snd_eq_zero sl2Base parityMap_snd_sl2

/-- For a torus, `α` is trivial. -/
theorem muTwoToCenter_torus : torusBase.muTwoToCenter R = 1 :=
  muTwoToCenter_eq_one_of_parityMap_snd_eq_zero torusBase parityMap_snd_torus

/-- For `PGL₃`, whose dual group `SL₃` has centre `μ₃`, `α` is trivial. -/
theorem muTwoToCenter_pgl3 : pgl3Base.muTwoToCenter R = 1 :=
  muTwoToCenter_eq_one_of_parityMap_snd_eq_zero pgl3Base parityMap_snd_pgl3

/-- For `PGL₂`, whose dual group `SL₂` has centre `μ₂`, the homomorphism `α(t)` takes the value
`t` on the class of the cocharacter `1`, which generates `π₁(PGL₂)`. -/
theorem muTwoToCenter_pgl2_apply (t : rootsOfUnity 2 R) :
    pgl2Base.muTwoToCenter R t (Multiplicative.ofAdd (Submodule.Quotient.mk 1)) = t := by
  rw [muTwoToCenter_apply, toAdd_ofAdd, parityMap_snd_pgl2_mk_one, ZMod.val_one, pow_one]

/-- For `PGL₂`, `α` is not trivial on `ℤ`-points: `α(-1)` takes the value `-1`. -/
theorem muTwoToCenter_pgl2_negOne :
    pgl2Base.muTwoToCenter ℤ (negOne ℤ) (Multiplicative.ofAdd (Submodule.Quotient.mk 1)) = -1 :=
  muTwoToCenter_pgl2_apply ℤ (negOne ℤ)

/-- For `PGL₂`, the morphism `α` is bijective on the points in every ring: it identifies `μ₂`
with the centre of the dual group `SL₂`. -/
theorem muTwoToCenter_pgl2_bijective : Function.Bijective (pgl2Base.muTwoToCenter R) := by
  constructor
  · intro s t h
    apply Subtype.ext
    rw [← muTwoToCenter_pgl2_apply R s, ← muTwoToCenter_pgl2_apply R t, h]
  · intro φ
    have h2 : (Submodule.Quotient.mk (2 : ℤ) : ℤ ⧸ pgl2.corootSpan ℤ) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨true, rfl⟩)
    have hφ : φ (Multiplicative.ofAdd (Submodule.Quotient.mk 1)) ^ 2 = 1 := by
      rw [← map_pow, ← ofAdd_nsmul, ← Submodule.Quotient.mk_smul,
        show (2 : ℕ) • (1 : ℤ) = 2 from rfl, h2, ofAdd_zero, map_one]
    refine ⟨⟨φ (Multiplicative.ofAdd (Submodule.Quotient.mk 1)), (mem_rootsOfUnity 2 _).2 hφ⟩,
      MonoidHom.ext fun x => ?_⟩
    obtain ⟨μ, hμ⟩ := Submodule.Quotient.mk_surjective _ (Multiplicative.toAdd x)
    have hx : x = Multiplicative.ofAdd (Submodule.Quotient.mk (1 : ℤ)) ^ μ := by
      rw [← ofAdd_zsmul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hμ, ofAdd_toAdd]
    rw [hx, map_zpow, map_zpow, muTwoToCenter_pgl2_apply]

/-- For `GL₂`, whose dual group `GL₂` has the scalar matrices as its centre, the homomorphism
`α(t)` takes the value `t` on the class of the cocharacter `s ↦ diag (s, 1)`, which generates
`π₁(GL₂) = ℤ`: `α(t)` is the scalar matrix `t`. -/
theorem muTwoToCenter_gl2_apply (t : rootsOfUnity 2 R) :
    gl2Base.muTwoToCenter R t (Multiplicative.ofAdd (Submodule.Quotient.mk (dual ![1, 0]))) =
      t := by
  rw [muTwoToCenter_apply, toAdd_ofAdd, parityMap_snd_gl2_first, ZMod.val_one, pow_one]

/-- For `GL₂`, the morphism `α` is injective on the points in every ring. -/
theorem muTwoToCenter_gl2_injective : Function.Injective (gl2Base.muTwoToCenter R) := by
  intro s t h
  apply Subtype.ext
  rw [← muTwoToCenter_gl2_apply R s, ← muTwoToCenter_gl2_apply R t, h]

end Examples

end MuTwoToCenterSanity
