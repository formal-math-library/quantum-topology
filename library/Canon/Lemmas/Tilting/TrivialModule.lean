/-
The trivial representation of the restricted quantum group as a tilting module.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.Tilting.WeylVector
import Canon.Tilting.Basic

/-!
# The trivial representation of the restricted quantum group

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C`, at a
unit `ζ` of a commutative `ℚ`-algebra `B`, and let `U` act on `B` through the counit.

* `QuantumGroup.exists_qBinomialInt_ne_zero`: for a nonzero integer `m`, some Gaussian binomial
  coefficient `[m choose t]` with `t ≠ 0` is not zero, at every unit `v`.
* `Tilting.weightSpace_trivialRep_zero`, `Tilting.isTypeOne_trivialRep`: every element of the
  trivial representation has weight `0`, so the trivial representation is of type 1.
* `Tilting.eq_zero_of_weightSpace_trivialRep_ne_bot`: over a field, `0` is its only weight.
* `Tilting.latticeLineEquiv`, `Tilting.baseChangeLineEquiv`: if the generators `E_i` and `F_i`
  kill a nonzero vector `v` of a module of a quantum group and the `K_μ` fix it, the lattice
  that the integral form generates from `v` is free of rank one, and so is every base change.
* `Tilting.isRepHom_weylZeroEquiv`: for every Cartan datum, the Weyl module of highest weight
  `0` is the trivial representation; hence the trivial representation has a Weyl filtration and
  a dual Weyl filtration (`Tilting.isTilting_trivialRep`).
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] [Nontrivial R] (v : Rˣ)

/-- For every `n`, the Gaussian binomial coefficients `[n + t choose t]` do not vanish for all
large `t`, whatever the unit `v`. -/
theorem exists_qBinomial_add_ne_zero (n s : ℕ) : ∃ t, s ≤ t ∧ qBinomial v (n + t) t ≠ 0 := by
  induction n generalizing s with
  | zero => exact ⟨s, le_rfl, by rw [zero_add, qBinomial_self]; exact one_ne_zero⟩
  | succ n ih =>
    by_contra h
    push Not at h
    obtain ⟨t, ht, hne⟩ := ih (s + 1)
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have h1 := h (t' + 1) (by omega)
    have h2 := h t' (by omega)
    rw [show n + 1 + (t' + 1) = (n + 1 + t') + 1 by omega, qBinomial_succ_succ, h2, mul_zero,
      add_zero] at h1
    apply hne
    rw [show n + (t' + 1) = n + 1 + t' by omega]
    exact (Units.mul_right_eq_zero _).1 h1

/-- For a nonzero integer `m`, some Gaussian binomial coefficient `[m choose t]` with `t ≠ 0`
is not zero, whatever the unit `v`. -/
theorem exists_qBinomialInt_ne_zero {m : ℤ} (hm : m ≠ 0) :
    ∃ t, t ≠ 0 ∧ qBinomialInt v m t ≠ 0 := by
  rcases lt_or_gt_of_ne hm with h | h
  · obtain ⟨t, ht, hne⟩ := exists_qBinomial_add_ne_zero v ((-m).toNat - 1) 1
    refine ⟨t, by omega, ?_⟩
    rw [qBinomialInt, if_neg (not_le.2 h), show (-m).toNat + t - 1 = (-m).toNat - 1 + t by omega]
    intro h0
    exact hne ((((isUnit_one.neg).pow t).mul_right_eq_zero).1 h0)
  · refine ⟨m.toNat, by omega, ?_⟩
    rw [qBinomialInt, if_pos h.le, qBinomial_self]
    exact one_ne_zero

end QuantumGroup

namespace Tilting

open QuantumGroup TensorProduct

section Line

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {A : Type*} [CommRing A] [Algebra A k]
variable {L : Type*} [AddCommGroup L] [Module k L] [Module (Uq k q R) L]
  [IsScalarTower k (Uq k q R) L] {v : L}

/-- If `F_i` kills `v`, so do the divided powers `F_i ^ r / [r]!` with `r ≠ 0`, seen in the
integral form and acting on the lattice spanned by `v`. -/
theorem dividedPower_F_smul_generator (hF : ∀ i, Uq.F k q R i • v = 0) (i : I) {r : ℕ}
    (hr : r ≠ 0) :
    (⟨dividedPowerB (q ^ C.d i) (Uq.F k q R i) r, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
        Uq.lusztigFormOver A q R) •
      (⟨v, Submodule.subset_span rfl⟩ : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) = 0 := by
  apply Subtype.ext
  change dividedPowerB (q ^ C.d i) (Uq.F k q R i) r • v = 0
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [dividedPowerB, smul_assoc, pow_succ, mul_smul, hF, smul_zero, smul_zero]

/-- If the `E_i` and the `F_i` kill `v` and the `K_μ` fix it, then every element of the integral
form multiplies `v` by a scalar of `A`. -/
theorem exists_smul_eq_algebraMap_smul (hE : ∀ i, Uq.E k q R i • v = 0)
    (hF : ∀ i, Uq.F k q R i • v = 0) (hK : ∀ μ, Uq.K k q R μ • v = v)
    (u : Uq.lusztigFormOver A q R) : ∃ a : A, (u : Uq k q R) • v = algebraMap A k a • v := by
  obtain ⟨u, hu⟩ := u
  change ∃ a : A, u • v = algebraMap A k a • v
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨1, by rw [dividedPower_zero, one_smul, map_one, one_smul]⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact ⟨0, by rw [dividedPowerB, smul_assoc, pow_succ, mul_smul, hE, smul_zero, smul_zero,
          map_zero, zero_smul]⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨1, by rw [dividedPower_zero, one_smul, map_one, one_smul]⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact ⟨0, by rw [dividedPowerB, smul_assoc, pow_succ, mul_smul, hF, smul_zero, smul_zero,
          map_zero, zero_smul]⟩
    · exact ⟨1, by rw [hK, map_one, one_smul]⟩
  | algebraMap a =>
    exact ⟨a, by rw [IsScalarTower.algebraMap_apply A k (Uq k q R), algebraMap_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [add_smul, ha, hb, map_add, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [mul_smul, hb, smul_comm, ha, smul_smul, map_mul, mul_comm]⟩

variable [Module A ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]
  [IsScalarTower A (Uq.lusztigFormOver A q R) ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]

/-- If the `E_i` and the `F_i` kill a nonzero vector `v` and the `K_μ` fix it, the lattice
spanned by `v` over the integral form is free of rank one over `A`, with basis `v`. -/
noncomputable def latticeLineEquiv (hinj : Function.Injective (algebraMap A k)) (hv : v ≠ 0)
    (hE : ∀ i, Uq.E k q R i • v = 0) (hF : ∀ i, Uq.F k q R i • v = 0)
    (hK : ∀ μ, Uq.K k q R μ • v = v) :
    A ≃ₗ[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton A _
      (⟨v, Submodule.subset_span rfl⟩ : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})))
    ⟨by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have h1 := congrArg Subtype.val ha
      rw [LinearMap.toSpanSingleton_apply, coe_smul_generator, Submodule.coe_zero] at h1
      exact hinj (((smul_eq_zero.1 h1).resolve_right hv).trans (map_zero _).symm),
    by
      intro w
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp w.2
      obtain ⟨a, ha⟩ := exists_smul_eq_algebraMap_smul hE hF hK u
      refine ⟨a, Subtype.ext ?_⟩
      rw [LinearMap.toSpanSingleton_apply, coe_smul_generator, ← ha]
      exact hu⟩

/-- The equivalence sends `1` to the generator `v` of the lattice. -/
theorem latticeLineEquiv_one (hinj : Function.Injective (algebraMap A k)) (hv : v ≠ 0)
    (hE : ∀ i, Uq.E k q R i • v = 0) (hF : ∀ i, Uq.F k q R i • v = 0)
    (hK : ∀ μ, Uq.K k q R μ • v = v) :
    latticeLineEquiv hinj hv hE hF hK 1 = ⟨v, Submodule.subset_span rfl⟩ :=
  one_smul A _

variable (B : Type*) [CommRing B] [Algebra A B]

/-- If the `E_i` and the `F_i` kill a nonzero vector `v` and the `K_μ` fix it, the base change
to `B` of the lattice spanned by `v` is free of rank one over `B`, with basis `1 ⊗ v`. -/
noncomputable def baseChangeLineEquiv (hinj : Function.Injective (algebraMap A k)) (hv : v ≠ 0)
    (hE : ∀ i, Uq.E k q R i • v = 0) (hF : ∀ i, Uq.F k q R i • v = 0)
    (hK : ∀ μ, Uq.K k q R μ • v = v) :
    B ⊗[A] ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}) ≃ₗ[B] B :=
  (LinearEquiv.baseChange A B _ _ (latticeLineEquiv hinj hv hE hF hK).symm).trans
    (TensorProduct.AlgebraTensorModule.rid A B B)

/-- The equivalence sends `b ⊗ v` to `b`. -/
theorem baseChangeLineEquiv_tmul_generator (hinj : Function.Injective (algebraMap A k))
    (hv : v ≠ 0) (hE : ∀ i, Uq.E k q R i • v = 0) (hF : ∀ i, Uq.F k q R i • v = 0)
    (hK : ∀ μ, Uq.K k q R μ • v = v) (b : B) :
    baseChangeLineEquiv B hinj hv hE hF hK (b ⊗ₜ[A]
      (⟨v, Submodule.subset_span rfl⟩ : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))) = b := by
  rw [baseChangeLineEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    ← latticeLineEquiv_one hinj hv hE hF hK, LinearEquiv.symm_apply_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

/-- If `F_i` kills `v`, then `1 ⊗ F_i ^ r / [r]!`, `r ≠ 0`, kills the generator `1 ⊗ v` of the
base change of the lattice spanned by `v`. -/
theorem baseChangeAction_dividedPower_F_generator (hF : ∀ i, Uq.F k q R i • v = 0) (i : I)
    {r : ℕ} (hr : r ≠ 0) :
    baseChangeAction A B (Uq.lusztigFormOver A q R) _
        ((1 : B) ⊗ₜ[A] (⟨dividedPowerB (q ^ C.d i) (Uq.F k q R i) r,
          Uq.dividedPower_F_mem_lusztigForm i r⟩ : Uq.lusztigFormOver A q R))
        ((1 : B) ⊗ₜ[A]
          (⟨v, Submodule.subset_span rfl⟩ : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))) =
      0 := by
  rw [baseChangeAction_tmul, dividedPower_F_smul_generator hF i hr, tmul_zero]

end Line

attribute [local instance] instModuleSpan instIsScalarTowerSpan

section WeylZero

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The generators `F_i` kill the vector `v_0` of the generic simple module of highest weight
`0`. -/
theorem F_smul_genericVector_zero (i : I) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i •
      WeylModule.genericVector C 0 = 0 := by
  have h := F_pow_smul_simpleVac (q := genericParameter ℚ) (R := RootDatum.rootLattice C)
    (wt := C.weight 0) (i := i) (n := 0) (by simp)
  rwa [zero_add, pow_one] at h

/-- The generators `K_μ` fix the vector `v_0` of the generic simple module of highest weight
`0`. -/
theorem K_smul_genericVector_zero (μ : I →₀ ℤ) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ •
      WeylModule.genericVector C 0 = WeylModule.genericVector C 0 := by
  have h : C.weight 0 μ = 0 := by rw [CartanDatum.weight_zero, AddMonoidHom.zero_apply]
  rw [WeylModule.K_smul_genericVector, h, zpow_zero, Units.val_one, one_smul]

/-- The Weyl module of highest weight `0` is free of rank one: the coordinate on the highest
weight vector. -/
noncomputable def weylZeroEquiv : WeylModule C B ζ 0 ≃ₗ[B] B :=
  letI := specializationAlgebra B ζ
  baseChangeLineEquiv (v := WeylModule.genericVector C 0) B
    (algebraMap_laurentSubalgebra_injective ℤ ℚ)
    (simpleVac_ne_zero (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight 0))
    (WeylModule.E_smul_genericVector C 0) (F_smul_genericVector_zero C)
    (K_smul_genericVector_zero C)

/-- The equivalence sends the highest weight vector to `1`. -/
theorem weylZeroEquiv_highestWeightVector :
    weylZeroEquiv C B ζ (WeylModule.highestWeightVector C B ζ 0) = 1 :=
  letI := specializationAlgebra B ζ
  baseChangeLineEquiv_tmul_generator (v := WeylModule.genericVector C 0) B
    (algebraMap_laurentSubalgebra_injective ℤ ℚ)
    (simpleVac_ne_zero (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight 0))
    (WeylModule.E_smul_genericVector C 0) (F_smul_genericVector_zero C)
    (K_smul_genericVector_zero C) 1

/-- Every vector of the Weyl module of highest weight `0` is a multiple of the highest weight
vector. -/
theorem eq_smul_highestWeightVector (w : WeylModule C B ζ 0) :
    w = weylZeroEquiv C B ζ w • WeylModule.highestWeightVector C B ζ 0 := by
  apply (weylZeroEquiv C B ζ).injective
  rw [map_smul, weylZeroEquiv_highestWeightVector, smul_eq_mul, mul_one]

/-- The divided powers `F_i^(r)`, `r ≠ 0`, kill the generator of the Weyl module of highest
weight `0`. -/
theorem F_smul_highestWeightVector_zero (i : I) {r : ℕ} (hr : r ≠ 0) :
    RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • WeylModule.highestWeightVector C B ζ 0 =
      0 :=
  letI := specializationAlgebra B ζ
  baseChangeAction_dividedPower_F_generator (v := WeylModule.genericVector C 0) B
    (F_smul_genericVector_zero C) i hr

/-- The divided power `E_i^(r)` acts on the Weyl module of highest weight `0` as the identity
for `r = 0` and as zero otherwise. -/
theorem weylZeroEquiv_E_smul (i : I) (r : ℕ) (w : WeylModule C B ζ 0) :
    weylZeroEquiv C B ζ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • w) =
      (if r = 0 then 1 else 0) * weylZeroEquiv C B ζ w := by
  split_ifs with hr
  · rw [hr, RestrictedUq.E_zero, one_smul, one_mul]
  · rw [eq_smul_highestWeightVector C B ζ w, smul_comm,
      WeylModule.E_smul_highestWeightVector C B ζ 0 i hr, smul_zero, map_zero, zero_mul]

/-- The divided power `F_i^(r)` acts on the Weyl module of highest weight `0` as the identity
for `r = 0` and as zero otherwise. -/
theorem weylZeroEquiv_F_smul (i : I) (r : ℕ) (w : WeylModule C B ζ 0) :
    weylZeroEquiv C B ζ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • w) =
      (if r = 0 then 1 else 0) * weylZeroEquiv C B ζ w := by
  split_ifs with hr
  · rw [hr, RestrictedUq.F_zero, one_smul, one_mul]
  · rw [eq_smul_highestWeightVector C B ζ w, smul_comm,
      F_smul_highestWeightVector_zero C B ζ i hr, smul_zero, map_zero, zero_mul]

/-- The elements `K_μ` act as the identity on the Weyl module of highest weight `0`. -/
theorem K_smul_weylZero (μ : I →₀ ℤ) (w : WeylModule C B ζ 0) :
    RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • w = w := by
  rw [eq_smul_highestWeightVector C B ζ w, smul_comm, WeylModule.K_smul_highestWeightVector,
    CartanDatum.weight_zero, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul]

end WeylZero

section Trivial

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The coordinate on the highest weight vector is an isomorphism from the Weyl module of
highest weight `0` to the trivial representation. -/
theorem isRepHom_weylZeroEquiv :
    Hopf.IsRepHom (WeylModule.action C B ζ 0)
      (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ))
      (weylZeroEquiv C B ζ).toLinearMap := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators _ B ζ) ?_
  rintro a ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
  · refine LinearMap.ext fun w => ?_
    change weylZeroEquiv C B ζ (RestrictedUq.E (RootDatum.rootLattice C) B ζ p.1 p.2 • w) =
      Coalgebra.counit (R := B) (RestrictedUq.E (RootDatum.rootLattice C) B ζ p.1 p.2) *
        weylZeroEquiv C B ζ w
    rw [weylZeroEquiv_E_smul, RestrictedUq.counit_E]
  · refine LinearMap.ext fun w => ?_
    change weylZeroEquiv C B ζ (RestrictedUq.F (RootDatum.rootLattice C) B ζ p.1 p.2 • w) =
      Coalgebra.counit (R := B) (RestrictedUq.F (RootDatum.rootLattice C) B ζ p.1 p.2) *
        weylZeroEquiv C B ζ w
    rw [weylZeroEquiv_F_smul, RestrictedUq.counit_F]
  · refine LinearMap.ext fun w => ?_
    change weylZeroEquiv C B ζ (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • w) =
      Coalgebra.counit (R := B) (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ) *
        weylZeroEquiv C B ζ w
    rw [K_smul_weylZero, RestrictedUq.counit_K, one_mul]

/-- Every element `a` of the restricted quantum group acts on the Weyl module of highest weight
`0` as the scalar `ε a`. -/
theorem action_weylZero_apply (a : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (w : WeylModule C B ζ 0) :
    WeylModule.action C B ζ 0 a w = Coalgebra.counit (R := B) a • w := by
  apply (weylZeroEquiv C B ζ).injective
  rw [map_smul]
  exact (isRepHom_weylZeroEquiv C B ζ).apply a w

/-- The dual of the Weyl module of highest weight `0` is free of rank one: the evaluation at
the highest weight vector. -/
noncomputable def dualWeylZeroEquiv : Module.Dual B (WeylModule C B ζ 0) ≃ₗ[B] B :=
  (weylZeroEquiv C B ζ).symm.dualMap.trans (LinearMap.ringLmapEquivSelf B B B)

/-- The evaluation at the highest weight vector is an isomorphism from the dual of the Weyl
module of highest weight `0` to the trivial representation. -/
theorem isRepHom_dualWeylZeroEquiv :
    Hopf.IsRepHom (Hopf.dualRep (WeylModule.action C B ζ 0))
      (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ))
      (dualWeylZeroEquiv C B ζ).toLinearMap := by
  intro a
  refine LinearMap.ext fun φ => ?_
  change φ (WeylModule.action C B ζ 0 (HopfAlgebra.antipode B a) ((weylZeroEquiv C B ζ).symm 1)) =
    Coalgebra.counit (R := B) a * φ ((weylZeroEquiv C B ζ).symm 1)
  rw [action_weylZero_apply, map_smul, HopfAlgebra.counit_antipode, smul_eq_mul]

/-- The trivial representation has a Weyl filtration: it is the Weyl module of highest weight
`0`. -/
theorem hasWeylFiltration_trivialRep :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
      Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
    HasWeylFiltration C B ζ B := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
    Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
  exact hasFiltration_of_linearEquiv_apply _ (i := ⟨0, fun _ => le_rfl⟩)
    ((isRepHom_weylZeroEquiv C B ζ).toLinearEquiv (weylZeroEquiv C B ζ)).symm

/-- The trivial representation has a dual Weyl filtration: it is the dual of the Weyl module
of highest weight `0`. -/
theorem hasDualWeylFiltration_trivialRep :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
      Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
    HasDualWeylFiltration C B ζ B := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
    Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
  exact hasFiltration_of_linearEquiv_apply _ (i := ⟨0, fun _ => le_rfl⟩)
    ((isRepHom_dualWeylZeroEquiv C B ζ).toLinearEquiv (dualWeylZeroEquiv C B ζ)).symm

/-- The trivial representation is a tilting module, for every Cartan datum and at every value
of the parameter. -/
theorem isTilting_trivialRep :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
      Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
    IsTilting C B ζ B :=
  ⟨hasWeylFiltration_trivialRep C B ζ, hasDualWeylFiltration_trivialRep C B ζ⟩

end Trivial

section Weights

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- Every element of the trivial representation has weight `0`. -/
theorem weightSpace_trivialRep_zero :
    RestrictedUq.weightSpace
      (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)) 0 = ⊤ := by
  refine eq_top_iff.2 fun v _ i => ⟨?_, fun t => ?_⟩
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_K, one_mul, Pi.zero_apply, zpow_zero,
      Units.val_one, one_smul]
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_kBinomial, Pi.zero_apply, smul_eq_mul]

/-- The trivial representation is of type 1. -/
theorem isTypeOne_trivialRep :
    RestrictedUq.IsTypeOne (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)) :=
  eq_top_iff.2 ((weightSpace_trivialRep_zero C B ζ).ge.trans (le_iSup _ 0))

/-- Over a field, `0` is the only weight of the trivial representation, at every value of the
parameter. -/
theorem eq_zero_of_weightSpace_trivialRep_ne_bot {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
    {y : I → ℤ}
    (h : RestrictedUq.weightSpace
      (Hopf.trivialRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) y ≠ ⊥) : y = 0 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  funext i
  by_contra hi
  obtain ⟨t, ht, hne⟩ := exists_qBinomialInt_ne_zero (ζ ^ C.d i) hi
  have h2 := (hv i).2 t
  rw [Hopf.trivialRep_apply, RestrictedUq.counit_kBinomial_zero, if_neg ht, zero_mul,
    smul_eq_mul] at h2
  exact hne ((mul_eq_zero.1 h2.symm).resolve_right hv0)

end Weights

end Tilting
