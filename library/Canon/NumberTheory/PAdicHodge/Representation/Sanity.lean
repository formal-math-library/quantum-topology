import Canon.NumberTheory.PAdicHodge.Representation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Instances.ZMultiples

open IsLocalRing
open scoped NNReal

namespace PAdicHodgeRepresentationSanity

section PAdicField

variable (p : ℕ) [hp : Fact p.Prime]

/-- `v(x) = log p · v_p(x)` on `ℚ_[p]`, the valuation with `e^{-v} = ‖·‖`. -/
noncomputable def vp : AddValuation ℚ_[p] (WithTop ℝ) :=
  AddValuation.map ((AddMonoidHom.mulLeft (Real.log p)).comp (Int.castAddHom ℝ)).withTopMap rfl
    (fun s t hst => by
      induction t using WithTop.recTopCoe with
      | top => exact le_top
      | coe t =>
        induction s using WithTop.recTopCoe with
        | top => exact absurd hst (by simp)
        | coe s =>
          exact WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_left
            (Int.cast_le.2 (WithTop.coe_le_coe.1 hst))
            (Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le))))
    (Padic.addValuation (p := p))

/-- `log p > 0`. -/
theorem log_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)

/-- `v(x) = log p · v_p(x)` for `x ≠ 0`. -/
theorem vp_apply {x : ℚ_[p]} (hx : x ≠ 0) :
    vp p x = ((Real.log p * x.valuation : ℝ) : WithTop ℝ) := by
  show WithTop.map ((AddMonoidHom.mulLeft (Real.log p)).comp (Int.castAddHom ℝ))
    (Padic.addValuation x) = _
  rw [Padic.addValuation.apply hx]
  rfl

/-- `v(p) = log p`. -/
theorem vp_p : vp p p = ((Real.log p : ℝ) : WithTop ℝ) := by
  rw [vp_apply p (by exact_mod_cast hp.out.ne_zero), Padic.valuation_p]
  simp

/-- `log p · v_p` is a valuation of height one. -/
theorem vp_isHeightOne : (vp p).IsHeightOne where
  top_iff a := by
    refine ⟨fun h => ?_, fun h => by subst h; exact AddValuation.map_zero _⟩
    by_contra ha
    rw [vp_apply p ha] at h
    exact WithTop.coe_ne_top h
  exists_ne_zero_ne_top := ⟨p, by rw [vp_p]; simp [(log_pos p).ne']⟩

/-- `log p · v_p` is discrete. -/
theorem vp_isDiscrete : (vp p).IsDiscrete where
  toIsHeightOne := vp_isHeightOne p
  discreteTopology := by
    refine DiscreteTopology.of_subset
      (inferInstance : DiscreteTopology (AddSubgroup.zmultiples (Real.log p))) ?_
    rintro r ⟨x, hx⟩
    by_cases h0 : x = 0
    · rw [h0, AddValuation.map_zero] at hx
      exact absurd hx.symm WithTop.coe_ne_top
    · rw [vp_apply p h0, WithTop.coe_inj] at hx
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨x.valuation, by rw [zsmul_eq_mul, ← hx, mul_comm]⟩

/-- `e^{-v}` is the `p`-adic norm. -/
theorem vp_expNeg : (vp p).expNeg = NormedField.valuation := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [AddValuation.expNeg_apply, NormedField.valuation_apply]
    simp only [vp_apply p hx, WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnnorm, Padic.norm_eq_zpow_neg_valuation hx,
      ← Real.rpow_intCast, Real.rpow_def_of_pos (by exact_mod_cast hp.out.pos)]
    congr 1
    push_cast
    ring

/-- The valuation uniformity of `log p · v_p` is the metric one. -/
theorem uniformSpace_vp : (vp p).valued.toUniformSpace = (inferInstance : UniformSpace ℚ_[p]) := by
  rw [AddValuation.valued, vp_expNeg]
  exact (let _ : Valued ℚ_[p] ℝ≥0 := NormedField.toValued; Valued.toUniformSpace_eq ℚ_[p] ℝ≥0).symm

/-- `ℚ_[p]` valued by `log p · v_p`. -/
noncomputable def padicField : ValuationField ℚ_[p] := ⟨vp p, vp_isHeightOne p⟩

/-- The residue field of `ℚ_[p]` is finite. -/
theorem residueField_finite :
    Finite (IsLocalRing.ResidueField (NormedField.valuation (K := ℚ_[p])).valuationSubring) := by
  set R := (NormedField.valuation (K := ℚ_[p])).valuationSubring
  refine Finite.of_surjective (fun i : Fin p => ((i : ℕ) : IsLocalRing.ResidueField R)) fun y => ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal R) y
  have hr : ‖(r : ℚ_[p])‖ ≤ 1 := by
    have h := (Valuation.mem_valuationSubring_iff _ _).1 r.2
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at h
    exact h
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range (⟨r, hr⟩ : ℤ_[p])
  have h2 : ‖(r : ℚ_[p]) - n‖ < 1 := by
    have := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hmem)
    exact this
  have h : (n : R) - r ∈ IsLocalRing.maximalIdeal R := by
    rw [Valuation.mem_maximalIdeal_iff, NormedField.valuation_apply, ← NNReal.coe_lt_coe,
      coe_nnnorm, NNReal.coe_one]
    have h3 : (((n : R) - r : R) : ℚ_[p]) = (n : ℚ_[p]) - r := by simp
    rw [h3, norm_sub_rev]
    exact h2
  exact ⟨⟨n, hn⟩, (map_natCast (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) n).symm.trans
    (Ideal.Quotient.eq.2 h)⟩

/-- The residue field of `ℚ_[p]` has characteristic `p`. -/
theorem residueField_charP :
    CharP (IsLocalRing.ResidueField (NormedField.valuation (K := ℚ_[p])).valuationSubring) p := by
  set R := (NormedField.valuation (K := ℚ_[p])).valuationSubring
  have hmem : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [Valuation.mem_maximalIdeal_iff, NormedField.valuation_apply, ← NNReal.coe_lt_coe,
      coe_nnnorm, NNReal.coe_one]
    simpa using Padic.norm_p_lt_one (p := p)
  have h0 : IsLocalRing.residue R (p : R) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hmem
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using h0)

/-- `ℚ_[p]` with `log p · v_p` is a local field (Fontaine–Ouyang, Example A.17). -/
theorem padic_isLocalField : (padicField p).IsLocalField where
  completeSpace := by
    show @CompleteSpace ℚ_[p] (vp p).valued.toUniformSpace
    rw [uniformSpace_vp]
    exact (inferInstance : CompleteSpace ℚ_[p])
  isDiscrete := vp_isDiscrete p
  perfectField := by
    show PerfectField (IsLocalRing.ResidueField (vp p).expNeg.valuationSubring)
    rw [vp_expNeg]
    have := residueField_finite p
    infer_instance
  exists_charP := ⟨p, hp.out, by
    show CharP (IsLocalRing.ResidueField (vp p).expNeg.valuationSubring) p
    rw [vp_expNeg]
    exact residueField_charP p⟩

/-- `ℚ_p` with its `p`-adic valuation is a `p`-adic field.
Catalogue: nt-def-p-adic-field-sanity-1. -/
theorem padicField_isPAdicField : (padicField p).IsPAdicField p where
  toIsLocalField := padic_isLocalField p
  charZero := inferInstance
  charP_residueField := by
    show CharP (IsLocalRing.ResidueField (vp p).expNeg.valuationSubring) p
    rw [vp_expNeg]
    exact residueField_charP p

/-- Non-instance: no valued field of characteristic `p` (e.g. `𝔽_p((t))`) is a `p`-adic field.
Catalogue: nt-def-p-adic-field-sanity-2. -/
theorem not_isPAdicField_of_charP {K : Type*} [Field K] [CharP K p] (F : ValuationField K) :
    ¬ F.IsPAdicField p := fun h => by
  have := h.charZero
  exact (Nat.cast_ne_zero.2 hp.out.ne_zero) (CharP.cast_eq_zero K p)

/-- Test, concrete instance: `ℚ_2` with its `2`-adic valuation is a `2`-adic field. Catches a
definition with no inhabitant at a concrete prime.
Catalogue: nt-def-p-adic-field. -/
theorem padicField_two_isPAdicField : (padicField 2).IsPAdicField 2 :=
  padicField_isPAdicField 2

omit hp in
/-- Characterisation: the residue characteristic `p` of a `p`-adic field is prime, so for `p` not
a prime there is no `p`-adic field. Catches a residue-characteristic clause not tied to `p`.
Catalogue: nt-def-p-adic-field. -/
theorem prime_of_isPAdicField {K : Type*} [Field K] {F : ValuationField K} {q : ℕ}
    (h : F.IsPAdicField q) : q.Prime := by
  obtain ⟨r, hr, hc⟩ := h.exists_charP
  rwa [CharP.eq _ h.charP_residueField hc]

omit hp in
/-- Characterisation: the residue characteristic of a `p`-adic field is `p`, so a field is a
`p`-adic field for at most one `p`.
Catalogue: nt-def-p-adic-field-sanity-3. -/
theorem isPAdicField_unique {K : Type*} [Field K] {F : ValuationField K} {q : ℕ}
    (h : F.IsPAdicField p) (h' : F.IsPAdicField q) : p = q :=
  CharP.eq _ h.charP_residueField h'.charP_residueField

end PAdicField

section Cyclotomic

/-- `g(ζ) = ζ^{χ(g) mod p^n}` for every `p^n`-th root of unity `ζ ∈ K^s`, `p ≠ char K`.
Catalogue: nt-def-p-adic-cyclotomic-character-sanity-1. -/
theorem galoisCyclotomicCharacter_spec (p : ℕ) [Fact p.Prime] (K Ks : Type*) [Field K] [Field Ks]
    [Algebra K Ks] [IsSepClosure K Ks] [NeZero (p : K)] (g : Field.absoluteGaloisGroupOf K Ks)
    {n : ℕ} (ζ : Ks) (hζ : ζ ^ p ^ n = 1) :
    g ζ = ζ ^ (((Field.galoisCyclotomicCharacter p K Ks g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow n).val := by
  have : IsSepClosed Ks := IsSepClosure.sep_closed (k := K) (K := Ks)
  have : NeZero (p : Ks) := ⟨by
    rw [← map_natCast (algebraMap K Ks)]
    exact (map_ne_zero _).2 (NeZero.ne _)⟩
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ Ks g) ζ hζ

/-- `𝔽̄_2`. -/
abbrev L2 : Type := AlgebraicClosure (ZMod 2)

/-- `3 ≠ 0` in `𝔽_2`. -/
instance : NeZero ((3 : ℕ) : ZMod 2) := ⟨by decide⟩

/-- The arithmetic Frobenius `x ↦ x²` of `G_{𝔽_2} = Gal(𝔽̄_2/𝔽_2)`. -/
noncomputable abbrev frob2 : Field.absoluteGaloisGroupOf (ZMod 2) L2 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) L2

/-- Test (`χ_ℓ(Frob_q) = q` for `q ≠ ℓ`): the `3`-adic cyclotomic character of `𝔽_2` sends the
arithmetic Frobenius to `2`.
Catalogue: nt-def-p-adic-cyclotomic-character-sanity-2. -/
theorem galoisCyclotomicCharacter_frobenius :
    ((Field.galoisCyclotomicCharacter 3 (ZMod 2) L2 frob2 : ℤ_[3]ˣ) : ℤ_[3]) = 2 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  change PadicInt.toZModPow n
    ((cyclotomicCharacter L2 3 (MulSemiringAction.toRingAut _ L2 frob2) : ℤ_[3]ˣ) : ℤ_[3]) = _
  rw [cyclotomicCharacter.toZModPow, map_ofNat]
  symm
  apply modularCyclotomicCharacter.unique
  intro t ht
  have ht' : (t : L2) ^ 3 ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  have h2 : (2 : ZMod (3 ^ n)).val = 2 % 3 ^ n := ZMod.val_natCast _ 2
  show frob2 (t : L2) = _
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card, h2]
  exact pow_eq_pow_mod 2 ht'

/-- Degenerate case: for `p = char K` the `p`-adic cyclotomic character
is trivial, `K^s` having no primitive `p`-th root of unity. Catches a definition that does not take
Mathlib's trivial branch there.
Catalogue: nt-def-p-adic-cyclotomic-character-sanity-3. -/
theorem galoisCyclotomicCharacter_eq_one_of_charP (p : ℕ) [Fact p.Prime] (K Ks : Type*) [Field K]
    [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] [CharP K p] :
    Field.galoisCyclotomicCharacter p K Ks = 1 := by
  have : CharP Ks p := (Algebra.charP_iff K Ks p).1 inferInstance
  have H : ¬ ∀ i : ℕ, ∃ ζ : Ks, IsPrimitiveRoot ζ (p ^ i) := by
    intro H
    obtain ⟨ζ, hζ⟩ := H 1
    rw [pow_one] at hζ
    exact hζ.neZero'.out (CharP.cast_eq_zero Ks p)
  refine ContinuousMonoidHom.ext fun g => Units.ext ?_
  change cyclotomicCharacter.toFun p (MulSemiringAction.toRingAut _ Ks g) = 1
  rw [cyclotomicCharacter.toFun, dif_neg H]

end Cyclotomic

section TateTwist

variable (p : ℕ) [Fact p.Prime] {K Ks k V : Type*} [Field K] [Field Ks] [Algebra K Ks]
  [IsSepClosure K Ks] [CommRing k] [Algebra ℤ_[p] k] [AddCommGroup V] [Module k V]

/-- Degenerate case: `M(0) = M`.
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module-sanity-1. -/
theorem tateTwist_zero (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V) :
    ρ.padicTateTwist p 0 = ρ := by
  refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
  change ((Units.map (algebraMap ℤ_[p] k).toMonoidHom
    (Field.galoisCyclotomicCharacter p K Ks g ^ (0 : ℤ)) : kˣ) : k) • ρ g v = ρ g v
  rw [zpow_zero, map_one, Units.val_one, one_smul]

/-- Characterisation: `M(r)(s) = M(r + s)`.
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module-sanity-2. -/
theorem tateTwist_tateTwist (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V)
    (r s : ℤ) : (ρ.padicTateTwist p r).padicTateTwist p s = ρ.padicTateTwist p (r + s) := by
  refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
  change ((Units.map (algebraMap ℤ_[p] k).toMonoidHom
      (Field.galoisCyclotomicCharacter p K Ks g ^ s) : kˣ) : k) •
      ((Units.map (algebraMap ℤ_[p] k).toMonoidHom
        (Field.galoisCyclotomicCharacter p K Ks g ^ r) : kˣ) : k) • ρ g v =
    ((Units.map (algebraMap ℤ_[p] k).toMonoidHom
      (Field.galoisCyclotomicCharacter p K Ks g ^ (r + s)) : kˣ) : k) • ρ g v
  rw [smul_smul, zpow_add, map_mul, Units.val_mul, mul_comm]

/-- The arithmetic Frobenius of `𝔽_2` acts on `ℤ_3(1)` by `2`.
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module-sanity-3. -/
theorem tateTwistPadicInt_frobenius :
    Field.tateTwistPadicInt 3 (ZMod 2) L2 1 frob2 1 = 2 := by
  change ((Units.map (algebraMap ℤ_[3] ℤ_[3]).toMonoidHom
    (Field.galoisCyclotomicCharacter 3 (ZMod 2) L2 frob2 ^ (1 : ℤ)) : ℤ_[3]ˣ) : ℤ_[3]) •
      (1 : ℤ_[3]) = 2
  rw [zpow_one, smul_eq_mul, mul_one]
  exact galoisCyclotomicCharacter_frobenius

/-- Test (Brinon–Conrad, Example 1.2.2, rank one): `ℤ_p(r)` is a continuous representation of
`G_K` on a finitely generated `ℤ_p`-module, an object of `Rep_{ℤ_p}(G_K)`.
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module-sanity-4. -/
theorem tateTwistPadicInt_mem {K Ks : Type} [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] (r : ℤ) :
    ∃ X : FGPadicIntRep p (Field.absoluteGaloisGroupOf K Ks),
      X.obj = Rep.of (Field.tateTwistPadicInt p K Ks r) := by
  refine ⟨⟨Rep.of (Field.tateTwistPadicInt p K Ks r), Module.Finite.self ℤ_[p], ?_⟩, rfl⟩
  change @Continuous _ ℤ_[p]
    (@instTopologicalSpaceProd _ ℤ_[p] _ (moduleTopology ℤ_[p] ℤ_[p]))
    (moduleTopology ℤ_[p] ℤ_[p])
    (fun x : Field.absoluteGaloisGroupOf K Ks × ℤ_[p] => Field.tateTwistPadicInt p K Ks r x.1 x.2)
  rw [← eq_moduleTopology ℤ_[p] ℤ_[p]]
  refine Continuous.congr (f := fun x : Field.absoluteGaloisGroupOf K Ks × ℤ_[p] =>
    ((Field.galoisCyclotomicCharacter p K Ks x.1 ^ r : ℤ_[p]ˣ) : ℤ_[p]) * x.2) ?_ fun x => rfl
  exact ((Units.continuous_val.comp
    ((map_continuous (Field.galoisCyclotomicCharacter p K Ks)).zpow r)).comp
      continuous_fst).mul continuous_snd

/-- Degenerate case: for `p = char K` the basis-fixed `ℤ_p(r)` is `ℤ_p`
with the trivial action (the source's `ℤ_p(1) = lim μ_{p^n}(K^s)` is `0` there).
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module-sanity-5. -/
theorem tateTwistPadicInt_of_charP [CharP K p] (r : ℤ) :
    Field.tateTwistPadicInt p K Ks r = Representation.trivial ℤ_[p] _ ℤ_[p] := by
  refine MonoidHom.ext fun g => LinearMap.ext fun x => ?_
  change ((Units.map (algebraMap ℤ_[p] ℤ_[p]).toMonoidHom
    (Field.galoisCyclotomicCharacter p K Ks g ^ r) : ℤ_[p]ˣ) : ℤ_[p]) • x = x
  rw [galoisCyclotomicCharacter_eq_one_of_charP p K Ks]
  change ((Units.map (algebraMap ℤ_[p] ℤ_[p]).toMonoidHom ((1 : ℤ_[p]ˣ) ^ r) : ℤ_[p]ˣ) : ℤ_[p]) •
    x = x
  rw [one_zpow, map_one, Units.val_one, one_smul]

end TateTwist

section FGPadicIntRep

variable (p : ℕ) [Fact p.Prime]

/-- Characterisation: a torsion module is allowed: `ℤ_p/p` with the trivial action of any
topological group is an object of `Rep_{ℤ_p}(Γ)`.
Catalogue: nt-def-continuous-galois-representation-on-a-finitely-generated-z-p-sanity-1. -/
theorem torsion_mem (Γ : Type) [Group Γ] [TopologicalSpace Γ] :
    ∃ X : FGPadicIntRep p Γ, X.obj =
      Rep.of (Representation.trivial ℤ_[p] Γ (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) :=
  ⟨⟨Rep.of _, Module.Finite.of_surjective _ (Submodule.mkQ_surjective _),
    by
      let : TopologicalSpace (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := moduleTopology ℤ_[p] _
      exact continuous_snd.congr fun _ => rfl⟩, rfl⟩

/-- The sign representation of `ℤˣ = {±1}` on `ℤ_p`. -/
noncomputable def signRep : Representation ℤ_[p] ℤˣ ℤ_[p] where
  toFun u := ((u : ℤ) : ℤ_[p]) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by
    refine LinearMap.ext fun x => ?_
    simp [mul_smul, mul_left_comm]

/-- Non-instance: the sign representation of `{±1}` with the indiscrete topology is not
continuous, so it is not an object of `Rep_{ℤ_p}({±1})`.
Catalogue: nt-def-continuous-galois-representation-on-a-finitely-generated-z-p-sanity-2. -/
theorem signRep_not_mem : ¬ ∃ X : @FGPadicIntRep p _ ℤˣ _ ⊤, X.obj = Rep.of (signRep p) := by
  let : TopologicalSpace ℤˣ := ⊤
  rintro ⟨X, hV⟩
  cases X
  rename_i V hP
  have hc := hP.2
  change V = Rep.of (signRep p) at hV
  subst hV
  change @Continuous (ℤˣ × ℤ_[p]) ℤ_[p]
    (@instTopologicalSpaceProd ℤˣ ℤ_[p] ⊤ (moduleTopology ℤ_[p] ℤ_[p]))
    (moduleTopology ℤ_[p] ℤ_[p]) (fun x => signRep p x.1 x.2) at hc
  rw [← eq_moduleTopology ℤ_[p] ℤ_[p]] at hc
  have h1 : Continuous fun u : ℤˣ => signRep p u 1 :=
    hc.comp (continuous_id.prodMk continuous_const)
  have h2 : @IsOpen ℤˣ ⊤ ((fun u : ℤˣ => signRep p u 1) ⁻¹' {1}ᶜ) :=
    isOpen_compl_singleton.preimage h1
  have hneg : signRep p (-1) 1 = -1 := by simp [signRep]
  rcases (TopologicalSpace.isOpen_top_iff _).1 h2 with h | h
  · have hm : (-1 : ℤˣ) ∈ (fun u : ℤˣ => signRep p u 1) ⁻¹' {1}ᶜ := by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hneg]
      norm_num
    rw [h] at hm
    exact hm
  · have hm : (1 : ℤˣ) ∈ (fun u : ℤˣ => signRep p u 1) ⁻¹' {1}ᶜ := by
      rw [h]
      trivial
    simp at hm

/-- Degenerate case: `Λ = 0` with the trivial action is an object.
Catalogue: nt-def-continuous-galois-representation-on-a-finitely-generated-z-p-sanity-4. -/
theorem zero_mem (Γ : Type) [Group Γ] [TopologicalSpace Γ] :
    ∃ X : FGPadicIntRep p Γ, X.obj = Rep.of (Representation.trivial ℤ_[p] Γ PUnit) :=
  ⟨⟨Rep.of _, Module.Finite.of_surjective (0 : ℤ_[p] →ₗ[ℤ_[p]] PUnit) fun _ => ⟨0, rfl⟩,
    by
      let : TopologicalSpace PUnit := moduleTopology ℤ_[p] _
      exact continuous_of_const fun _ _ => rfl⟩, rfl⟩

/-- Test (Brinon–Conrad, Example 1.2.2, rank one): `ℤ_p` with `Γ` acting through a character
`ψ : Γ → ℤ_p^×` is an object of `Rep_{ℤ_p}(Γ)` iff `ψ` is continuous.
Catalogue: nt-def-continuous-galois-representation-on-a-finitely-generated-z-p-sanity-5. -/
theorem character_mem_iff (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (ψ : Γ →* ℤ_[p]ˣ) :
    (∃ X : FGPadicIntRep p Γ,
      X.obj = Rep.of ((Representation.trivial ℤ_[p] Γ ℤ_[p]).twist ψ)) ↔ Continuous ψ := by
  have key : (letI := moduleTopology ℤ_[p] ℤ_[p]
      Continuous fun x : Γ × ℤ_[p] => (Representation.trivial ℤ_[p] Γ ℤ_[p]).twist ψ x.1 x.2) ↔
      Continuous fun x : Γ × ℤ_[p] => ((ψ x.1 : ℤ_[p]ˣ) : ℤ_[p]) * x.2 := by
    rw [← eq_moduleTopology ℤ_[p] ℤ_[p]]
    rfl
  have hval : Continuous ψ ↔ Continuous fun g => ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) := by
    refine ⟨fun h => Units.continuous_val.comp h, fun h => Units.continuous_iff.2 ⟨h, ?_⟩⟩
    exact (h.comp continuous_inv).congr fun g => by rw [Function.comp_apply, map_inv]
  rw [hval]
  constructor
  · rintro ⟨⟨V, hP⟩, hV⟩
    change V = _ at hV
    subst hV
    have h := (key.1 hP.2).comp (continuous_id.prodMk (continuous_const (y := (1 : ℤ_[p]))))
    simpa only [Function.comp_def, id, mul_one] using h
  · intro h
    have hc : Continuous fun x : Γ × ℤ_[p] => ((ψ x.1 : ℤ_[p]ˣ) : ℤ_[p]) * x.2 :=
      (h.comp continuous_fst).mul continuous_snd
    exact ⟨⟨Rep.of ((Representation.trivial ℤ_[p] Γ ℤ_[p]).twist ψ),
      Module.Finite.self ℤ_[p], key.2 hc⟩, rfl⟩

end FGPadicIntRep

section Ramified

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Degenerate case: the trivial representation is not infinitely ramified.
Catalogue: nt-def-infinitely-ramified-representation-sanity-1. -/
theorem trivial_not_isInfinitelyRamified (O : Type*) {K Ks : Type*} [CommRing O]
    [HenselianLocalRing O] [Field K] [Field Ks] [Algebra O K] [IsFractionRing O K] [Algebra K Ks]
    [Algebra O Ks] [IsScalarTower O K Ks] [IsSepClosure K Ks] :
    ¬ (Representation.trivial k (Field.absoluteGaloisGroupOf K Ks) V).IsInfinitelyRamified O :=
  fun h => h ((Set.finite_singleton (1 : Module.End k V)).subset (by rintro _ ⟨g, -, rfl⟩; rfl))

/-- Non-instance: over a field `𝒪 = K` (trivial valuation) the inertia group is trivial, so no
representation of `G_K`, however large its image, is infinitely ramified.
Catalogue: nt-def-infinitely-ramified-representation-sanity-2. -/
theorem not_isInfinitelyRamified_of_field {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V) :
    ¬ ρ.IsInfinitelyRamified K := by
  intro h
  refine h ((Set.finite_singleton (1 : Module.End k V)).subset ?_)
  rintro _ ⟨g, hg, rfl⟩
  have hg1 : g = 1 := by
    refine AlgEquiv.ext fun x => ?_
    have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have h0 := AddSubgroup.mem_inertia.1 hg ⟨x, hx⟩
    rw [Submodule.mem_toAddSubgroup, IsLocalRing.integralClosureMaximalIdeal,
      IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot,
      Ideal.radical_bot_of_isReduced, Ideal.mem_bot, sub_eq_zero] at h0
    exact congrArg Subtype.val h0
  subst hg1
  simp

/-- Characterisation: a representation injective on `G_K` is infinitely ramified as soon as the
inertia group is infinite. Catches a definition admitting nothing (body `False`), which the two
negative propositions above do not.
Catalogue: nt-def-infinitely-ramified-representation-sanity-4. -/
theorem isInfinitelyRamified_of_injective (O : Type*) {K Ks : Type*} [CommRing O]
    [HenselianLocalRing O] [Field K] [Field Ks] [Algebra O K] [IsFractionRing O K] [Algebra K Ks]
    [Algebra O Ks] [IsScalarTower O K Ks] [IsSepClosure K Ks]
    (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V) (hρ : Function.Injective ρ)
    (hI : (HenselianLocalRing.inertiaGroup O K Ks :
      Set (Field.absoluteGaloisGroupOf K Ks)).Infinite) :
    ρ.IsInfinitelyRamified O :=
  hI.image hρ.injOn

end Ramified

end PAdicHodgeRepresentationSanity
