import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.RootsOfUnity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RootsOfUnity

/-!
# Roots of unity on a quotient stack

At each point of a chart a root of unity of order `ℓ ^ m` is a multiple of a primitive root of the
algebraically closed field `F`, and the multiple is a locally constant function of the point. The
Frobenius automorphism acts on the roots of unity by multiplication by the number of elements
of `k`.

## Main definitions

* `WebsterWilliamson.QuotientStack.rootFunction`: the locally constant function of a root of unity.

## Main results

* `WebsterWilliamson.QuotientStack.injective_rootFunction`: the function determines the root.
* `WebsterWilliamson.QuotientStack.rootIndex_restriction`: the function of a restriction.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {ℓ m : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {Z : Set (SemiInvariant S)}

section Point

variable [IsAlgClosed F] {p : Chart S F}

/-- The value of a unit at a point. -/
def evalUnit (P : p.locus Z) :
    Additive (p.locusRing Z)ˣ →+ Additive (p.ring ⧸ P.1.asIdeal)ˣ :=
  (Units.map (Ideal.Quotient.factor ((p.mem_locus_iff Z).1 P.2)).toMonoidHom).toAdditive

variable (ℓ) in
/-- The generator of the group of the roots of unity at a point. -/
def rootAt (P : p.locus Z) : PowerTorsion ℓ p.level (Additive (p.ring ⧸ P.1.asIdeal)ˣ) :=
  PowerTorsion.map le_rfl (Units.map (algebraMap F (p.ring ⧸ P.1.asIdeal)).toMonoidHom).toAdditive
    (rootOfUnity k F ℓ p.level)

theorem bijective_multiples_rootAt (P : p.locus Z) :
    Function.Bijective (rootAt ℓ P).multiples := by
  refine PowerTorsion.bijective_multiples ?_
  have h : (rootAt ℓ P).val = (Units.map (algebraMap F _).toMonoidHom).toAdditive
    (rootOfUnity k F ℓ p.level).val := PowerTorsion.val_map_rfl _ _
  rw [h]
  exact (isPrimitiveRoot_rootOfUnity k F ℓ p.level).map_of_injective
    (Units.map_injective (algebraMap F (p.ring ⧸ P.1.asIdeal)).injective)

/-- The exponent of a root of unity at a point. -/
def rootIndex (P : p.locus Z) : PowerTorsion ℓ p.level (Additive (p.locusRing Z)ˣ) →ₗ[ℤ_[ℓ]]
    ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level :=
  (LinearEquiv.ofBijective _ (bijective_multiples_rootAt P)).symm.toLinearMap ∘ₗ
    PowerTorsion.map le_rfl (evalUnit P)

theorem multiples_rootIndex (P : p.locus Z)
    (x : PowerTorsion ℓ p.level (Additive (p.locusRing Z)ˣ)) :
    (rootAt ℓ P).multiples (rootIndex P x) = PowerTorsion.map le_rfl (evalUnit P) x :=
  (LinearEquiv.ofBijective _ (bijective_multiples_rootAt P)).apply_symm_apply _

theorem rootIndex_eq_mk_iff (P : p.locus Z)
    (x : PowerTorsion ℓ p.level (Additive (p.locusRing Z)ˣ)) (r : ℤ_[ℓ]) :
    rootIndex P x = Submodule.Quotient.mk r ↔
      Ideal.Quotient.factor ((p.mem_locus_iff Z).1 P.2) x.val.toMul.val =
        algebraMap F _ (r • rootOfUnity k F ℓ p.level).val.toMul.val := by
  rw [← (bijective_multiples_rootAt P).1.eq_iff, multiples_rootIndex]
  have h : (rootAt ℓ P).multiples (Submodule.Quotient.mk r) =
      PowerTorsion.map le_rfl (Units.map (algebraMap F _).toMonoidHom).toAdditive
        (r • rootOfUnity k F ℓ p.level) := (map_smul (PowerTorsion.map _ _) r _).symm
  rw [h, PowerTorsion.ext_iff, PowerTorsion.val_map_rfl, PowerTorsion.val_map_rfl]
  exact Units.ext_iff

theorem isLocallyConstant_rootIndex (x : PowerTorsion ℓ p.level (Additive (p.locusRing Z)ˣ)) :
    IsLocallyConstant fun P : p.locus Z ↦ rootIndex P x := by
  have : Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level) :=
    .of_surjective (fun i : Fin (ℓ ^ p.level) ↦ Ideal.Quotient.mk _ (i : ℤ_[ℓ])) fun r ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨⟨r.appr p.level, r.appr_lt p.level⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
      rw [Ideal.span_singleton_pow]
      exact r.appr_spec p.level
  intro s
  rw [← isClosed_compl_iff, ← Set.preimage_compl, ← Set.biUnion_preimage_singleton]
  refine (Set.toFinite _).isClosed_biUnion fun r _ ↦ ?_
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val.toMul.val
  convert (PrimeSpectrum.isClosed_zeroLocus
    {a - algebraMap F _ (r • rootOfUnity k F ℓ p.level).val.toMul.val}).preimage
      continuous_subtype_val
  ext P
  refine (rootIndex_eq_mk_iff P x r).trans ?_
  rw [← ha, Ideal.Quotient.factor_mk, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus,
    Set.singleton_subset_iff]
  exact Ideal.Quotient.eq

variable (ℓ Z p) in
/-- The locally constant function of the exponents of a root of unity. -/
def rootFunction : PowerTorsion ℓ p.level (Additive (p.locusRing Z)ˣ) →ₗ[ℤ_[ℓ]]
    LocallyConstant (p.locus Z) (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level) where
  toFun x := ⟨fun P ↦ rootIndex P x, isLocallyConstant_rootIndex x⟩
  map_add' x y := LocallyConstant.ext fun P ↦ map_add (rootIndex P) x y
  map_smul' r x := LocallyConstant.ext fun P ↦ map_smul (rootIndex P) r x

theorem injective_rootFunction : Function.Injective (rootFunction ℓ Z p) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ PowerTorsion.ext (Units.ext ?_)
  have hℓ : IsUnit ((ℓ ^ p.level : ℕ) : p.locusRing Z) := by
    have : IsUnit ((ℓ ^ p.level : ℕ) : k) := by
      rw [Nat.cast_pow]
      exact (isUnit_iff_ne_zero.2 (NeZero.ne (ℓ : k))).pow _
    simpa using this.map (algebraMap k (p.locusRing Z))
  refine StatementNotions.eq_of_pow_eq_one_of_sub_mem_jacobson
    (pow_ne_zero p.level (Fact.out : ℓ.Prime).ne_zero) hℓ (congr_arg Units.val x.pow_smul_val)
    (one_pow _) (Ideal.mem_sInf.2 fun {M} hM ↦ ?_)
  have := hM.2.isPrime
  let P : p.locus Z := ⟨⟨M.comap (Ideal.Quotient.mk _), inferInstance⟩,
    (p.mem_locus_iff Z).2 (Ideal.mk_ker.ge.trans (Ideal.comap_mono bot_le))⟩
  have h : rootIndex P x = Submodule.Quotient.mk 0 := congr($hx P)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val.toMul.val
  rw [rootIndex_eq_mk_iff, zero_smul, map_zero, toMul_zero, Units.val_one, map_one, ← ha,
    Ideal.Quotient.factor_mk, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h
  change x.val.toMul.val - 1 ∈ M
  rw [← ha, ← map_one (Ideal.Quotient.mk _), ← map_sub]
  exact h

theorem exists_rootFunction_eq_const (c : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level) :
    ∃ x, rootFunction ℓ Z p x = .const _ c := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨.map le_rfl (Units.map (algebraMap F (p.locusRing Z)).toMonoidHom).toAdditive
    (r • rootOfUnity k F ℓ p.level), LocallyConstant.ext fun P ↦ (rootIndex_eq_mk_iff P _ r).2 ?_⟩
  rw [PowerTorsion.val_map_rfl]
  rfl

end Point

variable [Fintype k] [Algebra.IsAlgebraic k F]

/-- The Frobenius automorphism acts on the roots of unity of order `ℓ ^ m` by multiplication by the
number of elements of `k`. -/
theorem map_frobenius_zpow (n : ℤ) (x : PowerTorsion ℓ m (Additive Fˣ)) :
    PowerTorsion.map le_rfl (Units.map (Chart.frobenius k F ^ n).toMonoidHom).toAdditive x =
      (((isUnit_natCard k ℓ).unit ^ n : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x := by
  let φ (n : ℤ) (x : PowerTorsion ℓ m (Additive Fˣ)) : PowerTorsion ℓ m (Additive Fˣ) :=
    PowerTorsion.map le_rfl (Units.map (Chart.frobenius k F ^ n).toMonoidHom).toAdditive x
  let v : ℤ_[ℓ]ˣ := (isUnit_natCard k ℓ).unit
  have h₁ (x) : φ 1 x = (v : ℤ_[ℓ]) • x := by
    change _ = (Nat.card k : ℤ_[ℓ]) • x
    refine PowerTorsion.ext ((PowerTorsion.val_map_rfl _ x).trans ?_)
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.card_eq_fintype_card]
    rfl
  have hadd (a b : ℤ) (x) : φ (a + b) x = φ a (φ b x) := by
    refine (congr_arg (PowerTorsion.map le_rfl · x) ?_).trans (PowerTorsion.map_map _ _ _ _ x).symm
    rw [zpow_add]
    rfl
  have hs (a : ℤ) (x) : φ (a + 1) x = (v : ℤ_[ℓ]) • φ a x := by
    rw [hadd, h₁]
    exact map_smul (PowerTorsion.map le_rfl _) _ _
  change φ n x = ((v ^ n : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x
  induction n with
  | zero => exact (PowerTorsion.map_id x).trans (one_smul _ _).symm
  | succ n ih => rw [hs, ih, smul_smul, zpow_add_one, mul_comm, Units.val_mul]
  | pred n ih =>
    have h := hs (-n - 1) x
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one, mul_comm, Units.val_mul, mul_smul, h, smul_smul, Units.inv_mul, one_smul]

omit [NeZero (ℓ : k)] in
theorem valueMap_scalarAut_mk {p q : Chart S F} (f : p ⟶ q) (v : ℤ_[ℓ]ˣ) (r : ℤ_[ℓ]) :
    valueMap (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
      (Ideal.span {(ℓ : ℤ_[ℓ])}))) (scalarAut _ v) f (Submodule.Quotient.mk r) =
        ((v ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
          (Submodule.Quotient.mk r : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level) := by
  rw [valueMap, ← map_zpow]
  rfl

variable [IsAlgClosed F] {p q : Chart S F}

/-- The map of the functions at two points that a morphism of charts induces. -/
def residueMap (f : p ⟶ q) (P : p.locus Z) :
    q.ring ⧸ (Chart.locusMap Z f P).1.asIdeal →+* p.ring ⧸ P.1.asIdeal :=
  Ideal.quotientMap P.1.asIdeal f.algHom.toRingHom le_rfl

/-- The generators of the groups of the roots of unity at two points. -/
theorem smul_map_rootAt (f : p ⟶ q) (P : p.locus Z) :
    (((isUnit_natCard k ℓ).unit ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • PowerTorsion.map f.level_le
      (Units.map (residueMap f P).toMonoidHom).toAdditive (rootAt ℓ (Chart.locusMap Z f P)) =
        rootAt ℓ P := by
  rw [rootAt, ← map_smul, ← map_smul, ← map_frobenius_zpow, PowerTorsion.map_map,
    PowerTorsion.map_map, rootAt, ← map_rootOfUnity k F ℓ f.level_le, PowerTorsion.map_map]
  refine congr_arg (PowerTorsion.map f.level_le · (rootOfUnity k F ℓ q.level))
    (AddMonoidHom.ext fun c ↦ Units.ext ?_)
  exact congr_arg (Ideal.Quotient.mk P.1.asIdeal) (f.algHom_frobenius _)

/-- The multiple of the primitive root is compatible with the restrictions of the twists of the
constant sheaf. -/
theorem rootIndex_restriction (f : p ⟶ q) (b : ℤ)
    (x : PowerTorsion ℓ q.level (Additive (q.locusRing Z)ˣ)) (P : p.locus Z) :
    rootIndex P ((((isUnit_natCard k ℓ).unit ^ (1 - b)) ^ f.power : ℤ_[ℓ]ˣ) •
      PowerTorsion.map f.level_le (Units.map (Chart.locusAlgHom Z f).toMonoidHom).toAdditive x) =
    valueMap (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
      (Ideal.span {(ℓ : ℤ_[ℓ])}))) (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) f
      (rootIndex (Chart.locusMap Z f P) x) := by
  apply (bijective_multiples_rootAt P).1
  have hx := multiples_rootIndex (Chart.locusMap Z f P) x
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (rootIndex (Chart.locusMap Z f P) x)
  rw [← hr] at hx ⊢
  have h : PowerTorsion.map le_rfl (evalUnit P) (PowerTorsion.map f.level_le
      (Units.map (Chart.locusAlgHom Z f).toMonoidHom).toAdditive x) =
        r • PowerTorsion.map f.level_le (Units.map (residueMap f P).toMonoidHom).toAdditive
          (rootAt ℓ (Chart.locusMap Z f P)) := by
    rw [← map_smul]
    refine Eq.trans ?_ (congr_arg (PowerTorsion.map f.level_le _) hx).symm
    rw [PowerTorsion.map_map, PowerTorsion.map_map]
    have e : (Ideal.Quotient.factor ((p.mem_locus_iff Z).1 P.2)).comp
        (Chart.locusAlgHom Z f).toRingHom = (residueMap f P).comp
          (Ideal.Quotient.factor ((q.mem_locus_iff Z).1 (Chart.locusMap Z f P).2)) :=
      Ideal.Quotient.ringHom_ext rfl
    exact congr_arg (PowerTorsion.map f.level_le · x)
      (AddMonoidHom.ext fun c ↦ Units.ext congr($e c.toMul.val))
  rw [multiples_rootIndex, Units.smul_def, map_smul, h]
  refine Eq.trans ?_ (congr_arg (rootAt ℓ P).multiples (valueMap_scalarAut_mk f _ r)).symm
  rw [map_smul]
  change _ = _ • r • rootAt ℓ P
  have e (v : ℤ_[ℓ]ˣ) (n : ℤ) : (v ^ (1 - b)) ^ n = (v ^ (-b)) ^ n * v ^ n := by
    rw [← mul_zpow, ← zpow_add_one, neg_add_eq_sub]
  rw [← smul_map_rootAt f P, e, Units.val_mul, mul_smul, smul_comm r]

end WebsterWilliamson.QuotientStack
