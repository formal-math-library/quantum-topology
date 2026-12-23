/-
The central powers of the root vectors as products.
-/
import Canon.Lemmas.QuantumGroup.DCK.DecreasingMonomials
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# Products of central powers of root vectors

The `l`-th powers of the root vectors of the quantum group `U` at a root of unity of order `l` are
central, so the products of such powers depend on the exponents like monomials in commuting
variables.

## Main results

* `StatementNotions.GenusOne.K_orderOf_smul_mem_center`: the torus elements `K_(l x)` are central.
* `StatementNotions.GenusOne.exists_lowerPower_eq`: the products of the `F_β ^ l`.
* `StatementNotions.GenusOne.exists_raisePower_eq`: the products of the `E_β ^ l K_(-l β)`.
-/

open QuantumGroup
open Uq.latticeSpecialization (K K_mul_K K_zero K_mul_E K_mul_F)

noncomputable section

namespace StatementNotions.GenusOne

/-- Central elements `f n` that depend additively on the exponents `n` are monomials. -/
private theorem exists_eq_prod_pow {k A ι : Type*} [CommRing k] [Ring A] [Algebra k A] [Fintype ι]
    {f : (ι → ℕ) → A} (h0 : f 0 = 1) (hadd : ∀ m n, f (m + n) = f m * f n)
    (hc : ∀ n, f n ∈ Subalgebra.center k A) :
    ∃ z : ι → Subalgebra.center k A, ∀ n, f n = ((∏ r, z r ^ n r : Subalgebra.center k A) : A) := by
  classical
  let φ : Multiplicative (ι → ℕ) →* Subalgebra.center k A :=
    { toFun n := ⟨f n.toAdd, hc _⟩
      map_one' := Subtype.ext h0
      map_mul' m n := Subtype.ext (hadd _ _) }
  refine ⟨fun r => φ (.ofAdd (Pi.single r 1)), fun n => ?_⟩
  have h : φ (.ofAdd n) = ∏ r, φ (.ofAdd (Pi.single r 1)) ^ n r := by
    simp_rw [← map_pow, ← map_prod, ← ofAdd_nsmul, ← ofAdd_sum, ← Pi.single_smul, nsmul_one,
      Nat.cast_id, Finset.univ_sum_single]
  exact congrArg Subtype.val h

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {w : List I}

/-- **The torus elements `K_(l x)` are central.** -/
theorem K_orderOf_smul_mem_center (x : Λ) :
    K ℂ G.weightDatum q (orderOf q • x) ∈ Subalgebra.center ℂ _ := by
  have hq (n : ℤ) : ((q ^ ((orderOf q : ℤ) * n) : ℂˣ) : ℂ) = 1 := by
    rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one]
  have h : Algebra.adjoin ℂ _ ≤ Subalgebra.centralizer ℂ {K ℂ G.weightDatum q (orderOf q • x)} :=
    Algebra.adjoin_le (s := Set.range (Uq.latticeSpecialization.E ℂ G.weightDatum q) ∪
      Set.range (Uq.latticeSpecialization.F ℂ _ q) ∪ Set.range (K ℂ _ q)) ?_
  · rw [Uq.latticeSpecialization.adjoin_eq_top] at h
    exact Subalgebra.mem_center_iff.2 fun u =>
      ((Subalgebra.mem_centralizer_iff ℂ).1 (h (x := u) trivial) _ rfl).symm
  · rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩) _ rfl
    · rw [K_mul_E, map_nsmul, nsmul_eq_mul, hq, one_smul]
    · rw [K_mul_F, map_nsmul, nsmul_eq_mul, ← mul_neg, hq, one_smul]
    · rw [K_mul_K, K_mul_K, add_comm]

variable [DecidableEq I]

/-- The products of the `E_β ^ l` depend additively on the exponents. -/
private theorem specE_add (hq : G.IsFrobeniusOrder q) (m n : Fin w.length → ℕ) :
    Uq.specE G.cartan q w (orderOf q • (m + n)) =
      Uq.specE G.cartan q w (orderOf q • m) * Uq.specE G.cartan q w (orderOf q • n) := by
  let z (r : Fin w.length) : Subalgebra.center ℂ (Uq.deConciniKacSpecialization ℂ G.cartan q) :=
    ⟨_, Uq.lCenter_le_center G.isFiniteType hq.one_lt hq.odd hq.coprime
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) w
      (Uq.rootVector_pow_mem_lCenter_self w r).1⟩
  have hz (m : Fin w.length → ℕ) : Uq.specE G.cartan q w (orderOf q • m) =
      ((∏ r, z r ^ m r : Subalgebra.center ℂ _) : Uq.deConciniKacSpecialization ℂ G.cartan q) := by
    rw [← List.prod_ofFn, ← List.prod_reverse, Uq.specE]
    refine Eq.trans ?_ (map_list_prod
      (Subalgebra.center ℂ (Uq.deConciniKacSpecialization ℂ G.cartan q)).val _).symm
    rw [List.map_reverse, List.map_ofFn]
    simp [z, Function.comp_def, pow_mul]
  simp_rw [hz, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rfl

/-- The products of the central elements `F_β ^ l`. -/
theorem exists_lowerPower_eq (hq : G.IsFrobeniusOrder q) (hw : G.cartan.IsLongestWord w) :
    ∃ z : Fin w.length → Subalgebra.center ℂ (Uq.latticeSpecialization ℂ G.weightDatum q),
      ∀ n, lowerPower G q w n = ((∏ r, z r ^ n r : Subalgebra.center ℂ _) : _) := by
  refine exists_eq_prod_pow ?_ (fun m n => ?_) fun n => ?_
  · simp [lowerPower, Uq.specF, Uq.specE, List.prod_eq_one]
  · rw [lowerPower, Uq.specF, specE_add hq, map_mul, map_mul]
    rfl
  · exact ((Uq.span_specF_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) G.weightDatum
      (injective_rootSum_weightDatum G)).le
        (Submodule.subset_span ⟨_, fun r => dvd_mul_right _ _, rfl⟩)).2

/-- The products of the central elements `E_β ^ l K_(-l β)`. -/
theorem exists_raisePower_eq (hq : G.IsFrobeniusOrder q) (hw : G.cartan.IsLongestWord w) :
    ∃ z : Fin w.length → Subalgebra.center ℂ (Uq.latticeSpecialization ℂ G.weightDatum q),
      ∀ n, raisePower G q w n = ((∏ r, z r ^ n r : Subalgebra.center ℂ _) : _) := by
  have hE (n : Fin w.length → ℕ) : Uq.latticeSpecialization.ofRootLattice G.weightDatum
      (Uq.specE G.cartan q w (orderOf q • n)) ∈ Subalgebra.center ℂ _ :=
    ((Uq.span_specE_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) G.weightDatum
      (injective_rootSum_weightDatum G)).le
        (Submodule.subset_span ⟨_, fun r => dvd_mul_right _ _, rfl⟩)).2
  refine exists_eq_prod_pow ?_ (fun m n => ?_) fun n => mul_mem (hE n) ?_
  · simp [raisePower, Uq.specE, List.prod_eq_one, K_zero]
  · rw [raisePower, raisePower, raisePower, specE_add hq, map_mul, smul_add, map_add, map_add,
      neg_add, ← K_mul_K, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, Subalgebra.mem_center_iff.1 (hE n)]
  · rw [map_nsmul, map_nsmul, ← smul_neg]
    exact K_orderOf_smul_mem_center _

end StatementNotions.GenusOne

end
