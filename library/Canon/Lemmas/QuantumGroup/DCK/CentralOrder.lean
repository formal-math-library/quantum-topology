/-
The l-centre of the specialised form is central wherever no order of a `ζ_i` is too small.
-/
import Canon.Lemmas.QuantumGroup.DCK.Finite

/-!
# Centrality of `Z₀` by the orders of the `ζ_i = ζ ^ d_i`

For a primitive root `ζ` of odd order `l`, the `E_i ^ m` and `F_i ^ m` are central for the order `m`
of `ζ_i` as soon as `1 < m` and `1 - a_ij ≤ m`; as `m` divides `l`, the `l`-th powers are
central
too.  This holds for `l` prime to the `d_i`, and also where `d_i < l` and `(1 - a_ij) d_i ≤ l`, as
for a simple Lie algebra and `l` above its Coxeter number.

## Main results

* `Uq.orderOf_pow_d_bounds`: the bounds on the orders in these two cases.
* `Uq.lCenter_le_center_of_orders`: `Z₀` is central.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ}

/-- The pairing with the root `α_i` of any element of the root lattice is a multiple of `d_i`. -/
theorem d_dvd_pairing (i : I) (μ : I →₀ ℤ) :
    (C.d i : ℤ) ∣ (RootDatum.rootLattice C).pairing i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact dvd_add ha hb
  | single j n =>
    refine ⟨n * C.cartan i j, ?_⟩
    simp only [RootDatum.rootLattice, LatticeDatum.pairing_mk, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, smul_eq_mul]
    linear_combination n * C.symm j i

/-- The order `m` of `ζ_i` is odd, divides `l`, exceeds `1` and is at least `1 - a_ij`, if `l` is
prime to the `d_i` or if `d_i < l` and `(1 - a_ij) d_i ≤ l`. -/
theorem orderOf_pow_d_bounds [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hl : 1 < l)
    (hodd : Odd l) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hd : (∀ i, l.Coprime (C.d i)) ∨
      ∀ i j, C.d i < l ∧ (1 - C.cartan i j) * (C.d i : ℤ) ≤ l) (i : I) :
    1 < orderOf (ζ ^ C.d i) ∧ Odd (orderOf (ζ ^ C.d i)) ∧ orderOf (ζ ^ C.d i) ∣ l ∧
      ∀ j, i ≠ j → C.serreExp i j ≤ orderOf (ζ ^ C.d i) := by
  have hu : IsPrimitiveRoot ζ l := IsPrimitiveRoot.coe_units_iff.1 hζ
  set m := orderOf (ζ ^ C.d i) with hm
  have hml : m ∣ l := orderOf_dvd_of_pow_eq_one (pow_d_pow_eq_one hζ i)
  have hpos : 0 < m := Nat.pos_of_dvd_of_pos hml (by omega)
  have hdvd : l ∣ C.d i * m := hu.dvd_of_pow_eq_one _ (by
    rw [pow_mul, hm, pow_orderOf_eq_one])
  refine ⟨?_, hodd.of_dvd_nat hml, hml, ?_⟩
  · rcases hd with hd | hd
    · rwa [Nat.dvd_antisymm hml ((hd i).dvd_of_dvd_mul_left hdvd)]
    · by_contra h
      rw [show m = 1 by omega, mul_one] at hdvd
      have := Nat.le_of_dvd (C.d_pos i) hdvd
      have := (hd i i).1
      omega
  · intro j hij
    rcases hd with hd | hd
    · rw [Nat.dvd_antisymm hml ((hd i).dvd_of_dvd_mul_left hdvd)]
      exact serreExp_le_of_coprime hC hl hodd hd hij
    · have h1 := Nat.le_of_dvd (Nat.mul_pos (C.d_pos i) hpos) hdvd
      have h2 := (hd i j).2
      have h3 : (l : ℤ) ≤ C.d i * m := by exact_mod_cast h1
      have h4 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
      have h5 : 1 - C.cartan i j ≤ (m : ℤ) :=
        le_of_mul_le_mul_right (by linarith) h4
      rw [CartanDatum.serreExp]
      omega

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hodd : Odd l)
  (hζ : IsPrimitiveRoot (ζ : k) l)
  (hord : ∀ i, 1 < orderOf (ζ ^ C.d i) ∧ Odd (orderOf (ζ ^ C.d i)) ∧ orderOf (ζ ^ C.d i) ∣ l ∧
    ∀ j, i ≠ j → C.serreExp i j ≤ orderOf (ζ ^ C.d i))

omit [Fintype I] [DecidableEq I] in
include hord in
/-- An even power below twice the order of `ζ_i` is not `1`. -/
theorem pow_d_two_mul_ne_one_of_orders (i : I) {n : ℕ} (h0 : 0 < n)
    (hn : n < orderOf (ζ ^ C.d i)) : (ζ ^ C.d i) ^ (2 * n) ≠ 1 := fun h => by
  obtain ⟨-, hoddm, -, -⟩ := hord i
  have h2 := (Nat.coprime_two_right.2 hoddm).dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one h)
  exact absurd (Nat.le_of_dvd h0 h2) (by omega)

omit [Fintype I] [DecidableEq I] in
include hord in
/-- Such a `ζ` is a good value of the parameter. -/
theorem isGoodValue_of_orders : IsGoodValue C ζ where
  sub_inv_ne_zero i h := by
    refine pow_d_two_mul_ne_one_of_orders hord i one_pos (hord i).1 ?_
    rw [sub_eq_zero, Units.val_inj] at h
    rw [mul_one, sq]
    nth_rewrite 1 [h]
    rw [inv_mul_cancel]
  qFactorial_ne_zero i j hij n hn := by
    refine qFactorial_ne_zero_of_lt _ (fun s h0 hs => pow_d_two_mul_ne_one_of_orders hord i h0 hs) ?_
    have := (hord i).2.2.2 j hij
    have h1 := C.cartan_nonpos i j hij
    rw [CartanDatum.serreExp] at this
    omega

omit [DecidableEq I] [Fintype I] in
include hord in
/-- `E_i ^ l` and `F_i ^ l` are central. -/
theorem E_F_pow_mul_comm_of_orders (i : I) (x : Uq k ζ (RootDatum.rootLattice C)) :
    E k ζ (RootDatum.rootLattice C) i ^ l * x = x * E k ζ (RootDatum.rootLattice C) i ^ l ∧
      F k ζ (RootDatum.rootLattice C) i ^ l * x = x * F k ζ (RootDatum.rootLattice C) i ^ l := by
  classical
  obtain ⟨h1, hoddm, ⟨t, ht⟩, hser⟩ := hord i
  have hv := fun n => pow_d_two_mul_ne_one_of_orders hord i (n := n)
  set m := orderOf (ζ ^ C.d i) with hm
  have hpow : (ζ ^ C.d i) ^ m = 1 := by rw [hm, pow_orderOf_eq_one]
  have hsq : ((ζ ^ C.d i) ^ 2) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have hpair : ∀ μ, (ζ ^ (RootDatum.rootLattice C).pairing i μ) ^ m = 1 := fun μ => by
    obtain ⟨c, hc⟩ := d_dvd_pairing (C := C) i μ
    rw [hc, zpow_mul, zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hpow, one_zpow]
  have hE : ∀ y, E k ζ (RootDatum.rootLattice C) i ^ m * y =
      y * E k ζ (RootDatum.rootLattice C) i ^ m := by
    refine mul_comm_of_generators (fun j => ?_) (fun j => ?_) (fun μ => ?_)
    · by_cases hij : i = j
      · subst hij
        rw [← pow_succ, ← pow_succ']
      · exact pow_mul_comm_of_qSerre _ h1 hoddm hv hpow (hser j hij) (qSerre_E hij)
    · by_cases hij : i = j
      · subst hij
        exact (F_mul_E_pow_comm i hsq (hv 1 one_pos h1)).symm
      · exact ((show Commute (E k ζ (RootDatum.rootLattice C) i) (F k ζ _ j) from
          E_mul_F_comm hij).pow_left m).eq
    · rw [K_mul_E_pow, ← Units.val_pow_eq_pow_val, hpair, Units.val_one, one_smul]
  have hF : ∀ y, F k ζ (RootDatum.rootLattice C) i ^ m * y =
      y * F k ζ (RootDatum.rootLattice C) i ^ m := by
    refine mul_comm_of_generators (fun j => ?_) (fun j => ?_) (fun μ => ?_)
    · by_cases hij : i = j
      · subst hij
        exact (E_mul_F_pow_comm i hsq (hv 1 one_pos h1)).symm
      · exact ((show Commute (F k ζ (RootDatum.rootLattice C) i) (E k ζ _ j) from
          (E_mul_F_comm (Ne.symm hij)).symm).pow_left m).eq
    · by_cases hij : i = j
      · subst hij
        rw [← pow_succ, ← pow_succ']
      · exact pow_mul_comm_of_qSerre _ h1 hoddm hv hpow (hser j hij) (qSerre_F hij)
    · rw [K_mul_F_pow, ← Units.val_pow_eq_pow_val, zpow_neg, inv_pow, hpair, inv_one,
        Units.val_one, one_smul]
  rw [ht, pow_mul, pow_mul]
  exact ⟨((show Commute _ x from hE x).pow_left t).eq, ((show Commute _ x from hF x).pow_left t).eq⟩

include hC hζ hord in
/-- **`Z₀` is central.** -/
theorem lCenter_le_center_of_orders (w : List I) :
    deConciniKacSpecialization.lCenter k C ζ w l ≤
      Subalgebra.center k (deConciniKacSpecialization k C ζ) := by
  have hgood := isGoodValue_of_orders hord
  have hsurj : ∀ x, (∀ y, x * y = y * x) →
      specHom hgood x ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ) := fun x hx => by
    rw [Subalgebra.mem_center_iff]
    intro z
    obtain ⟨y, rfl⟩ := specHom_surjective hgood z
    rw [← map_mul, ← map_mul, hx]
  have hK : ∀ μ : I →₀ ℤ, (∃ ν, μ = (l : ℤ) • ν) →
      deConciniKacSpecialization.K k C ζ μ ∈ Subalgebra.center k
        (deConciniKacSpecialization k C ζ) := fun μ hμ => by
    rw [← specHom_K hgood]
    exact hsurj _ (K_mul_comm_of_dvd hζ hμ)
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · change deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∈ _
    rw [(specRootVector_eq_foldr hgood hC w r).1, ← foldr_pow]
    refine foldr_mem_center _ _ ?_
    rw [← specHom_E hgood, ← map_pow]
    exact hsurj _ fun y => (E_F_pow_mul_comm_of_orders hord _ y).1
  · change deConciniKacSpecialization.negRootVector k C ζ w r ^ l ∈ _
    rw [(specRootVector_eq_foldr hgood hC w r).2, ← foldr_pow]
    refine foldr_mem_center _ _ ?_
    rw [← specHom_F hgood, ← map_pow]
    exact hsurj _ fun y => (E_F_pow_mul_comm_of_orders hord _ y).2
  · exact hK _ ⟨Finsupp.single i 1, by rw [Finsupp.smul_single, smul_eq_mul, mul_one]⟩
  · exact hK _ ⟨Finsupp.single i (-1), by rw [Finsupp.smul_single, smul_eq_mul, mul_neg, mul_one]⟩

end Uq

end QuantumGroup

end
