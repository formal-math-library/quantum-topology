/-
The braid operators exist on the presented algebra at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.Central
import Canon.Lemmas.QuantumGroup.DCK.PresentedBraid

/-!
# Bonds in finite type and the factorials of the braid operators

* `CartanDatum.IsFiniteType.bond_add_bond_lt_four`: the two bonds at a common index have products
  `a_ab a_ba` of sum less than four.
* `Uq.exists_braidEnd`: at a primitive `l`-th root of unity, `l > 1` odd and prime to every
  `d_i`, where for `l = 3` no double bond has a neighbour, every `T_i` is an endomorphism of the
  presented algebra.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I]

/-- **Two bonds at a common index**: their products sum to less than `4`. -/
theorem CartanDatum.IsFiniteType.bond_add_bond_lt_four [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {a b c : I} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) :
    C.cartan a b * C.cartan b a + C.cartan b c * C.cartan c b < 4 := by
  have hne : ((-C.cartan a b) • Pi.single a 1 + (2 : ℤ) • Pi.single b 1 +
      (-C.cartan c b) • Pi.single c 1 : I → ℤ) ≠ 0 := by
    intro h0
    have h := congrFun h0 b
    simp [hab.symm, hcb.symm] at h
  have hpos := hC _ hne
  rw [C.rootNorm_smul_single_add] at hpos
  have hda : (0 : ℤ) < C.d a := by exact_mod_cast C.d_pos a
  have hdb : (0 : ℤ) < C.d b := by exact_mod_cast C.d_pos b
  have s1 := C.symm a b
  have s2 := C.symm c b
  have e : 2 * (C.d a : ℤ) * (-C.cartan a b) ^ 2 + 2 * C.d b * 2 ^ 2 +
      2 * C.d c * (-C.cartan c b) ^ 2 + 2 * (-C.cartan a b) * 2 * (C.d a * C.cartan a b) +
      2 * (-C.cartan a b) * (-C.cartan c b) * (C.d a * C.cartan a c) +
      2 * 2 * (-C.cartan c b) * (C.d b * C.cartan b c) =
      2 * C.d b * (4 - (C.cartan a b * C.cartan b a + C.cartan b c * C.cartan c b)) +
      2 * (C.cartan a b * C.cartan c b * C.cartan a c) * C.d a := by
    linear_combination (-2 * C.cartan a b) * s1 + (2 * C.cartan c b) * s2
  rw [e] at hpos
  have h3 : C.cartan a b * C.cartan c b * C.cartan a c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (C.cartan_nonpos a b hab) (C.cartan_nonpos c b hcb))
      (C.cartan_nonpos a c hac)
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hdb.le (sub_nonneg.mpr hcon), mul_nonpos_of_nonpos_of_nonneg h3 hda.le]

/-- A triangle of bonds is not of finite type. -/
theorem CartanDatum.IsFiniteType.cartan_eq_zero_of_triangle [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : C.cartan a b ≠ 0) (h2 : C.cartan a c ≠ 0) : C.cartan b c = 0 := by
  by_contra h3
  have hne : ((1 : ℤ) • Pi.single a 1 + (1 : ℤ) • Pi.single b 1 + (1 : ℤ) • Pi.single c 1 :
      I → ℤ) ≠ 0 := by
    intro h0
    have h := congrFun h0 a
    simp [hab, hac] at h
  have hpos := hC _ hne
  rw [C.rootNorm_smul_single_add] at hpos
  have key : ∀ {x y : I}, x ≠ y → C.cartan x y ≠ 0 →
      (C.d x : ℤ) * C.cartan x y ≤ -C.d x ∧ (C.d x : ℤ) * C.cartan x y ≤ -C.d y := fun {x y} hxy hx => by
    have hx1 := C.cartan_nonpos x y hxy
    have hy1 := C.cartan_nonpos y x hxy.symm
    have hy : C.cartan y x ≠ 0 := fun h => hx ((C.cartan_eq_zero_iff y x).1 h)
    have hdx : (0 : ℤ) < C.d x := by exact_mod_cast C.d_pos x
    have hdy : (0 : ℤ) < C.d y := by exact_mod_cast C.d_pos y
    have hx2 : C.cartan x y ≤ -1 := by omega
    have hy2 : C.cartan y x ≤ -1 := by omega
    refine ⟨by nlinarith, ?_⟩
    rw [C.symm x y]
    nlinarith
  have k1 := key hab h1
  have k2 := key hac h2
  have k3 := key hbc h3
  nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

namespace Uq

variable [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ}

/-- **The braid operators on the presented algebra at a root of unity.** -/
theorem exists_braidEnd (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (h3 : l = 3 → ∀ i j, C.cartan i j = -2 →
      ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0) (i : I) :
    ∃ T : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] Uq k ζ (RootDatum.rootLattice C),
      (∀ j, T (E k ζ (RootDatum.rootLattice C) j) = braidE k ζ C i j) ∧
      (∀ j, T (F k ζ (RootDatum.rootLattice C) j) = braidF k ζ C i j) ∧
      ∀ μ, T (K k ζ (RootDatum.rootLattice C) μ) =
        K k ζ (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hfac : ∀ n, n < l → qFactorial (ζ ^ C.d i) n ≠ 0 := fun n hn =>
    qFactorial_ne_zero_of_lt _ (fun m h0 hm => pow_d_two_mul_ne_one hodd hd hζ i h0 hm) hn
  obtain ⟨e, he⟩ := hodd
  -- the facts about one bond
  have bond : ∀ x y, x ≠ y → (C.cartan x y = 0 → C.cartan y x = 0) ∧
      -3 ≤ C.cartan x y ∧ C.cartan x y * C.cartan y x ≤ 3 ∧
      (C.cartan x y ≠ 0 → -C.cartan x y ≤ C.cartan x y * C.cartan y x) ∧
      (C.cartan x y = -3 → l ≠ 3) := fun x y hxy => by
    have h4 := hC.cartan_mul_cartan_lt_four hxy
    have h1 := C.cartan_nonpos x y hxy
    have h2 := C.cartan_nonpos y x hxy.symm
    refine ⟨(C.cartan_eq_zero_iff x y).1, ?_, by omega, fun h => ?_, fun h => ?_⟩
    · rcases eq_or_lt_of_le h2 with h | h
      · have := (C.cartan_eq_zero_iff y x).1 h
        omega
      · nlinarith
    · have : C.cartan y x ≠ 0 := fun h' => h ((C.cartan_eq_zero_iff y x).1 h')
      nlinarith [show C.cartan y x ≤ -1 by omega]
    · rintro rfl
      obtain ⟨-, hd3⟩ := hC.cartan_eq_neg_one_of_cartan_eq_neg_three h
      exact (Nat.prime_three.coprime_iff_not_dvd.mp (hd y))
        (by exact_mod_cast (Dvd.intro (C.d x : ℤ) hd3.symm : (3 : ℤ) ∣ C.d y))
  refine ⟨liftOfIsRep (isRep_braid_of_qFactorial_ne_zero i (hgood.sub_inv_ne_zero i)
    (fun j hj => hgood.qFactorial_ne_zero i j (Ne.symm hj) _ le_rfl)
    (fun j m hj hm hjm => hfac _ ?_) (fun j hj => hfac _ ?_)),
    fun j => liftOfIsRep_E _ j, fun j => liftOfIsRep_F _ j, fun μ => liftOfIsRep_K _ μ⟩
  · -- two neighbours
    obtain ⟨r, hr⟩ : ∃ r : ℕ, C.cartan i j = -(r : ℤ) :=
      ⟨(-C.cartan i j).toNat, by have := C.cartan_nonpos i j (Ne.symm hj); omega⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, C.cartan i m = -(t : ℤ) :=
      ⟨(-C.cartan i m).toNat, by have := C.cartan_nonpos i m (Ne.symm hm); omega⟩
    obtain ⟨u, hu⟩ : ∃ u : ℕ, C.cartan j m = -(u : ℤ) :=
      ⟨(-C.cartan j m).toNat, by have := C.cartan_nonpos j m hjm; omega⟩
    have hn : C.serreExp j m = 1 + u := by rw [CartanDatum.serreExp, hu]; omega
    rw [hn, hr, ht, neg_neg, neg_neg, Int.toNat_natCast, Int.toNat_natCast]
    obtain ⟨-, bij, pij, qij, gij⟩ := bond i j (Ne.symm hj)
    obtain ⟨-, bim, pim, qim, gim⟩ := bond i m (Ne.symm hm)
    obtain ⟨zjm, bjm, pjm, qjm, gjm⟩ := bond j m hjm
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [mul_zero, zero_add]
      omega
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rcases Nat.eq_zero_or_pos u with rfl | hu0
      · simp only [add_zero, one_mul]
        omega
      -- a path i – j – m
      have hp := hC.bond_add_bond_lt_four (a := i) (b := j) (c := m) (Ne.symm hj) hjm.symm
        (Ne.symm hm)
      have hq1 := qij (by omega)
      have hq2 := qjm (by omega)
      have hr2 : r ≤ 2 := by omega
      have hu2 : u ≤ 2 := by omega
      have hru : r + u ≤ 3 := by omega
      rcases (show l = 3 ∨ 5 ≤ l by omega) with hl3 | hl5
      · have r1 : r ≠ 2 := fun h => by
          have := (h3 hl3 i j (by omega) m hm hjm.symm).2
          omega
        have u1 : u ≠ 2 := fun h => by
          have := (h3 hl3 j m (by omega) i (Ne.symm hj) (Ne.symm hm)).1
          have := (C.cartan_eq_zero_iff j i).1 this
          omega
        interval_cases r <;> interval_cases u <;> omega
      · interval_cases r <;> interval_cases u <;> omega
    · -- two bonds at i
      have hu0 : u = 0 := by
        have := hC.cartan_eq_zero_of_triangle (Ne.symm hj) (Ne.symm hm) hjm
          (show C.cartan i j ≠ 0 by omega) (show C.cartan i m ≠ 0 by omega)
        omega
      subst hu0
      have hp := hC.bond_add_bond_lt_four (a := j) (b := i) (c := m) hj hm hjm
      rw [mul_comm (C.cartan j i)] at hp
      have hq1 := qij (by omega)
      have hq2 := qim (by omega)
      rcases (show l = 3 ∨ 5 ≤ l by omega) with hl3 | hl5
      · have r1 : r ≠ 2 := fun h => by
          have := (h3 hl3 i j (by omega) m hm hjm.symm).1
          omega
        have t1 : t ≠ 2 := fun h => by
          have := (h3 hl3 i m (by omega) j hj hjm).1
          omega
        omega
      · omega
  · -- one bond
    obtain ⟨r, hr⟩ : ∃ r : ℕ, C.cartan i j = -(r : ℤ) :=
      ⟨(-C.cartan i j).toNat, by have := C.cartan_nonpos i j (Ne.symm hj); omega⟩
    obtain ⟨p, hp⟩ : ∃ p : ℕ, C.cartan j i = -(p : ℤ) :=
      ⟨(-C.cartan j i).toNat, by have := C.cartan_nonpos j i hj; omega⟩
    have hn : C.serreExp j i = 1 + p := by rw [CartanDatum.serreExp, hp]; omega
    rw [hn, hr, neg_neg, Int.toNat_natCast]
    obtain ⟨-, bij, pij, qij, gij⟩ := bond i j (Ne.symm hj)
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [mul_zero, Nat.zero_sub]
      omega
    have hpr : r * p ≤ 3 := by
      rw [hr, hp, neg_mul_neg] at pij
      exact_mod_cast pij
    have hmul : (1 + p) * r = r + r * p := by ring
    rw [hmul]
    have hr3 : r ≤ 3 := by omega
    interval_cases r <;> omega

end Uq

end QuantumGroup
