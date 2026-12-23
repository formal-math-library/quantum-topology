import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialValues
import Canon.QuantumGroup.CartanQEv

/-!
# The even binomials of the Cartan part

The even element `Q^ev(n)` of the Cartan part of a quantum group is a Laurent polynomial in the
generators `K_j` over the field of rational functions in `v`.  With `v = exp (ℏ / 2)` and the
exponential `exp (ℏ y_j)` in the place of `K_j ^ 2` it becomes a formal power series: the product of
the even binomials of the elements `y_j`.

## Main results

* `Published3.Links.EvenBinomial.exists_map_cartanQEv`: one variable.
* `Published3.Links.EvenBinomial.exists_map_evenCartanMonomial`: several variables.
-/

noncomputable section

open PowerSeries Finset Canon.FormalQuantumGroup
open AddMonoidAlgebra (single)
open Canon.QuantumGroup (formalExp)

namespace Published3.Links.EvenBinomial

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {A : Type*} {B : Type*} [Ring B]

omit [CharZero k] in
/-- A multiplicative family over the integers is an exponential if it is one at one. -/
theorem eq_exp [Ring A] [Algebra k A] (ψ : A⟦X⟧ →+* B) {f : ℤ → B} {x : A} (hf : f 0 = 1)
    (hf' : ∀ a b, f (a + b) = f a * f b) (h : f 1 = ψ (expSeries (k := k) x)) (z : ℤ) :
    f z = ψ (expSeries (k := k) ((z : k) • x)) := by
  let F : Multiplicative ℤ →* B := ⟨⟨fun z => f z.toAdd, hf⟩, fun a b => hf' _ _⟩
  let G : Multiplicative ℤ →* B :=
    ⟨⟨fun z => ψ (expSeries (k := k) ((z.toAdd : k) • x)),
      by simp [expSeries_zero_eq_one]⟩, fun a b => by
      simp only [toAdd_mul, Int.cast_add, add_smul, ← map_mul]
      rw [expSeries_add_of_commute (((Commute.refl x).smul_left _).smul_right _)]⟩
  exact DFunLike.congr_fun (MonoidHom.ext_mint (f := F) (g := G)
    (h.trans (by simp [G]))) (Multiplicative.ofAdd z)

/-- Two maps from commutative rings that agree on the factors agree on the products. -/
theorem map_prod_eq {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* B)
    (ψ : S →+* B) (s : Finset ι) (u : ι → R) (w : ι → S) (h : ∀ i ∈ s, φ (u i) = ψ (w i)) :
    φ (∏ i ∈ s, u i) = ψ (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, map_mul, map_mul, h a (mem_insert_self _ _),
      ih fun i hi => h i (mem_insert_of_mem hi)]

/-- A map from a commutative ring takes products to products in any order. -/
theorem map_prod_eq_noncommProd {R ι : Type*} [CommRing R] (φ : R →+* B) (s : Finset ι)
    (u : ι → R) (w : ι → B) (hw : (s : Set ι).Pairwise (Function.onFun Commute w))
    (h : ∀ i, φ (u i) = w i) : φ (∏ i ∈ s, u i) = s.noncommProd w hw := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, noncommProd_insert_of_notMem _ _ _ _ ha, map_mul, h, ih]

variable {ι : Type*} [DecidableEq ι] (φ : AddMonoidAlgebra (RatFunc ℚ) (ι → ℤ) →+* B)
  {m : ℕ} {c : k} {y : A} {j : ι}

/-- One factor of the even element of the Cartan part as a series over a commutative ring. -/
theorem map_factor_comm [CommRing A] [Algebra k A] (ψ : A⟦X⟧ →+* B) (hm : m ≠ 0) (hc : c ≠ 0)
    (hv : φ (single 0 (RatFunc.X ^ (2 * m))) = ψ (scalarSeries (formalExp c : k⟦X⟧)))
    (hK : φ (single (Pi.single j 2) 1) = ψ (expSeries (k := k) y)) (n : ℕ) :
    φ (single (Pi.single j (-(2 * ⌊(n : ℚ) / 2⌋))) (1 : RatFunc ℚ) *
      (∏ i ∈ range n, (1 - single (Pi.single j 2)
          ((RatFunc.X ^ (2 * m)) ^ (-⌊((n : ℚ) - 1) / 2⌋) * (RatFunc.X ^ (2 * m)) ^ i))) *
      single 0 (∏ i ∈ range n, (1 - RatFunc.X ^ (2 * m) * (RatFunc.X ^ (2 * m)) ^ i))⁻¹) =
      ψ (evenCartanSeries c y n) := by
  rw [← expSeries_smul_one] at hv
  set q : RatFunc ℚ := RatFunc.X ^ (2 * m) with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hqz (z : ℤ) : φ (single 0 (q ^ z)) = ψ (expSeries (k := k) ((z : k) • c • 1)) := by
    refine eq_exp ψ (f := fun z : ℤ => φ (single 0 (q ^ z))) ?_ ?_ ?_ z
    · simp [← AddMonoidAlgebra.one_def]
    · intro a b
      simp [zpow_add₀ hq0, ← map_mul, AddMonoidAlgebra.single_mul_single]
    · simpa using hv
  have hKz (z : ℤ) : φ (single (Pi.single j (2 * z)) 1) =
      ψ (expSeries (k := k) ((z : k) • y)) := by
    refine eq_exp ψ (f := fun z : ℤ => φ (single (Pi.single j (2 * z)) 1)) ?_ ?_ ?_ z
    · simp [← AddMonoidAlgebra.one_def]
    · intro a b
      simp [mul_add, Pi.single_add, ← map_mul, AddMonoidAlgebra.single_mul_single]
    · simpa using hK
  have h1 : ⌊(n : ℚ) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
    simpa using Rat.floor_natCast_div_natCast n 2
  have hden : φ (single 0 (∏ i ∈ range n, (1 - q * q ^ i))) =
      ψ (∏ i ∈ range n, (1 - scalarSeries (formalExp (c * (i + 1)) : k⟦X⟧))) := by
    refine map_prod_eq (φ.comp AddMonoidAlgebra.singleZeroRingHom) ψ _ _ _ fun i _ => ?_
    rw [map_sub, map_sub, map_one, map_one, ← pow_succ']
    congr 1
    rw [← expSeries_smul_one]
    simpa [smul_smul, mul_comm, ← zpow_natCast] using hqz (i + 1 : ℕ)
  have hnum : φ (∏ i ∈ range n, (1 - single (Pi.single j 2) (q ^ (-⌊((n : ℚ) - 1) / 2⌋) * q ^ i))) =
      ψ (∏ i ∈ range n,
        (1 - expSeries (k := k) (y + (c * ((i : k) - ((n - 1) / 2 : ℕ))) • 1))) := by
    refine map_prod_eq φ ψ _ _ _ fun i hi => ?_
    have h2 : ⌊((n : ℚ) - 1) / 2⌋ = (((n - 1) / 2 : ℕ) : ℤ) := by
      have := Rat.floor_natCast_div_natCast (n - 1) 2
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)] at this
      simpa using this
    rw [map_sub, map_sub, map_one, map_one, h2, ← zpow_natCast q i, ← zpow_add₀ hq0,
      expSeries_add_of_commute ((Commute.one_right y).smul_right _), map_mul, ← hK]
    have h3 := hqz (-(((n - 1) / 2 : ℕ) : ℤ) + i)
    rw [smul_smul, show (((-(((n - 1) / 2 : ℕ) : ℤ) + i : ℤ) : k) * c) =
      c * ((i : k) - ((n - 1) / 2 : ℕ)) by
        rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]; ring] at h3
    rw [← h3, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hD : ∏ i ∈ range n, (1 - q * q ^ i) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun h => ?_
    rw [← pow_succ', hq, ← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
      ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h
    have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)
    simp [hm] at this
  have key : φ (single 0 (∏ i ∈ range n, (1 - q * q ^ i))) * ψ (evenCartanSeries c y n) =
      φ (single (Pi.single j (-(2 * ⌊(n : ℚ) / 2⌋))) (1 : RatFunc ℚ) *
        ∏ i ∈ range n, (1 - single (Pi.single j 2) (q ^ (-⌊((n : ℚ) - 1) / 2⌋) * q ^ i))) := by
    have h3 := hKz (-⌊(n : ℚ) / 2⌋)
    rw [mul_neg, h1, Int.cast_neg, Int.cast_natCast] at h3
    rw [map_mul φ, hden, hnum, h1, h3, ← map_mul, ← map_mul]
    congr 1
    have h4 := scalarSeries_mul_evenCartanSeries hc y n
    simp only [pochhammerSeries, map_prod, map_sub, map_one] at h4
    have hneg (f : ℕ → A⟦X⟧) :
        ∏ i ∈ range n, (1 - f i) = (-1) ^ n * ∏ i ∈ range n, (f i - 1) := by
      simpa using prod_neg (fun i => f i - 1) (s := range n)
    rw [hneg, hneg, mul_assoc, h4, mul_left_comm]
  have hinv : φ (single 0 (∏ i ∈ range n, (1 - q * q ^ i))⁻¹) *
      φ (single 0 (∏ i ∈ range n, (1 - q * q ^ i))) = 1 := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, inv_mul_cancel₀ hD, add_zero,
      ← AddMonoidAlgebra.one_def, map_one]
  rw [mul_comm _ (single 0 _), map_mul, ← key, ← mul_assoc, hinv, one_mul]

/-- One factor of the even element of the Cartan part as a series over any algebra. -/
theorem map_factor [Ring A] [Algebra k A] (ψ : A⟦X⟧ →+* B) (hm : m ≠ 0) (hc : c ≠ 0)
    (hv : φ (single 0 (RatFunc.X ^ (2 * m))) = ψ (scalarSeries (formalExp c : k⟦X⟧)))
    (hK : φ (single (Pi.single j 2) 1) = ψ (expSeries (k := k) y)) (n : ℕ) :
    φ (single (Pi.single j (-(2 * ⌊(n : ℚ) / 2⌋))) (1 : RatFunc ℚ) *
      (∏ i ∈ range n, (1 - single (Pi.single j 2)
          ((RatFunc.X ^ (2 * m)) ^ (-⌊((n : ℚ) - 1) / 2⌋) * (RatFunc.X ^ (2 * m)) ^ i))) *
      single 0 (∏ i ∈ range n, (1 - RatFunc.X ^ (2 * m) * (RatFunc.X ^ (2 * m)) ^ i))⁻¹) =
      ψ (evenCartanSeries c y n) := by
  let p : Polynomial k →ₐ[k] A := Polynomial.aeval y
  have hp : p Polynomial.X = y := Polynomial.aeval_X y
  let g : (Polynomial k)⟦X⟧ →+* B := ψ.comp (mapAlgHom p : (Polynomial k)⟦X⟧ →+* A⟦X⟧)
  have hg (u : (Polynomial k)⟦X⟧) : g u = ψ (mapAlgHom p u) := rfl
  have hv' : φ (single 0 (RatFunc.X ^ (2 * m))) = g (scalarSeries (formalExp c : k⟦X⟧)) := by
    rw [hg, mapAlgHom_scalarSeries, hv]
  have hK' : φ (single (Pi.single j 2) 1) = g (expSeries (k := k) Polynomial.X) := by
    rw [hg, mapAlgHom_expSeries_apply, hp, hK]
  rw [map_factor_comm φ g hm hc hv' hK' n, hg, mapAlgHom_evenCartanSeries, hp]

omit [CharZero k] [Algebra ℚ k] in
/-- A map of algebras acts on the coefficients of Laurent series. -/
theorem exists_laurentMap {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (g : A →ₐ[k] B) : ∃ G : LaurentSeries A →+* LaurentSeries B, ∀ u : A⟦X⟧,
      G (HahnSeries.ofPowerSeries ℤ A u) = HahnSeries.ofPowerSeries ℤ B (mapAlgHom g u) := by
  let g' : A →+* B := g
  refine ⟨{
    toFun x := x.map g'
    map_one' := by ext n; by_cases h : n = 0 <;> simp [h, HahnSeries.coeff_one]
    map_mul' _ _ := HahnSeries.map_mul g'.toNonUnitalRingHom
    map_zero' := by ext n; simp
    map_add' x y := by ext n; simp }, fun u => ?_⟩
  ext n
  change g' ((HahnSeries.ofPowerSeries ℤ A u).coeff n) = _
  rcases lt_or_ge n 0 with hn | hn
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, map_zero] <;>
    · rintro ⟨j, hj⟩
      simp at hj
      omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
    simp [mapAlgHom_apply, g']

/-- **The even binomial of one exponential.**  There is a map from the Laurent polynomials in one
generator `K` to the Laurent series over any algebra with `v ↦ exp (c ℏ / 2)` and
`K ↦ exp (ℏ y / 2)`, and it sends the official `Q^ev(n)` to the even binomial of `y`. -/
theorem exists_map_cartanQEv [Ring A] [Algebra k A] (hc : c ≠ 0) (y : A) :
    ∃ φ : AddMonoidAlgebra (RatFunc ℚ) (Unit → ℤ) →+* LaurentSeries A,
      φ (single 0 RatFunc.X) =
        HahnSeries.ofPowerSeries ℤ A (scalarSeries (formalExp (c / 2) : k⟦X⟧)) ∧
      φ (single (Pi.single () 1) 1) =
        HahnSeries.ofPowerSeries ℤ A (expSeries (k := k) ((1 / 2 : k) • y)) ∧
      ∀ n, φ (HabiroLe.cartanQEv ℚ 1 fun _ => n) =
        HahnSeries.ofPowerSeries ℤ A (evenCartanSeries c y n) := by
  have := charZero_laurentSeries (k := k)
  obtain ⟨S, hS⟩ := exists_laurentMap (Algebra.ofId k (Polynomial k))
  obtain ⟨G, hG⟩ := exists_laurentMap (Polynomial.aeval (R := k) y)
  let e (z : ℤ) : (Polynomial k)⟦X⟧ :=
    expSeries (k := k) ((z : k) • (1 / 2 : k) • (Polynomial.X : Polynomial k))
  have he0 : e 0 = 1 := (congrArg (expSeries (k := k)) (by rw [Int.cast_zero, zero_smul])).trans
    expSeries_zero_eq_one
  have he (a b : ℤ) : e (a + b) = e a * e b := by
    rw [← expSeries_add_of_commute (Commute.all _ _), ← add_smul, ← Int.cast_add]
  let g : Multiplicative (Unit → ℤ) →* LaurentSeries (Polynomial k) :=
    { toFun μ := HahnSeries.ofPowerSeries ℤ (Polynomial k) (e (μ.toAdd ()))
      map_one' := (congrArg _ he0).trans (map_one _)
      map_mul' a b := (congrArg _ (he _ _)).trans (map_mul _ _ _) }
  let φ := AddMonoidAlgebra.liftNCRingHom
    (S.comp (Canon.ratHom (evalLaurent_laurentParam_injective hc))) g fun _ _ => Commute.all _ _
  have hv : (G.comp φ) (single 0 RatFunc.X) =
      HahnSeries.ofPowerSeries ℤ A (scalarSeries (formalExp (c / 2) : k⟦X⟧)) := by
    have h : φ (single 0 RatFunc.X) = S (laurentParam c : LaurentSeries k) := by
      rw [← Canon.ratHom_qVar (evalLaurent_laurentParam_injective hc)]
      refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
      exact (congrArg (_ * ·) (map_one g)).trans (mul_one _)
    rw [RingHom.comp_apply, h]
    refine (congrArg G (hS _)).trans ((hG _).trans (congrArg _ ?_))
    ext N
    simp [mapAlgHom_apply, scalarSeries, div_eq_inv_mul]
  have hK (z : ℤ) : (G.comp φ) (single (Pi.single () z) 1) =
      HahnSeries.ofPowerSeries ℤ A (expSeries (k := k) ((z : k) • (1 / 2 : k) • y)) := by
    have h : φ (single (Pi.single () z) 1) = HahnSeries.ofPowerSeries ℤ (Polynomial k) (e z) := by
      refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
      exact (congrArg (· * _) (map_one (S.comp (Canon.ratHom _)))).trans (one_mul _)
    rw [RingHom.comp_apply, h, hG, mapAlgHom_expSeries_apply, map_smul, map_smul,
      Polynomial.aeval_X]
  refine ⟨G.comp φ, hv, (hK 1).trans (by rw [Int.cast_one, one_smul]), fun n => ?_⟩
  rw [HabiroLe.cartanQEv, Fintype.prod_unique]
  refine map_factor (m := 1) (G.comp φ) (HahnSeries.ofPowerSeries ℤ A) one_ne_zero hc ?_ ?_ n
  · have h : formalExp c = formalExp (c / 2) ^ 2 := by
      rw [← zpow_natCast, ← Canon.QuantumGroup.formalExp_intCast_mul, Int.cast_natCast,
        Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    rw [h, Units.val_pow_eq_pow_val, map_pow, map_pow, ← hv, ← map_pow,
      AddMonoidAlgebra.single_pow, smul_zero, mul_one]
  · refine (hK 2).trans ?_
    rw [smul_smul, Int.cast_ofNat, mul_one_div_cancel two_ne_zero, one_smul]

section Monomial

variable {I : Type*} [Fintype I] [DecidableEq I] {a : I → I → ℤ} {d : I → kˣ} {m : I → ℕ}

omit [CharZero k] [Fintype I] [DecidableEq I] in
/-- A scalar series in the extension to Laurent series. -/
theorem toLaurent_scalarSeries (s : k⟦X⟧) : toLaurent a d (mk a d (scalarSeries s)) =
    algebraMap (LaurentSeries k) _ (algebraMap k⟦X⟧ (LaurentSeries k) s) := by
  rw [← IsScalarTower.algebraMap_apply]
  exact (toLaurent a d).commutes s

omit [Fintype I] [DecidableEq I] in
/-- A map that sends `v` to `exp (ℏ / 2)` sends its powers to exponentials. -/
theorem map_single_pow {ι : Type*}
    (φ : AddMonoidAlgebra (RatFunc ℚ) (ι → ℤ) →+* LaurentExtension a d)
    (hv : φ (single 0 RatFunc.X) = algebraMap (LaurentSeries k) _ (genericParam k)) (n : ℕ) :
    φ (single 0 (RatFunc.X ^ (2 * n))) =
      toLaurent a d (mk a d (scalarSeries (formalExp (n : k) : k⟦X⟧))) := by
  have h : (formalExp (n : k) : k⟦X⟧ˣ) = formalExp (algebraMap ℚ k (1 / 2) * 1) ^ (2 * n) := by
    rw [← zpow_natCast, ← Canon.QuantumGroup.formalExp_intCast_mul]
    congr 1
    simp
    ring
  rw [toLaurent_scalarSeries, h, Units.val_pow_eq_pow_val, map_pow, map_pow]
  refine Eq.trans ?_ (congrArg (· ^ (2 * n)) hv)
  rw [← map_pow, AddMonoidAlgebra.single_pow, smul_zero]

omit [CharZero k] [DecidableEq I] in
/-- The exponentials of the rows of a matrix give a map of the free abelian group. -/
theorem exists_cartanHom (M : Matrix I I k) : ∃ g : Multiplicative (I → ℤ) →* LaurentExtension a d,
    ∀ μ : I → ℤ, g (.ofAdd μ) = toLaurent a d
      (mk a d (expSeries (k := k) (∑ j, (μ j : k) • (1 / 2 : k) • cartanRow M j))) := by
  let f (μ : I → ℤ) : Free I k := ∑ j, (μ j : k) • (1 / 2 : k) • cartanRow M j
  have hf (μ ν : I → ℤ) : f (μ + ν) = f μ + f ν := by
    simp [f, add_smul, sum_add_distrib]
  have hc (μ ν : I → ℤ) : Commute (constClass a d (f μ)) (constClass a d (f ν)) := by
    simp only [f, map_sum, map_smul]
    exact Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun l _ =>
      ((((commute_constClass_cartanRow a d M j l).smul_left _).smul_left _).smul_right
        _).smul_right _
  have hm (μ ν : I → ℤ) : mk a d (expSeries (k := k) (f (μ + ν))) =
      mk a d (expSeries (k := k) (f μ)) * mk a d (expSeries (k := k) (f ν)) := by
    rw [← map_mul]
    refine mk_congr ?_
    rw [map_mul, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply,
      ← expSeries_add_of_commute (hc _ _), ← map_add, ← hf]
  exact ⟨{ toFun μ := toLaurent a d (mk a d (expSeries (k := k) (f μ.toAdd)))
           map_one' := by simp [f, expSeries_zero_eq_one]
           map_mul' μ ν := (congrArg _ (hm _ _)).trans (map_mul _ _ _) }, fun _ => rfl⟩

/-- A map that sends `v` to `exp (ℏ / 2)` and the square of each Cartan generator to the exponential
of a row of a matrix sends the even elements of the Cartan part to the even monomials. -/
theorem map_cartanQEv (hd : ∀ i, (d i : k) = m i) (M : Matrix I I k)
    (φ : AddMonoidAlgebra (RatFunc ℚ) (I → ℤ) →+* LaurentExtension a d)
    (hv : φ (single 0 RatFunc.X) = algebraMap (LaurentSeries k) _ (genericParam k))
    (hK : ∀ i, φ (single (Pi.single i 2) 1) =
      toLaurent a d (mk a d (expSeries (k := k) (cartanRow M i)))) (κ : I → ℕ) :
    φ (HabiroLe.cartanQEv ℚ m κ) = toLaurent a d (evenCartanMonomial a d M κ) := by
  have hm (i : I) : m i ≠ 0 := fun h => (d i).ne_zero (by rw [hd, h, Nat.cast_zero])
  let ψ : (Free I k)⟦X⟧ →+* LaurentExtension a d :=
    (toLaurent a d : Canon.FormalQuantumGroup a d →+* _).comp (mk a d : (Free I k)⟦X⟧ →+* _)
  exact (map_prod_eq_noncommProd φ _ _ _ _ fun i =>
    map_factor φ ψ (hm i) (d i).ne_zero ((map_single_pow φ hv _).trans (by rw [hd]; rfl)) (hK i)
      _).trans
      (map_noncommProd _ _ _ (toLaurent a d)).symm

/-- **The even Cartan monomials.**  There is a map from the Laurent polynomials in the generators
`K_i` to the quantum group over Laurent series with `v ↦ exp (ℏ / 2)` and `K_i ↦ exp (ℏ y_i / 2)`,
where `y_i` is the `i`-th row of the matrix, and it sends the official `Q^ev(κ)` to the even
monomial of the matrix. -/
theorem exists_map_evenCartanMonomial (hd : ∀ i, (d i : k) = m i) (M : Matrix I I k) :
    ∃ φ : AddMonoidAlgebra (RatFunc ℚ) (I → ℤ) →+* LaurentExtension a d,
      φ (single 0 RatFunc.X) = algebraMap (LaurentSeries k) _ (genericParam k) ∧
      (∀ i, φ (single (Pi.single i 1) 1) =
        toLaurent a d (mk a d (expSeries (k := k) ((1 / 2 : k) • cartanRow M i)))) ∧
      ∀ κ, φ (HabiroLe.cartanQEv ℚ m κ) = toLaurent a d (evenCartanMonomial a d M κ) := by
  obtain ⟨g, hg⟩ := exists_cartanHom (a := a) (d := d) M
  let φ := AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (LaurentSeries k) (LaurentExtension a d)).comp (genericScalar k)) g
    fun x μ => Algebra.commute_algebraMap_left (genericScalar k x) (g μ)
  have hv : φ (single 0 RatFunc.X) = algebraMap (LaurentSeries k) _ (genericParam k) := by
    rw [← genericScalar_qVar]
    refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
    exact (congrArg (_ * ·) (map_one g)).trans (mul_one _)
  have hK (i : I) (z : ℤ) : φ (single (Pi.single i z) 1) =
      toLaurent a d (mk a d (expSeries (k := k) ((z : k) • (1 / 2 : k) • cartanRow M i))) := by
    refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
    refine (congrArg (· * _) (map_one ((algebraMap (LaurentSeries k) (LaurentExtension a d)).comp
      (genericScalar k)))).trans ((one_mul _).trans ((hg _).trans ?_))
    rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, Int.cast_zero, zero_smul])
      (fun h => (h (mem_univ i)).elim), Pi.single_eq_same]
  refine ⟨φ, hv, fun i => (hK i 1).trans (by rw [Int.cast_one, one_smul]), fun κ =>
    map_cartanQEv hd M φ hv (fun i => (hK i 2).trans ?_) κ⟩
  rw [smul_smul, Int.cast_ofNat, mul_one_div_cancel two_ne_zero, one_smul]

end Monomial

end Published3.Links.EvenBinomial
