/-
The Laurent expansion at `q = 0` of Lusztig's form on two monomials.
-/
import Canon.Lemmas.QuantumGroup.LusztigShuffle
import Mathlib.RingTheory.LaurentSeries

/-!
# The Laurent expansion of Lusztig's form on words

The value of Lusztig's form on the monomials of two words `w`, `w'` is a product of factors
`(1 - q_i²)⁻¹` times `∑_u q ^ deg u`, the sum over the colour preserving permutations `u` of a set
of variables placed in both words.  So its coefficient at `q ^ N` counts the pairs of such a `u`
and a monomial `e` in the variables with `deg u + 2 ∑ d e = N`.  For a symmetric datum these pairs
index the bases of the operators between the words.

* `QuantumGroup.PositivityRoute.permDegree`: the degree of a permutation of placed variables.
* `QuantumGroup.PositivityRoute.coeff_form_word_weighted`: the coefficient of the expansion.
* `QuantumGroup.PositivityRoute.coeff_form_word`: the coefficient for a symmetric datum.
* `QuantumGroup.PositivityRoute.finite_monomialIndex`: the index sets are finite.
-/

noncomputable section

namespace QuantumGroup

namespace PositivityRoute

open scoped RatFunc

section Series

variable {X : Type*} [Fintype X] {d : X → ℕ}

/-- The power series `1 + t ^ k + t ^ (2 k) + ⋯`. -/
def geometric (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if k ∣ n then 1 else 0

/-- The geometric series is inverse to `1 - t ^ k`. -/
theorem one_sub_pow_mul_geometric {k : ℕ} (hk : 0 < k) :
    (1 - PowerSeries.X ^ k) * geometric k = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geometric, PowerSeries.coeff_mk]
  rcases lt_or_ge n k with h | h
  · rw [if_neg (not_le.2 h), sub_zero]
    exact if_congr ⟨fun h' => Nat.eq_zero_of_dvd_of_lt h' h, fun h' => h' ▸ dvd_zero k⟩ rfl rfl
  · rw [if_pos h, if_neg (by omega : ¬n = 0), if_congr (Nat.dvd_sub_iff_left h dvd_rfl) rfl rfl,
      sub_self]

/-- There are finitely many monomials of a degree, in variables of positive degrees. -/
theorem finite_monomials (hd : ∀ x, 0 < d x) (m N : ℤ) :
    Finite {e : X → ℕ // m + 2 * ∑ x, ((d x * e x : ℕ) : ℤ) = N} := by
  refine Finite.of_injective (fun e x => (⟨e.1 x, Nat.lt_succ_of_le ?_⟩ : Fin ((N - m).toNat + 1)))
    fun _ _ h => Subtype.ext (funext fun x => congrArg Fin.val (congrFun h x))
  have h1 := Finset.single_le_sum (f := fun x => d x * e.1 x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)
  have h2 := Nat.le_mul_of_pos_left (e.1 x) (hd x)
  have h3 := e.2
  rw [← Nat.cast_sum] at h3
  omega

/-- The coefficients of a product of geometric series count monomials. -/
theorem coeff_prod_geometric (hd : ∀ x, 0 < d x) (M : ℕ) :
    (∏ x, geometric (2 * d x)).coeff M = Nat.card {e : X → ℕ // 2 * ∑ x, d x * e x = M} := by
  classical
  rw [PowerSeries.coeff_prod]
  simp only [geometric, PowerSeries.coeff_mk, Finset.prod_boole, Finset.mem_univ, true_imp_iff,
    Finset.sum_boole]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  have hd' : ∀ x, 0 < 2 * d x := fun x => Nat.mul_pos Nat.two_pos (hd x)
  refine Nat.card_congr
    { toFun := fun l => ⟨fun x => l.1 x / (2 * d x), ?_⟩
      invFun := fun e => ⟨Finsupp.equivFunOnFinite.symm fun x => 2 * d x * e.1 x, ?_⟩
      left_inv := fun l => ?_
      right_inv := fun e => ?_ }
  · obtain ⟨h, he⟩ := Finset.mem_filter.1 l.2
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Finset.mem_finsuppAntidiag.1 h).1
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, Nat.mul_div_cancel' (he x)]
  · refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩,
      fun x => ⟨e.1 x, rfl⟩⟩
    simpa [Finset.mul_sum, mul_assoc] using e.2
  · obtain ⟨h, he⟩ := Finset.mem_filter.1 l.2
    exact Subtype.ext (Finsupp.ext fun x => Nat.mul_div_cancel' (he x))
  · exact Subtype.ext (funext fun x => Nat.mul_div_cancel_left _ (hd' x))

end Series

variable {I : Type*} (C : CartanDatum I)

/-- The expansion of `(1 - q ^ k)⁻¹`. -/
theorem algebraMap_inv_one_sub_pow {k : ℕ} (hk : 0 < k) :
    algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (1 - (RatFunc.X : RatFunc ℚ) ^ k)⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℚ (geometric k) := by
  have hX : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 :=
    RatFunc.coe_X
  rw [map_inv₀]
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  rw [map_sub, map_one, map_pow, hX]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (one_sub_pow_mul_geometric hk)
  rwa [map_mul, map_sub, map_one, map_pow, HahnSeries.ofPowerSeries_X] at h

variable {X : Type*} [Fintype X]

/-- The degree of a permutation of variables of colours `c` placed in two words by `p` and `p'`:
minus the pairings of the colours of the pairs whose order it reverses. -/
def permDegree {L L' : Type*} [LinearOrder L] [LinearOrder L'] (c : X → I) (p : X → L)
    (p' : X → L') (u : Equiv.Perm X) : ℤ :=
  -∑ x, ∑ y, if p x < p y ∧ p' (u y) < p' (u x) then C.pairing (c x) (c y) else 0

/-- The pairs of a colour preserving permutation and a monomial of total degree `N`. -/
def monomialIndex {L L' : Type*} [LinearOrder L] [LinearOrder L'] (c : X → I) (p : X → L)
    (p' : X → L') (N : ℤ) : Type _ :=
  {z : {u : Equiv.Perm X // ∀ x, c (u x) = c x} × (X → ℕ) //
    permDegree C c p p' z.1.1 + 2 * ∑ x, ((z.2 x : ℤ)) = N}

/-- There are finitely many pairs of each degree. -/
instance finite_monomialIndex {L L' : Type*} [LinearOrder L] [LinearOrder L'] (c : X → I)
    (p : X → L) (p' : X → L') (N : ℤ) : Finite (monomialIndex C c p p' N) := by
  classical
  have := fun m : ℤ => finite_monomials (X := X) (d := fun _ => 1) (fun _ => Nat.one_pos) m N
  refine Finite.of_surjective (α := Σ u : {u : Equiv.Perm X // ∀ x, c (u x) = c x},
    {e : X → ℕ // permDegree C c p p' u.1 + 2 * ∑ x, ((1 * e x : ℕ) : ℤ) = N})
    (fun z => ⟨(z.1, z.2.1), by simpa using z.2.2⟩) fun z => ⟨⟨z.1.1, z.1.2, ?_⟩, rfl⟩
  simpa using z.2

/-- The coefficients of a product of the series `(1 - q ^ (2 d))⁻¹`, shifted by `m`. -/
theorem coeff_single_mul_prod_geometric {d : X → ℕ} (hd : ∀ x, 0 < d x) (m N : ℤ) :
    (HahnSeries.single m (1 : ℚ) *
        HahnSeries.ofPowerSeries ℤ ℚ (∏ x, geometric (2 * d x))).coeff N =
      Nat.card {e : X → ℕ // m + 2 * ∑ x, ((d x * e x : ℕ) : ℤ) = N} := by
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · have : IsEmpty {e : X → ℕ // m + 2 * ∑ x, ((d x * e x : ℕ) : ℤ) = N} :=
      ⟨fun e => by have h2 := e.2; rw [← Nat.cast_sum] at h2; omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · rw [coeff_prod_geometric hd]
    refine congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_))
    rw [← Nat.cast_sum]
    omega

/-- **Lusztig's form on two monomials, expanded at `q = 0`.**  Its coefficient at `q ^ N` is the
number of pairs of a colour preserving permutation of the placed variables and a monomial in them
of total degree `N`, where a variable of colour `i` has the degree `2 d i`. -/
theorem coeff_form_word_weighted (c : X → I) (w w' : List I)
    (p : X ≃ Fin w.length) (p' : X ≃ Fin w'.length) (hp : ∀ x, w.get (p x) = c x)
    (hp' : ∀ x, w'.get (p' x) = c x) (N : ℤ) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w'))).coeff N =
      Nat.card {z : {u : Equiv.Perm X // ∀ x, c (u x) = c x} × (X → ℕ) //
        permDegree C c p p' z.1.1 + 2 * ∑ x, ((C.d (c x) * z.2 x : ℕ) : ℤ) = N} := by
  classical
  have hlen : w.length = w'.length := by
    rw [← Fintype.card_fin w.length, ← Fintype.card_fin w'.length, ← Fintype.card_congr p,
      ← Fintype.card_congr p']
  have hw' : w' = List.ofFn (w'.get ∘ Fin.cast hlen) := by
    conv_lhs => rw [← List.ofFn_get w', List.ofFn_congr hlen.symm]
    rfl
  have hd : ∀ x, 0 < C.d (c x) := fun x => C.d_pos _
  have := fun m : ℤ => finite_monomials hd m N
  have hprod : algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (∏ a, (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (w.get a)) ^ 2)⁻¹) =
        HahnSeries.ofPowerSeries ℤ ℚ (∏ x, geometric (2 * C.d (c x))) := by
    rw [map_prod, map_prod, ← p.prod_comp]
    exact Finset.prod_congr rfl fun x _ => by
      rw [hp, ← pow_mul, mul_comm, algebraMap_inv_one_sub_pow (Nat.mul_pos Nat.two_pos (hd x))]
  conv_lhs => rw [← List.ofFn_get w, hw', LusztigFree.form_word_ofFn]
  rw [map_mul, hprod, map_sum, Finset.mul_sum, HahnSeries.coeff_sum]
  let E : Equiv.Perm X ≃ Equiv.Perm (Fin w.length) :=
    { toFun := fun u => p.symm.trans (u.trans (p'.trans (finCongr hlen.symm)))
      invFun := fun σ => p.trans (σ.trans ((finCongr hlen).trans p'.symm))
      left_inv := fun u => Equiv.ext fun x => by simp
      right_inv := fun σ => Equiv.ext fun a => by simp }
  have hcond : ∀ u : Equiv.Perm X, (∀ a, (w'.get ∘ Fin.cast hlen) (E u a) = w.get a) ↔
      ∀ x, c (u x) = c x := fun u => by
    simp only [Function.comp_apply, E, Equiv.coe_fn_mk, Equiv.trans_apply]
    refine ⟨fun h x => ?_, fun h a => ?_⟩
    · have h := h (p x)
      rw [hp, p.symm_apply_apply] at h
      rwa [show Fin.cast hlen (finCongr hlen.symm (p' (u x))) = p' (u x) from rfl, hp'] at h
    · change w'.get (p' (u (p.symm a))) = _
      rw [hp', h, ← hp (p.symm a), p.apply_symm_apply]
  have hdeg : ∀ u : Equiv.Perm X,
      -LusztigFree.invPairing C w.get (E u) = permDegree C c p p' u := fun u => by
    rw [LusztigFree.invPairing, permDegree, ← p.sum_comp]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
    rw [← p.sum_comp]
    refine Finset.sum_congr rfl fun y _ => if_congr ?_ (by rw [hp, hp]) rfl
    simp [E]
  have hX : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 :=
    RatFunc.coe_X
  rw [Nat.card_congr ({
      toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } : _ ≃ Σ u : {u : Equiv.Perm X // ∀ x, c (u x) = c x},
        {e : X → ℕ // permDegree C c p p' u.1 + 2 * ∑ x, ((C.d (c x) * e x : ℕ) : ℤ) = N}),
    Nat.card_sigma, Nat.cast_sum, ← E.sum_comp,
    ← Finset.sum_subtype (Finset.univ.filter fun u : Equiv.Perm X => ∀ x, c (u x) = c x)
      (by simp) (fun u => (Nat.card {e : X → ℕ //
        permDegree C c p p' u + 2 * ∑ x, ((C.d (c x) * e x : ℕ) : ℤ) = N} : ℚ)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [if_congr (hcond u) rfl rfl]
  split_ifs with h
  · rw [map_zpow₀, hdeg, hX, ← RatFunc.single_zpow, mul_comm]
    exact coeff_single_mul_prod_geometric hd _ N
  · simp

/-- The expansion for a symmetric datum. -/
theorem coeff_form_word (hC : ∀ i, C.pairing i i = 2) (c : X → I) (w w' : List I)
    (p : X ≃ Fin w.length) (p' : X ≃ Fin w'.length) (hp : ∀ x, w.get (p x) = c x)
    (hp' : ∀ x, w'.get (p' x) = c x) (N : ℤ) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w'))).coeff N =
      Nat.card (monomialIndex C c p p' N) := by
  have hd : ∀ i, C.d i = 1 := fun i => by
    have h := hC i
    rw [CartanDatum.pairing, C.cartan_diag] at h
    omega
  rw [coeff_form_word_weighted C c w w' p p' hp hp']
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun z => by simp [hd]))

end PositivityRoute

end QuantumGroup

end
