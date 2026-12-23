import Canon.Other.Proofs.Lemmas.Algebra.ChoosePrimePow
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Verma
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Frobenius endomorphism of the algebra on divided powers

In characteristic `p`, with `q = p ^ r`, the assignment `x i n ↦ x i (q n)` respects the product
rule, by Lucas' congruence, and the higher Serre relations: moving all powers of `x i` to the left
turns the relation at `(q n, q m)` into a combination of the vanishing ones. In the highest weight
`q l + (q - 1) ρ` it commutes with the raising operators as it does in the weight `l`.

## Main definitions

* `Canon.DividedPresentation.frobeniusHom`: the endomorphism.

## Main statements

* `Canon.DividedPresentation.frobeniusHom_mem_weightPiece`: it multiplies weights by `q`.
* `Canon.DividedPresentation.raising_frobeniusHom`: its commutation with raising.
* `Canon.DividedPresentation.frobeniusHom_mem_integrableKernel`: it descends to the quotients.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

namespace GeneralizedCartanMatrix

variable {A : Type*} [Ring A]

/-- A product with a divided power on the right, with the powers moved to the left. -/
lemma mul_eq_sum_mul_alternatingSum {y : ℕ → A} (h0 : y 0 = 1)
    (h : ∀ a b, y a * y b = (a + b).choose a • y (a + b)) (z : A) (s : ℕ) :
    z * y s = ∑ u ∈ antidiagonal s,
      y u.1 * ∑ v ∈ antidiagonal u.2, (-1 : ℤ) ^ v.1 • (y v.1 * z * y v.2) := by
  let E := PowerSeries.mk y
  let F := PowerSeries.mk fun n => (-1 : ℤ) ^ n • y n
  have hEF : E * F = 1 := by
    ext1 n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    have e : ∀ v ∈ antidiagonal n, PowerSeries.coeff v.1 E * PowerSeries.coeff v.2 F =
        ((-1 : ℤ) ^ v.2 * n.choose v.2) • y n := fun v hv => by
      have hv := mem_antidiagonal.1 hv
      simp only [E, F, PowerSeries.coeff_mk, mul_smul_comm, h, hv, smul_smul, ← natCast_zsmul]
      rw [Nat.choose_symm_of_eq_add hv.symm]
    rw [sum_congr rfl e, ← sum_smul, ← Nat.sum_antidiagonal_swap]
    simp only [Prod.snd_swap]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => (-1 : ℤ) ^ a * (n.choose a : ℤ)),
      Int.alternating_sum_range_choose]
    split_ifs with hn
    · rw [hn, h0, one_smul]
    · rw [zero_smul]
  have key : PowerSeries.C z * E = E * (F * PowerSeries.C z * E) := by
    rw [← mul_assoc, ← mul_assoc, hEF, one_mul]
  have := congrArg (PowerSeries.coeff s) key
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul] at this
  simpa only [E, F, PowerSeries.coeff_mul _ (F * PowerSeries.C z), PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mk, smul_mul_assoc] using this

end GeneralizedCartanMatrix

namespace DividedPresentation

open GeneralizedCartanMatrix

variable (p : ℕ) [Fact p.Prime] [CharP R p] (r : ℕ)

/-- The higher Serre relation at `(q n, q m)` with all exponents of `x i` divisible by `q`. -/
lemma higherSerre_x_pow {i j : I} (hij : i ≠ j) {n m : ℕ} (hn : 1 ≤ n)
    (hm : (n : ℤ) * -C.a i j < m) :
    higherSerre (fun l a => (x l (p ^ r * a) : DividedPresentation C R)) i j n m = 0 := by
  set q := p ^ r
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos r
  set Y : DividedPresentation C R := x j (q * n)
  let ad : ℕ → DividedPresentation C R := fun u =>
    ∑ v ∈ antidiagonal u, (-1 : ℤ) ^ v.1 • (x i v.1 * Y * x i v.2)
  let F : ℕ → ℕ → DividedPresentation C R := fun a u =>
    ((-1 : ℤ) ^ a * (q * m - u).choose (q * a)) • (x i (q * m - u) * ad u)
  calc higherSerre _ i j n m = ∑ a ∈ range (m + 1), ∑ u ∈ range (q * m + 1), F a u := by
        rw [higherSerre, Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (-1 : ℤ) ^ a • ((x i (q * a) : DividedPresentation C R) * Y * x i (q * b)))]
        refine sum_congr rfl fun a ha => ?_
        have ha := mem_range.1 ha
        rw [mul_assoc, mul_eq_sum_mul_alternatingSum (isDividedFamily_x.zero i)
          (isDividedFamily_x.mul i), ← Nat.sum_antidiagonal_swap,
          Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, smul_sum]
        refine (sum_congr rfl fun u hu => ?_).trans (sum_subset
          (range_subset_range.2 (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le m a))))
          fun u hu hu' => ?_)
        · have hu := mem_range.1 hu
          have hqa : q * a + q * (m - a) = q * m := by rw [← mul_add]; congr 1; omega
          simp only [F, Prod.swap_prod_mk, ad]
          rw [← mul_assoc, isDividedFamily_x.mul i, smul_mul_assoc, ← natCast_zsmul, smul_smul,
            show q * a + (q * (m - a) - u) = q * m - u by omega]
        · rw [mem_range] at hu hu'
          have hqa : q * a + q * (m - a) = q * m := by rw [← mul_add]; congr 1; omega
          simp only [F]
          rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
    _ = ∑ u ∈ range (q * m + 1), ∑ a ∈ range (m + 1), F a u := sum_comm
    _ = 0 := sum_eq_zero fun u hu => by
      simp only [F, ← sum_smul]
      by_cases hA : (q * m - u) / q = 0
      · have hlt : q * m < q + u := by have := (Nat.div_eq_zero_iff.1 hA); omega
        have had : ad u = 0 := by
          refine isDividedFamily_x.serre hij (q * n) u (Nat.mul_pos hq hn) ?_
          calc ((q * n : ℕ) : ℤ) * -C.a i j = q * (n * -C.a i j) := by push_cast; ring
            _ ≤ q * ((m : ℤ) - 1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
            _ < u := by
              have : ((q * m : ℕ) : ℤ) < q + u := by exact_mod_cast hlt
              push_cast at this
              linarith
        rw [had, mul_zero, smul_zero]
      · rw [← Int.cast_smul_eq_zsmul R]
        have hchoose : ∀ a, (((q * m - u).choose (q * a) : ℕ) : R) =
            (((q * m - u) / q).choose a : R) := fun a => by
          rw [natCast_choose_eq_mul R p r, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hq,
            Nat.choose_zero_right, one_mul]
        have hle : (q * m - u) / q ≤ m :=
          (Nat.div_le_div_right (Nat.sub_le _ _)).trans_eq (Nat.mul_div_cancel_left m hq)
        have hsum : (∑ a ∈ range (m + 1), (-1 : ℤ) ^ a * ((q * m - u) / q).choose a) = 0 := by
          rw [← sum_subset (range_subset_range.2 (Nat.succ_le_succ hle)) fun a _ ha => by
            rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using ha), Nat.cast_zero,
              mul_zero]]
          exact Int.alternating_sum_range_choose_of_ne hA
        have h' := congrArg (Int.cast : ℤ → R) hsum
        push_cast at h' ⊢
        simp only [hchoose, h', zero_smul]

lemma isDividedFamily_x_pow :
    C.IsDividedFamily fun i a => (x i (p ^ r * a) : DividedPresentation C R) where
  zero i := by simp only [mul_zero]; exact isDividedFamily_x.zero i
  mul i a b := by
    simp only [isDividedFamily_x.mul i, ← mul_add]
    rw [← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R ((a + b).choose a)]
    congr 1
    simp [natCast_choose_eq_mul R p r (p ^ r * (a + b)), pow_pos (Fact.out : p.Prime).pos r]
  serre i j h n m hn hm := higherSerre_x_pow p r h hn hm

variable (C R) in
/-- The Frobenius endomorphism `x i n ↦ x i (p ^ r * n)`. -/
def frobeniusHom : DividedPresentation C R →ₐ[R] DividedPresentation C R :=
  lift (fun i a => x i (p ^ r * a)) (isDividedFamily_x_pow p r)

@[simp] lemma frobeniusHom_x (i : I) (n : ℕ) :
    frobeniusHom C R p r (x i n) = x i (p ^ r * n) :=
  lift_x _ _ i n

/-- Weights are multiplied by `q`. -/
theorem frobeniusHom_mem_weightPiece {ν : I →₀ ℕ} {u : DividedPresentation C R}
    (hu : u ∈ weightPiece C R ν) :
    frobeniusHom C R p r u ∈ weightPiece C R (p ^ r • ν) := by
  refine weightPiece_le
    (W := fun ν => (weightPiece C R (p ^ r • ν)).comap (frobeniusHom C R p r).toLinearMap)
    ?_ (fun i n => ?_) (fun μ ν u hu v hv => ?_) ν hu
  · simpa using one_mem_weightPiece
  · simpa [Finsupp.smul_single] using x_mem_weightPiece i (p ^ r * n)
  · simpa [smul_add] using mul_mem_weightPiece hu hv

/-- The Frobenius maps the ideal of the weight `l` into that of a weight below `q (l + 1)`. -/
theorem frobeniusHom_mem_integrableKernel {l L : I → ℕ} (hL : ∀ i, L i < p ^ r * (l i + 1))
    {u : DividedPresentation C R} (hu : u ∈ integrableKernel C R l) :
    frobeniusHom C R p r u ∈ integrableKernel C R L := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, n, hn, rfl⟩ := hv
    rw [frobeniusHom_x]
    exact x_mem_integrableKernel ((hL i).trans_le (Nat.mul_le_mul_left _ hn))
  | zero => simp
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  | smul a v _ hv => rw [smul_eq_mul, map_mul]; exact mul_mem_integrableKernel _ hv

/-- In the weight `q l + (q - 1) ρ` raising by `m` is zero on the image unless `q` divides `m`,
and then it is the image of raising by `m / q` in the weight `l`. -/
theorem raising_frobeniusHom {l L : I → ℤ} {i : I}
    (hL : L i = (p ^ r : ℕ) * l i + ((p ^ r : ℕ) - 1)) (m : ℕ) (u : DividedPresentation C R) :
    raising L i m (frobeniusHom C R p r u) =
      if p ^ r ∣ m then frobeniusHom C R p r (raising l i (m / p ^ r) u) else 0 := by
  set q := p ^ r with hq_def
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos r
  let T : Submodule R (DividedPresentation C R) :=
    { carrier := {v | ∀ m, raising L i m (frobeniusHom C R p r v) =
        if q ∣ m then frobeniusHom C R p r (raising l i (m / q) v) else 0}
      add_mem' := fun {v w} hv hw m => by
        simp only [map_add, hv m, hw m]
        split_ifs <;> simp
      zero_mem' := fun m => by simp
      smul_mem' := fun c v hv m => by
        simp only [map_smul, hv m]
        split_ifs <;> simp }
  let W : (I →₀ ℕ) → Submodule R (DividedPresentation C R) := fun μ => weightPiece C R μ ⊓
    ⨅ (ν : I →₀ ℕ) (v : DividedPresentation C R) (_ : v ∈ weightPiece C R ν ⊓ T),
      T.comap (LinearMap.mulRight R v)
  have hW : ∀ {μ : I →₀ ℕ} {a : DividedPresentation C R}, a ∈ weightPiece C R μ →
      (∀ ν, ∀ v ∈ weightPiece C R ν, v ∈ T → a * v ∈ T) → a ∈ W μ := fun ha h =>
    ⟨ha, by simpa [Submodule.mem_iInf] using fun ν v hv hv' => h ν v hv hv'⟩
  have hW' : ∀ {μ ν : I →₀ ℕ} {a v : DividedPresentation C R}, a ∈ W μ →
      v ∈ weightPiece C R ν → v ∈ T → a * v ∈ T := fun {μ ν a v} ha hv hv' => by
    have := Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 ha.2 ν) v
    exact Submodule.mem_iInf _ |>.1 this ⟨hv, hv'⟩
  have hone : (1 : DividedPresentation C R) ∈ T := fun m => by
    rw [map_one, raising_one, raising_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [if_neg hm.ne']
      by_cases h : q ∣ m
      · rw [if_pos h, if_neg (Nat.div_pos (Nat.le_of_dvd hm h) hq).ne', map_zero]
      · rw [if_neg h]
  have hle : ∀ μ, weightPiece C R μ ≤ W μ := weightPiece_le
    (hW one_mem_weightPiece fun ν v _ hv => by rwa [one_mul])
    (fun j n => hW (x_mem_weightPiece j n) fun ν v hv hv' m => ?_)
    fun μ ν a ha b hb => hW (mul_mem_weightPiece ha.1 hb.1) fun κ v hv hv' => by
      rw [mul_assoc]
      exact hW' ha (mul_mem_weightPiece hb.1 hv) (hW' hb hv hv')
  · suffices h : u ∈ T from h m
    induction u using induction_weightPiece with
    | piece ν v hv => simpa using hW' (hle ν hv) one_mem_weightPiece hone
    | add v w hv hw => exact add_mem hv hw
  rw [map_mul, frobeniusHom_x]
  rcases eq_or_ne j i with rfl | hj
  swap
  · rw [raising_x_mul_of_ne _ hj, raising_x_mul_of_ne _ hj, hv' m]
    split_ifs <;> simp
  rw [raising_x_mul_self _ _ _ _ (frobeniusHom_mem_weightPiece p r hv)]
  have hw : stringWeight C L j (q • ν) = q * stringWeight C l j ν + (q - 1) := by
    rw [stringWeight, stringWeight, hL, Finsupp.sum_smul_index (fun k => by simp),
      mul_sub, Finsupp.mul_sum]
    simp only [Nat.cast_mul, mul_assoc]
    ring
  rw [hw, ← hq_def]
  have hc : ∀ (t : ℕ) (y : DividedPresentation C R) (z : ℤ),
      Ring.choose z t • y = ((z % (q : ℕ)).toNat.choose (t % q) : R) •
        (Ring.choose (z / (q : ℕ)) (t / q) • y) := fun t y z => by
    rw [← Int.cast_smul_eq_zsmul R, intCast_choose_eq_mul R p r, ← hq_def, mul_smul,
      Int.cast_smul_eq_zsmul]
  have hv' : ∀ m, raising L j m (frobeniusHom C R p r v) =
      if q ∣ m then frobeniusHom C R p r (raising l j (m / q) v) else 0 := hv'
  simp only [hv', mul_ite, mul_zero, smul_ite, smul_zero]
  by_cases hm : q ∣ m
  · obtain ⟨m, rfl⟩ := hm
    rw [if_pos (dvd_mul_right q m), Nat.mul_div_cancel_left _ hq, raising_x_mul_self _ _ _ _ hv,
      map_sum]
    refine (sum_bij_ne_zero (fun s _ _ => q * s) ?_ ?_ ?_ ?_).symm
    · intro s hs _
      rw [mem_range, Nat.mul_min_mul_left]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (mem_range.1 hs)))
    · exact fun a _ _ b _ _ h => Nat.eq_of_mul_eq_mul_left hq h
    · intro t ht hne
      have hdvd : q ∣ q * m - t := by
        by_contra h
        exact hne (if_neg h)
      rw [mem_range, Nat.mul_min_mul_left] at ht
      obtain ⟨s, rfl⟩ : q ∣ t := by
        have := Nat.dvd_sub (dvd_mul_right q m) hdvd
        rwa [Nat.sub_sub_self (by
          have := Nat.mul_le_mul_left q (min_le_right n m); omega)] at this
      refine ⟨s, mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_mul_le_mul_left (Nat.lt_succ_iff.1 ht) hq)), fun h0 => hne ?_, rfl⟩
      rw [← Nat.mul_sub, if_pos (dvd_mul_right q _), Nat.mul_div_cancel_left _ hq, ← Nat.mul_sub,
        hc (q * s), show (q : ℤ) * stringWeight C l j ν + ((q : ℤ) - 1) + (q * m : ℕ) - (q * n : ℕ)
          =
          (q - 1) + (stringWeight C l j ν + m - n) * q by push_cast; ring,
        Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ (by omega),
        Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        zero_add, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hq, Nat.choose_zero_right,
        Nat.cast_one, one_smul]
      rwa [map_zsmul, map_mul, frobeniusHom_x] at h0
    · intro s hs _
      rw [← Nat.mul_sub, if_pos (dvd_mul_right q _), Nat.mul_div_cancel_left _ hq, ← Nat.mul_sub,
        hc (q * s), show (q : ℤ) * stringWeight C l j ν + ((q : ℤ) - 1) + (q * m : ℕ) - (q * n : ℕ)
          =
          (q - 1) + (stringWeight C l j ν + m - n) * q by push_cast; ring,
        Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ (by omega),
        Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        zero_add, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hq, Nat.choose_zero_right,
        Nat.cast_one, one_smul, map_zsmul, map_mul, frobeniusHom_x]
  · rw [if_neg hm]
    refine sum_eq_zero fun t ht => ?_
    split_ifs with h
    swap
    · rfl
    have ht := mem_range.1 ht
    have hmt : q * ((m - t) / q) + t = m := by
      rw [Nat.mul_div_cancel' h]; omega
    have htmod : t % q = m % q := by
      conv_rhs => rw [← hmt, Nat.mul_add_mod]
    have hc0 : 0 < m % q := Nat.pos_of_ne_zero fun h0 => hm (Nat.dvd_of_mod_eq_zero h0)
    have hmd : (m : ℤ) = (q : ℤ) * (m / q : ℕ) + (m % q : ℕ) := by
      exact_mod_cast (Nat.div_add_mod m q).symm
    have hlt := Nat.mod_lt m hq
    rw [hc, show (q : ℤ) * stringWeight C l j ν + ((q : ℤ) - 1) + m - (q * n : ℕ) =
        ((m % q : ℕ) - 1 : ℤ) + (stringWeight C l j ν + (m / q : ℕ) - n + 1) * q by
      push_cast at hmd ⊢; linear_combination hmd,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega), htmod,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

end DividedPresentation

end Canon

end
