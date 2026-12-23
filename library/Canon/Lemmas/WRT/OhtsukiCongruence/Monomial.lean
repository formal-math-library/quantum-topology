/-
Exponential sums of monomials and their formal Gaussian moments.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.BoxSum
import Canon.Lemmas.WRT.OhtsukiCongruence.ExpTransform
import Mathlib.LinearAlgebra.Lagrange

/-!
# Exponential sums of monomials

Let `L` be the series in `X = q - 1` that becomes `ħ` at `q = exp ħ`. To the order `p - 1` the
monomial `(L a) ^ u` is a combination of exponentials `q ^ (l a)` with `p`-integral coefficients,
so its exponential sum over the Gauss sums is congruent, to the order `(p - 1) / 2`, to the series
that becomes the formal Gaussian moments of `(ħ a) ^ u`.

## Main results

* `OhtsukiLaplace.fromHbar`, `OhtsukiLaplace.toHbar_fromHbar`
* `CyclotomicAdic.isCongr_boxSum_monomial`
-/

noncomputable section

open Finset OhtsukiGauss FormalGauss

namespace OhtsukiLaplace

/-- The coefficient at `1` of `exp ħ - 1` is a unit. -/
theorem isUnit_coeff_one_expSubOne : IsUnit (PowerSeries.coeff 1 (PowerSeries.exp ℚ - 1)) := by
  simp [PowerSeries.coeff_exp]

/-- The series in `X = q - 1` that becomes `ħ`. -/
def hbarX : PowerSeries ℚ :=
  (PowerSeries.exp ℚ - 1).substInvOfIsUnit isUnit_coeff_one_expSubOne

/-- The change of variable from `ħ` back to `X = q - 1`. -/
def fromHbar (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.subst hbarX F

/-- `hbarX` becomes `ħ`. -/
theorem toHbar_hbarX : toHbar hbarX = PowerSeries.X := by
  rw [toHbar_apply, hbarX, PowerSeries.subst_substInvOfIsUnit_left _ (by simp)]

/-- The change back is a right inverse. -/
theorem toHbar_fromHbar (F : PowerSeries ℚ) : toHbar (fromHbar F) = F := by
  rw [toHbar_apply, fromHbar,
    PowerSeries.subst_comp_subst_apply (a := hbarX)
      (PowerSeries.HasSubst.substInvOfIsUnit _ isUnit_coeff_one_expSubOne) hasSubst_expSubOne,
    ← toHbar_apply]
  erw [toHbar_hbarX]
  exact PowerSeries.X_subst F

/-- The coefficients of a series below an order vanish when those in `ħ` do. -/
theorem coeff_eq_zero_of_toHbar {F : PowerSeries ℚ} {M : ℕ}
    (h : ∀ d < M, PowerSeries.coeff d (toHbar F) = 0) : ∀ d < M, PowerSeries.coeff d F = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hh := h d hd
    rw [coeff_toHbar, sum_range_succ, sum_eq_zero fun k hk => by
      rw [ih k (mem_range.1 hk) ((mem_range.1 hk).trans hd), zero_mul], zero_add] at hh
    have h1 : PowerSeries.coeff d ((PowerSeries.exp ℚ - 1) ^ d) = 1 := by
      obtain ⟨g, hg⟩ := (PowerSeries.X_dvd_iff (φ := PowerSeries.exp ℚ - 1)).2 (by simp)
      have hg0 : PowerSeries.constantCoeff g = 1 := by
        have := congrArg (PowerSeries.coeff 1) hg
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
        simpa [PowerSeries.coeff_exp] using this.symm
      rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hg0, one_pow]
    rwa [h1, mul_one] at hh

/-- The change to `ħ` is injective. -/
theorem toHbar_injective : Function.Injective toHbar := fun F G h => by
  ext d
  have := coeff_eq_zero_of_toHbar (F := F - G) (M := d + 1) (fun _ _ => by simp [h]) d
    d.lt_succ_self
  rwa [map_sub, sub_eq_zero] at this

end OhtsukiLaplace

open OhtsukiLaplace

namespace CyclotomicAdic

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

/-- A congruence to a series is one to every series with the same coefficients below the order. -/
theorem IsCongr.of_coeff_eq {N : ℕ} {F G : PowerSeries ℚ} {x : ℂ} (h : IsCongr p ζ N F x)
    (hFG : ∀ k < N, PowerSeries.coeff k F = PowerSeries.coeff k G) : IsCongr p ζ N G x := by
  obtain ⟨hF, y, hy, he⟩ := h
  refine ⟨fun k hk => hFG k hk ▸ hF k hk, y, hy, ?_⟩
  rw [← he, partialSum, partialSum]
  exact congrArg _ (sum_congr rfl fun k hk => by rw [hFG k (mem_range.1 hk)])

/-- The coefficient of the exponential of node `l` in the combination that stands for `t ^ k`
among the functions `t < M`. -/
def nodeCoeff (M k l : ℕ) : ℚ :=
  (k.factorial : ℚ) * (Lagrange.basis (range M) (fun j : ℕ => (j : ℚ)) l).coeff k

/-- The node coefficients reproduce the powers below `M`. -/
theorem sum_nodeCoeff_mul_pow {M k t : ℕ} (ht : t < M) :
    ∑ l ∈ range M, nodeCoeff M k l * (l : ℚ) ^ t = if k = t then (k.factorial : ℚ) else 0 := by
  have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) (range M) := Nat.cast_injective.injOn
  have h := congrArg (fun P : Polynomial ℚ => (k.factorial : ℚ) * P.coeff k)
    (Lagrange.eq_interpolate hinj (f := Polynomial.X ^ t)
      (by rw [Polynomial.degree_X_pow, card_range]; exact_mod_cast ht))
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, mul_sum, mul_ite, mul_one,
    mul_zero] at h
  rw [h]
  exact sum_congr rfl fun l _ => by rw [nodeCoeff]; ring

/-- The node coefficients of nodes below `p` are `p`-integral. -/
theorem isPIntegral_nodeCoeff {M k l : ℕ} (hM : M ≤ p) (hl : l < M) :
    IsPIntegral p (nodeCoeff M k l) := by
  refine (isPIntegral_natCast _).mul ?_
  suffices h : ∀ s : Finset ℕ, (∀ j ∈ s, j < M ∧ j ≠ l) → ∀ i, IsPIntegral p
      ((∏ j ∈ s, Lagrange.basisDivisor (l : ℚ) (j : ℚ)).coeff i) from
    h _ (fun j hj => ⟨mem_range.1 (mem_erase.1 hj).2, (mem_erase.1 hj).1⟩) k
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ i
    rw [prod_empty, Polynomial.coeff_one]
    split_ifs
    · simpa using isPIntegral_intCast (p := p) 1
    · exact isPIntegral_zero
  | insert j s hj ih =>
    intro hs
    rw [prod_insert hj]
    refine isPIntegral_coeff_mul (fun i => ?_) (ih fun a ha => hs a (mem_insert_of_mem ha))
    obtain ⟨hjM, hjl⟩ := hs j (mem_insert_self j s)
    rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    refine (isPIntegral_inv ?_).mul (IsPIntegral.sub ?_ ?_)
    · rw [show (l : ℚ) - (j : ℚ) = (((l : ℤ) - j : ℤ) : ℚ) by push_cast; rfl, Rat.num_intCast]
      intro hd
      have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    · split_ifs
      · simpa using isPIntegral_intCast (p := p) 1
      · exact isPIntegral_zero
    · split_ifs
      · exact isPIntegral_natCast j
      · exact isPIntegral_zero

/-- Below `M` the monomial `(L a) ^ k` is the combination of the exponentials. -/
theorem coeff_hbarX_pow_mul {M k : ℕ} (a : ℚ) {i : ℕ} (hi : i < M) :
    PowerSeries.coeff i (∑ l ∈ range M, PowerSeries.C (nodeCoeff M k l) * qPow (l * a)) =
      PowerSeries.coeff i (hbarX ^ k * PowerSeries.C (a ^ k)) := by
  have hC : ∀ c : ℚ, toHbar (PowerSeries.C c) = PowerSeries.C c := fun c => by
    rw [toHbar_apply, PowerSeries.subst_C]
    rfl
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (coeff_eq_zero_of_toHbar (fun d hd => ?_) i hi))
  rw [map_sub, map_sum, map_sub, map_sum, sub_eq_zero, map_mul, map_pow, toHbar_hbarX, hC,
    PowerSeries.coeff_X_pow_mul']
  simp only [map_mul, hC, toHbar_qPow, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, mul_pow, Algebra.algebraMap_self, RingHom.id_apply]
  rw [show ∑ x ∈ range M, nodeCoeff M k x * ((x : ℚ) ^ d * a ^ d * (1 / (d.factorial : ℚ))) =
      (∑ x ∈ range M, nodeCoeff M k x * (x : ℚ) ^ d) * (a ^ d * (1 / (d.factorial : ℚ))) by
    rw [sum_mul]; exact sum_congr rfl fun x _ => by ring, sum_nodeCoeff_mul_pow hd,
    PowerSeries.coeff_C]
  rcases eq_or_ne k d with rfl | hne
  · have := k.factorial_ne_zero
    simp only [if_true, le_refl, Nat.sub_self]
    field_simp
  · rw [if_neg hne, zero_mul]
    split_ifs <;> first | rfl | omega

/-- The coefficients of `L` below `p` are `p`-integral. -/
theorem isPIntegral_coeff_hbarX {i : ℕ} (hi : i < p) :
    IsPIntegral p (PowerSeries.coeff i hbarX) := by
  have h := coeff_hbarX_pow_mul (M := p) (k := 1) 1 hi
  simp only [pow_one, map_one, mul_one] at h
  rw [← h, map_sum]
  refine isPIntegral_sum _ _ fun l hl => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    Ring.choose_natCast]
  exact (isPIntegral_nodeCoeff le_rfl (mem_range.1 hl)).mul (isPIntegral_natCast _)

variable (hζ : IsPrimitiveRoot ζ p)

/-- The value of `L` at `ζ`, to the order `p - 1`. -/
def hbarValue (p : ℕ) (ζ : ℂ) : ℂ :=
  partialSum ζ (p - 1) hbarX

/-- The value is congruent to the series. -/
theorem isCongr_hbarValue : IsCongr p ζ (p - 1) hbarX (hbarValue p ζ) :=
  isCongr_partialSum fun _ hk => isPIntegral_coeff_hbarX (by omega)

/-- The exponential sum of a power over the Gauss sum. -/
theorem isCongr_lineSum_pow (hp2 : p ≠ 2) {f : ℤ} (hf : (f : ZMod p) ≠ 0) (e : ℤ) {k : ℕ} :
    IsCongr p ζ ((p - 1) / 2)
      (∑ l ∈ range (p - 1),
        PowerSeries.C (nodeCoeff (p - 1) k l) * qPow (-((e : ℚ) + l) ^ 2 / (4 * f)))
      (hbarValue p ζ ^ k * (lineSum hζ f e (fun x => ((x : ℂ)) ^ k) /
        ∑ x, character hζ ((f : ZMod p) * x ^ 2))) := by
  have hM : p - 1 ≤ p := Nat.sub_le _ _
  have hx : ∀ x : ℕ, ∃ r ∈ localAdjoin p ζ,
      ∑ l ∈ range (p - 1), (nodeCoeff (p - 1) k l : ℂ) * character hζ ((l * x : ℕ) : ZMod p) -
        hbarValue p ζ ^ k * (x : ℂ) ^ k = (ζ - 1) ^ (p - 1) * r := fun x => by
    have h1 : IsCongr p ζ (p - 1)
        (∑ l ∈ range (p - 1), PowerSeries.C (nodeCoeff (p - 1) k l) * qPow (l * (x : ℚ)))
        (∑ l ∈ range (p - 1),
          (nodeCoeff (p - 1) k l : ℂ) * character hζ ((l * x : ℕ) : ZMod p)) :=
      isCongr_sum _ _ _ fun l hl => by
        refine (isCongr_C (isPIntegral_nodeCoeff hM (mem_range.1 hl))).mul ?_
        have h := isCongr_addChar hζ (r := ((l * x : ℕ) : ℚ)) (isPIntegral_natCast _)
        rw [Rat.cast_natCast] at h
        simpa using h
    have h2 := ((isCongr_hbarValue (p := p) (ζ := ζ)).pow k).mul
      (isCongr_C (q := (x : ℚ) ^ k) (by simpa using isPIntegral_natCast (p := p) (x ^ k)))
    obtain ⟨r, hr, he⟩ :=
      isCongr_zero_iff.1 ((h1.sub h2).of_coeff_eq (G := 0) fun i hi => by
        rw [map_sub, coeff_hbarX_pow_mul _ hi, map_zero, sub_self])
    exact ⟨r, hr, by push_cast at he ⊢; linear_combination he⟩
  choose r hr hre using hx
  set G := ∑ x, character hζ ((f : ZMod p) * x ^ 2) with hGdef
  obtain ⟨w, hw, hwe⟩ := exists_inv_gaussSum hζ hp2 hf
  have hG := sum_addChar_sq_ne_zero hζ hp2 hf
  have hpi : ∀ l : ℕ, IsPIntegral p (-((e : ℚ) + l) ^ 2 / (4 * f)) := fun l => by
    rw [show -((e : ℚ) + l) ^ 2 / (4 * f) = ((-(e + l) ^ 2 : ℤ) : ℚ) * (((4 * f : ℤ) : ℚ))⁻¹ by
      push_cast; ring]
    refine (isPIntegral_intCast _).mul (isPIntegral_inv ?_)
    rw [Rat.num_intCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero (Ring.two_ne_zero (ringChar_ne_two hp2))
      (Ring.two_ne_zero (ringChar_ne_two hp2))) hf
  have hline : ∀ l : ℕ,
      (∑ x ∈ range p, character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) *
        character hζ ((l * x : ℕ) : ZMod p)) / G =
      character hζ ((-((e : ℚ) + l) ^ 2 / (4 * f) : ℚ) : ZMod p) := fun l => by
    have h4 : (4 : ZMod p) * f ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]
      exact mul_ne_zero (mul_ne_zero (Ring.two_ne_zero (ringChar_ne_two hp2))
        (Ring.two_ne_zero (ringChar_ne_two hp2))) hf
    rw [show ∑ x ∈ range p, character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) *
        character hζ ((l * x : ℕ) : ZMod p) =
        ∑ x : ZMod p, character hζ ((f : ZMod p) * x ^ 2 + ((e : ZMod p) + l) * x) from
      sum_bij' (fun x _ => (x : ZMod p)) (fun x _ => x.val) (fun x _ => mem_univ _)
        (fun x _ => mem_range.2 x.val_lt) (fun x hx => ZMod.val_natCast_of_lt (mem_range.1 hx))
        (fun x _ => ZMod.natCast_zmod_val x) fun x _ => by
          rw [← AddChar.map_add_eq_mul]; push_cast; ring_nf,
      sum_addChar_sq_add hζ hp2 hf, mul_div_cancel_right₀ _ hG]
    congr 1
    have hden := natCast_den_ne_zero (hpi l)
    have hmul : ((-((e : ℚ) + l) ^ 2 / (4 * f) : ℚ) * ((4 * f : ℤ) : ℚ) : ℚ) =
        ((-(e + l) ^ 2 : ℤ) : ℚ) := by
      have hfQ : (f : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => hf (by simp [h])
      push_cast
      field_simp
    have hcast := congrArg (fun q : ℚ => (q : ZMod p)) hmul
    rw [Rat.cast_mul_of_ne_zero hden (natCast_den_ne_zero (isPIntegral_intCast _)),
      Rat.cast_intCast, Rat.cast_intCast] at hcast
    push_cast at hcast
    rw [div_eq_iff h4]
    exact hcast.symm
  obtain ⟨hFi, y, hy, hye⟩ := isCongr_sum (range (p - 1))
    (fun l : ℕ => PowerSeries.C (nodeCoeff (p - 1) k l) * qPow (-((e : ℚ) + l) ^ 2 / (4 * f)))
    (fun l : ℕ => (nodeCoeff (p - 1) k l : ℂ) *
      character hζ ((-((e : ℚ) + l) ^ 2 / (4 * f) : ℚ) : ZMod p)) (N := (p - 1) / 2) fun l hl =>
    (isCongr_C (isPIntegral_nodeCoeff hM (mem_range.1 hl))).mul
      ((isCongr_addChar hζ (hpi l)).mono (Nat.div_le_self _ _))
  refine ⟨hFi, y - w * ∑ x ∈ range p,
      character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) * r x,
    sub_mem hy (mul_mem hw (sum_mem fun x _ => mul_mem (adjoin_le_localAdjoin ?_) (hr x))), ?_⟩
  · rw [character_apply]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) _
  have hdouble : ∑ l ∈ range (p - 1), (nodeCoeff (p - 1) k l : ℂ) *
      character hζ ((-((e : ℚ) + l) ^ 2 / (4 * f) : ℚ) : ZMod p) =
      (∑ x ∈ range p, character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) *
        (hbarValue p ζ ^ k * (x : ℂ) ^ k + (ζ - 1) ^ (p - 1) * r x)) / G := by
    simp only [← hline, mul_div_assoc', ← sum_div]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← hre x, add_sub_cancel, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [hdouble] at hye
  have hhalf : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by
    obtain ⟨j, hj⟩ := hp.out.odd_of_ne_two hp2; omega
  have hS : (∑ x ∈ range p, character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) *
        (hbarValue p ζ ^ k * (x : ℂ) ^ k + (ζ - 1) ^ (p - 1) * r x)) =
      hbarValue p ζ ^ k * lineSum hζ f e (fun x => (x : ℂ) ^ k) + (ζ - 1) ^ (p - 1) *
        ∑ x ∈ range p, character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) * r x := by
    rw [lineSum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hsplit : (ζ - 1) ^ (p - 1) = (ζ - 1) ^ ((p - 1) / 2) * (G * w) := by
    rw [hwe, ← pow_add, hhalf]
  have hcancel : ∀ S : ℂ, (ζ - 1) ^ ((p - 1) / 2) * (G * w) * S / G =
      (ζ - 1) ^ ((p - 1) / 2) * (w * S) := fun S => by
    rw [div_eq_iff (show G ≠ 0 from hG)]
    ring
  rw [hS, add_div, hsplit, hcancel] at hye
  linear_combination hye

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The exponential sum of a monomial over the box**, times the value of `L` to its degree, is
congruent to the series of the moments of `ħ ^ |u|` times the monomial. -/
theorem isCongr_boxSum_monomial (hp2 : p ≠ 2) {f : σ → ℤ} (hf : ∀ j, (f j : ZMod p) ≠ 0)
    (e : σ → ℤ) (u : σ →₀ ℕ) :
    IsCongr p ζ ((p - 1) / 2)
      (fromHbar (moments (fun j => -1 / (2 * (f j : ℚ))) (expLinear (fun j => (e j : ℚ)) *
        (PowerSeries.X ^ u.degree * PowerSeries.C (MvPolynomial.monomial u (1 : ℚ))))))
      (hbarValue p ζ ^ u.degree * boxSum hζ f e fun a => ∏ j, ((a j : ℤ) : ℂ) ^ u j) := by
  have hval : boxSum hζ f e (fun a => ∏ j, ((a j : ℤ) : ℂ) ^ u j) =
      ∏ j, lineSum hζ (f j) (e j) (fun x => (x : ℂ) ^ u j) /
        ∑ x, character hζ ((f j : ZMod p) * x ^ 2) := by
    rw [← boxSum_prod hζ f e fun j x => (x : ℂ) ^ u j]
    simp only [boxSum, Int.toNat_natCast, Int.cast_natCast]
  rw [hval, show hbarValue p ζ ^ u.degree = ∏ j, hbarValue p ζ ^ u j by
    rw [prod_pow_eq_pow_sum, Finsupp.degree_eq_sum], ← prod_mul_distrib]
  refine (isCongr_prod univ _ _ fun j _ => isCongr_lineSum_pow hζ hp2 (hf j) (e j)).of_coeff_eq
    fun N hN => ?_
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    (coeff_eq_zero_of_toHbar (fun d hd => ?_) N hN))
  set c : σ → ℚ := fun j => -1 / (2 * (f j : ℚ))
  set B := Fintype.piFinset fun _ : σ => range (p - 1) with hB
  have hC : ∀ c : ℚ, toHbar (PowerSeries.C c) = PowerSeries.C c := fun c => by
    rw [toHbar_apply, PowerSeries.subst_C]
    rfl
  have hsum : ∀ (s : Finset (σ → ℕ)), FormalGauss.IsExpType (∑ l ∈ s,
        PowerSeries.C (MvPolynomial.C (∏ j, nodeCoeff (p - 1) (u j) (l j))) *
          expLinear (fun j => (e j : ℚ) + l j)) ∧
      moments c (∑ l ∈ s, PowerSeries.C (MvPolynomial.C (∏ j, nodeCoeff (p - 1) (u j) (l j))) *
          expLinear (fun j => (e j : ℚ) + l j)) =
        ∑ l ∈ s, PowerSeries.C (∏ j, nodeCoeff (p - 1) (u j) (l j)) *
          PowerSeries.rescale (∑ j, c j * ((e j : ℚ) + l j) ^ 2 / 2) (PowerSeries.exp ℚ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun d e he => by simp at he, by simp⟩
    | insert l s hl ih =>
      have h1 : FormalGauss.IsExpType
          (PowerSeries.C (MvPolynomial.C (∏ j, nodeCoeff (p - 1) (u j) (l j))) *
            expLinear (fun j => (e j : ℚ) + l j)) := by
        have h := (isExpType_map_C (PowerSeries.C (∏ j, nodeCoeff (p - 1) (u j) (l j)))).mul
          (isExpType_expLinear fun j => (e j : ℚ) + l j)
        rwa [PowerSeries.map_C] at h
      rw [sum_insert hl, sum_insert hl]
      refine ⟨h1.add ih.1, ?_⟩
      rw [moments_add h1.isSummable ih.1.isSummable, ih.2, ← PowerSeries.map_C,
        moments_map_C_mul (isExpType_expLinear _).isSummable, moments_expLinear]
      rfl
  have hcomb : toHbar (∏ j, ∑ l ∈ range (p - 1),
      PowerSeries.C (nodeCoeff (p - 1) (u j) l) * qPow (-((e j : ℚ) + l) ^ 2 / (4 * f j))) =
      moments c (∑ l ∈ B, PowerSeries.C (MvPolynomial.C (∏ j, nodeCoeff (p - 1) (u j) (l j))) *
          expLinear (fun j => (e j : ℚ) + l j)) := by
    rw [(hsum B).2, prod_univ_sum, map_sum, hB]
    refine sum_congr rfl fun l _ => ?_
    rw [map_prod, map_prod]
    simp only [map_mul, hC, toHbar_qPow]
    rw [prod_mul_distrib]
    congr 1
    induction (univ : Finset σ) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj, ← PowerSeries.exp_mul_exp_eq_exp_add, ih]
      congr 3
      simp only [c]
      ring
  set P := PowerSeries.X ^ u.degree * PowerSeries.C (MvPolynomial.monomial u (1 : ℚ)) with hP
  set E := ∑ l ∈ B, PowerSeries.C (MvPolynomial.C (∏ j, nodeCoeff (p - 1) (u j) (l j))) *
      expLinear (fun j => (e j : ℚ) + l j) with hE
  have hPexp : FormalGauss.IsExpType P := fun d v hv => by
    rw [hP, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C] at hv
    split_ifs at hv with h1 h2
    · rw [MvPolynomial.coeff_monomial] at hv
      split_ifs at hv with h3
      · rw [← h3]; exact h1
      · exact absurd rfl hv
    · exact absurd (MvPolynomial.coeff_zero v) hv
    · exact absurd (MvPolynomial.coeff_zero v) hv
  have hR := (isExpType_expLinear (fun j => (e j : ℚ))).mul hPexp
  have hEP : E = expLinear (fun j => (e j : ℚ)) * ∑ l ∈ B,
      PowerSeries.C (MvPolynomial.C (∏ j, nodeCoeff (p - 1) (u j) (l j))) *
        expLinear (fun j => (l j : ℚ)) := by
    rw [hE, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, ← expLinear_add]
    rfl
  have hlow : ∀ i < p - 1, PowerSeries.coeff i (∑ l ∈ B,
      PowerSeries.C (MvPolynomial.C (∏ j, nodeCoeff (p - 1) (u j) (l j))) *
        expLinear (fun j => (l j : ℚ))) = PowerSeries.coeff i P := fun i hi => by
    ext v
    rw [map_sum, MvPolynomial.coeff_sum, hP, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    simp only [PowerSeries.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_coeff_expLinear,
      mul_ite, mul_zero, sum_ite, sum_const_zero, add_zero]
    by_cases hv : v.degree = i
    · rw [filter_true_of_mem fun _ _ => hv, hB]
      simp only [← prod_mul_distrib]
      rw [← prod_univ_sum (fun _ : σ => range (p - 1))
        (fun j l => nodeCoeff (p - 1) (u j) l * ((l : ℚ) ^ v j / (v j).factorial))]
      simp only [mul_div_assoc', ← sum_div]
      rw [prod_congr rfl fun j _ => congrArg (· / ((v j).factorial : ℚ))
        (sum_nodeCoeff_mul_pow (show v j < p - 1 by
          have := Finsupp.le_degree j v; omega))]
      by_cases huv : u = v
      · subst huv
        rw [hv, if_pos le_rfl, Nat.sub_self, if_pos rfl, MvPolynomial.coeff_monomial, if_pos rfl]
        exact prod_eq_one fun j _ => by
          rw [if_pos rfl, div_self]
          exact_mod_cast Nat.factorial_ne_zero _
      · obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 huv
        rw [prod_eq_zero (mem_univ j) (by rw [if_neg hj, zero_div])]
        split_ifs <;> simp [MvPolynomial.coeff_monomial, huv]
    · rw [filter_false_of_mem fun _ _ => hv, sum_empty]
      split_ifs with h1 h2
      · rw [MvPolynomial.coeff_monomial, if_neg]
        rintro rfl
        omega
      · simp
      · simp
  rw [map_sub, map_sub, sub_eq_zero, toHbar_fromHbar, hcomb]
  have hbnd : ∀ R : PowerSeries (MvPolynomial σ ℚ), FormalGauss.IsExpType R → ∀ v,
      (PowerSeries.coeff (d + v.degree / 2) R).coeff v ≠ 0 → v.degree ≤ 2 * d := fun R hR v hv => by
    have := hR _ _ hv; omega
  rw [coeff_moments_eq (hbnd _ (hsum B).1), coeff_moments_eq (hbnd _ hR)]
  refine sum_congr rfl fun v hv => congrArg _ ?_
  rw [← hE, hEP, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine congrArg (MvPolynomial.coeff v) (sum_congr rfl fun ij hij => ?_)
  rw [hlow ij.2 (by
    have := mem_antidiagonal.1 hij
    have := mem_exponents.1 hv
    omega)]

end CyclotomicAdic

end
