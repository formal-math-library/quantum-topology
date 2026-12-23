import Canon.Lemmas.HenningsSmall.FourierWindow
import Canon.Models.QuantumSl2.SmallCentre
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Monic

/-!
# The Casimir element of the small quantum group

The Casimir element `C = (q - q⁻¹)² F E + q K + q⁻¹ K⁻¹` of `u_q(sl₂)` has Cartan part
`y(h) = q ^ (h+1) + q ^ (-h-1)` and is annihilated by `∏_h (X - y(h))`. Hence the algebra it
generates is spanned by the Chebyshev elements `x_n`, `n < ℓ`, with Cartan part
`∑_{r ≤ n} q ^ ((n-2r)(h+1))`, and the form reading off the coefficient of `F^(ℓ-1) K⁻¹ E^(ℓ-1)`
vanishes on it. A central element whose coefficients lie in the windows `n - a` is determined by
its Cartan part.
-/

noncomputable section

open UqSl2 Polynomial

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

variable (q) in
/-- The Cartan part `q ^ (h+1) + q ^ (-h-1)` of the Casimir element. -/
def casimirValue (h : ZMod ℓ) : k := rootExp q (h + 1) + rootExp q (-(h + 1))

variable (q) in
/-- The coefficients of the Casimir element. -/
def casimirCoeff : ℕ → ZMod ℓ → k
  | 0, h => casimirValue q h
  | 1, _ => ((q : k) - (q : k)⁻¹) ^ 2
  | _ + 2, _ => 0

variable (q ℓ) in
/-- The Casimir element of `u_q(sl₂)`. -/
def casimir : SmallU q ℓ := weightZeroElt q (casimirCoeff q)

variable (q) in
/-- The character value `∑_{r ≤ n} q ^ ((n - 2r)(h+1))`. -/
def charValue (n : ℕ) (h : ZMod ℓ) : k :=
  ∑ r ∈ Finset.range (n + 1), rootExp q (((n : ZMod ℓ) - 2 * (r : ZMod ℓ)) * (h + 1))

/-- The Chebyshev recursion of the character values. -/
theorem casimirValue_mul_charValue (hq : (q : k) ^ ℓ = 1) (n : ℕ) (h : ZMod ℓ) :
    casimirValue q h * charValue q (n + 1) h = charValue q (n + 2) h + charValue q n h := by
  have e1 : rootExp q (h + 1) * charValue q (n + 1) h =
      ∑ r ∈ Finset.range (n + 2), rootExp q (((n + 2 : ℕ) : ZMod ℓ) * (h + 1) -
        2 * (r : ZMod ℓ) * (h + 1)) := by
    rw [charValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← rootExp_add hq]; congr 1; push_cast; ring
  have e2 : rootExp q (-(h + 1)) * charValue q (n + 1) h =
      charValue q n h + rootExp q (((n + 2 : ℕ) : ZMod ℓ) * (h + 1) -
        2 * ((n + 2 : ℕ) : ZMod ℓ) * (h + 1)) := by
    rw [charValue, charValue, Finset.mul_sum, Finset.sum_range_succ _ (n + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← rootExp_add hq]; congr 1; push_cast; ring
    · rw [← rootExp_add hq]; congr 1; push_cast; ring
  have e3 : charValue q (n + 2) h = ∑ r ∈ Finset.range (n + 3),
      rootExp q (((n + 2 : ℕ) : ZMod ℓ) * (h + 1) - 2 * (r : ZMod ℓ) * (h + 1)) := by
    rw [charValue]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; ring
  rw [casimirValue, add_mul, e1, e2, e3, Finset.sum_range_succ _ (n + 2)]
  ring

/-- The coefficients of the Casimir element satisfy the recursion. -/
theorem isHarishChandra_casimirCoeff (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) :
    IsHarishChandra q (casimirCoeff q : ℕ → ZMod ℓ → k) := by
  have hq := hζ.pow_eq_one
  intro a _ h
  match a with
  | 0 =>
    simp only [casimirCoeff, casimirValue, quantumNumber, Nat.cast_zero, zero_add, sub_zero]
    have hc := rootExp_sub_inv_ne_zero hζ hℓ
    rw [show h - 2 + 1 = h + -1 by ring, show -(h + -1 : ZMod ℓ) = -h + 1 by ring,
      show -(h + 1 : ZMod ℓ) = -h + -1 by ring, rootExp_add hq, rootExp_add hq, rootExp_add hq,
      rootExp_add hq, rootExp_neg hq 1, rootExp_one hq]
    field_simp
    ring
  | 1 => simp [casimirCoeff]
  | a + 2 => simp [casimirCoeff]

variable [IsSmallRoot q ℓ]

/-- The Casimir element is central. -/
theorem commute_casimir (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (x : SmallU q ℓ) :
    Commute (casimir q ℓ) x :=
  (isHarishChandra_casimirCoeff hζ hℓ).commute hζ hℓ x

omit [IsSmallRoot q ℓ] in
/-- The Casimir element is `(q - q⁻¹)² F E + q K + q⁻¹ K⁻¹`. -/
theorem casimir_eq (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) :
    casimir q ℓ = ((q : k) - (q : k)⁻¹) ^ 2 •
        (toSmall q ℓ (gen .F) * toSmall q ℓ (gen .E)) +
      ((q : k) • toSmall q ℓ (gen .K) + (q : k)⁻¹ • toSmall q ℓ (gen .Kinv)) := by
  have hq := hζ.pow_eq_one
  obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  have hrange : Finset.range ℓ = Finset.range (m + 2) := by rw [hm]
  rw [casimir, weightZeroElt, hrange, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun a _ => by simp [casimirCoeff], zero_add]
  congr 1
  · simp only [casimirCoeff, weightMon, zero_add, pow_one, ← Finset.smul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_weightIdem hζ, mul_one]
  · simp only [casimirCoeff, casimirValue, weightMon, pow_zero, one_mul, mul_one, add_smul,
      Finset.sum_add_distrib, neg_add, rootExp_add hq, rootExp_neg hq 1, rootExp_one hq,
      mul_comm _ (q : k), mul_comm _ ((q : k)⁻¹), mul_smul, ← Finset.smul_sum]
    congr 2
    · simp only [← K_mul_weightIdem hq, ← Finset.mul_sum, sum_weightIdem hζ, mul_one]
    · simp only [← Kinv_mul_weightIdem hq, ← Finset.mul_sum, sum_weightIdem hζ, mul_one]

/-- The coefficients of `C z`. -/
theorem casimir_mul (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (p : ℕ → ZMod ℓ → k) :
    casimir q ℓ * weightZeroElt q p = weightZeroElt q (hcMul (casimirCoeff q) p) :=
  weightZeroElt_mul hζ (commute_casimir hζ hℓ)

omit [IsSmallRoot q ℓ] [NeZero ℓ] in
/-- The leading coefficient of `C z`. -/
theorem hcMul_casimirCoeff_zero (p : ℕ → ZMod ℓ → k) (h : ZMod ℓ) :
    hcMul (casimirCoeff q) p 0 h = casimirValue q h * p 0 h := by
  simp [hcMul, casimirCoeff]

omit [IsSmallRoot q ℓ] [NeZero ℓ] in
/-- The further coefficients of `C z`. -/
theorem hcMul_casimirCoeff_succ (p : ℕ → ZMod ℓ → k) (n : ℕ) (h : ZMod ℓ) :
    hcMul (casimirCoeff q) p (n + 1) h =
      casimirValue q h * p (n + 1) h + ((q : k) - (q : k)⁻¹) ^ 2 * p n (h - 2) := by
  rw [hcMul, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun a _ => by simp [casimirCoeff]]
  simp only [casimirCoeff, zero_add, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one,
    Nat.add_sub_cancel, Nat.sub_zero]
  ring

variable (q) in
/-- The Cartan coefficients of a weight-zero element, read off in the weight basis. -/
def cartanCoeff (hζ : IsPrimitiveRoot (q : k) ℓ) (z : SmallU q ℓ) (a : ℕ) (h : ZMod ℓ) : k :=
  weightCoeff hζ a h a z

/-- A central element is given by its Cartan coefficients. -/
theorem eq_weightZeroElt_cartanCoeff (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ)
    {z : SmallU q ℓ} (hz : ∀ x, Commute z x) : z = weightZeroElt q (cartanCoeff q hζ z) :=
  eq_weightZeroElt_of_commute hζ hodd (hz _).symm

/-- The Cartan coefficients of a weight-zero element. -/
theorem cartanCoeff_weightZeroElt (hζ : IsPrimitiveRoot (q : k) ℓ) (p : ℕ → ZMod ℓ → k)
    {a : ℕ} (ha : a < ℓ) (h : ZMod ℓ) : cartanCoeff q hζ (weightZeroElt q p) a h = p a h := by
  rw [cartanCoeff, weightCoeff_weightZeroElt hζ p ha ha, if_pos rfl]

/-- Polynomials in the Casimir element are central. -/
theorem commute_aeval_casimir (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (P : k[X])
    (x : SmallU q ℓ) : Commute (aeval (casimir q ℓ) P) x := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact Algebra.commute_algebraMap_left a x
  | add P Q hP hQ => rw [map_add]; exact hP.add_left hQ
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact (Algebra.commute_algebraMap_left a x).mul_left ((commute_casimir hζ hℓ x).pow_left _)

/-- The coefficients of a product of `C - y(s)` vanish on windows inside the set of nodes. -/
theorem cartanCoeff_prod_eq_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (n : ℕ) (hn : n < ℓ) (S : Finset (ZMod ℓ)) (h : ZMod ℓ)
    (hS : ∀ j ≤ n, h - 2 * (j : ZMod ℓ) ∈ S) :
    cartanCoeff q hζ (aeval (casimir q ℓ) (∏ s ∈ S, (X - C (casimirValue q s)))) n h = 0 := by
  induction n generalizing S h with
  | zero =>
    have h0 : h ∈ S := by simpa using hS 0 le_rfl
    set P := ∏ s ∈ S.erase h, (X - C (casimirValue q s))
    rw [← Finset.mul_prod_erase S _ h0, map_mul, map_sub, aeval_X, aeval_C,
      eq_weightZeroElt_cartanCoeff hζ hodd (commute_aeval_casimir hζ hℓ P),
      Algebra.algebraMap_eq_smul_one, small_sub_eq, add_mul, casimir_mul hζ hℓ, smul_mul_assoc,
      smul_mul_assoc, one_mul, cartanCoeff, map_add, map_smul, map_smul,
      weightCoeff_weightZeroElt hζ _ hn hn, weightCoeff_weightZeroElt hζ _ hn hn]
    simp [hcMul_casimirCoeff_zero]
  | succ n ih =>
    have h0 : h ∈ S := by simpa using hS 0 (Nat.zero_le _)
    set P := ∏ s ∈ S.erase h, (X - C (casimirValue q s))
    have hprev : cartanCoeff q hζ (aeval (casimir q ℓ) P) n (h - 2) = 0 := by
      refine ih (by omega) _ _ fun j hj => Finset.mem_erase.2 ⟨?_, ?_⟩
      · intro e
        have e2 : (2 : ZMod ℓ) * ((j + 1 : ℕ) : ZMod ℓ) = 0 := by
          have e3 : h - 2 - 2 * (j : ZMod ℓ) - h = 0 := sub_eq_zero.2 e
          rw [← neg_eq_zero, ← e3]; push_cast; ring
        have := Nat.le_of_dvd (Nat.succ_pos j)
          ((ZMod.natCast_eq_zero_iff _ _).1 ((isUnit_two hodd).mul_right_eq_zero.1 e2))
        omega
      · convert hS (j + 1) (by omega) using 1
        push_cast; ring
    rw [← Finset.mul_prod_erase S _ h0, map_mul, map_sub, aeval_X, aeval_C,
      eq_weightZeroElt_cartanCoeff hζ hodd (commute_aeval_casimir hζ hℓ P),
      Algebra.algebraMap_eq_smul_one, small_sub_eq, add_mul, casimir_mul hζ hℓ, smul_mul_assoc,
      smul_mul_assoc, one_mul, cartanCoeff, map_add, map_smul, map_smul,
      weightCoeff_weightZeroElt hζ _ hn hn, weightCoeff_weightZeroElt hζ _ hn hn]
    simp [hcMul_casimirCoeff_succ, hprev]

/-- `∏_h (C - y(h)) = 0`. -/
theorem aeval_casimir_prod (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ) :
    aeval (casimir q ℓ) (∏ s : ZMod ℓ, (X - C (casimirValue q s))) = 0 := by
  rw [eq_weightZeroElt_cartanCoeff hζ hodd (commute_aeval_casimir hζ hℓ _),
    weightZeroElt_congr (p' := fun _ _ => (0 : k)) fun a ha g =>
      cartanCoeff_prod_eq_zero hζ hodd hℓ a ha Finset.univ g fun _ _ => Finset.mem_univ _]
  simp [weightZeroElt]

/-! ### Chebyshev elements -/

variable (q ℓ) in
/-- The Chebyshev elements `x_n`: `x_0 = 1`, `x_1 = C`, `x_(n+2) = C x_(n+1) - x_n`. -/
def chebyshevElt : ℕ → SmallU q ℓ
  | 0 => 1
  | 1 => casimir q ℓ
  | n + 2 => casimir q ℓ * chebyshevElt (n + 1) + (-1 : k) • chebyshevElt n

/-- Chebyshev elements are central. -/
theorem commute_chebyshevElt (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) :
    ∀ (n : ℕ) (x : SmallU q ℓ), Commute (chebyshevElt q ℓ n) x
  | 0, x => Commute.one_left x
  | 1, x => commute_casimir hζ hℓ x
  | n + 2, x => ((commute_casimir hζ hℓ x).mul_left (commute_chebyshevElt hζ hℓ (n + 1) x)).add_left
      ((commute_chebyshevElt hζ hℓ n x).smul_left _)

/-- Polynomials in the Casimir element are combinations of Chebyshev elements. -/
theorem aeval_casimir_mem_span (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (P : k[X]) :
    aeval (casimir q ℓ) P ∈
      Submodule.span k (Set.range fun n : Fin ℓ => chebyshevElt q ℓ n) := by
  set W : ℕ → Submodule k (SmallU q ℓ) := fun m =>
    Submodule.span k (chebyshevElt q ℓ '' {n | n ≤ m})
  have hpow : ∀ m, casimir q ℓ ^ m ∈ W m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact Submodule.subset_span ⟨0, show (0 : ℕ) ≤ 0 from le_rfl, rfl⟩
    | succ m ih =>
      rw [pow_succ']
      refine (Submodule.span_le (p := (W (m + 1)).comap
        (LinearMap.mulLeft k (casimir q ℓ)))).2 ?_ ih
      rintro _ ⟨n, hn, rfl⟩
      have hn' : n ≤ m := hn
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      match n with
      | 0 =>
        rw [show chebyshevElt q ℓ 0 = 1 from rfl, mul_one]
        exact Submodule.subset_span ⟨1, show 1 ≤ m + 1 by omega, rfl⟩
      | n + 1 =>
        have e : casimir q ℓ * chebyshevElt q ℓ (n + 1) =
            chebyshevElt q ℓ (n + 2) + chebyshevElt q ℓ n := by
          rw [show chebyshevElt q ℓ (n + 2) = casimir q ℓ * chebyshevElt q ℓ (n + 1) +
            (-1 : k) • chebyshevElt q ℓ n from rfl]
          module
        rw [e]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨n + 2, show _ ≤ m + 1 by omega, rfl⟩)
          (Submodule.subset_span ⟨n, show n ≤ m + 1 by omega, rfl⟩)
  set M := ∏ s : ZMod ℓ, (X - C (casimirValue q s))
  have hM : M.Monic := monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _
  have hdeg : M.natDegree = ℓ := by
    rw [natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _]
    simp
  rw [← modByMonic_add_div P M, map_add, map_mul, aeval_casimir_prod hζ hodd hℓ,
    zero_mul, add_zero, aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have hlt : (P %ₘ M).natDegree < ℓ := hdeg ▸ natDegree_modByMonic_lt P hM fun e => by
    rw [e, natDegree_one] at hdeg; omega
  refine Submodule.span_mono ?_ (hpow i)
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨⟨n, by rw [Finset.mem_range] at hi; exact lt_of_le_of_lt hn (by omega)⟩, rfl⟩

/-! ### Windows -/

variable (q) in
/-- The coefficients lie in the windows `n - a` and vanish for `a > n`. -/
def InDegree (n : ℕ) (p : ℕ → ZMod ℓ → k) : Prop :=
  ∀ a < ℓ, (a ≤ n → InWindow q (n - a) (p a)) ∧ (n < a → p a = 0)

omit [IsSmallRoot q ℓ] in
/-- A central element of degree below `ℓ` with vanishing Cartan part vanishes. -/
theorem eq_zero_of_inDegree (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {p : ℕ → ZMod ℓ → k} (hp : IsHarishChandra q p) {n : ℕ} (hn : n < ℓ) (hd : InDegree q n p)
    (h0 : ∀ h, p 0 h = 0) : ∀ a < ℓ, ∀ h, p a h = 0 := by
  intro a
  induction a with
  | zero => exact fun _ h => h0 h
  | succ a ih =>
    intro ha h
    have hs : ∀ g, g ≠ (a : ZMod ℓ) → p (a + 1) g = 0 := fun g hg => by
      have hn' : ((a : ZMod ℓ) + 1) ≠ 0 := by
        intro e'
        have := (ZMod.natCast_eq_zero_iff (a + 1) ℓ).1 (by push_cast; exact e')
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      have e := hp a ha g
      rw [ih (by omega), ih (by omega), zero_add] at e
      exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero (quantumNumber_ne_zero hζ hodd hℓ hn')
        (quantumNumber_ne_zero hζ hodd hℓ (sub_ne_zero.2 hg)))
    by_cases hh : h = (a : ZMod ℓ)
    · subst hh
      rcases Nat.lt_or_ge n (a + 1) with hlt | hge
      · rw [(hd (a + 1) ha).2 hlt]; rfl
      · exact ((hd (a + 1) ha).1 hge).eq_zero_of_support (by omega) _ hs
    · exact hs h hh

omit [IsSmallRoot q ℓ] in
/-- `C` raises the degree by one. -/
theorem InDegree.hcMul_casimir (hζ : IsPrimitiveRoot (q : k) ℓ) {n : ℕ}
    {p : ℕ → ZMod ℓ → k} (hd : InDegree q n p) : InDegree q (n + 1) (hcMul (casimirCoeff q) p) := by
  have hq := hζ.pow_eq_one
  have hy : ∀ {m : ℕ} {f : ZMod ℓ → k}, InWindow q m f →
      InWindow q (m + 1) fun h => casimirValue q h * f h := fun {m f} hf => by
    have e : (fun h => casimirValue q h * f h) =
        (fun h => rootExp q (1 + h) * f h) + fun h => rootExp q (-1 - h) * f h := by
      funext h
      simp only [casimirValue, Pi.add_apply, add_mul]
      congr 3 <;> ring
    rw [e]
    exact (hf.mul_rootExp hq 1).add (hf.mul_rootExp_neg hq _)
  intro a ha
  match a with
  | 0 =>
    refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
    rw [show hcMul (casimirCoeff q) p 0 = fun h => casimirValue q h * p 0 h from
      funext (hcMul_casimirCoeff_zero p)]
    exact hy ((hd 0 (NeZero.pos ℓ)).1 (Nat.zero_le n))
  | a + 1 =>
    have e : hcMul (casimirCoeff q) p (a + 1) = (fun h => casimirValue q h * p (a + 1) h) +
        ((q : k) - (q : k)⁻¹) ^ 2 • fun h => p a (h + -2) := by
      funext h
      simp [hcMul_casimirCoeff_succ, sub_eq_add_neg]
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
    · rw [e, Nat.add_sub_add_right]
      refine InWindow.add ?_ ((((hd a (by omega)).1 (by omega)).shift hq _).smul _)
      rcases Nat.lt_or_ge n (a + 1) with hlt | hge
      · rw [(hd (a + 1) ha).2 hlt]
        simpa [Pi.zero_def] using InWindow.zero (q := q) (ℓ := ℓ) (n - a)
      · rw [show n - a = n - (a + 1) + 1 by omega]
        exact hy ((hd (a + 1) ha).1 hge)
    · rw [e, (hd (a + 1) ha).2 (by omega), (hd a (by omega)).2 (by omega)]
      funext h; simp

omit [IsSmallRoot q ℓ] in
/-- Degrees grow by two. -/
theorem InDegree.add_two {n : ℕ} {p : ℕ → ZMod ℓ → k} (hd : InDegree q n p) :
    InDegree q (n + 2) p := by
  intro a ha
  refine ⟨fun _ => ?_, fun h => (hd a ha).2 (by omega)⟩
  rcases Nat.lt_or_ge n a with hlt | hge
  · rw [(hd a ha).2 hlt]; exact InWindow.zero _
  · rw [show n + 2 - a = n - a + 2 by omega]
    exact ((hd a ha).1 hge).add_two

/-- The coefficients of the Chebyshev elements have degree `n` and Cartan part the character. -/
theorem exists_chebyshevElt_coeff (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ) :
    ∀ n : ℕ, ∃ p : ℕ → ZMod ℓ → k, chebyshevElt q ℓ n = weightZeroElt q p ∧ InDegree q n p ∧
      ∀ h, p 0 h = charValue q n h
  | 0 => by
    refine ⟨fun a _ => if a = 0 then 1 else 0, ?_, fun a _ => ⟨fun ha => ?_, fun ha => ?_⟩,
      fun h => by simp [charValue]⟩
    · rw [show chebyshevElt q ℓ 0 = 1 from rfl, weightZeroElt,
        Finset.sum_eq_single 0 (fun a _ ha => by simp [ha])
          (fun h' => absurd (Finset.mem_range.2 (NeZero.pos ℓ)) h')]
      simp [weightMon, sum_weightIdem hζ]
    · obtain rfl : a = 0 := by omega
      simpa using InWindow.const hζ hodd (1 : k)
    · funext h; simp [Nat.pos_iff_ne_zero.1 ha]
  | 1 => by
    obtain ⟨p, hp, hd, hp0⟩ := exists_chebyshevElt_coeff hζ hodd hℓ 0
    refine ⟨hcMul (casimirCoeff q) p, ?_, hd.hcMul_casimir hζ, fun h => ?_⟩
    · rw [← casimir_mul hζ hℓ, ← hp]; exact (mul_one _).symm
    · rw [hcMul_casimirCoeff_zero, hp0]
      simp [charValue, casimirValue, Finset.sum_range_succ]
      ring_nf
  | n + 2 => by
    obtain ⟨p, hp, hd, hp0⟩ := exists_chebyshevElt_coeff hζ hodd hℓ (n + 1)
    obtain ⟨p', hp', hd', hp0'⟩ := exists_chebyshevElt_coeff hζ hodd hℓ n
    refine ⟨fun a => hcMul (casimirCoeff q) p a + (-1 : k) • p' a, ?_, fun a ha => ?_, fun h => ?_⟩
    · rw [show chebyshevElt q ℓ (n + 2) = casimir q ℓ * chebyshevElt q ℓ (n + 1) +
        (-1 : k) • chebyshevElt q ℓ n from rfl, hp, hp', casimir_mul hζ hℓ]
      simp [weightZeroElt, Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul]
    · exact ⟨fun hle => ((hd.hcMul_casimir hζ a ha).1 hle).add
          ((hd'.add_two a ha).1 hle |>.smul _),
        fun hlt => by
          show hcMul (casimirCoeff q) p a + (-1 : k) • p' a = 0
          rw [(hd.hcMul_casimir hζ a ha).2 hlt, (hd'.add_two a ha).2 hlt]; simp⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcMul_casimirCoeff_zero, hp0, hp0',
        casimirValue_mul_charValue hζ.pow_eq_one]
      ring

/-- A central element of degree `n < ℓ` with Cartan part the character is `x_n`. -/
theorem eq_chebyshevElt (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {p : ℕ → ZMod ℓ → k} (hp : IsHarishChandra q p) {n : ℕ} (hn : n < ℓ) (hd : InDegree q n p)
    (h0 : ∀ h, p 0 h = charValue q n h) : weightZeroElt q p = chebyshevElt q ℓ n := by
  obtain ⟨p', hp', hd', h0'⟩ := exists_chebyshevElt_coeff hζ hodd hℓ n
  have hc' : IsHarishChandra q p' := IsHarishChandra.of_commute hζ hℓ (by
    rw [← hp']; exact (commute_chebyshevElt hζ hℓ n _).symm)
  have hz := eq_zero_of_inDegree hζ hodd hℓ (p := fun a => p a + (-1 : k) • p' a) (fun a ha h => by
      have e1 := hp a ha h
      have e2 := hc' a ha h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination e1 - e2) hn
    (fun a ha => ⟨fun hle => ((hd a ha).1 hle).add (((hd' a ha).1 hle).smul _),
      fun hlt => by
        show p a + (-1 : k) • p' a = 0
        rw [(hd a ha).2 hlt, (hd' a ha).2 hlt]; simp⟩)
    (fun h => by simp [h0, h0'])
  rw [hp']
  exact weightZeroElt_congr fun a ha g => by
    have e := hz a ha g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg] at e
    exact sub_eq_zero.1 e

/-! ### The top coefficient -/

variable (q) in
/-- The form reading off the coefficient of `F ^ (ℓ-1) K⁻¹ E ^ (ℓ-1)`, up to the factor `ℓ`. -/
def topForm (hζ : IsPrimitiveRoot (q : k) ℓ) : SmallU q ℓ →ₗ[k] k :=
  ∑ h : ZMod ℓ, rootExp q h • weightCoeff hζ (ℓ - 1) h (ℓ - 1)

/-- The top form of an element of weight zero. -/
theorem topForm_weightZeroElt (hζ : IsPrimitiveRoot (q : k) ℓ) (p : ℕ → ZMod ℓ → k) :
    topForm q hζ (weightZeroElt q p) = ∑ h : ZMod ℓ, rootExp q h * p (ℓ - 1) h := by
  have hl : ℓ - 1 < ℓ := Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos
  simp [topForm, weightCoeff_weightZeroElt hζ p hl hl]

/-- The top form vanishes on the algebra generated by the Casimir element. -/
theorem topForm_aeval_casimir (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (P : k[X]) : topForm q hζ (aeval (casimir q ℓ) P) = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (topForm q hζ))).2 ?_
    (aeval_casimir_mem_span hζ hodd hℓ P)
  rintro _ ⟨n, rfl⟩
  obtain ⟨p, hp, hd, -⟩ := exists_chebyshevElt_coeff hζ hodd hℓ (n : ℕ)
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  dsimp only
  rw [hp, topForm_weightZeroElt]
  rcases Nat.lt_or_ge (n : ℕ) (ℓ - 1) with hlt | hge
  · simp [(hd (ℓ - 1) (by omega)).2 hlt]
  · have e : (n : ℕ) = ℓ - 1 := by omega
    have hw := (hd (ℓ - 1) (by omega)).1 hge
    rw [e, Nat.sub_self] at hw
    have h2 : ((2 : ZMod ℓ) * ((ℓ + 1) / 2 : ℕ) : ZMod ℓ) = 1 := by
      obtain ⟨m, hm⟩ := hodd
      rw [show (ℓ + 1) / 2 = m + 1 by omega]
      have : ((2 * (m + 1) : ℕ) : ZMod ℓ) = ((ℓ + 1 : ℕ) : ZMod ℓ) := by
        congr 1; omega
      push_cast at this
      rw [ZMod.natCast_self, zero_add] at this
      exact_mod_cast this
    have hj := hw ((ℓ + 1) / 2) (by omega) (by omega)
    rw [← hj]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_comm]
    congr 2
    rw [Nat.cast_zero]
    linear_combination (-h) * h2

end HenningsSmall
