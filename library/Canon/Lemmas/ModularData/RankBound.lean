import Canon.Lemmas.ModularData.AdjointIntegral

/-!
# The class equation of a fusion rule with integral Frobenius–Perron dimension

Let `N` be the fusion rule of a fusion category with classes of simple objects `I` (no
commutativity is assumed), `F` its Frobenius–Perron dimension, and `Fm z x` the multiplicity of
the class `x` in the underlying object of the class `z` of simple objects of the Drinfeld
centre, with classes `Z`.  The induction identity for `Fm` gives the class equation
`∑ z, Fm z one * G z = ∑ x, F x ^ 2`, where `G z = ∑ x, Fm z x * F x` is the dimension of `z`
(`sum_mul_pushforward_eq`), with at most `card I` summands counted with multiplicity
(`sum_apply_one_le_card`), and `∑ z, G z ^ 2 = (∑ x, F x ^ 2) ^ 2` (`sum_pushforward_sq`).

If `Δ = ∑ x, F x ^ 2` is a natural number and the numbers `Δ ^ 2 / G z ^ 2` are algebraic
integers, the classes `z` over the unit class have integral dimension dividing `Δ`, and the
class equation writes `1` as a sum of at most `card I` unit fractions, one of which is `1 / Δ`:
a bound for the denominators of such sums bounds `Δ` (`natCast_le_of_classEquation`).  This is
the proof of Proposition 8.38 of Etingof, Nikshych and Ostrik, *On fusion categories*.
-/

namespace ModularData

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {F : I → ℝ} {Fm : Z → I → ℕ}

omit [Fintype Z] in
/-- The sum over `u` of `N (dual t) one u * N u t y` is `N (dual t) t y`. -/
private theorem sum_unit_mul (hunit : ∀ x y, N x one y = if x = y then 1 else 0) (t y : I) :
    ∑ u, N (dual t) one u * N u t y = N (dual t) t y := by
  rw [sum_eq_single (dual t) (fun u _ hu => by rw [hunit, if_neg (Ne.symm hu), zero_mul])
    (fun h => absurd (mem_univ _) h), hunit, if_pos rfl, one_mul]

/-- **The class equation.** The sum over the classes `z` of the centre of the multiplicity of
the unit class in `z` times the dimension of `z` is the sum of the squares of the dimensions. -/
theorem sum_mul_pushforward_eq
    (hunit : ∀ x y, N x one y = if x = y then 1 else 0)
    (hF : ∀ x y, F x * F y = ∑ z, (N x y z : ℝ) * F z) (hFdual : ∀ x, F (dual x) = F x)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y) :
    ∑ z, (Fm z one : ℝ) * ∑ y, (Fm z y : ℝ) * F y = ∑ x, F x ^ 2 := by
  calc ∑ z, (Fm z one : ℝ) * ∑ y, (Fm z y : ℝ) * F y
      = ∑ y, ((∑ z, Fm z one * Fm z y : ℕ) : ℝ) * F y := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun z _ => by ring
    _ = ∑ y, ∑ t, (N (dual t) t y : ℝ) * F y := by
        refine sum_congr rfl fun y _ => ?_
        rw [hFind one y, ← sum_mul]
        congr 1
        push_cast
        refine sum_congr rfl fun t _ => ?_
        exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (sum_unit_mul hunit t y)
    _ = ∑ t, F (dual t) * F t := by
        rw [sum_comm]
        exact sum_congr rfl fun t _ => (hF (dual t) t).symm
    _ = ∑ x, F x ^ 2 := sum_congr rfl fun t _ => by rw [hFdual, sq]

/-- The multiplicities of the unit class in the classes of the centre have sum at most the
number of classes. -/
theorem sum_apply_one_le_card
    (hdual : Function.Involutive dual) (hN1 : ∀ y, N y (dual y) one = 1)
    (hunit : ∀ x y, N x one y = if x = y then 1 else 0)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y) :
    ∑ z, Fm z one ≤ Fintype.card I := by
  calc ∑ z, Fm z one ≤ ∑ z, Fm z one * Fm z one :=
        sum_le_sum fun z _ => Nat.le_mul_self _
    _ = ∑ t : I, 1 := by
        rw [hFind one one]
        refine sum_congr rfl fun t _ => ?_
        have h := hN1 (dual t)
        rw [hdual t] at h
        rw [sum_unit_mul hunit t one, h]
    _ = Fintype.card I := by simp

omit [DecidableEq I] in
/-- The sum of the squares of the dimensions of the classes of the centre is the square of the
sum of the squares of the dimensions. -/
theorem sum_pushforward_sq
    (hF : ∀ x y, F x * F y = ∑ z, (N x y z : ℝ) * F z) (hFdual : ∀ x, F (dual x) = F x)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y) :
    ∑ z, (∑ x, (Fm z x : ℝ) * F x) ^ 2 = (∑ x, F x ^ 2) ^ 2 := by
  calc ∑ z, (∑ x, (Fm z x : ℝ) * F x) ^ 2
      = ∑ x, ∑ y, ((∑ z, Fm z x * Fm z y : ℕ) : ℝ) * (F x * F y) := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun z _ => by ring
    _ = ∑ x, ∑ t, ∑ u, (N (dual t) x u : ℝ) * (F x * (F u * F t)) := by
        refine sum_congr rfl fun x _ => ?_
        simp_rw [hFind x]
        push_cast
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [hF u t, mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ t, F x ^ 2 * F t ^ 2 := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
        have h := hF (dual t) x
        rw [hFdual] at h
        calc ∑ u, (N (dual t) x u : ℝ) * (F x * (F u * F t))
            = F x * F t * ∑ u, (N (dual t) x u : ℝ) * F u := by
              rw [mul_sum]
              exact sum_congr rfl fun u _ => by ring
          _ = F x ^ 2 * F t ^ 2 := by rw [← h]; ring
    _ = (∑ x, F x ^ 2) ^ 2 := by
        rw [sq, sum_mul_sum]

/-- **A bound for the dimension from the class equation.** Let `F` be the Frobenius–Perron
dimension of a fusion rule `N` on `I`, with `∑ x, F x ^ 2` a natural number `Δ`; let `Fm` be
the multiplicities of the forgetful functor from the centre, with classes `Z`, and `G` the
dimension of the classes of the centre, with `(∑ w, G w ^ 2) / G z ^ 2` integral over `ℤ` for
all `z`.  If `L` bounds the denominators in every way of writing `1` as a sum of at most
`card I` unit fractions, then `Δ ≤ L`. -/
theorem natCast_le_of_classEquation {oneZ : Z} {G : Z → ℝ} {Δ L : ℕ}
    (hL : ∀ m n : Z → ℕ, ∑ z, m z ≤ Fintype.card I → (∀ z, 0 < n z) →
      ∑ z, (m z : ℚ) / (n z : ℚ) = 1 → ∀ z, m z ≠ 0 → n z ≤ L)
    (hdual : Function.Involutive dual) (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N (dual x) z y = N x y z)
    (hunit : ∀ x y, N x one y = if x = y then 1 else 0)
    (hF : ∀ x y, F x * F y = ∑ z, (N x y z : ℝ) * F z) (hFpos : ∀ x, 0 < F x)
    (hF1 : F one = 1) (hFdual : ∀ x, F (dual x) = F x) (hΔ : ∑ x, F x ^ 2 = Δ)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y)
    (hFone : ∀ x, Fm oneZ x = if x = one then 1 else 0)
    (hG : ∀ z, G z = ∑ x, (Fm z x : ℝ) * F x)
    (hint : ∀ z, IsIntegral ℤ ((∑ w, (G w : ℂ) ^ 2) / (G z : ℂ) ^ 2)) :
    Δ ≤ L := by
  classical
  have hΔpos : 0 < Δ := by
    have h1 : (0 : ℝ) < ∑ x, F x ^ 2 := sum_pos (fun x _ => pow_pos (hFpos x) 2) ⟨one, mem_univ _⟩
    rw [hΔ] at h1
    exact_mod_cast h1
  -- the classes over the unit class have natural dimensions
  have hnat : ∀ z, Fm z one ≠ 0 → ∃ a : ℕ, G z = a := by
    intro z hz
    rw [hG]
    refine Finset.sum_induction _ (fun r : ℝ => ∃ a : ℕ, r = a) ?_ ⟨0, by simp⟩ ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by push_cast; rfl⟩
    · intro x _
      by_cases hx : Fm z x = 0
      · exact ⟨0, by simp [hx]⟩
      · have hne : ∑ z', Fm z' one * Fm z' x ≠ 0 := fun h0 =>
          Nat.mul_ne_zero hz hx ((Finset.sum_eq_zero_iff.mp h0) z (mem_univ z))
        rw [hFind one x] at hne
        obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [sum_unit_mul hunit t x] at ht
        have ht' : N (dual t) (dual (dual t)) x ≠ 0 := by rwa [hdual t]
        obtain ⟨a, ha⟩ :=
          exists_natCast_eq_of_fusionCoeff_dual_ne_zero hfrob hF hFpos hFdual hΔ ht'
        exact ⟨Fm z x * a, by rw [ha]; push_cast; rfl⟩
  have hnat' : ∀ z, ∃ a : ℕ, Fm z one ≠ 0 → G z = a := fun z => by
    by_cases hz : Fm z one = 0
    · exact ⟨0, fun h => absurd hz h⟩
    · obtain ⟨a, ha⟩ := hnat z hz
      exact ⟨a, fun _ => ha⟩
  choose a ha using hnat'
  have hapos : ∀ z, Fm z one ≠ 0 → 0 < a z := by
    intro z hz
    have h1 : (Fm z one : ℝ) * F one ≤ G z := by
      rw [hG]
      exact Finset.single_le_sum (f := fun x => (Fm z x : ℝ) * F x)
        (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hFpos x).le) (mem_univ one)
    have h2 : (0 : ℝ) < (Fm z one : ℝ) * F one :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) (hFpos one)
    have h3 : (0 : ℝ) < (a z : ℝ) := by
      rw [← ha z hz]
      exact h2.trans_le h1
    exact_mod_cast h3
  -- they divide `Δ`
  have hsumG : ∑ w, G w ^ 2 = (Δ : ℝ) ^ 2 := by
    simp_rw [hG]
    rw [sum_pushforward_sq hF hFdual hFind, hΔ]
  have hdvd : ∀ z, Fm z one ≠ 0 → a z ∣ Δ := by
    intro z hz
    have ha0 : (a z : ℚ) ≠ 0 := by exact_mod_cast (hapos z hz).ne'
    have h2 : (∑ w, (G w : ℂ) ^ 2) / (G z : ℂ) ^ 2
        = algebraMap ℚ ℂ ((Δ : ℚ) ^ 2 / (a z : ℚ) ^ 2) := by
      have h3 : (∑ w, (G w : ℂ) ^ 2) = (((Δ : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [← hsumG]
        push_cast
        rfl
      rw [h3, ha z hz, eq_ratCast]
      push_cast
      rfl
    have h1 := hint z
    rw [h2] at h1
    have h3 : IsIntegral ℤ ((Δ : ℚ) ^ 2 / (a z : ℚ) ^ 2) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp h1
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
    have h4 : (Δ : ℚ) ^ 2 = (a z : ℚ) ^ 2 * (c : ℚ) := by
      have h5 : (c : ℚ) = (Δ : ℚ) ^ 2 / (a z : ℚ) ^ 2 := hc
      rw [h5]
      field_simp
    have h5 : ((a z : ℤ)) ^ 2 ∣ (Δ : ℤ) ^ 2 := ⟨c, by exact_mod_cast h4⟩
    exact Int.natCast_dvd_natCast.mp ((Int.pow_dvd_pow_iff two_ne_zero).mp h5)
  -- the class equation with natural numbers
  have hclass : ∑ z, Fm z one * a z = Δ := by
    have h1 := sum_mul_pushforward_eq (Fm := Fm) hunit hF hFdual hFind
    rw [hΔ] at h1
    have h2 : ((∑ z, Fm z one * a z : ℕ) : ℝ) = (Δ : ℝ) := by
      rw [← h1]
      push_cast
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : Fm z one = 0
      · simp [hz]
      · rw [← ha z hz, hG]
    exact_mod_cast h2
  -- `1` as a sum of unit fractions
  let n : Z → ℕ := fun z => if Fm z one = 0 then 1 else Δ / a z
  have hn : ∀ z, 0 < n z := fun z => by
    by_cases hz : Fm z one = 0
    · simp [n, hz]
    · simp only [n, if_neg hz]
      exact Nat.div_pos (Nat.le_of_dvd hΔpos (hdvd z hz)) (hapos z hz)
  have hΔ0 : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔpos.ne'
  have hsum : ∑ z, (Fm z one : ℚ) / (n z : ℚ) = 1 := by
    have hterm : ∀ z, (Fm z one : ℚ) / (n z : ℚ) = ((Fm z one * a z : ℕ) : ℚ) / (Δ : ℚ) := by
      intro z
      by_cases hz : Fm z one = 0
      · simp [hz]
      · have ha0 : (a z : ℚ) ≠ 0 := by exact_mod_cast (hapos z hz).ne'
        simp only [n, if_neg hz]
        rw [Nat.cast_div (hdvd z hz) ha0]
        push_cast
        field_simp
    simp_rw [hterm]
    rw [← sum_div, ← Nat.cast_sum, hclass, div_self hΔ0]
  have h1 : Fm oneZ one = 1 := by rw [hFone, if_pos rfl]
  have hone := hL (fun z => Fm z one) n (sum_apply_one_le_card hdual hN1 hunit hFind) hn hsum
    oneZ (by rw [h1]; exact one_ne_zero)
  have h2 : a oneZ = 1 := by
    have h3 := ha oneZ (by rw [h1]; exact one_ne_zero)
    rw [hG, sum_eq_single one (fun x _ hx => by rw [hFone, if_neg hx, Nat.cast_zero, zero_mul])
      (fun h => absurd (mem_univ _) h), h1, hF1, Nat.cast_one, mul_one] at h3
    exact_mod_cast h3.symm
  have h3 : n oneZ = Δ := by
    simp only [n, h1, h2]
    simp
  rwa [h3] at hone

end ModularData
