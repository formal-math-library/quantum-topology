import Canon.Lemmas.ModularData.CenterData
import Canon.Lemmas.ModularData.ComplexCharacter
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The class equation of a braided fusion category with integral dimensions

Let `N` be the fusion rule of a braided spherical fusion category whose simple objects have
positive integral dimensions `n x`, with the numerical data of its Drinfeld centre over the
complex numbers (`ModularData.IsCenterData`).  For a character `χ` of the fusion rule, with
codegree `f(χ) = ∑ x, χ x * χ (dual x)`, the number `c(χ) = D / f(χ)`, where `D = ∑ x, n x ^ 2`,
is the dimension of a simple object of the centre: a positive integer that divides `D`, and
`c(χ) χ(x) / n x` is an algebraic integer for every label `x`
(`IsCenterData.exists_nat_mul_codegree_eq`).  The characters form a finite set, and the numbers
`c(χ)` add up to `D` (`IsCenterData.exists_classEquation`); more generally, for a set of labels
`P` closed under the fusion rule, the `c(χ)` of the characters that agree with the dimension on
`P` add up to `D` divided by the sum of the squares of the dimensions of the members of `P`.

These are the class equation of a finite group and the integrality of the central characters,
with the characters of the Grothendieck ring in the part of the conjugacy classes.
-/

namespace ModularData

open Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {n : I → ℕ} {d : I → ℂ}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J ℂ} {dJ : J → ℂ}
variable {Fm : J → I → ℕ} {g : I → J}

/-- **The size of the class of a character.** For centre data with integral dimensions `n`
and a character `χ` of the fusion rule, there is a positive integer `c` with
`c * ∑ x, χ x * χ (dual x) = ∑ x, n x ^ 2` such that `c * χ x / n x` is an algebraic integer
for every label `x`: the dimension of the simple object of the centre whose row of the
`S`-matrix is the push-forward of `χ`. -/
theorem IsCenterData.exists_nat_mul_codegree_eq
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g)
    {χ : I → ℂ} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ1 : χ one = 1) :
    ∃ c : ℕ, 0 < c ∧ (c : ℂ) * ∑ x, χ x * χ (dual x) = ∑ x, (n x : ℂ) ^ 2 ∧
      ∀ x, IsIntegral ℤ ((c : ℂ) * χ x / n x) := by
  have hχ0 : χ ≠ 0 := fun h0 => by
    rw [h0, Pi.zero_apply] at hχ1
    exact zero_ne_one hχ1
  -- the push-forward of `χ` is a row of the `S`-matrix of the centre
  obtain ⟨j, hj, hcod⟩ := h.exists_pushforward_eq_S_div hχ hχ1
  -- the dimension of that row is a positive integer
  have hc : dJ j = ((∑ x, Fm j x * n x : ℕ) : ℂ) := by
    rw [h.hdJF, Nat.cast_sum]
    exact sum_congr rfl fun x _ => (Nat.cast_mul _ _).symm
  have hc0 : 0 < ∑ x, Fm j x * n x := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply h.hdJ j
    rw [hc, h0, Nat.cast_zero]
  have hcne : ((∑ x, Fm j x * n x : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0.ne'
  refine ⟨∑ x, Fm j x * n x, hc0, ?_, fun x => ?_⟩
  · -- the codegree of the row
    have hsq : (∑ x, χ x * χ (dual x)) ^ 2 = (∑ x, (n x : ℂ) ^ 2) ^ 2 / dJ j ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 (h.hdJ j))]
      exact hcod
    -- both the codegree and the sum of the squares of the dimensions are positive reals
    have hreal := sum_mul_dual_eq_sum_norm_sq h.hdual h.hfrob h.hcomm hχ hχ0
    have hpos : 0 < ∑ x, ‖χ x‖ ^ 2 :=
      sum_pos' (fun x _ => sq_nonneg _) ⟨one, mem_univ _, by rw [hχ1]; norm_num⟩
    rw [hreal, hc] at hsq
    have hR : ((∑ x, Fm j x * n x : ℕ) : ℝ) * ∑ x, ‖χ x‖ ^ 2 = ((∑ x, n x ^ 2 : ℕ) : ℝ) := by
      have h2 : (((∑ x, Fm j x * n x : ℕ) : ℝ) * ∑ x, ‖χ x‖ ^ 2) ^ 2
          = ((∑ x, n x ^ 2 : ℕ) : ℝ) ^ 2 := by
        have h3 : ((((∑ x, Fm j x * n x : ℕ) : ℝ) * ∑ x, ‖χ x‖ ^ 2 : ℝ) : ℂ) ^ 2
            = (((∑ x, n x ^ 2 : ℕ) : ℝ) : ℂ) ^ 2 := by
          rw [Complex.ofReal_mul, mul_pow, hsq, Complex.ofReal_natCast, Complex.ofReal_natCast,
            mul_div_cancel₀ _ (pow_ne_zero 2 hcne)]
          push_cast
          rfl
        exact_mod_cast h3
      exact (sq_eq_sq₀ (mul_nonneg (Nat.cast_nonneg _) hpos.le) (Nat.cast_nonneg _)).mp h2
    rw [hreal]
    have h4 := congrArg (fun r : ℝ => (r : ℂ)) hR
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at h4
    rw [h4]
    push_cast
    rfl
  · -- the values of `χ` are entries of the row
    have hχx : χ x = S j (g x) / dJ j := by
      rw [← hj (g x), sum_eq_single x
        (fun y _ hy => by rw [h.hFg, if_neg (Ne.symm hy), Nat.cast_zero, zero_mul])
        (fun hx => absurd (mem_univ x) hx), h.hFg, if_pos rfl, Nat.cast_one, one_mul]
    have h2 : ((∑ x, Fm j x * n x : ℕ) : ℂ) * χ x / n x = S (g x) j / dJ (g x) := by
      rw [← hc, hχx, h.dJ_g, h.hsymm (g x) j, mul_div_cancel₀ _ (h.hdJ j)]
    rw [h2]
    exact isIntegral_S_div_dim h.hS h.hone h.hdJ (g x) j

/-- **Completeness of the characters.** For complex centre data the characters of the fusion
rule form a finite set, and they satisfy the second orthogonality relation. -/
theorem IsCenterData.exists_finset_complete
    (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g) :
    ∃ X : Finset (I → ℂ),
      (∀ χ : I → ℂ, χ ∈ X ↔ (∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) ∧ χ one = 1) ∧
      ∀ x y, ∑ χ ∈ X, χ x * χ (dual y) / (∑ z, χ z * χ (dual z)) = if x = y then 1 else 0 := by
  classical
  obtain ⟨X, hX, horth⟩ := exists_finset_sum_mul_dual_div_codegree (k := ℂ) h.hdual h.hfrob
    h.hcomm h.hdet h.hdualJ h.hM1 h.hfrobJ h.hcommJ h.hS h.hsymm h.hone h.hSdual h.hdJ h.hdJdual
    h.hdJ1 h.hg h.hg1 h.hgdual h.hgmul h.hgmul'
  refine ⟨X, fun χ => ⟨hX χ, fun hχ => ?_⟩, horth⟩
  -- a character occurs among the members of `X`, by the orthogonality relation
  have hc := sum_filter_mul_codegree_eq_one (ι := X) (ψ := fun i => (i : I → ℂ))
    (w := fun i => 1 / ∑ z, (i : I → ℂ) z * (i : I → ℂ) (dual z)) h.hdual h.hfrob h.hcomm
    (fun i => (hX i i.2).1) (fun x => ?_) hχ.1 hχ.2
  · by_contra hmem
    have h0 : ∀ i : X, (i : I → ℂ) ≠ χ := fun i hi => hmem (hi ▸ i.2)
    rw [filter_false_of_mem fun i _ => h0 i, sum_empty, zero_mul] at hc
    exact zero_ne_one hc
  · rw [← horth one x, ← sum_coe_sort X fun χ => χ one * χ (dual x) / ∑ z, χ z * χ (dual z)]
    exact sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
/-- Orthogonality of characters on a set of labels closed under the fusion rule: if two
functions that are multiplicative for the structure constants do not agree on the set `P`,
then `∑ x with P x, χ₁ x * χ₂ (dual x) = 0`. -/
theorem sum_filter_mul_dual_eq_zero_of_ne {k : Type*} [Field k]
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    {P : I → Prop} [DecidablePred P] (hP : IsFusionClosed N dual one P)
    {χ₁ χ₂ : I → k}
    (h₁ : ∀ x y, χ₁ x * χ₁ y = ∑ z, (N x y z : k) * χ₁ z)
    (h₂ : ∀ x y, χ₂ x * χ₂ y = ∑ z, (N x y z : k) * χ₂ z)
    (hne : ¬ ∀ x, P x → χ₁ x = χ₂ x) :
    ∑ x with P x, χ₁ x * χ₂ (dual x) = 0 := by
  -- the restrictions to the set are multiplicative for the restricted structure constants
  have hres : ∀ χ : I → k, (∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) →
      ∀ a b : {x // P x}, χ a * χ b = ∑ c : {x // P x}, (N a b c : k) * χ c := by
    intro χ hχ a b
    rw [hχ, ← sum_subtype (univ.filter P) (fun x => by simp) fun z => (N a b z : k) * χ z]
    refine (sum_filter_of_ne fun z _ hz => ?_).symm
    exact hP.mul_mem a b z a.2 b.2 fun h0 => hz (by rw [h0, Nat.cast_zero, zero_mul])
  have key := sum_mul_dual_eq_zero_of_ne (I := {x // P x}) (N := fun a b c => N a b c)
    (dual := fun a => ⟨dual a, hP.dual_mem a a.2⟩) (χ₁ := fun a => χ₁ a) (χ₂ := fun a => χ₂ a)
    (fun a => Subtype.ext (hdual a)) (fun a b c => hfrob a b c) (fun a b c => hcomm a b c)
    (hres χ₁ h₁) (hres χ₂ h₂) fun heq => hne fun x hx => congrFun heq ⟨x, hx⟩
  rw [sum_subtype (p := P) (univ.filter P) (fun x => by simp) fun x => χ₁ x * χ₂ (dual x)]
  exact key

/-- If `c * f = D` for a positive integer `c`, a natural number `D` and a complex algebraic
integer `f`, then `c` divides `D`: a rational algebraic integer is an integer. -/
theorem dvd_of_natCast_mul_eq_natCast {c D : ℕ} {f : ℂ} (hc : 0 < c) (hf : IsIntegral ℤ f)
    (h : (c : ℂ) * f = D) : c ∣ D := by
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hc0' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hq : f = algebraMap ℚ ℂ ((D : ℚ) / c) := by
    rw [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, eq_div_iff hc0', mul_comm,
      h]
  rw [hq, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective,
    IsIntegrallyClosed.isIntegral_iff] at hf
  obtain ⟨m, hm⟩ := hf
  have h2 : (D : ℚ) = (c : ℚ) * (m : ℚ) := by
    have h3 : ((m : ℤ) : ℚ) = (D : ℚ) / c := hm
    rw [h3, mul_div_cancel₀ _ hc0]
  exact Int.natCast_dvd_natCast.mp ⟨m, by exact_mod_cast h2⟩

open Classical in
/-- **The class equation.** For complex centre data with integral dimensions `n`, the
characters of the fusion rule form a finite set `X`, and there are positive integers `c χ`,
for `χ` in `X`, with `c χ * ∑ x, χ x * χ (dual x) = ∑ x, n x ^ 2`, each dividing
`∑ x, n x ^ 2`, such that `c χ * χ x / n x` is an algebraic integer for all `χ` and `x`; the
dimension function has `c = 1`; the `c χ` add up to `∑ x, n x ^ 2`; and for every set `P` of
labels closed under the fusion rule, the sum of the `c χ` over the characters that agree with
the dimension on `P`, times the sum of the `n x ^ 2` over `P`, is `∑ x, n x ^ 2`. -/
theorem IsCenterData.exists_classEquation
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g) :
    ∃ (X : Finset (I → ℂ)) (c : (I → ℂ) → ℕ),
      (∀ χ : I → ℂ, χ ∈ X ↔ (∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) ∧ χ one = 1) ∧
      (∀ χ ∈ X, 0 < c χ ∧ (c χ : ℂ) * ∑ x, χ x * χ (dual x) = ∑ x, (n x : ℂ) ^ 2 ∧
        c χ ∣ ∑ x, n x ^ 2 ∧ ∀ x, IsIntegral ℤ ((c χ : ℂ) * χ x / n x)) ∧
      c (fun x => (n x : ℂ)) = 1 ∧ ∑ χ ∈ X, c χ = ∑ x, n x ^ 2 ∧
      ∀ (P : I → Prop) [DecidablePred P], IsFusionClosed N dual one P →
        (∑ χ ∈ X with ∀ x, P x → χ x = (n x : ℂ), c χ) * ∑ x with P x, n x ^ 2
          = ∑ x, n x ^ 2 := by
  obtain ⟨X, hX, horth⟩ := h.exists_finset_complete
  -- the sizes of the classes
  have hex : ∀ χ : I → ℂ, ∃ c : ℕ, χ ∈ X → 0 < c ∧
      (c : ℂ) * ∑ x, χ x * χ (dual x) = ∑ x, (n x : ℂ) ^ 2 ∧
      ∀ x, IsIntegral ℤ ((c : ℂ) * χ x / n x) := by
    intro χ
    by_cases hχ : χ ∈ X
    · obtain ⟨c, hc⟩ := h.exists_nat_mul_codegree_eq ((hX χ).1 hχ).1 ((hX χ).1 hχ).2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' hχ⟩
  choose c hc using hex
  -- the sum of the squares of the dimensions
  have hD : ∑ x, (n x : ℂ) ^ 2 = ((∑ x, n x ^ 2 : ℕ) : ℂ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun x _ => (Nat.cast_pow _ _).symm
  have hn1 : n one = 1 := by exact_mod_cast h.hd1
  have hDpos : 0 < ∑ x, n x ^ 2 :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨one, mem_univ _, by rw [hn1]; norm_num⟩
  have hD0 : ∑ x, (n x : ℂ) ^ 2 ≠ 0 := by
    rw [hD]
    exact Nat.cast_ne_zero.mpr hDpos.ne'
  have hndual : ∀ x, (n (dual x) : ℂ) = n x := h.hddual
  -- the characters
  have hχ0 : ∀ χ ∈ X, χ ≠ 0 := fun χ hχ h0 => by
    have h1 := ((hX χ).1 hχ).2
    rw [h0, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have hdual1 : ∀ χ ∈ X, χ (dual one) = 1 := fun χ hχ => by
    rw [← conj_apply_eq_apply_dual h.hdual h.hfrob h.hcomm ((hX χ).1 hχ).1 (hχ0 χ hχ) one,
      ((hX χ).1 hχ).2, map_one]
  have hinv : ∀ χ ∈ X, 1 / ∑ z, χ z * χ (dual z) = (c χ : ℂ) / ∑ x, (n x : ℂ) ^ 2 :=
    fun χ hχ => by
      have hc0 : (c χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hc χ hχ).1.ne'
      have hf0 : ∑ z, χ z * χ (dual z) ≠ 0 := fun h0 => by
        have h1 := (hc χ hχ).2.1
        rw [h0, mul_zero] at h1
        exact hD0 h1.symm
      rw [← (hc χ hχ).2.1, div_mul_eq_div_div, div_self hc0]
  have hnX : (fun x => (n x : ℂ)) ∈ X := (hX _).2 ⟨h.hd, h.hd1⟩
  refine ⟨X, c, hX, fun χ hχ => ⟨(hc χ hχ).1, (hc χ hχ).2.1, ?_, (hc χ hχ).2.2⟩, ?_, ?_, ?_⟩
  · -- the codegree is an algebraic integer
    refine dvd_of_natCast_mul_eq_natCast (hc χ hχ).1 (IsIntegral.sum _ fun z _ => ?_)
      ((hc χ hχ).2.1.trans hD)
    exact (isIntegral_of_mul_eq_sum ((hX χ).1 hχ).1 (hχ0 χ hχ) z).mul
      (isIntegral_of_mul_eq_sum ((hX χ).1 hχ).1 (hχ0 χ hχ) (dual z))
  · -- the codegree of the dimension function
    have h1 := (hc _ hnX).2.1
    have h2 : ∑ x, (n x : ℂ) * (n (dual x) : ℂ) = ∑ x, (n x : ℂ) ^ 2 :=
      sum_congr rfl fun x _ => by rw [hndual, sq]
    rw [h2] at h1
    have h3 : (c (fun x => (n x : ℂ)) : ℂ) = 1 := mul_right_cancel₀ hD0 (by rw [h1, one_mul])
    exact_mod_cast h3
  · -- the orthogonality relation at the unit
    have h1 := horth one one
    rw [if_pos rfl] at h1
    have h2 : ∑ χ ∈ X, (c χ : ℂ) / ∑ x, (n x : ℂ) ^ 2 = 1 := by
      rw [← h1]
      refine sum_congr rfl fun χ hχ => ?_
      rw [((hX χ).1 hχ).2, hdual1 χ hχ, one_mul, hinv χ hχ]
    rw [← sum_div, div_eq_one_iff_eq hD0, hD] at h2
    exact_mod_cast h2
  · -- the orthogonality relation at the unit, summed over `P` with the dimensions as weights
    intro P _ hP
    have hA : ∀ χ ∈ X, ∑ y with P y, (n y : ℂ) * χ (dual y)
        = if ∀ x, P x → χ x = (n x : ℂ) then ∑ x with P x, (n x : ℂ) ^ 2 else 0 := by
      intro χ hχ
      split_ifs with hPχ
      · refine sum_congr rfl fun y hy => ?_
        rw [hPχ _ (hP.dual_mem y (mem_filter.mp hy).2), hndual, sq]
      · exact sum_filter_mul_dual_eq_zero_of_ne h.hdual h.hfrob h.hcomm hP h.hd ((hX χ).1 hχ).1
          fun heq => hPχ fun x hx => (heq x hx).symm
    have hsum : ∑ y with P y, (n y : ℂ) *
        ∑ χ ∈ X, χ one * χ (dual y) / (∑ z, χ z * χ (dual z)) = 1 := by
      simp_rw [horth]
      rw [sum_eq_single one (fun y _ hy => by rw [if_neg (Ne.symm hy), mul_zero])
        (fun h' => absurd (mem_filter.mpr ⟨mem_univ one, hP.one_mem⟩) h'), if_pos rfl, mul_one,
        hn1, Nat.cast_one]
    have hsum2 : ∑ χ ∈ X, (∑ y with P y, (n y : ℂ) * χ (dual y)) *
        ((c χ : ℂ) / ∑ x, (n x : ℂ) ^ 2) = 1 := by
      rw [← hsum]
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun χ hχ => ?_
      rw [← hinv χ hχ, ((hX χ).1 hχ).2]
      ring
    have hsum3 : (∑ χ ∈ X with ∀ x, P x → χ x = (n x : ℂ), (c χ : ℂ)) *
        ∑ x with P x, (n x : ℂ) ^ 2 = ∑ x, (n x : ℂ) ^ 2 := by
      have h1 : ∑ χ ∈ X, (∑ y with P y, (n y : ℂ) * χ (dual y)) *
          ((c χ : ℂ) / ∑ x, (n x : ℂ) ^ 2)
          = (∑ χ ∈ X with ∀ x, P x → χ x = (n x : ℂ), (c χ : ℂ)) *
            (∑ x with P x, (n x : ℂ) ^ 2) / ∑ x, (n x : ℂ) ^ 2 := by
        rw [sum_filter, sum_mul, sum_div]
        refine sum_congr rfl fun χ hχ => ?_
        rw [hA χ hχ]
        split_ifs <;> ring
      rw [h1] at hsum2
      exact (div_eq_one_iff_eq hD0).mp hsum2
    rw [hD] at hsum3
    exact_mod_cast hsum3

end ModularData
