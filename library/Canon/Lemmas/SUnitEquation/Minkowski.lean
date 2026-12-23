import Canon.Lemmas.SUnitEquation.Abv
import Canon.Lemmas.SUnitEquation.Minkowski.Cells
import Canon.Lemmas.SUnitEquation.Minkowski.Generator
import Canon.Lemmas.SUnitEquation.Minkowski.Points
import Canon.Lemmas.SUnitEquation.Minkowski.Residue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Minkowski's first theorem for `S`-integral points

A box of large volume contains a non-zero `S`-integral point. The proof is by the pigeonhole
principle, without measure theory.

First the box is multiplied by a power of an `S`-unit `β` of the ring of integers that has the
same valuation at all places of `S`; by the product formula this does not change the volume,
and it makes the bounds at the finite places at most `1`. For such a box the points are looked
for among the integral points: the bound at a finite place is then a congruence modulo a power
of the prime ideal, and the bound at an infinite place holds for the difference of two points
whose values under the form fall into the same small square of the complex plane. There are
more integral points of bounded size than there are squares and residue classes, so two of them
have the same squares and the same classes, and their difference is the point wanted.

* `SUnitEquation.exists_integral_ne_zero_formAbv_le`: the theorem for integral points and boxes
  that are at most `1` at the finite places.
* `SUnitEquation.exists_ne_zero_inBox`: Minkowski's first theorem for `S`-integral points.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of a linear form with integer coefficients, the row `i` of the matrix `N`, at a
point with coordinates in the ring of integers. -/
noncomputable def intForm (N : Matrix ι ι ℤ) (i : ι) (z : ι → 𝓞 K) : 𝓞 K :=
  ∑ j, (N i j : 𝓞 K) * z j

omit [NumberField K] [DecidableEq ι] in
/-- The value of the form of the row `i` of `N` at a point with integral coordinates is, in the
field, the sum of the `N i j * z j`. -/
theorem coe_intForm (N : Matrix ι ι ℤ) (i : ι) (z : ι → 𝓞 K) :
    ((intForm N i z : 𝓞 K) : K) = ∑ j, (N i j : K) * (z j : K) := by
  simp [intForm]

omit [NumberField K] [DecidableEq ι] in
/-- The form of a row of `N` takes a difference of two points to the difference of its values. -/
theorem intForm_sub (N : Matrix ι ι ℤ) (i : ι) (z z' : ι → 𝓞 K) :
    intForm N i (z - z') = intForm N i z - intForm N i z' := by
  simp [intForm, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
/-- The multiplicities of the infinite places, counted once for each coordinate, add up to the
degree of the field times the number of coordinates. -/
theorem sum_mult_prod :
    ∑ p : InfinitePlace K × ι, p.1.mult = Module.finrank ℚ K * Fintype.card ι := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Finset.mul_sum, InfinitePlace.sum_mult_eq, mul_comm]

omit [DecidableEq ι] in
/-- **Minkowski's first theorem for integral points**: if the bounds of a box are at most `1`
at the finite places and its volume is large, then the box contains a non-zero point with
coordinates in the ring of integers. -/
theorem exists_integral_ne_zero_formAbv_le (L : Place K S → Matrix ι ι ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      (∀ (w : S) (i : ι), A (Sum.inr w) i ≤ 1) → C < ∏ v, ∏ i, A v i →
      ∃ y : ι → 𝓞 K, y ≠ 0 ∧ ∀ v i, formAbv L v i (fun j => (y j : K)) ≤ A v i := by
  classical
  obtain ⟨C₀, hC₀, hX⟩ := exists_finset_integral_points (S := S) L
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  set d : ℕ := Module.finrank ℚ K with hd
  set M : ℕ := Fintype.card ι with hM
  set q : S → ℕ := fun w => Ideal.absNorm (w : FinitePlace K).maximalIdeal.asIdeal with hq
  have hq2 : ∀ w : S, 1 < q w := fun w => two_le_absNorm_maximalIdeal (w : FinitePlace K)
  have hq0 : ∀ w : S, (0 : ℝ) < q w := fun w => by exact_mod_cast zero_lt_one.trans (hq2 w)
  refine ⟨(9 * C₀) ^ (d * M) * (∏ w : S, (q w : ℝ)) ^ M, by positivity, ?_⟩
  intro A hA hA1 hvol
  -- the case of no coordinates: the volume is `1`
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    have hM0 : M = 0 := Fintype.card_eq_zero
    simp [hM0] at hvol
  have hMpos : 0 < M := Fintype.card_pos
  have hdpos : 0 < d := Module.finrank_pos
  have hdM : d * M ≠ 0 := (Nat.mul_pos hdpos hMpos).ne'
  -- the exponents at the finite places
  have hAinv : ∀ p : S × ι, (1 : ℝ) ≤ (A (Sum.inr p.1) p.2)⁻¹ := fun p =>
    (one_le_inv₀ (hA _ _)).2 (hA1 p.1 p.2)
  choose a ha1 ha2 using fun p : S × ι => exists_pow_between (hq2 p.1) (hAinv p)
  -- the radii at the infinite places
  set ρ : InfinitePlace K × ι → ℝ := fun p => A (Sum.inl p.1) p.2 ^ ((p.1.mult : ℝ)⁻¹) with hρdef
  have hρ : ∀ p, 0 < ρ p := fun p => Real.rpow_pos_of_pos (hA _ _) _
  have hρm : ∀ p : InfinitePlace K × ι, ρ p ^ p.1.mult = A (Sum.inl p.1) p.2 := by
    intro p
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul (hA _ _).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 InfinitePlace.mult_ne_zero), Real.rpow_one]
  -- the size of the points
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ p, ρ p ≤ C₀ * B := by
    refine ⟨⌈∑ p, ρ p⌉₊, fun p => ?_⟩
    calc ρ p ≤ ∑ p, ρ p := Finset.single_le_sum (fun p _ => (hρ p).le) (Finset.mem_univ p)
      _ ≤ (⌈∑ p, ρ p⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ C₀ * (⌈∑ p, ρ p⌉₊ : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hC₀
  obtain ⟨X, hXcard, hXb⟩ := hX B
  set R : ℝ := C₀ * B with hR
  -- the cells
  choose c T T' hc hT hT' hTcard hT'card using
    fun p : InfinitePlace K × ι => exists_cells (hρ p) (hB p)
  set Tsel : InfinitePlace K × ι → Finset (ℤ × ℤ) := fun p => if p.1.IsReal then T' p else T p
    with hTsel
  have hmem : ∀ (z : ι → 𝓞 K), z ∈ X → ∀ p : InfinitePlace K × ι,
      c p (p.1.embedding (intForm (L (Sum.inl p.1)) p.2 z : K)) ∈ Tsel p := by
    intro z hz p
    have hnorm : ‖p.1.embedding (intForm (L (Sum.inl p.1)) p.2 z : K)‖ ≤ R := by
      rw [InfinitePlace.norm_embedding_eq, coe_intForm]
      exact hXb z hz p.1 p.2
    by_cases hreal : p.1.IsReal
    · simp only [hTsel, hreal, if_true]
      exact hT' p _ hnorm (im_embedding_eq_zero hreal _)
    · simp only [hTsel, hreal, if_false]
      exact hT p _ hnorm
  have hTselcard : ∀ p : InfinitePlace K × ι, ((Tsel p).card : ℝ) ≤ (9 * R / ρ p) ^ p.1.mult := by
    intro p
    by_cases hreal : p.1.IsReal
    · simp only [hTsel, hreal, if_true, InfinitePlace.mult, pow_one]
      exact hT'card p
    · simp only [hTsel, hreal, if_false, InfinitePlace.mult]
      exact hTcard p
  -- the pigeonholes
  let Hole : Type _ := (∀ p : InfinitePlace K × ι, ↥(Tsel p)) ×
    (∀ p : S × ι, 𝓞 K ⧸ (p.1 : FinitePlace K).maximalIdeal.asIdeal ^ a p)
  have : Finite Hole := inferInstanceAs (Finite ((∀ p : InfinitePlace K × ι, ↥(Tsel p)) ×
    (∀ p : S × ι, 𝓞 K ⧸ (p.1 : FinitePlace K).maximalIdeal.asIdeal ^ a p)))
  have : Fintype Hole := Fintype.ofFinite Hole
  let f : ↥X → Hole := fun z =>
    (fun p => ⟨c p (p.1.embedding (intForm (L (Sum.inl p.1)) p.2 (z : ι → 𝓞 K) : K)),
      hmem z z.2 p⟩,
     fun p => Ideal.Quotient.mk _ (intForm (L (Sum.inr p.1)) p.2 (z : ι → 𝓞 K)))
  have hcardHole : Nat.card Hole =
      (∏ p : InfinitePlace K × ι, (Tsel p).card) * ∏ p : S × ι, q p.1 ^ a p := by
    show Nat.card ((∀ p : InfinitePlace K × ι, ↥(Tsel p)) ×
      (∀ p : S × ι, 𝓞 K ⧸ (p.1 : FinitePlace K).maximalIdeal.asIdeal ^ a p)) = _
    rw [Nat.card_prod, Nat.card_pi, Nat.card_pi]
    congr 1
    · exact Finset.prod_congr rfl fun p _ => Nat.card_eq_finsetCard _
    · exact Finset.prod_congr rfl fun p _ => card_quotient_maximalIdeal_pow _ _
  -- the count
  have hvolpos : 0 < ∏ v : Place K S, ∏ i, A v i :=
    Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => hA v i
  have hRnn : 0 ≤ R := mul_nonneg hC₀pos.le (Nat.cast_nonneg B)
  have hcount : Nat.card Hole < X.card := by
    refine lt_of_lt_of_le ?_ hXcard
    rw [hcardHole]
    have h1 : ∏ p : InfinitePlace K × ι, (9 * R / ρ p) ^ p.1.mult =
        (9 * R) ^ (d * M) / ∏ w : InfinitePlace K, ∏ i, A (Sum.inl w) i := by
      simp_rw [div_pow, hρm]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_prod,
        Fintype.prod_prod_type]
    have h2 : ∏ p : S × ι, ((q p.1 : ℝ) * (A (Sum.inr p.1) p.2)⁻¹) =
        (∏ w : S, (q w : ℝ)) ^ M / ∏ w : S, ∏ i, A (Sum.inr w) i := by
      rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Finset.prod_pow, Finset.prod_inv_distrib]
      rw [div_eq_mul_inv]
    have h3 : ∏ v : Place K S, ∏ i, A v i =
        (∏ w : InfinitePlace K, ∏ i, A (Sum.inl w) i) * ∏ w : S, ∏ i, A (Sum.inr w) i :=
      Fintype.prod_sum_type _
    have hVinf : 0 < ∏ w : InfinitePlace K, ∏ i, A (Sum.inl w) i :=
      Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => hA _ i
    have hVfin : 0 < ∏ w : S, ∏ i, A (Sum.inr w) i :=
      Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => hA _ i
    have hle1 : ((∏ p : InfinitePlace K × ι, (Tsel p).card : ℕ) : ℝ) ≤
        (9 * R) ^ (d * M) / ∏ w : InfinitePlace K, ∏ i, A (Sum.inl w) i := by
      rw [← h1, Nat.cast_prod]
      exact Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) fun p _ => hTselcard p
    have hle2 : ((∏ p : S × ι, q p.1 ^ a p : ℕ) : ℝ) ≤
        (∏ w : S, (q w : ℝ)) ^ M / ∏ w : S, ∏ i, A (Sum.inr w) i := by
      rw [← h2, Nat.cast_prod]
      refine Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) fun p _ => ?_
      rw [Nat.cast_pow]
      exact ha2 p
    have hreal : (((∏ p : InfinitePlace K × ι, (Tsel p).card) *
        ∏ p : S × ι, q p.1 ^ a p : ℕ) : ℝ) < (((B + 1) ^ (d * M) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc ((∏ p : InfinitePlace K × ι, (Tsel p).card : ℕ) : ℝ) *
            ((∏ p : S × ι, q p.1 ^ a p : ℕ) : ℝ)
          ≤ (9 * R) ^ (d * M) / (∏ w : InfinitePlace K, ∏ i, A (Sum.inl w) i) *
            ((∏ w : S, (q w : ℝ)) ^ M / ∏ w : S, ∏ i, A (Sum.inr w) i) :=
            mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (by positivity)
        _ = (B : ℝ) ^ (d * M) * (((9 * C₀) ^ (d * M) * (∏ w : S, (q w : ℝ)) ^ M) /
              ∏ v : Place K S, ∏ i, A v i) := by
            rw [h3, hR, ← mul_assoc 9 C₀ (B : ℝ), mul_pow]
            field_simp
        _ ≤ (B : ℝ) ^ (d * M) * 1 := by
            gcongr
            exact (div_le_one hvolpos).2 hvol.le
        _ < (((B + 1) ^ (d * M) : ℕ) : ℝ) := by
            rw [mul_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
            exact pow_lt_pow_left₀ (lt_add_one _) (Nat.cast_nonneg B) hdM
    exact_mod_cast hreal
  -- two points in the same pigeonhole
  obtain ⟨z, z', hne, hzz'⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_eq_finsetCard]
    exact hcount)
  refine ⟨(z : ι → 𝓞 K) - z', sub_ne_zero.2 fun h => hne (Subtype.ext h), ?_⟩
  have hf1 := congrArg Prod.fst hzz'
  have hf2 := congrArg Prod.snd hzz'
  rintro (w | w) i
  · -- an infinite place
    have hcell : c (w, i) (w.embedding (intForm (L (Sum.inl w)) i (z : ι → 𝓞 K) : K)) =
        c (w, i) (w.embedding (intForm (L (Sum.inl w)) i (z' : ι → 𝓞 K) : K)) :=
      congrArg Subtype.val (congrFun hf1 (w, i))
    have hdist := hc (w, i) _ _ hcell
    rw [← map_sub, InfinitePlace.norm_embedding_eq] at hdist
    have hval : (∑ j, (L (Sum.inl w) i j : K) * (((z : ι → 𝓞 K) - z') j : K)) =
        (intForm (L (Sum.inl w)) i (z : ι → 𝓞 K) : K) -
          (intForm (L (Sum.inl w)) i (z' : ι → 𝓞 K) : K) := by
      rw [← coe_intForm, intForm_sub]
      simp
    show w (∑ j, (L (Sum.inl w) i j : K) * (((z : ι → 𝓞 K) - z') j : K)) ^ w.mult ≤ _
    rw [hval, ← hρm (w, i)]
    exact pow_le_pow_left₀ (apply_nonneg w _) hdist _
  · -- a finite place of `S`
    have hcls : (Ideal.Quotient.mk ((w : FinitePlace K).maximalIdeal.asIdeal ^ a (w, i)))
          (intForm (L (Sum.inr w)) i (z : ι → 𝓞 K)) =
        (Ideal.Quotient.mk ((w : FinitePlace K).maximalIdeal.asIdeal ^ a (w, i)))
          (intForm (L (Sum.inr w)) i (z' : ι → 𝓞 K)) := congrFun hf2 (w, i)
    rw [Ideal.Quotient.eq, ← intForm_sub] at hcls
    have hle := apply_le_of_mem_maximalIdeal_pow (w : FinitePlace K) (a (w, i)) hcls
    rw [coe_intForm] at hle
    show (w : FinitePlace K) (∑ j, (L (Sum.inr w) i j : K) * (((z : ι → 𝓞 K) - z') j : K)) ≤ _
    refine hle.trans ?_
    rw [inv_pow]
    exact inv_le_of_inv_le₀ (hA _ _) (ha1 (w, i))

/-- (GN-N2) **Minkowski's first theorem for `S`-integral points** (by the pigeonhole principle):
a box of large volume contains a non-zero `S`-integral point. -/
theorem exists_ne_zero_inBox (L : Place K S → Matrix ι ι ℤ) (_hL : ∀ v, (L v).det ≠ 0) :
    ∃ C₁ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) → C₁ ≤ ∏ v, ∏ i, A v i →
      ∃ x : ι → K, x ≠ 0 ∧ InBox L A 1 x := by
  classical
  obtain ⟨C, -, hmain⟩ := exists_integral_ne_zero_formAbv_le L
  obtain ⟨β, h, hh, hβ, hβw⟩ := exists_isSUnit_apply_eq S
  refine ⟨C + 1, fun A hA hvol => ?_⟩
  -- a power of `β` makes the bounds at the finite places at most `1`
  have hβle : ∀ w : S, (w : FinitePlace K) (β : K) ≤ 2⁻¹ := by
    intro w
    rw [hβw w w.2]
    have hq : (2 : ℝ) ≤ Ideal.absNorm (w : FinitePlace K).maximalIdeal.asIdeal := by
      exact_mod_cast two_le_absNorm_maximalIdeal (w : FinitePlace K)
    calc ((Ideal.absNorm (w : FinitePlace K).maximalIdeal.asIdeal : ℝ)⁻¹) ^ h
        ≤ (2⁻¹ : ℝ) ^ h := pow_le_pow_left₀ (by positivity) (inv_anti₀ two_pos hq) h
      _ ≤ (2⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
      _ = 2⁻¹ := pow_one _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ w : S, ∑ i, A (Sum.inr w) i) one_lt_two
  have hk1 : ∀ (w : S) (i : ι), (w : FinitePlace K) (β : K) ^ k * A (Sum.inr w) i ≤ 1 := by
    intro w i
    have hAle : A (Sum.inr w) i ≤ ∑ w : S, ∑ i, A (Sum.inr w) i :=
      (Finset.single_le_sum (fun i _ => (hA (Sum.inr w) i).le) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun w : S => ∑ i, A (Sum.inr w) i)
          (fun w _ => Finset.sum_nonneg fun i _ => (hA _ i).le) (Finset.mem_univ w))
    calc (w : FinitePlace K) (β : K) ^ k * A (Sum.inr w) i
        ≤ (2⁻¹ : ℝ) ^ k * 2 ^ k :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (hβle w) k) (hAle.trans hk.le)
            (hA _ _).le (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  set b : K := (β : K) ^ k with hb
  have hbunit : IsSUnit K S b := hβ.pow k
  have hb0 : b ≠ 0 := hbunit.1
  set A' : Place K S → ι → ℝ := fun v i => abv v b * A v i with hA'
  have hA'pos : ∀ v i, 0 < A' v i := fun v i => mul_pos (abv_pos hb0) (hA v i)
  have hA'1 : ∀ (w : S) (i : ι), A' (Sum.inr w) i ≤ 1 := by
    intro w i
    show (w : FinitePlace K) b * A (Sum.inr w) i ≤ 1
    rw [hb, map_pow]
    exact hk1 w i
  have hvol' : ∏ v, ∏ i, A' v i = ∏ v, ∏ i, A v i := by
    simp only [hA', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_pow, prod_abv_eq_one hbunit, one_pow, one_mul]
  obtain ⟨y, hy0, hy⟩ := hmain A' hA'pos hA'1 (by rw [hvol']; linarith)
  refine ⟨fun j => b⁻¹ * (y j : K), ?_, ?_, ?_⟩
  · intro hx
    apply hy0
    funext j
    have hj : b⁻¹ * (y j : K) = 0 := congrFun hx j
    have hyj : (y j : K) = 0 := (mul_eq_zero.1 hj).resolve_left (inv_ne_zero hb0)
    exact_mod_cast hyj
  · intro j w hw
    rw [map_mul, map_inv₀, hbunit.2 w hw, inv_one, one_mul]
    exact isSInteger_coe S (y j) w hw
  · intro v i
    have hform : formAbv L v i (fun j => b⁻¹ * (y j : K)) =
        (abv v b)⁻¹ * formAbv L v i (fun j => (y j : K)) := by
      unfold formAbv
      rw [← abv_inv, ← abv_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hform, one_mul]
    calc (abv v b)⁻¹ * formAbv L v i (fun j => (y j : K))
        ≤ (abv v b)⁻¹ * (abv v b * A v i) :=
          mul_le_mul_of_nonneg_left (hy v i) (inv_nonneg.2 (abv_nonneg v b))
      _ = A v i := by rw [← mul_assoc, inv_mul_cancel₀ (abv_pos hb0).ne', one_mul]

end SUnitEquation
