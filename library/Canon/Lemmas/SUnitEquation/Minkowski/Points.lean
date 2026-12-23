import Canon.Lemmas.SUnitEquation.Gauge
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Many integral points of bounded size

The points of `𝓞 K ^ ι` whose coordinates have coefficients between `0` and `B` in an integral
basis are `(B + 1) ^ (d * M)` in number, `d` the degree of `K` and `M` the number of
coordinates, and every integer linear form has absolute value at most a constant times `B` on
them at every infinite place. This is the supply of points for the pigeonhole proof of
Minkowski's first theorem for `S`-integral points.

* `SUnitEquation.exists_finset_integral_points`: the statement.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι]

omit [NumberField K] in
/-- The absolute value of an integer at an infinite place. -/
theorem infinitePlace_apply_intCast (w : InfinitePlace K) (n : ℤ) : w (n : K) = |(n : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

/-- The point of `𝓞 K ^ ι` with given coefficients in the integral basis. -/
noncomputable def integralPoint {B : ℕ}
    (m : ι → Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Fin (B + 1)) : ι → 𝓞 K :=
  fun j => ∑ k, ((m j k : ℕ) : ℤ) • RingOfIntegers.basis K k

omit [Fintype ι] in
/-- Points with different coefficients in the integral basis are different. -/
theorem integralPoint_injective (B : ℕ) :
    Function.Injective (integralPoint (K := K) (ι := ι) (B := B)) := by
  intro m m' h
  funext j k
  have hj := congrFun h j
  have hrepr := congrArg (fun x => (RingOfIntegers.basis K).repr x k) hj
  simp only [integralPoint, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul] at hrepr
  simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hrepr
  exact Fin.ext (by exact_mod_cast hrepr)

/-- **Many integral points of bounded size.** There is a constant `C₀` such that for every `B`
there are at least `(B + 1) ^ (d * M)` points with coordinates in `𝓞 K` on which every form of
the systems at the infinite places has absolute value at most `C₀ * B`. -/
theorem exists_finset_integral_points (L : Place K S → Matrix ι ι ℤ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ B : ℕ, ∃ X : Finset (ι → 𝓞 K),
      (B + 1) ^ (Module.finrank ℚ K * Fintype.card ι) ≤ X.card ∧
      ∀ z ∈ X, ∀ (w : InfinitePlace K) (i : ι),
        w (∑ j, (L (Sum.inl w) i j : K) * (z j : K)) ≤ C₀ * B := by
  classical
  set T : InfinitePlace K → ι → ℝ := fun w i =>
    ∑ j, ∑ k, |(L (Sum.inl w) i j : ℝ)| * w (RingOfIntegers.basis K k : K) with hT
  have hTnn : ∀ w i, 0 ≤ T w i := fun w i =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (abs_nonneg _) (apply_nonneg w _)
  refine ⟨1 + ∑ w, ∑ i, T w i, le_add_of_nonneg_right
    (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => hTnn w i), fun B => ?_⟩
  refine ⟨Finset.univ.image (integralPoint (K := K) (ι := ι) (B := B)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (integralPoint_injective B), Finset.card_univ]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  · intro z hz w i
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
    have hTle : T w i ≤ 1 + ∑ w, ∑ i, T w i := by
      have h1 : T w i ≤ ∑ i, T w i :=
        Finset.single_le_sum (fun i _ => hTnn w i) (Finset.mem_univ i)
      have h2 : ∑ i, T w i ≤ ∑ w, ∑ i, T w i :=
        Finset.single_le_sum (f := fun w => ∑ i, T w i)
          (fun w _ => Finset.sum_nonneg fun i _ => hTnn w i) (Finset.mem_univ w)
      linarith
    have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have hterm : ∀ j, w ((L (Sum.inl w) i j : K) * (integralPoint m j : K)) ≤
        ∑ k, |(L (Sum.inl w) i j : ℝ)| * w (RingOfIntegers.basis K k : K) * B := by
      intro j
      rw [map_mul, infinitePlace_apply_intCast, integralPoint]
      have hcoe : ((∑ k, ((m j k : ℕ) : ℤ) • RingOfIntegers.basis K k : 𝓞 K) : K) =
          ∑ k, (((m j k : ℕ) : ℤ) : K) * (RingOfIntegers.basis K k : K) := by
        push_cast [zsmul_eq_mul]
        rfl
      rw [hcoe]
      calc |(L (Sum.inl w) i j : ℝ)| *
            w (∑ k, (((m j k : ℕ) : ℤ) : K) * (RingOfIntegers.basis K k : K))
          ≤ |(L (Sum.inl w) i j : ℝ)| *
            ∑ k, w ((((m j k : ℕ) : ℤ) : K) * (RingOfIntegers.basis K k : K)) :=
            mul_le_mul_of_nonneg_left (w.1.sum_le _ _) (abs_nonneg _)
        _ = ∑ k, |(L (Sum.inl w) i j : ℝ)| *
              w ((((m j k : ℕ) : ℤ) : K) * (RingOfIntegers.basis K k : K)) := Finset.mul_sum _ _ _
        _ ≤ ∑ k, |(L (Sum.inl w) i j : ℝ)| * w (RingOfIntegers.basis K k : K) * B := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [map_mul, infinitePlace_apply_intCast, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg w _)
            rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast Nat.le_of_lt_succ (m j k).2
    calc w (∑ j, (L (Sum.inl w) i j : K) * (integralPoint m j : K))
        ≤ ∑ j, w ((L (Sum.inl w) i j : K) * (integralPoint m j : K)) := w.1.sum_le _ _
      _ ≤ ∑ j, ∑ k, |(L (Sum.inl w) i j : ℝ)| * w (RingOfIntegers.basis K k : K) * B :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = T w i * B := by
          rw [hT, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ∑ w, ∑ i, T w i) * B := mul_le_mul_of_nonneg_right hTle hB

end SUnitEquation
