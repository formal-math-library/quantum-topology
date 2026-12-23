/-
The level of an affine map to the circle and the middle level of its integral turns.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Middle levels

Let a map to the circle be affine on the faces of a set of weights, with variation under a third on
each, and one at no vertex.  Its turns rounded down at the vertices are a cocycle of values at most
one.  On a face that meets the level one the vertices just above and just below the level form two
fixed classes, and scaling the two parts of a weight to one half each carries the level onto the
middle level of the cocycle, face by face.

## Main results

* `LowDimensionalTopology.Tower.exists_middleLevel`: the cocycle and the homeomorphism of the levels.
-/

open Set Real

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weights in `A` and those off `A` scaled to one half each. -/
def halvedPoint (A : Finset ι) (u : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ A then u i / (2 * ∑ j ∈ A, u j) else u i / (2 * ∑ j ∈ Aᶜ, u j)

section MiddlePoint

variable {A : Finset ι} {u : ι → ℝ}

/-- The two parts of a middle point weigh one half each. -/
theorem sum_halvedPoint (hA : ∑ j ∈ A, u j ≠ 0) (hB : ∑ j ∈ Aᶜ, u j ≠ 0) :
    ∑ i ∈ A, halvedPoint A u i = 1 / 2 ∧ ∑ i ∈ Aᶜ, halvedPoint A u i = 1 / 2 := by
  constructor
  · rw [Finset.sum_congr rfl fun i hi => show halvedPoint A u i = u i / (2 * ∑ j ∈ A, u j) from
      if_pos hi, ← Finset.sum_div]
    field_simp
  · rw [Finset.sum_congr rfl fun i hi => show halvedPoint A u i = u i / (2 * ∑ j ∈ Aᶜ, u j) from
      if_neg (Finset.mem_compl.1 hi), ← Finset.sum_div]
    field_simp

/-- A middle point has the support of the point. -/
theorem halvedPoint_eq_zero_iff (hA : ∑ j ∈ A, u j ≠ 0) (hB : ∑ j ∈ Aᶜ, u j ≠ 0) (i : ι) :
    halvedPoint A u i = 0 ↔ u i = 0 := by
  unfold halvedPoint
  split_ifs <;> simp [hA, hB]

/-- A middle point is in the simplex. -/
theorem halvedPoint_mem (hu : u ∈ stdSimplex ℝ ι) (hA : ∑ j ∈ A, u j ≠ 0)
    (hB : ∑ j ∈ Aᶜ, u j ≠ 0) : halvedPoint A u ∈ stdSimplex ℝ ι := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold halvedPoint
    split_ifs <;> exact div_nonneg (hu.1 i)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => hu.1 j))
  · rw [← Finset.sum_add_sum_compl A, (sum_halvedPoint hA hB).1, (sum_halvedPoint hA hB).2]
    norm_num

end MiddlePoint

/-- Two sums of weights are the sum. -/
theorem sum_add_sum_compl_weight {u : ι → ℝ} (hu : u ∈ stdSimplex ℝ ι) (A : Finset ι) :
    ∑ j ∈ A, u j + ∑ j ∈ Aᶜ, u j = 1 := by
  rw [Finset.sum_add_sum_compl]
  exact hu.2

omit [Fintype ι] [DecidableEq ι] in
/-- A weighted sum of values under a bound is under that bound times the weight. -/
theorem sum_mul_lt_of_lt {u a : ι → ℝ} {r : ℝ} {A : Finset ι} (hu : ∀ i, 0 ≤ u i)
    (hA : ∑ j ∈ A, u j ≠ 0) (ha : ∀ i ∈ A, u i ≠ 0 → a i < r) :
    ∑ i ∈ A, u i * a i < r * ∑ j ∈ A, u j := by
  rw [Finset.mul_sum]
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
  · rcases eq_or_ne (u j) 0 with h | h
    · simp [h]
    · nlinarith [ha j hj h, hu j]
  · nlinarith [ha i hi hne, (hu i).lt_of_ne' hne]

/-- **The middle level.**  A map to the circle, affine on faces with variation under a third and
one at no vertex, has turns `z` of size at most one, and its level one goes onto the middle level
of `z` face by face. -/
theorem exists_middleLevel {S : Set (ι → ℝ)} (hSs : S ⊆ stdSimplex ℝ ι) (hSc : IsClosed S)
    (hface : ∀ u ∈ S, ∀ v ∈ stdSimplex ℝ ι, (∀ i, u i = 0 → v i = 0) → v ∈ S)
    {φ : (ι → ℝ) → Circle} (hφc : ContinuousOn φ S)
    (hlift : ∀ u ∈ S, ∃ c : ι → ℝ, (∀ i j, u i ≠ 0 → u j ≠ 0 → |c i - c j| < 1 / 3) ∧
      ∀ v ∈ stdSimplex ℝ ι, (∀ i, u i = 0 → v i = 0) →
        φ v = Circle.exp (2 * π * ∑ i, v i * c i))
    (hvert : ∀ i, Pi.single i (1 : ℝ) ∈ S → φ (Pi.single i 1) ≠ 1) :
    ∃ (z : ι → ι → ℤ) (θ : ι → ℝ), (∀ i j, |z i j| ≤ 1) ∧ (∀ i, θ i ∈ Ico (0 : ℝ) 1) ∧
      (∀ u ∈ S, ∀ a b c, u a ≠ 0 → u b ≠ 0 → u c ≠ 0 → z a b + z b c = z a c) ∧
      (∀ u ∈ S, ∀ o, u o ≠ 0 → φ u = Circle.exp (2 * π * ∑ v, u v * (z o v + θ v))) ∧
      ∃ e : {u : ι → ℝ | u ∈ S ∧ φ u = 1} ≃ₜ
          {u : ι → ℝ | u ∈ S ∧ ∃ o, u o ≠ 0 ∧ |∑ v, u v * (z o v : ℝ)| = 1 / 2},
        ∀ u i, (e u : ι → ℝ) i = 0 ↔ (u : ι → ℝ) i = 0 := by
  -- the turns of the vertices
  let θ : ι → ℝ := fun i => Int.fract (Complex.arg (φ (Pi.single i 1) : ℂ) / (2 * π))
  have hθI : ∀ i, θ i ∈ Ico (0 : ℝ) 1 := fun i =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hθ : ∀ i, Circle.exp (2 * π * θ i) = φ (Pi.single i 1) := fun i => by
    conv_rhs => rw [← Circle.exp_arg (φ (Pi.single i 1))]
    refine Circle.exp_eq_exp.2 ⟨-⌊Complex.arg (φ (Pi.single i 1) : ℂ) / (2 * π)⌋, ?_⟩
    simp only [θ, Int.fract]
    push_cast
    field_simp
    ring
  let z : ι → ι → ℤ := fun i j => round (θ i - θ j)
  have hzval : ∀ i j (k : ℤ), |θ j + k - θ i| < 1 / 2 → z i j = k := fun i j k h => by
    simp only [z, round_eq, Int.floor_eq_iff]
    constructor <;> linarith [abs_lt.1 h]
  have hz1 : ∀ i j, |z i j| ≤ 1 := fun i j => by
    have h := abs_le.1 (abs_sub_round (θ i - θ j))
    have h1 : (-2 : ℝ) < (z i j : ℝ) := by linarith [h.2, (hθI i).1, (hθI j).2]
    have h2 : (z i j : ℝ) < 2 := by linarith [h.1, (hθI i).2, (hθI j).1]
    have h1' : (-2 : ℤ) < z i j := by exact_mod_cast h1
    have h2' : z i j < 2 := by exact_mod_cast h2
    exact abs_le.2 ⟨by omega, by omega⟩
  -- on a face the turns are lifted by whole numbers
  have hlift' : ∀ u ∈ S, ∃ k : ι → ℤ, (∀ i j, u i ≠ 0 → u j ≠ 0 →
      |(θ i + k i) - (θ j + k j)| < 1 / 3 ∧ z i j = k j - k i) ∧
      (∀ i, u i ≠ 0 → 0 < θ i) ∧
      ∀ v ∈ stdSimplex ℝ ι, (∀ i, u i = 0 → v i = 0) →
        φ v = Circle.exp (2 * π * ∑ i, v i * (θ i + k i)) := by
    intro u hu
    obtain ⟨c, hvar, hc⟩ := hlift u hu
    have hmem : ∀ i, u i ≠ 0 → Pi.single i (1 : ℝ) ∈ S ∧
        Circle.exp (2 * π * c i) = φ (Pi.single i 1) := fun i hi => by
      have hsupp : ∀ j, u j = 0 → (Pi.single i (1 : ℝ) : ι → ℝ) j = 0 := fun j hj =>
        Pi.single_eq_of_ne (fun (e : j = i) => hi (e ▸ hj)) _
      refine ⟨hface u hu _ (single_mem_stdSimplex ℝ i) hsupp, ?_⟩
      rw [hc _ (single_mem_stdSimplex ℝ i) hsupp]
      simp [Pi.single_apply]
    have hk : ∀ i, ∃ k : ℤ, u i ≠ 0 → c i = θ i + k := fun i => by
      by_cases hi : u i = 0
      · exact ⟨0, fun h => absurd hi h⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hmem i hi).2.trans (hθ i).symm)
      exact ⟨m, fun _ => mul_left_cancel₀ hπ (by linarith)⟩
    choose k hk using hk
    have hclose : ∀ i j, u i ≠ 0 → u j ≠ 0 → |(θ i + k i) - (θ j + k j)| < 1 / 3 :=
      fun i j hi hj => by rw [← hk i hi, ← hk j hj]; exact hvar i j hi hj
    refine ⟨k, fun i j hi hj => ⟨hclose i j hi hj, hzval i j _ ?_⟩, fun i hi => ?_,
      fun v hv hs => ?_⟩
    · have h := hclose j i hj hi
      rw [show θ j + ((k j - k i : ℤ) : ℝ) - θ i = θ j + k j - (θ i + k i) by push_cast; ring]
      linarith
    · refine (hθI i).1.lt_of_ne fun h => hvert i (hmem i hi).1 ?_
      rw [← hθ i, ← h, mul_zero, Circle.exp_zero]
    · rw [hc v hv hs]
      refine congrArg (fun r => Circle.exp (2 * π * r)) (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : u i = 0
      · simp [hs i hi]
      · rw [hk i hi]
  have hcoc : ∀ u ∈ S, ∀ a b c, u a ≠ 0 → u b ≠ 0 → u c ≠ 0 → z a b + z b c = z a c :=
    fun u hu a b c ha hb hc => by
      obtain ⟨k, hk, -⟩ := hlift' u hu
      rw [(hk a b ha hb).2, (hk b c hb hc).2, (hk a c ha hc).2]
      ring
  have hformula : ∀ u ∈ S, ∀ o, u o ≠ 0 →
      φ u = Circle.exp (2 * π * ∑ v, u v * (z o v + θ v)) := fun u hu o ho => by
    obtain ⟨k, hk, -, hφ⟩ := hlift' u hu
    rw [hφ u (hSs hu) fun _ h => h, Circle.exp_eq_exp]
    refine ⟨k o, ?_⟩
    have : ∀ v, u v * (θ v + k v) = u v * (z o v + θ v) + k o * u v := fun v => by
      by_cases hv : u v = 0
      · simp [hv]
      · rw [(hk o v ho hv).2]
        push_cast
        ring
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, ← Finset.mul_sum,
      (hSs hu).2]
    ring
  -- the classes above and below
  set A : Finset ι := Finset.univ.filter fun i => θ i < 1 / 2 with hA_def
  have hmemA : ∀ i, i ∈ A ↔ θ i < 1 / 2 := fun i => by simp [hA_def]
  -- a face with two lifts has the classes as its two sides
  have hside : ∀ u ∈ S, ∀ k : ι → ℤ, (∀ i j, u i ≠ 0 → u j ≠ 0 →
      |(θ i + k i) - (θ j + k j)| < 1 / 3) → (∀ i, u i ≠ 0 → 0 < θ i) →
      ∀ a b, u a ≠ 0 → u b ≠ 0 → k b < k a → ∀ i, u i ≠ 0 →
        (i ∈ A → k i = k a) ∧ (i ∉ A → k i = k a - 1) := by
    intro u _ k hk hpos a b ha hb hab i hi
    have hba : (k b : ℝ) + 1 ≤ k a := by exact_mod_cast hab
    have h1 := abs_lt.1 (hk i a hi ha)
    have h2 := abs_lt.1 (hk i b hi hb)
    have h3 := abs_lt.1 (hk a b ha hb)
    constructor <;> intro hiA <;> rw [hmemA] at hiA
    · have e1 : ((k i : ℤ) : ℝ) < ((k a + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [hpos a ha, (hθI b).2, (hθI i).1]
      have e2 : ((k a - 1 : ℤ) : ℝ) < ((k i : ℤ) : ℝ) := by
        push_cast
        linarith [hpos a ha, (hθI b).2]
      have := Int.cast_lt.1 e1
      have := Int.cast_lt.1 e2
      omega
    · push Not at hiA
      have e1 : ((k i : ℤ) : ℝ) < ((k a : ℤ) : ℝ) := by linarith [(hθI b).2, hpos a ha]
      have e2 : ((k a - 2 : ℤ) : ℝ) < ((k i : ℤ) : ℝ) := by
        push_cast
        linarith [hpos a ha, (hθI i).2, (hθI b).2]
      have := Int.cast_lt.1 e1
      have := Int.cast_lt.1 e2
      omega
  let sA : (ι → ℝ) → ℝ := fun u => ∑ j ∈ A, u j
  let sB : (ι → ℝ) → ℝ := fun u => ∑ j ∈ Aᶜ, u j
  have hnn : ∀ u ∈ S, ∀ i, 0 ≤ u i := fun u hu i => (hSs hu).1 i
  -- the lifted sum splits over the classes
  have hsplit : ∀ u ∈ S, ∀ (k : ι → ℤ) (m : ℤ), (∀ i, u i ≠ 0 →
      (i ∈ A → k i = m) ∧ (i ∉ A → k i = m - 1)) → ∑ i, u i * (θ i + k i) =
        m + (∑ i ∈ A, u i * θ i + ∑ i ∈ Aᶜ, u i * (θ i - 1)) := by
    intro u hu k m hk
    have : ∀ i, u i * (θ i + k i) = u i * m + u i * if i ∈ A then θ i else θ i - 1 := fun i => by
      by_cases hi : u i = 0
      · simp [hi]
      split_ifs with h
      · rw [(hk i hi).1 h]; ring
      · rw [(hk i hi).2 h]; push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_mul,
      (hSs hu).2, one_mul, ← Finset.sum_add_sum_compl A]
    congr 2 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · rw [if_pos hi]
    · rw [if_neg (Finset.mem_compl.1 hi)]
  -- a point of the level meets both classes, and lies between them
  have hlevel : ∀ u ∈ S, φ u = 1 → sA u ≠ 0 ∧ sB u ≠ 0 ∧
      ∑ i ∈ A, u i * θ i + ∑ i ∈ Aᶜ, u i * (θ i - 1) = 0 ∧
      ∀ o v, u o ≠ 0 → u v ≠ 0 → o ∈ A → z o v = if v ∈ A then 0 else -1 := by
    intro u hu hu1
    obtain ⟨k, hk, hpos, hφ⟩ := hlift' u hu
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∑ i, u i * (θ i + k i) = m := by
      have he := (hφ u (hSs hu) fun _ h => h).symm.trans hu1
      rw [← Circle.exp_zero, Circle.exp_eq_exp] at he
      obtain ⟨n, hn⟩ := he
      exact ⟨n, mul_left_cancel₀ hπ (by linarith)⟩
    obtain ⟨o, -, ho⟩ : ∃ o ∈ Finset.univ, u o ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero ((hSs hu).2.symm ▸ one_ne_zero)
    -- two lifts differ
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, u a ≠ 0 ∧ u b ≠ 0 ∧ k b < k a := by
      by_contra hall
      push Not at hall
      have heq : ∀ i, u i ≠ 0 → k i = k o := fun i hi =>
        le_antisymm (hall i o hi ho) (hall o i ho hi)
      have hsum : ∑ i, u i * (θ i + k i) = k o + ∑ i, u i * θ i := by
        have : ∀ i, u i * (θ i + k i) = u i * k o + u i * θ i := fun i => by
          by_cases hi : u i = 0
          · simp [hi]
          · rw [heq i hi]; ring
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_mul,
          (hSs hu).2, one_mul]
      have h0 : 0 < ∑ i, u i * θ i := Finset.sum_pos' (fun i _ => mul_nonneg (hnn u hu i)
        (hθI i).1) ⟨o, Finset.mem_univ o, mul_pos ((hnn u hu o).lt_of_ne' ho) (hpos o ho)⟩
      have h1 : ∑ i, u i * θ i < 1 := by
        simpa [(hSs hu).2] using sum_mul_lt_of_lt (a := θ) (A := Finset.univ) (r := 1) (hnn u hu)
          (by rw [(hSs hu).2]; exact one_ne_zero) fun i _ _ => (hθI i).2
      have e1 : (k o : ℤ) < m := Int.cast_lt.1 (by linarith : ((k o : ℤ) : ℝ) < m)
      have e2 : m < k o + 1 :=
        Int.cast_lt.1 (by push_cast; linarith : (m : ℝ) < ((k o + 1 : ℤ) : ℝ))
      omega
    have hsd := hside u hu k (fun i j hi hj => (hk i j hi hj).1) hpos a b ha hb hab
    have haA : a ∈ A := by_contra fun h => by
      have := (hsd a ha).2 h
      omega
    have hbA : b ∉ A := fun h => by
      have := (hsd b hb).1 h
      omega
    have hne : sA u ≠ 0 ∧ sB u ≠ 0 := by
      refine ⟨(Finset.sum_pos' (fun i _ => hnn u hu i) ⟨a, haA, ?_⟩).ne',
        (Finset.sum_pos' (fun i _ => hnn u hu i) ⟨b, Finset.mem_compl.2 hbA, ?_⟩).ne'⟩
      exacts [(hnn u hu a).lt_of_ne' ha, (hnn u hu b).lt_of_ne' hb]
    refine ⟨hne.1, hne.2, ?_, fun o v ho hv hoA => ?_⟩
    swap
    · rw [(hk o v ho hv).2, (hsd o ho).1 hoA]
      split_ifs with h
      · rw [(hsd v hv).1 h]; ring
      · rw [(hsd v hv).2 h]; ring
    have hsum := hsplit u hu k (k a) hsd
    set P := ∑ i ∈ A, u i * θ i + ∑ i ∈ Aᶜ, u i * (θ i - 1)
    have hone := sum_add_sum_compl_weight (hSs hu) A
    have hA0 : 0 ≤ sA u := Finset.sum_nonneg fun i _ => hnn u hu i
    have hB0 : 0 ≤ sB u := Finset.sum_nonneg fun i _ => hnn u hu i
    have h1 : ∑ i ∈ A, u i * θ i < 1 / 2 * sA u :=
      sum_mul_lt_of_lt (hnn u hu) hne.1 fun i hi _ => (hmemA i).1 hi
    have h2 : ∑ i ∈ Aᶜ, u i * (θ i - 1) < 0 * sB u :=
      sum_mul_lt_of_lt (hnn u hu) hne.2 fun i _ _ => sub_neg.2 (hθI i).2
    have h3 : 0 ≤ ∑ i ∈ A, u i * θ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hnn u hu i) (hθI i).1
    have h4 : -(1 * sB u) ≤ ∑ i ∈ Aᶜ, u i * (θ i - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hnn u hu i, (hθI i).1]
    have hlo : -1 < P := by
      have : 0 < sA u := hA0.lt_of_ne' hne.1
      linarith
    have hhi : P < 1 := by linarith
    have e1 : k a - 1 < m := Int.cast_lt.1 (by push_cast; linarith :
      ((k a - 1 : ℤ) : ℝ) < (m : ℝ))
    have e2 : m < k a + 1 := Int.cast_lt.1 (by push_cast; linarith :
      (m : ℝ) < ((k a + 1 : ℤ) : ℝ))
    obtain rfl : m = k a := by omega
    linarith
  -- the middle level is met in both classes, in halves
  have hmiddle : ∀ u ∈ S, ∀ o, u o ≠ 0 → |∑ v, u v * (z o v : ℝ)| = 1 / 2 →
      sA u = 1 / 2 ∧ sB u = 1 / 2 ∧ ∃ (k : ι → ℤ) (m : ℤ),
        (∀ v ∈ stdSimplex ℝ ι, (∀ i, u i = 0 → v i = 0) →
          φ v = Circle.exp (2 * π * ∑ i, v i * (θ i + k i))) ∧
        (∀ i, u i ≠ 0 → (i ∈ A → k i = m) ∧ (i ∉ A → k i = m - 1)) ∧
        ∀ i, u i ≠ 0 → 0 < θ i := by
    intro u hu o ho hhalf
    obtain ⟨k, hk, hpos, hφ⟩ := hlift' u hu
    have hval : ∀ v, u v * (z o v : ℝ) = u v * ((k v : ℝ) - k o) := fun v => by
      by_cases hv : u v = 0
      · simp [hv]
      · rw [(hk o v ho hv).2]; push_cast; ring
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, u a ≠ 0 ∧ u b ≠ 0 ∧ k b < k a := by
      by_contra hall
      push Not at hall
      have : ∀ v, u v * (z o v : ℝ) = 0 := fun v => by
        by_cases hv : u v = 0
        · simp [hv]
        · rw [hval, le_antisymm (hall v o hv ho) (hall o v ho hv), sub_self, mul_zero]
      rw [Finset.sum_eq_zero fun v _ => this v, abs_zero] at hhalf
      norm_num at hhalf
    have hsd := hside u hu k (fun i j hi hj => (hk i j hi hj).1) hpos a b ha hb hab
    have hone := sum_add_sum_compl_weight (hSs hu) A
    have hsum : ∑ v, u v * (z o v : ℝ) = ((k a : ℝ) - k o) - sB u := by
      have : ∀ v, u v * (z o v : ℝ) =
          u v * ((k a : ℝ) - k o) - if v ∈ A then 0 else u v := fun v => by
        rw [hval]
        by_cases hv : u v = 0
        · simp [hv]
        split_ifs with h
        · rw [(hsd v hv).1 h]; ring
        · rw [(hsd v hv).2 h]; push_cast; ring
      rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (hSs hu).2, one_mul, ← Finset.sum_add_sum_compl A,
        Finset.sum_eq_zero (fun v hv => if_pos hv), zero_add]
      congr 1
      exact Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_compl.1 hv)
    rw [hsum] at hhalf
    have hB : sB u = 1 / 2 := by
      by_cases hoA : o ∈ A
      · rw [(hsd o ho).1 hoA, sub_self, zero_sub, abs_neg,
          abs_of_nonneg (Finset.sum_nonneg fun i _ => hnn u hu i)] at hhalf
        exact hhalf
      · rw [(hsd o ho).2 hoA] at hhalf
        push_cast at hhalf
        have h0 : 0 ≤ sA u := Finset.sum_nonneg fun i _ => hnn u hu i
        rw [abs_of_nonneg (by linarith)] at hhalf
        linarith
    exact ⟨by linarith, hB, k, k a, hφ, hsd, hpos⟩
  -- the map
  have hμ : ∀ u, u ∈ S → φ u = 1 → halvedPoint A u ∈ S ∧
      ∃ o, halvedPoint A u o ≠ 0 ∧ |∑ v, halvedPoint A u v * (z o v : ℝ)| = 1 / 2 := by
    intro u hu hu1
    obtain ⟨hA, hB, -, hz⟩ := hlevel u hu hu1
    obtain ⟨a, haA, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    have hzero := halvedPoint_eq_zero_iff hA hB
    refine ⟨hface u hu _ (halvedPoint_mem (hSs hu) hA hB) fun i hi => (hzero i).2 hi, a,
      fun h => ha ((hzero a).1 h), ?_⟩
    have : ∀ v, halvedPoint A u v * (z a v : ℝ) = if v ∈ A then 0 else -halvedPoint A u v :=
      fun v => by
        by_cases hv : u v = 0
        · simp [(hzero v).2 hv]
        rw [hz a v ha hv haA]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.sum_add_sum_compl A,
      Finset.sum_eq_zero (fun v hv => if_pos hv), zero_add,
      Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_compl.1 hv), Finset.sum_neg_distrib,
      (sum_halvedPoint hA hB).2, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  let L : Set (ι → ℝ) := {u | u ∈ S ∧ φ u = 1}
  let R : Set (ι → ℝ) := {u | u ∈ S ∧ ∃ o, u o ≠ 0 ∧ |∑ v, u v * (z o v : ℝ)| = 1 / 2}
  have : CompactSpace L := isCompact_iff_compactSpace.1
    ((isCompact_stdSimplex ℝ ι).of_isClosed_subset
      (hφc.preimage_isClosed_of_isClosed hSc isClosed_singleton) fun u hu => hSs hu.1)
  let μ : L → R := fun u => ⟨halvedPoint A u.1, hμ u.1 u.2.1 u.2.2⟩
  have hμc : Continuous μ := Continuous.subtype_mk (continuous_pi fun i => by
    unfold halvedPoint
    split_ifs
    · exact Continuous.div ((continuous_apply i).comp continuous_subtype_val)
        (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (continuous_apply j).comp continuous_subtype_val)) fun u =>
        mul_ne_zero two_ne_zero (hlevel u.1 u.2.1 u.2.2).1
    · exact Continuous.div ((continuous_apply i).comp continuous_subtype_val)
        (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (continuous_apply j).comp continuous_subtype_val)) fun u =>
        mul_ne_zero two_ne_zero (hlevel u.1 u.2.1 u.2.2).2.1) _
  -- one point of the level over a middle point
  have hinj : Function.Injective μ := by
    rintro ⟨u, hu, hu1⟩ ⟨w, hw, hw1⟩ he
    obtain ⟨hA, hB, hP, -⟩ := hlevel u hu hu1
    obtain ⟨hA', hB', hP', -⟩ := hlevel w hw hw1
    have he' : ∀ i, halvedPoint A u i = halvedPoint A w i :=
      fun i => congrFun (congrArg Subtype.val he) i
    have hnu : ∀ i ∈ A, w i = sA w / sA u * u i := fun i hi => by
      have := he' i
      simp only [halvedPoint, if_pos hi] at this
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hA) (mul_ne_zero two_ne_zero hA')] at this
      show w i = sA w / sA u * u i
      rw [div_mul_eq_mul_div, eq_div_iff hA]
      linear_combination -(1 / 2 : ℝ) * this
    have hnu' : ∀ i ∈ Aᶜ, w i = sB w / sB u * u i := fun i hi => by
      have := he' i
      simp only [halvedPoint, if_neg (Finset.mem_compl.1 hi)] at this
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hB) (mul_ne_zero two_ne_zero hB')] at this
      show w i = sB w / sB u * u i
      rw [div_mul_eq_mul_div, eq_div_iff hB]
      linear_combination -(1 / 2 : ℝ) * this
    set a := ∑ i ∈ A, u i * θ i
    set b := ∑ i ∈ Aᶜ, u i * (θ i - 1)
    have ha' : ∑ i ∈ A, w i * θ i = sA w / sA u * a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [hnu i hi]; ring
    have hb' : ∑ i ∈ Aᶜ, w i * (θ i - 1) = sB w / sB u * b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [hnu' i hi]; ring
    have hapos : 0 < a := by
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
      refine Finset.sum_pos' (fun j _ => mul_nonneg (hnn u hu j) (hθI j).1) ⟨i, hi, ?_⟩
      obtain ⟨k, -, hpos, -⟩ := hlift' u hu
      exact mul_pos ((hnn u hu i).lt_of_ne' hne) (hpos i hne)
    have h1 := sum_add_sum_compl_weight (hSs hu) A
    have h2 := sum_add_sum_compl_weight (hSs hw) A
    rw [ha', hb'] at hP'
    have heq : sA w / sA u = sB w / sB u := by
      have : (sA w / sA u - sB w / sB u) * a = 0 := by
        linear_combination hP' - sB w / sB u * hP
      linarith [(mul_eq_zero.1 this).resolve_right hapos.ne']
    have hone : sA w / sA u = 1 := by
      have e1 : sA w = sA w / sA u * sA u := (div_mul_cancel₀ _ hA).symm
      have e2 : sB w = sA w / sA u * sB u := by rw [heq, div_mul_cancel₀ _ hB]
      have h1' : sA u + sB u = 1 := h1
      have h2' : sA w + sB w = 1 := h2
      linear_combination h2' - e1 - e2 - sA w / sA u * h1'
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ A
    · have := hnu i hi
      rw [hone, one_mul] at this
      exact this.symm
    · have := hnu' i (Finset.mem_compl.2 hi)
      rw [← heq, hone, one_mul] at this
      exact this.symm
  -- every middle point is reached
  have hsurj : Function.Surjective μ := by
    rintro ⟨v, hv, o, ho, hhalf⟩
    obtain ⟨hA, hB, k, m, hφ, hk, hpos⟩ := hmiddle v hv o ho hhalf
    have hA' : ∑ j ∈ A, v j = 1 / 2 := hA
    have hB' : ∑ j ∈ Aᶜ, v j = 1 / 2 := hB
    set a := ∑ i ∈ A, v i * θ i
    set b := ∑ i ∈ Aᶜ, v i * (θ i - 1)
    have ha : 0 < a := by
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ j ∈ A, v j ≠ 0 by rw [hA']; norm_num)
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hnn v hv j) (hθI j).1)
        ⟨i, hi, mul_pos ((hnn v hv i).lt_of_ne' hne) (hpos i hne)⟩
    have hb : b < 0 := by
      simpa using sum_mul_lt_of_lt (a := fun i => θ i - 1) (r := 0) (hnn v hv)
        (show ∑ j ∈ Aᶜ, v j ≠ 0 by rw [hB']; norm_num) fun i _ _ => sub_neg.2 (hθI i).2
    -- scale the classes so that the sum is on the level
    set p := 2 * (-b) / (a - b)
    set q := 2 * a / (a - b)
    have hab : 0 < a - b := by linarith
    have hp : 0 < p := div_pos (by linarith) hab
    have hq : 0 < q := div_pos (by linarith) hab
    let u : ι → ℝ := fun i => if i ∈ A then p * v i else q * v i
    have huA : ∑ j ∈ A, u j = p / 2 := by
      rw [Finset.sum_congr rfl fun i hi => show u i = p * v i from if_pos hi, ← Finset.mul_sum,
        hA']
      ring
    have huB : ∑ j ∈ Aᶜ, u j = q / 2 := by
      rw [Finset.sum_congr rfl fun i hi => show u i = q * v i from
        if_neg (Finset.mem_compl.1 hi), ← Finset.mul_sum, hB']
      ring
    have hpq : p / 2 + q / 2 = 1 := by
      simp only [p, q]
      field_simp
      ring
    have hsupp : ∀ i, u i = 0 ↔ v i = 0 := fun i => by
      simp only [u]
      split_ifs <;> simp [hp.ne', hq.ne']
    have hus : u ∈ stdSimplex ℝ ι := by
      refine ⟨fun i => ?_, ?_⟩
      · simp only [u]
        split_ifs <;> nlinarith [hnn v hv i]
      · rw [← Finset.sum_add_sum_compl A, huA, huB, hpq]
    have huS : u ∈ S := hface v hv u hus fun i hi => (hsupp i).2 hi
    have hu1 : φ u = 1 := by
      rw [hφ u hus fun i hi => (hsupp i).2 hi,
        hsplit u huS k m fun i hi => hk i fun h => hi ((hsupp i).2 h),
        show ∑ i ∈ A, u i * θ i = p * a by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by simp only [u, if_pos hi]; ring,
        show ∑ i ∈ Aᶜ, u i * (θ i - 1) = q * b by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by
            simp only [u, if_neg (Finset.mem_compl.1 hi)]; ring,
        show p * a + q * b = 0 by simp only [p, q]; field_simp; ring, add_zero,
        ← Circle.exp_zero, Circle.exp_eq_exp]
      exact ⟨m, by ring⟩
    refine ⟨⟨u, huS, hu1⟩, Subtype.ext (funext fun i => ?_)⟩
    show halvedPoint A u i = v i
    unfold halvedPoint
    split_ifs with hi
    · rw [huA, show u i = p * v i from if_pos hi]
      field_simp
    · rw [huB, show u i = q * v i from if_neg hi]
      field_simp
  refine ⟨z, θ, hz1, hθI, hcoc, hformula,
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective μ ⟨hinj, hsurj⟩) hμc,
    fun u i => ?_⟩
  exact halvedPoint_eq_zero_iff (hlevel u.1 u.2.1 u.2.2).1 (hlevel u.1 u.2.1 u.2.2).2.1 i

end LowDimensionalTopology.Tower
