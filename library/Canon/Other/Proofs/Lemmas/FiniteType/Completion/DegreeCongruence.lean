import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.LowDegree
import Canon.Other.Proofs.FiniteType.ChordOperations

/-!
# Series that agree below a degree

The series starting in degree `n` form a two-sided ideal, and modulo the next degree a product of
series with constant term one varies linearly with its factors, and one degree further with a
correction by their terms of degree one. Power series in such series, their exponentials and their
logarithms respect the congruence. Maps of strands respect both the constant term and the degree.
-/

noncomputable section

namespace Canon.GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {n : ℕ} {x y x' y' d : gradedCompletion 𝒜}

theorem mul_mem_degreeGE_left (hy : y ∈ degreeGE n) : x * y ∈ degreeGE n := by
  simpa using mul_mem_degreeGE (i := 0) (fun k hk => absurd hk k.not_lt_zero) hy

theorem mul_mem_degreeGE_right (hx : x ∈ degreeGE n) : x * y ∈ degreeGE n := by
  simpa using mul_mem_degreeGE (j := 0) hx fun k hk => absurd hk k.not_lt_zero

theorem mul_sub_mul_mem_degreeGE {x' y' : gradedCompletion 𝒜} (hx : x' - x ∈ degreeGE n)
    (hy : y' - y ∈ degreeGE n) : x' * y' - x * y ∈ degreeGE n := by
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by rw [sub_mul, mul_sub]; abel]
  exact add_mem (mul_mem_degreeGE_right hx) (mul_mem_degreeGE_left hy)

theorem component_mul_of_mem_left (hd : d ∈ degreeGE n) (hy : component 0 y = 1) :
    component n (d * y) = component n d := by
  rw [component_mul, Finset.sum_eq_single (n, 0)]
  · rw [hy, mul_one]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_or_ge i n with h | h
    · rw [hd i h, zero_mul]
    · exact absurd (by simp only [Prod.mk.injEq]; omega) hne
  · simp

theorem component_mul_of_mem_right (hd : d ∈ degreeGE n) (hx : component 0 x = 1) :
    component n (x * d) = component n d := by
  rw [component_mul, Finset.sum_eq_single (0, n)]
  · rw [hx, one_mul]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_or_ge j n with h | h
    · rw [hd j h, mul_zero]
    · exact absurd (by simp only [Prod.mk.injEq]; omega) hne
  · simp

theorem component_mul_sub_mul {x' y' : gradedCompletion 𝒜} (hx : x' - x ∈ degreeGE n)
    (hy : y' - y ∈ degreeGE n) (hx₀ : component 0 x = 1) (hy₀ : component 0 y' = 1) :
    component n (x' * y' - x * y) = component n (x' - x) + component n (y' - y) := by
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by rw [sub_mul, mul_sub]; abel,
    map_add, component_mul_of_mem_left hx hy₀, component_mul_of_mem_right hy hx₀]

theorem component_zero_units_inv (u : (gradedCompletion 𝒜)ˣ)
    (h : component 0 (u : gradedCompletion 𝒜) = 1) :
    component 0 ((u⁻¹ : (gradedCompletion 𝒜)ˣ) : gradedCompletion 𝒜) = 1 := by
  have h' : component 0 ((u : gradedCompletion 𝒜) *
      ((u⁻¹ : (gradedCompletion 𝒜)ˣ) : gradedCompletion 𝒜)) = 1 := by
    rw [Units.mul_inv, component_one, if_pos rfl]
  rw [component_mul] at h'
  simpa [h] using h'

theorem units_inv_sub_inv_mem_degreeGE {u v : (gradedCompletion 𝒜)ˣ}
    (h : (u : gradedCompletion 𝒜) - v ∈ degreeGE n) :
    ((u⁻¹ : (gradedCompletion 𝒜)ˣ) : gradedCompletion 𝒜) - (v⁻¹ : (gradedCompletion 𝒜)ˣ) ∈
      degreeGE n := by
  rw [show ((u⁻¹ : (gradedCompletion 𝒜)ˣ) : gradedCompletion 𝒜) - (v⁻¹ : (gradedCompletion 𝒜)ˣ) =
      (u⁻¹ : (gradedCompletion 𝒜)ˣ) * (-((u : gradedCompletion 𝒜) - v)) *
        (v⁻¹ : (gradedCompletion 𝒜)ˣ) by simp [mul_sub, sub_mul, mul_assoc]]
  exact mul_mem_degreeGE_right (mul_mem_degreeGE_left (neg_mem h))

theorem component_succ_mul_of_mem_left (hd : d ∈ degreeGE n) (hy : component 0 y = 1) :
    component (n + 1) (d * y) = component (n + 1) d + component n d * component 1 y := by
  have e : d * y = (d - GradedCompletion.of n ⟨component n d, component_mem n d⟩) * y +
      GradedCompletion.of n ⟨component n d, component_mem n d⟩ * y := by
    rw [sub_mul, sub_add_cancel]
  have hr : d - GradedCompletion.of n ⟨component n d, component_mem n d⟩ ∈ degreeGE (n + 1) :=
    fun k hk => by
      rw [map_sub, component_of]
      split_ifs with h
      · rw [h, sub_self]
      · rw [hd k (by omega), sub_zero]
  rw [e, map_add, component_mul_of_mem_left hr hy, map_sub, component_of, if_neg (by omega),
    sub_zero, component_mul, Finset.sum_eq_single (n, 1)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [component_of, if_neg, zero_mul]
    dsimp only at hij ⊢
    rintro rfl
    exact hne (Prod.ext rfl (by dsimp only; omega))
  · simp

theorem component_succ_mul_of_mem_right (hd : d ∈ degreeGE n) (hx : component 0 x = 1) :
    component (n + 1) (x * d) = component 1 x * component n d + component (n + 1) d := by
  have e : x * d = x * (d - GradedCompletion.of n ⟨component n d, component_mem n d⟩) +
      x * GradedCompletion.of n ⟨component n d, component_mem n d⟩ := by
    rw [mul_sub, sub_add_cancel]
  have hr : d - GradedCompletion.of n ⟨component n d, component_mem n d⟩ ∈ degreeGE (n + 1) :=
    fun k hk => by
      rw [map_sub, component_of]
      split_ifs with h
      · rw [h, sub_self]
      · rw [hd k (by omega), sub_zero]
  rw [e, map_add, component_mul_of_mem_right hr hx, map_sub, component_of, if_neg (by omega),
    sub_zero, add_comm, component_mul, Finset.sum_eq_single (1, n)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [component_of, if_neg, mul_zero]
    dsimp only at hij ⊢
    rintro rfl
    exact hne (Prod.ext (by dsimp only; omega) rfl)
  · simp [Nat.add_comm]

/-- In the degree after the first one in which the factors differ, the difference of two products
is linear in the differences of the factors, with the terms of degree one of the others. -/
theorem component_succ_mul_sub_mul (hx : x' - x ∈ degreeGE n) (hy : y' - y ∈ degreeGE n)
    (hx₀ : component 0 x = 1) (hy₀ : component 0 y' = 1) :
    component (n + 1) (x' * y' - x * y) =
      component (n + 1) (x' - x) + component n (x' - x) * component 1 y' +
        (component 1 x * component n (y' - y) + component (n + 1) (y' - y)) := by
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by rw [sub_mul, mul_sub]; abel,
    map_add, component_succ_mul_of_mem_left hx hy₀, component_succ_mul_of_mem_right hy hx₀]

theorem pow_sub_pow_mem_degreeGE (h : x - y ∈ degreeGE n) (k : ℕ) :
    x ^ k - y ^ k ∈ degreeGE n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact mul_sub_mul_mem_degreeGE ih h

theorem evalSeries_sub_evalSeries_mem_degreeGE (hx : component 0 x = 0) (hy : component 0 y = 0)
    (h : x - y ∈ degreeGE n) (f : PowerSeries R) :
    evalSeries x hx f - evalSeries y hy f ∈ degreeGE n := fun j hj => by
  rw [map_sub, component_evalSeries, component_evalSeries, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← smul_sub, ← map_sub, pow_sub_pow_mem_degreeGE h k j hj, smul_zero]

variable [Algebra ℚ R]

theorem log_sub_log_mem_degreeGE (hx : component 0 x = 1) (hy : component 0 y = 1)
    (h : x - y ∈ degreeGE n) : log x hx - log y hy ∈ degreeGE n := by
  simp only [log_eq_evalSeries]
  exact evalSeries_sub_evalSeries_mem_degreeGE _ _ (by simpa using h) _

/-- For series without constant and linear terms the exponential is linear in the first two
degrees in which they differ. -/
theorem component_exp_sub_exp (hx : x ∈ degreeGE 2) (hy : y ∈ degreeGE 2)
    (h : x - y ∈ degreeGE n) {j : ℕ} (hj : j ≤ n + 1) :
    component j (exp x (hx 0 two_pos) - exp y (hy 0 two_pos)) = component j (x - y) := by
  have hp : ∀ k, x ^ (k + 2) - y ^ (k + 2) ∈ degreeGE (n + 2) := fun k => by
    rw [show x ^ (k + 2) - y ^ (k + 2) = (x ^ (k + 1) - y ^ (k + 1)) * x + y ^ (k + 1) * (x - y) by
      rw [pow_succ x (k + 1), pow_succ y (k + 1), sub_mul, mul_sub]; abel]
    refine add_mem (mul_mem_degreeGE (pow_sub_pow_mem_degreeGE h _) hx) ?_
    have := mul_mem_degreeGE (mul_mem_degreeGE_left (x := y ^ k) hy) h
    rwa [← pow_succ, add_comm] at this
  simp only [exp, map_sub, component_evalSeries, ← Finset.sum_sub_distrib, ← smul_sub]
  rcases j with _ | j
  · simp [hx 0 two_pos, hy 0 two_pos]
  rw [Finset.sum_eq_single 1]
  · simp
  · rintro (_ | _ | k) _ hk
    · simp
    · exact absurd rfl hk
    · rw [← map_sub (component (j + 1)), hp k _ (by omega), smul_zero]
  · simp

end Canon.GradedCompletion

namespace Canon.FiniteType.ChordSeries

open GradedCompletion

variable {R : Type*} [CommRing R] {m m' n : ℕ}

theorem mem_degreeGE_iff {x : ChordSeries R m} :
    x ∈ degreeGE n ↔ ∀ k < n, component R m k x = 0 := by
  refine ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · rw [component, LinearMap.comp_apply, h k hk, map_zero]
  · rw [← lof_component, h k hk, map_zero]

theorem component_zero_eq_one_iff {x : ChordSeries R m} :
    GradedCompletion.component 0 x = 1 ↔ component R m 0 x = FramedChordSpace.one :=
  ⟨fun h => by
    rw [component, LinearMap.comp_apply, h]
    exact DirectSum.component.lof_self R (M := FramedChordSpace R (Skeleton.strands m)) 0 _,
  fun h => by rw [← lof_component, h]; rfl⟩

theorem extendStrands_mem_degreeGE (ι : Fin m ↪ Fin m') {x : ChordSeries R m}
    (hx : x ∈ degreeGE n) : extendStrands ι x ∈ degreeGE n :=
  mem_degreeGE_iff.2 fun k hk => by
    rw [component_extendStrands, mem_degreeGE_iff.1 hx k hk, map_zero]

theorem pullStrands_mem_degreeGE (f : Fin m' → Fin m) {x : ChordSeries R m}
    (hx : x ∈ degreeGE n) : pullStrands f x ∈ degreeGE n :=
  mem_degreeGE_iff.2 fun k hk => by
    rw [component_pullStrands, mem_degreeGE_iff.1 hx k hk, map_zero]

theorem component_zero_extendStrands (ι : Fin m ↪ Fin m') {x : ChordSeries R m}
    (hx : GradedCompletion.component 0 x = 1) :
    GradedCompletion.component 0 (extendStrands ι x) = 1 := by
  rw [component_zero_eq_one_iff] at hx ⊢
  rw [component_extendStrands, hx, FramedChordSpace.extendStrands_one]

theorem component_zero_pullStrands (f : Fin m' → Fin m) {x : ChordSeries R m}
    (hx : GradedCompletion.component 0 x = 1) :
    GradedCompletion.component 0 (pullStrands f x) = 1 := by
  rw [component_zero_eq_one_iff] at hx ⊢
  rw [component_pullStrands, hx, FramedChordSpace.pullStrands_one]

/-- Without chords there is only the empty diagram, so a series that becomes `1` after pulling
back along a map of strands has constant term one. -/
theorem component_zero_of_pullStrands (f : Fin m' → Fin m) {x : ChordSeries R m}
    (hx : component R m' 0 (pullStrands f x) = FramedChordSpace.one) :
    component R m 0 x = FramedChordSpace.one := by
  obtain ⟨r, hr⟩ : ∃ r : R, component R m 0 x = r • FramedChordSpace.one := by
    induction component R m 0 x using FramedChordSpace.induction_on with
    | diagram D =>
      refine ⟨1, ?_⟩
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      rw [one_smul, FramedChordSpace.one, ChordDiagram.empty]
      exact congrArg _ (congrArg _ (ChordWord.ext (funext fun c =>
        List.eq_nil_iff_forall_not_mem.2 fun a _ => a.elim0)))
    | zero => exact ⟨0, (zero_smul R _).symm⟩
    | add a b ha hb =>
      obtain ⟨⟨r, rfl⟩, s, rfl⟩ := ha, hb
      exact ⟨r + s, (add_smul r s _).symm⟩
    | smul c a ha =>
      obtain ⟨r, rfl⟩ := ha
      exact ⟨c * r, (mul_smul c r _).symm⟩
  rw [component_pullStrands, hr, map_smul, FramedChordSpace.pullStrands_one] at hx
  have h1 := congrArg (FramedChordSpace.lift (R := R) (fun _ => (1 : R)) fun T => by simp) hx
  rw [map_smul, FramedChordSpace.one] at h1
  erw [FramedChordSpace.lift_ofDiagram] at h1
  rw [smul_eq_mul, mul_one] at h1
  rw [hr, h1, one_smul]

end Canon.FiniteType.ChordSeries
