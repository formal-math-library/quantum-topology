/-
The sheets of the ends that are given by polynomials.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Cycles
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HolomorphicRoots
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPolynomial

/-!
# The sheets of a polynomial end

Near a closed orbit with a flat tube the ends of a current are given by polynomials. The roots of
these are holomorphic functions on a half-plane, the sheets of the end.

## Main results

* `SeibergWitten.VortexEnd.exists_perm_of_forall`: the monodromy of the sheets.
* `SeibergWitten.VortexSurface.IsPolynomialEnd.exists_holomorphic_sheets`: the sheets.
-/

open Complex EmbeddedContact.Ends Filter Function Polynomial Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexEnd

open VortexLine VortexSurface

/-- **The monodromy** of functions on a half-plane that are permuted by a translation, up to a
phase. -/
theorem exists_perm_of_forall {τ φ S : ℝ} {n : ℕ} {a : Fin n → ℂ → ℂ} (hτ : 0 < τ)
    (ha : ∀ i, ContinuousOn (a i) {b | S < b.re}) (hi : ∀ b : ℂ, S < b.re → Injective (a · b))
    (h : ∀ b : ℂ, S < b.re → ∀ i, ∃ j, a i (b + τ * I) = exp (-(φ * I)) * a j b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i b, S < b.re →
      a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b := by
  let f (i : Fin n) (x : ℝ × ℝ) : ℂ := exp (φ * x.2 * I) * a i (x.1 + τ * x.2 * I)
  have hre (x : ℝ × ℝ) : (x.1 + τ * x.2 * I : ℂ).re = x.1 := by simp
  have hf (i) (x : ℝ × ℝ) : f i (x + (0, 1)) =
      exp (φ * x.2 * I) * (exp (φ * I) * a i (x.1 + τ * x.2 * I + τ * I)) := by
    simp only [f, ← mul_assoc, ← exp_add]
    congr 2 <;> simp <;> ring
  have he : exp (φ * I) * exp (-(φ * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h1 (i) : ContinuousOn (f i) {x | S < x.1} := by
    refine ContinuousOn.mul (by fun_prop) ((ha i).comp (by fun_prop) fun x hx => ?_)
    exact lt_of_lt_of_eq hx (hre x).symm
  obtain ⟨π, hπ⟩ := exists_perm h1 (fun x hx i j hij => hi _ (lt_of_lt_of_eq hx (hre x).symm)
    (mul_left_cancel₀ (exp_ne_zero _) hij)) fun x hx i => by
      obtain ⟨j, hj⟩ := h (x.1 + τ * x.2 * I) (lt_of_lt_of_eq hx (hre x).symm) i
      exact ⟨j, by rw [hf, hj, ← mul_assoc (exp (φ * I)), he, one_mul]⟩
  refine ⟨π, fun i b hb => ?_⟩
  have h2 := hπ 1 (b.re, b.im / τ) i hb
  rw [Nat.cast_one, hf, pow_one] at h2
  have h3 : ((b.re : ℝ) + τ * (b.im / τ : ℝ) * I : ℂ) = b := by
    rw [← ofReal_mul, mul_div_cancel₀ _ hτ.ne', re_add_im]
  have h4 := mul_left_cancel₀ (exp_ne_zero _) h2
  rw [h3] at h4
  rw [← h4, ← mul_assoc, mul_comm (exp _) (exp _), he, one_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m : ι → ℕ} {Z : Set (ℝ × Y)} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {i : ι} {ν : ℝ}

/-- The polynomials of an end after one period. -/
theorem _root_.SeibergWitten.VortexSurface.IsPolynomialEnd.eval_flatPolynomial_add {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) (hc : IsPolynomialEnd he u v T k Z ς c) (b w : ℂ) :
    (flatPolynomial ν ς (c i) (b + (T i).period * I)).eval
      (exp (-((ς * ν * (T i).period : ℝ) * I)) * w) =
        exp (-(m i * (ς * ν * (T i).period : ℝ) * I)) * (flatPolynomial ν ς (c i) b).eval w := by
  have h1 (j s t) : c i j (s, ς * (t + (T i).period)) = c i j (s, ς * t) := by
    rcases hς with rfl | rfl
    · rw [one_mul, one_mul, hc.periodic]
    · rw [← hc.periodic i j s (-1 * (t + _))]
      ring_nf
  simp only [flatPolynomial, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, mul_add,
    mul_pow, ← exp_nat_mul, Finset.mul_sum]
  refine congrArg₂ _ (by ring_nf) (Finset.sum_congr rfl fun j _ => ?_)
  have h2 : exp (-((m i - (j : ℕ)) * ν * (ς * (b.im + (T i).period : ℝ))) * I) *
      exp ((j : ℕ) * -((ς * ν * (T i).period : ℝ) * I)) =
        exp (-(m i * (ς * ν * (T i).period : ℝ) * I)) *
          exp (-((m i - (j : ℕ)) * ν * (ς * b.im)) * I) := by
    rw [← exp_add, ← exp_add]
    push_cast
    ring_nf
  rw [show (b + (T i).period * I : ℂ).re = b.re by simp,
    show (b + (T i).period * I : ℂ).im = b.im + (T i).period by simp, h1]
  linear_combination c i j (b.re, ς * b.im) * w ^ (j : ℕ) * h2

/-- **The sheets of a polynomial end** in a flat tube are holomorphic. -/
theorem _root_.SeibergWitten.VortexSurface.IsPolynomialEnd.exists_holomorphic_sheets
    (hT : (T i).IsAdapted he u v b₀) (hν : ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0)
    (hk : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hc : IsPolynomialEnd he u v T k Z ς c) (hm : ∀ᶠ s in atTop, ∀ t,
      {z | ‖z‖ < (T i).radius / 2 ∧ (ς * s, T i (t, z)) ∈ Z}.ncard + k i = m i) :
    k i ≤ m i ∧ ∃ (S : ℝ) (a : Fin (m i - k i) → ℂ → ℂ),
      (∀ j, DifferentiableOn ℂ (a j) {b | S < b.re}) ∧
      (∃ σ : Equiv.Perm (Fin (m i - k i)), ∀ j b, S < b.re →
        a j (b + (T i).period * I) = exp (-((ς * ν * (T i).period : ℝ) * I)) * a (σ j) b) ∧
      (∀ j, Tendsto (a j) (comap re atTop) (𝓝 0)) ∧
      (∀ b : ℂ, S < b.re → Injective (a · b) ∧ (k i ≠ 0 → ∀ j, a j b ≠ 0) ∧
        flatPolynomial ν ς (c i) b = X ^ k i * ∏ j, (X - C (a j b))) ∧
      ∀ (s t : ℝ) (z : ℂ), S < s → ‖z‖ < (T i).radius / 2 →
        ((ς * s, T i (t, z)) ∈ Z ↔ ∃ j, exp (-(ν * t * I)) * z = a j ⟨s, ς * t⟩) := by
  obtain ⟨S, hd, hS⟩ := hc.exists_eq_prod hT hν hk hς hm
  have hςς (s : ℝ) : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  have hb' (b : ℂ) : (⟨b.re, ς * (ς * b.im)⟩ : ℂ) = b := Complex.ext rfl (hςς _)
  let P : ℂ → ℂ[X] := flatPolynomial ν ς (c i)
  choose! A hA hA0 hPA hAZ using hS
  let B (b : ℂ) : Finset ℂ := A b.re (ς * b.im)
  let Q (b : ℂ) : ℂ[X] := ∏ a ∈ B b, (X - C a)
  have hPQ (b : ℂ) (hb : S < b.re) : P b = X ^ k i * Q b := by
    have h1 := hPA b.re (ς * b.im) hb
    rwa [hb'] at h1
  have hkm : k i ≤ m i := (Nat.le_add_left _ _).trans_eq (hA (S + 1) 0 (lt_add_one S))
  obtain ⟨a, ha, haQ⟩ := exists_holomorphic_roots (U := {b | S < b.re})
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt S) (n := m i - k i) (P := Q)
    (fun j => (hd (j + k i)).congr fun b hb => by
      rw [show (flatPolynomial ν ς (c i) b) = _ from hPQ b hb, coeff_X_pow_mul])
    fun b hb => ⟨B b, Nat.eq_sub_of_add_eq (hA b.re (ς * b.im) hb), rfl⟩
  have hQ0 {b w : ℂ} : (Q b).eval w = 0 ↔ w ∈ B b := by
    simp [Q, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have haB (b : ℂ) (hb : S < b.re) (w : ℂ) : w ∈ B b ↔ ∃ j, a j b = w := by
    rw [← hQ0, (haQ b hb).2, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  have haP (b : ℂ) (hb : S < b.re) (j) : (P b).eval (a j b) = 0 := by
    rw [hPQ b hb, (haQ b hb).2, eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  -- the translation by one period
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (m i - k i)), ∀ j b, S < b.re →
      a j (b + (T i).period * I) = exp (-((ς * ν * (T i).period : ℝ) * I)) * a (π j) b := by
    refine exists_perm_of_forall (T i).period_pos (fun j => (ha j).continuousOn)
      (fun b hb => (haQ b hb).1) fun b hb j => ?_
    set φ : ℝ := ς * ν * (T i).period
    have hbτ : S < (b + (T i).period * I).re := by simpa using hb
    obtain ⟨w, hw⟩ : ∃ w, exp (-(φ * I)) * w = a j (b + (T i).period * I) :=
      ⟨exp (φ * I) * a j (b + (T i).period * I), by
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]⟩
    have h1 := IsPolynomialEnd.eval_flatPolynomial_add (i := i) hς hc (ν := ν) b w
    rw [hw, show (flatPolynomial ν ς (c i) _).eval _ = 0 from haP _ hbτ j, eq_comm, mul_eq_zero,
      or_iff_right (exp_ne_zero _), show flatPolynomial ν ς (c i) b = _ from hPQ b hb, eval_mul,
      eval_pow, eval_X, mul_eq_zero, hQ0, haB b hb] at h1
    refine (h1.resolve_left fun h2 => ?_).imp fun j' hj' => by rw [hj', hw]
    have hk0 : k i ≠ 0 := fun hk0 => by simp [hk0] at h2
    refine hA0 _ _ hbτ hk0 ((haB _ hbτ 0).2 ⟨j, ?_⟩)
    rw [← hw, eq_zero_of_pow_eq_zero h2, mul_zero]
  refine ⟨hkm, S, a, ha, ⟨π, hπ⟩, fun j => ?_, fun b hb => ⟨(haQ b hb).1, fun hk0 j hj => ?_, ?_⟩,
    fun s t z hs hz => ?_⟩
  · refine Metric.tendsto_nhds.2 fun r hr0 => ?_
    filter_upwards [tendsto_comap.eventually (hc.eventually_sum_lt i hr0),
      tendsto_comap.eventually (eventually_gt_atTop S)] with b h1 h2
    rw [dist_zero_right]
    exact norm_lt_of_eval_flatPolynomial hς hr0 (h1 _).2 (haP b h2 j)
  · exact hA0 _ _ hb hk0 ((haB b hb 0).2 ⟨j, hj⟩)
  · rw [← (haQ b hb).2]
    exact hPQ b hb
  · rw [hAZ s t hs z hz, show A s t = B ⟨s, ς * t⟩ by simp only [B, hςς], haB _ hs]
    simp only [eq_comm]

end SeibergWitten.VortexEnd
