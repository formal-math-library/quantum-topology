/-
The brackets of a surgery presentation of a banded link at level three.
-/
import Canon.WRT.LinkTrace
import Canon.Lemmas.Checks.BracketQuarterTurn
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.WRT.TracePresentation

/-!
# Surgery presentations at level three

At a root `A` of the twelfth cyclotomic polynomial, `A = u A₁` with `u = A ^ 3`, `u ^ 2 = -1`, and
`A₁ = A ^ (-2)`, where a circle has the value `1` and the bracket of every diagram is `1`.  So the
bracket of a framed link at `A` only depends on its linking matrix, and the brackets of a surgery
presentation are Gauss sums of this matrix.

## Main results

* `WRT.SphereTrace.multiBracketAt_eq_prod_eval_one`: the brackets at `A₁`.
* `WRT.SphereTrace.traceBracket_three`: the numerator and the denominator of the normalised trace at
  level three.
-/

open scoped Manifold ContDiff Matrix
open Metric Polynomial Finset Diagram LinkPoly

namespace WRT.SphereTrace

variable {R : Type*} [CommRing R]

/-- At a root of `X ^ 2 - X + 1` the Kauffman state sum of every diagram is `1`. -/
theorem bracketAt_eq_one {A : Rˣ} (hA : (A : R) ^ 2 - A + 1 = 0) (E : PD) : bracketAt A E = 1 := by
  have hi : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have h1 : ((A⁻¹ : Rˣ) : R) = 1 - A := by linear_combination ((A⁻¹ : Rˣ) : R) * hA + (1 - A) * hi
  have hδ : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [h1]
    linear_combination (-2) * hA
  have h2 : ∀ s : E.State, (A : R) ^ (univ.filter fun c => s c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ E.numCircles s =
      ∏ c, if s c = true then ((A⁻¹ : Rˣ) : R) else A := fun s => by
    rw [hδ, one_pow, mul_one, prod_ite, prod_const, prod_const, mul_comm]
    simp
  unfold bracketAt
  rw [sum_congr rfl fun s _ => h2 s]
  have h3 := Finset.prod_univ_sum (fun _ : E.Crossing => (univ : Finset Bool))
    fun _ b => if b = true then ((A⁻¹ : Rˣ) : R) else A
  rw [Fintype.piFinset_univ] at h3
  refine h3.symm.trans (prod_eq_one fun c _ => ?_)
  simp [h1]

/-- At a root of `X ^ 2 - X + 1` the bracket of a diagram with colours on its components is the
product of the values of the colours at `1`. -/
theorem multiBracketAt_eq_prod_eval_one {A : Rˣ} (hA : (A : R) ^ 2 - A + 1 = 0) (D : PD)
    (p : D.Component → R[X]) : multiBracketAt A D p = ∏ i, (p i).eval 1 := by
  unfold multiBracketAt
  simp only [bracketAt_eq_one hA, mul_one]
  rw [← Finset.prod_univ_sum]
  exact prod_congr rfl fun i _ => by simp [eval_eq_sum, Polynomial.sum]

/-- The bracket of a diagram at level three, the components that are drawn carrying the usual
colour: a sign times a power of the factor of a full twist. -/
theorem multiBracketAt_chebyshevS_three {A : Rˣ} (hA : (A : R) ^ 4 - A ^ 2 + 1 = 0) (D : PD)
    (o : D.Orientation) {j : D.Component → ℕ} (hj : ∀ i, j i < 2) :
    multiBracketAt A D (fun i => Chebyshev.S R (j i)) =
      (((-1) ^ ∑ i, j i) * twistFactor A 1 ^ ((fun i => (j i : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ
        fun i => (j i : ℤ)) : Rˣ) := by
  have hu : (A ^ 3) ^ 2 = -1 := Units.ext <| by
    push_cast
    linear_combination ((A : R) ^ 2 + 1) * hA
  have hA' : (((A ^ 2)⁻¹ : Rˣ) : R) ^ 2 - ((A ^ 2)⁻¹ : Rˣ) + 1 = 0 := by
    have hi : (A : R) ^ 2 * (((A ^ 2)⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
    linear_combination (((A ^ 2)⁻¹ : Rˣ) : R) ^ 2 * hA +
      ((((A ^ 2)⁻¹ : Rˣ) : R) - (A : R) ^ 2 * (((A ^ 2)⁻¹ : Rˣ) : R) - 1) * hi
  have hm : A ^ 3 * (A ^ 2)⁻¹ = A := by
    rw [pow_succ' A 2, mul_inv_cancel_right]
  have ht : (A ^ 3)⁻¹ = twistFactor A 1 := inv_eq_of_mul_eq_one_right <| Units.ext <| by
    rw [Units.val_mul, coe_twistFactor_one]
    push_cast
    linear_combination (-(A : R) ^ 2 - 1) * hA
  have h := Checks.QuarterTurn.multiBracketAt_chebyshevS_mul (A := (A ^ 2)⁻¹) D o hu j
  rw [hm, multiBracketAt_eq_prod_eval_one hA', prod_eq_one fun i _ => ?_, mul_one, zpow_neg,
    ← inv_zpow, ht] at h
  · exact h
  · have := hj i
    interval_cases hji : j i <;> simp

/-- **The brackets of a surgery presentation at level three** are Gauss sums of the linking matrix
`B` of the presentation: the surgered components run through the colours `1` and `2`, and the
others carry the colour `b + 1`, which is `1` or `2`. -/
theorem traceBracket_three {A : Rˣ} (hA : (A : R) ^ 4 - A ^ 2 + 1 = 0) (D : PD) (o : D.Orientation)
    {n k : ℕ} {lab : D.Component → Fin (n + k)} (hlab : Function.Bijective lab)
    (f : Fin (n + k) → ℤ) {B : Matrix (Fin (n + k)) (Fin (n + k)) ℤ}
    (hB : ∀ s t, framedLinkingMatrix D o (fun s => f (lab s)) s t = B (lab s) (lab t))
    {b : ℕ} (hb : b < 2) :
    traceBracket A 3 D o lab f (fun _ => b + 1) = (-1) ^ (k * b) *
      ∑ y ∈ Fintype.piFinset fun _ : Fin n => range 2,
        ((twistFactor A 1 ^ ((fun i => ((Fin.append y (fun _ => b) i : ℕ) : ℤ)) ⬝ᵥ B *ᵥ
          fun i => ((Fin.append y (fun _ => b) i : ℕ) : ℤ)) : Rˣ) : R) := by
  classical
  let m : D.Component → ℤ := fun s => f (lab s) - D.linking o s s
  let δ : R := -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)
  let α : D.Component → ℕ → R := fun s i => Fin.addCases (motive := fun _ => R)
    (fun _ => (Chebyshev.S R i).eval δ * ((twistFactor A i ^ m s : Rˣ) : R))
    (fun _ => if i = b then ((twistFactor A i ^ m s : Rˣ) : R) else 0) (lab s)
  have hcol : (fun s => Fin.addCases (motive := fun _ => R[X])
      (fun _ => twistedColor A (range (3 - 1)) (f (lab s) - D.linking o s s))
      (fun _ => bandColor A (b + 1) (f (lab s) - D.linking o s s)) (lab s)) =
      fun s => ∑ i ∈ range 2, C (α s i) * Chebyshev.S R i := funext fun s => by
    simp only [α, m]
    generalize lab s = x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp only [Fin.addCases_left]
      rfl
    · simp only [Fin.addCases_right]
      rw [Finset.sum_eq_single_of_mem b (mem_range.2 hb) fun i _ hi => by rw [if_neg hi]; simp,
        if_pos rfl]
      simp [bandColor]
  unfold traceBracket
  rw [hcol, multiBracketAt_sum_C_mul, mul_sum]
  symm
  have hlt : ∀ y ∈ Fintype.piFinset fun _ : Fin n => range 2, ∀ x : Fin (n + k),
      Fin.append y (fun _ => b) x < 2 := fun y hy x => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · rw [Fin.append_left]
      exact mem_range.1 (Fintype.mem_piFinset.1 hy i)
    · rwa [Fin.append_right]
  refine Finset.sum_of_injOn (fun y s => Fin.append y (fun _ => b) (lab s)) ?_ ?_ ?_ ?_
  · intro y _ y' _ h
    funext i
    obtain ⟨s, hs⟩ := hlab.2 (Fin.castAdd k i)
    have := congrFun h s
    simpa only [hs, Fin.append_left] using this
  · exact fun y hy => Fintype.mem_piFinset.2 fun s => mem_range.2 (hlt y hy (lab s))
  · intro j hj hj'
    obtain ⟨s, i, hs, hi⟩ : ∃ (s : D.Component) (i : Fin k), lab s = Fin.natAdd n i ∧ j s ≠ b := by
      by_contra h
      push Not at h
      refine hj' ⟨fun i => j (Function.surjInv hlab.2 (Fin.castAdd k i)),
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hj _, funext fun s => ?_⟩
      obtain ⟨i, hi⟩ | ⟨i, hi⟩ : (∃ i, lab s = Fin.castAdd k i) ∨ ∃ i, lab s = Fin.natAdd n i := by
        generalize lab s = x
        exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) x
      · simp only [hi, Fin.append_left]
        rw [← hi, Function.leftInverse_surjInv hlab s]
      · simp only [hi, Fin.append_right]
        exact (h s i hi).symm
    rw [prod_eq_zero (mem_univ s), zero_mul]
    simp only [α, hs, Fin.addCases_right, if_neg hi]
  · intro y hy
    rw [multiBracketAt_chebyshevS_three hA D o fun s => hlt y hy (lab s)]
    set w : D.Component → ℕ := fun s => Fin.append y (fun _ => b) (lab s) with hw
    let e := Equiv.ofBijective lab hlab
    let τ : Fin (n + k) → R := Fin.append (fun _ => 1) fun _ => (-1) ^ b
    have hw2 : ∀ s, w s < 2 := fun s => hlt y hy (lab s)
    have h1 : (fun i => ((Fin.append y (fun _ => b) i : ℕ) : ℤ)) ⬝ᵥ B *ᵥ
        (fun i => ((Fin.append y (fun _ => b) i : ℕ) : ℤ)) =
          (fun s => (w s : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ (fun s => (w s : ℤ)) +
            ∑ s, (w s : ℤ) * m s := by
      have h : (fun i => ((Fin.append y (fun _ => b) i : ℕ) : ℤ)) ⬝ᵥ B *ᵥ
          (fun i => ((Fin.append y (fun _ => b) i : ℕ) : ℤ)) =
            (fun s => (w s : ℤ)) ⬝ᵥ framedLinkingMatrix D o (fun s => f (lab s)) *ᵥ
              fun s => (w s : ℤ) := by
        refine (e.sum_comp _).symm.trans (sum_congr rfl fun s _ => congrArg (HMul.hMul _) ?_)
        exact (e.sum_comp _).symm.trans (sum_congr rfl fun t _ => congrArg (· * _) (hB s t).symm)
      rw [h, Checks.QuarterTurn.dotProduct_framedLinkingMatrix]
      refine congrArg (HAdd.hAdd _) (sum_congr rfl fun s _ => congrArg (· * _) ?_)
      have := hw2 s
      interval_cases w s <;> rfl
    have hδ : δ = -1 := by
      have hi : (A : R) ^ 2 * (((A ^ 2)⁻¹ : Rˣ) : R) = 1 := by
        rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
      simp only [δ, Units.val_pow_eq_pow_val]
      linear_combination -(((A ^ 2)⁻¹ : Rˣ) : R) * hA + ((A : R) ^ 2 - 1) * hi
    have h2 : ∀ s, α s (w s) * (-1) ^ w s =
        τ (lab s) * ((twistFactor A 1 ^ ((w s : ℤ) * m s) : Rˣ) : R) := fun s => by
      have hs := hw2 s
      simp only [α, τ, hw, m] at hs ⊢
      revert hs
      generalize lab s = x
      refine Fin.addCases (fun i => ?_) (fun i => ?_) x
      · simp only [Fin.addCases_left, Fin.append_left]
        intro hs
        interval_cases y i <;> simp [hδ, twistFactor_zero]
      · simp only [Fin.addCases_right, Fin.append_right]
        intro _
        interval_cases b <;> simp [twistFactor_zero, mul_comm]
    have h3 : ∏ s, τ (lab s) = (-1) ^ (k * b) := by
      refine (e.prod_comp τ).trans ?_
      simp [Fin.prod_univ_add, τ, ← pow_mul, mul_comm]
    have h4 : (∏ s, α s (w s)) * (-1) ^ ∑ s, w s =
        (-1) ^ (k * b) * ((twistFactor A 1 ^ ∑ s, (w s : ℤ) * m s : Rˣ) : R) := by
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, prod_congr rfl fun s _ => h2 s,
        prod_mul_distrib, h3, ← Units.coe_prod]
      refine congrArg (fun u : Rˣ => (-1) ^ (k * b) * (u : R)) ?_
      exact (map_prod (zpowersHom Rˣ (twistFactor A 1))
        (fun s => Multiplicative.ofAdd ((w s : ℤ) * m s)) univ).symm
    rw [h1, add_comm, zpow_add, Units.val_mul, ← mul_assoc, ← h4]
    push_cast
    ring

end WRT.SphereTrace
