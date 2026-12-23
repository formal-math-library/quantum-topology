import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Lemmas.Knot.Dilation
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy

/-!
# Symmetries of torus links

Half a turn about the first axis carries `T(p, q)` to `T(-p, -q)`, and so does reversal of all
components, up to their order. In particular torus links are invertible. The `(0, 1)` torus knot
is a round circle.
-/

noncomputable section

open scoped ContDiff
open Real

namespace Canon

/-- The rotation of space about the first axis, through `α` at time one. -/
def rotationIsotopy (α : ℝ) : AmbientIsotopy := AmbientIsotopy.twist 0 (fun _ => α) contDiff_const

lemma rotationIsotopy_one (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (rotationIsotopy α).toFun 1 p = rotateFirstAxis α p := by
  simp [rotationIsotopy, AmbientIsotopy.twist, twistMap]

lemma rotateFirstAxis_pi_torusPoint (θ φ : ℝ) :
    rotateFirstAxis π (torusPoint θ φ) = torusPoint (-θ) (-φ) := by
  ext j
  fin_cases j <;> simp [rotateFirstAxis, torusPoint]

namespace Link

/-- Half a turn about the first axis carries `T(p, q)` to `T(-p, -q)`. -/
theorem torusLink_isIsotopic_neg (p q : ℤ) :
    (torusLink p q).IsIsotopic (torusLink (-p) (-q)) := by
  have hd : Int.gcd (-p) (-q) = Int.gcd p q := by rw [Int.gcd_neg, Int.neg_gcd]
  refine ⟨finCongr hd.symm, rotationIsotopy π, fun _ => .id, fun i t => ?_⟩
  change (rotationIsotopy π).toFun 1 (torusCurve p q i t) = torusCurve (-p) (-q) i t
  simp only [rotationIsotopy_one, torusCurve, hd,
    Int.neg_ediv_of_dvd (Int.gcd_dvd_left p q), Int.neg_ediv_of_dvd (Int.gcd_dvd_right p q),
    Int.cast_neg, neg_sq]
  generalize ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) = a
  generalize ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) = b
  generalize ((i : ℕ) : ℝ) / ((Int.gcd p q : ℝ) * (a ^ 2 + b ^ 2)) = s
  rw [show 2 * π * -a * t + -(2 * π * -b * s) = -(2 * π * a * t + -(2 * π * b * s)) by ring,
    show 2 * π * -b * t + 2 * π * -a * s = -(2 * π * b * t + 2 * π * a * s) by ring]
  exact rotateFirstAxis_pi_torusPoint _ _

/-- The components of `T(-p, -q)` are those of `T(p, q)` run backwards, in the opposite order. -/
theorem torusLink_reverse_isIsotopic (p q : ℤ) :
    (torusLink p q).reverse.IsIsotopic (torusLink (-p) (-q)) := by
  rcases eq_or_ne (Int.gcd p q) 0 with h0 | hne
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
    exact ⟨finCongr rfl, .refl, fun _ => .id, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  have : NeZero (Int.gcd p q) := ⟨hne⟩
  have hd : Int.gcd (-p) (-q) = Int.gcd p q := by rw [Int.gcd_neg, Int.neg_gcd]
  obtain ⟨x, y, hxy⟩ := bezout_div_gcd hne
  have hN := div_gcd_ne_zero hne
  set a : ℤ := p / (Int.gcd p q : ℤ) with ha
  set b : ℤ := q / (Int.gcd p q : ℤ) with hb
  let j : Fin (Int.gcd p q) → ℤ := fun i => if (i : ℕ) = 0 then 0 else 1
  have hj : ∀ i : Fin (Int.gcd p q), ((-i : Fin _) : ℕ) + ((i : ℕ) : ℤ) = Int.gcd p q * j i := by
    intro i
    rw [Fin.val_neg]
    by_cases hi : i = 0
    · subst hi
      simp [j]
    · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
      simp only [if_neg hi, j, if_neg hi', mul_one]
      have := i.isLt
      omega
  let c : Fin (Int.gcd p q) → ℝ := fun i =>
    -(((a * (j i * y) + b * -(j i * x) : ℤ) : ℝ)) / ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
  refine ⟨(Equiv.neg (Fin (Int.gcd p q))).trans (finCongr hd.symm), .refl,
    fun i => CircleReparam.shift (c i), ?_⟩
  show ∀ (i : Fin (Int.gcd p q)) (t : ℝ),
    torusCurve p q i (-t) = torusCurve (-p) (-q) ((-i : Fin _) : ℕ) (t + c i)
  intro i t
  have hk : (((-i : Fin _) : ℕ) : ℝ) + (i : ℕ) = Int.gcd p q * (j i : ℝ) := by
    exact_mod_cast hj i
  have hdR : (Int.gcd p q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne
  have hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≠ 0 := by
    rcases hN with h | h
    · exact ne_of_gt (by have := pow_two_pos_of_ne_zero h; positivity)
    · exact ne_of_gt (by have := pow_two_pos_of_ne_zero h; positivity)
  have hxyR : (x : ℝ) * a + y * b = 1 := by exact_mod_cast hxy
  simp only [torusCurve, hd, Int.neg_ediv_of_dvd (Int.gcd_dvd_left p q),
    Int.neg_ediv_of_dvd (Int.gcd_dvd_right p q), Int.cast_neg, neg_sq, ← ha, ← hb]
  refine torusPoint_eq_iff.2 ⟨?_, ?_⟩
  · refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-(j i * y), ?_⟩
    simp only [c]
    push_cast
    field_simp
    linear_combination -(b : ℝ) * hk + (b : ℝ) * (Int.gcd p q : ℝ) * (j i : ℝ) * hxyR
  · refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨j i * x, ?_⟩
    simp only [c]
    push_cast
    field_simp
    linear_combination (a : ℝ) * hk - (a : ℝ) * (Int.gcd p q : ℝ) * (j i : ℝ) * hxyR

/-- Every torus link is isotopic to itself with all components reversed. -/
theorem torusLink_isIsotopic_reverse (p q : ℤ) :
    (torusLink p q).IsIsotopic (torusLink p q).reverse :=
  (torusLink_isIsotopic_neg p q).trans (torusLink_reverse_isIsotopic p q).symm

/-- The core direction of the standard torus gives an unknot. -/
theorem torusLink_one_zero_isUnknot : (torusLink 1 0).IsUnknot := by
  refine IsIsotopic.isIsotopicUnoriented (IsIsotopic.symm ⟨finCongr (show 1 = Int.gcd 1 0 by decide),
    dilationIsotopy (Real.log 3), fun _ => .id, ?_⟩)
  show ∀ (i : Fin 1) (t : ℝ), Real.exp (1 * Real.log 3) • unitCircleAt ((i : ℕ) : ℝ) t =
    torusCurve 1 0 (i : ℕ) t
  intro i t
  have hd : Int.gcd 1 0 = 1 := by decide
  have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.isLt
  rw [one_mul, Real.exp_log (by norm_num)]
  ext k
  fin_cases k <;> simp [unitCircleAt, torusCurve, torusPoint, hd] <;> norm_num

/-- The meridian circle of the standard torus is an unknot. -/
theorem torusLink_zero_one_isUnknot : (torusLink 0 1).IsUnknot := by
  have hd : Int.gcd 0 1 = 1 := by decide
  let M : Link :=
    { numComponents := 1
      curve := fun _ t => !₂[Real.cos (2 * π * t), 0, -Real.sin (2 * π * t)]
      smooth := fun _ => contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
      periodic := fun _ t => by simp [mul_add]
      deriv_ne_zero := fun i t => by
        have he : (fun u => !₂[Real.cos (2 * π * u), 0, -Real.sin (2 * π * u)]) =
            fun u => torusPoint (0 * u + 0) (2 * π * u + 0) - EuclideanSpace.single 0 2 := by
          funext u
          ext j
          fin_cases j <;> simp [torusPoint]
        show deriv (fun u => !₂[Real.cos (2 * π * u), 0, -Real.sin (2 * π * u)]) t ≠ 0
        rw [he, deriv_sub_const]
        exact deriv_torusPoint_line_ne_zero (Or.inr (by positivity)) 0 0 t
      eq_imp := fun i j s t h => by
        refine ⟨Subsingleton.elim i j, ?_⟩
        have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
        have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
        simp at h0 h2
        obtain ⟨k, hk⟩ :=
          Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0.symm h2.symm)
        exact ⟨k, by
          have : 2 * π * (t - s) = 2 * π * (k : ℝ) := by linear_combination hk
          linarith [mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) this]⟩ }
  have h1 : (torusLink 0 1).IsIsotopic M := by
    refine ⟨finCongr hd, AmbientIsotopy.translation (EuclideanSpace.single 0 (-2)), fun _ => .id, ?_⟩
    show ∀ (i : Fin (Int.gcd 0 1)) (t : ℝ), _ + (1 : ℝ) • _ =
      !₂[Real.cos (2 * π * t), 0, -Real.sin (2 * π * t)]
    intro i t
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_eq i.isLt hd)
    show torusCurve 0 1 i t + _ = _
    ext j
    fin_cases j <;> simp [torusCurve, torusPoint, hd, hi]
  have h2 : M.IsIsotopic (unlink 1) := by
    refine ⟨finCongr rfl, rotationIsotopy (π / 2), fun _ => .id, fun i t => ?_⟩
    show (rotationIsotopy (π / 2)).toFun 1 !₂[Real.cos (2 * π * t), 0, -Real.sin (2 * π * t)] =
      unitCircleAt ((i : ℕ) : ℝ) t
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.isLt
    rw [rotationIsotopy_one, hi]
    ext j
    fin_cases j <;> simp [rotateFirstAxis, unitCircleAt]
  exact (h1.trans h2).isIsotopicUnoriented

end Link

end Canon

end
