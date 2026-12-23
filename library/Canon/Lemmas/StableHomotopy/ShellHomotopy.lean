import Canon.Lemmas.StableHomotopy.SphereFamilyNull

/-!
# The shell swept by the family of spheres

The null-homotopy of the stabilised universal family of spheres, followed by the cone line, gives
for each point `(p, B, w)` and each time `u` a point of the Thom space of the trivial bundle
`ℝ^{q+(n+1)}`. With `w = a b₀ + w'`, `z = √(1 - |w|²)` and the new vector `e` the vectors lie in
`w' + ℝ b₀ + ℝ e`. Two deformations carry this loop to the suspension in the new coordinate,
`u ↦ (√(1 - s²) w, s)` for `s = 2 u - 1`: the first pushes the part with a negative coefficient
at `b₀` outwards and turns the frame back, the second is linear.

## Main definitions

* `StiefelThom.shellFirst`, `StiefelThom.shellSecond`: the coefficients of the two deformations.
* `StiefelThom.shellMap`: the map on Thom spaces of a family of coefficients.

## Main statements

* `StiefelThom.shellFirst_spec`, `StiefelThom.shellSecond_spec`: both deformations are relative
  to the boundary and well defined on orbits.
-/

open Matrix
open scoped unitInterval

namespace StiefelThom

/-- The coefficients of a point of the shell: the angle of the frame and the coefficients of
`w'`, `b₀` and `e`. -/
abbrev ShellCoeff := ℝ × ℝ × ℝ × ℝ

/-- The square length of the vector with the given coefficients. -/
def shellSq (C : ShellCoeff) (a z : ℝ) : ℝ :=
  C.2.1 ^ 2 * (1 - a ^ 2 - z ^ 2) + C.2.2.1 ^ 2 + C.2.2.2 ^ 2

/-- A family of coefficients that is relative to the boundary and well defined on orbits. -/
def IsShellFamily (F : (I × I) × ℝ × ℝ → ShellCoeff) : Prop :=
  Continuous F ∧ ∀ l u : I, ∀ a z : ℝ, 0 ≤ a → 0 ≤ z → a ^ 2 + z ^ 2 ≤ 1 →
    ((u = 0 ∨ u = 1 ∨ z = 0) → 1 ≤ shellSq (F ((l, u), a, z)) a z) ∧
      (a = 0 → 1 ≤ shellSq (F ((l, u), a, z)) a z ∨
        (F ((l, u), a, z)).1 = 1 ∧ (F ((l, u), a, z)).2.2.1 = 0)

/-- The truncation of a real number to `[0, 1]`. -/
noncomputable def shellTime (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- The time of the turn along the loop. -/
noncomputable def shellAngle (u : ℝ) : ℝ :=
  shellTime (2 - 4 * u)

/-- The coefficient at `b₀` along the loop. -/
noncomputable def shellX (u a z : ℝ) : ℝ :=
  (a - z) * Real.cos (shellAngle u * (Real.pi / 2))

/-- The coefficient at `e` along the loop. -/
noncomputable def shellY (u a z : ℝ) : ℝ :=
  Real.sin (shellAngle u * (Real.pi / 2)) *
      ((1 - shellTime (1 - 4 * u)) * (z - a) - shellTime (1 - 4 * u) * √(a ^ 2 + z ^ 2)) +
    shellTime (2 * u - 1) * √(2 * a * z)

/-- The scale that keeps the moved boundary outside the disc. -/
def shellScale (l : ℝ) : ℝ :=
  1 + 4 * l * (1 - l)

/-- The first deformation: the negative part of the coefficient at `b₀` is moved to `e`. -/
noncomputable def shellFirst (p : (I × I) × ℝ × ℝ) : ShellCoeff :=
  (1 - (1 - (p.1.1 : ℝ)) * (1 - shellAngle p.1.2), shellScale p.1.1,
    shellScale p.1.1 * (shellX p.1.2 p.2.1 p.2.2 + p.1.1 * max (-shellX p.1.2 p.2.1 p.2.2) 0),
    shellScale p.1.1 * (shellY p.1.2 p.2.1 p.2.2 + p.1.1 * max (-shellX p.1.2 p.2.1 p.2.2) 0))

/-- The second deformation: linear to the suspension in the new coordinate. -/
noncomputable def shellSecond (p : (I × I) × ℝ × ℝ) : ShellCoeff :=
  (1, shellScale p.1.1 * ((1 - (p.1.1 : ℝ)) + p.1.1 * √(1 - (2 * (p.1.2 : ℝ) - 1) ^ 2)),
    shellScale p.1.1 * ((1 - (p.1.1 : ℝ)) * max (shellX p.1.2 p.2.1 p.2.2) 0 +
      p.1.1 * (√(1 - (2 * (p.1.2 : ℝ) - 1) ^ 2) * p.2.1)),
    shellScale p.1.1 * ((1 - (p.1.1 : ℝ)) *
        (shellY p.1.2 p.2.1 p.2.2 + max (-shellX p.1.2 p.2.1 p.2.2) 0) +
      p.1.1 * (2 * (p.1.2 : ℝ) - 1)))

section Inequalities

variable {u a z : ℝ}

/-- The truncation lies in `[0, 1]`. -/
theorem shellTime_mem (x : ℝ) : 0 ≤ shellTime x ∧ shellTime x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The truncation is zero on the negative numbers. -/
theorem shellTime_of_nonpos {x : ℝ} (h : x ≤ 0) : shellTime x = 0 := by
  rw [shellTime, min_eq_right (by linarith), max_eq_left h]

/-- The truncation is one from one on. -/
theorem shellTime_of_one_le {x : ℝ} (h : 1 ≤ x) : shellTime x = 1 := by
  rw [shellTime, min_eq_left h, max_eq_right zero_le_one]

/-- Either the frame has not begun to turn back, or the vector is no longer pushed out. -/
theorem shellAngle_eq_one_or (u : ℝ) : shellAngle u = 1 ∨ shellTime (1 - 4 * u) = 0 := by
  rcases le_total u (1 / 4) with h | h
  · exact Or.inl (shellTime_of_one_le (by linarith))
  · exact Or.inr (shellTime_of_nonpos (by linarith))

/-- The quarter turn has cosine and sine that are not negative. -/
theorem shell_cos_sin_nonneg (u : ℝ) :
    0 ≤ Real.cos (shellAngle u * (Real.pi / 2)) ∧
      0 ≤ Real.sin (shellAngle u * (Real.pi / 2)) := by
  obtain ⟨h0, h1⟩ := shellTime_mem (2 - 4 * u)
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩, Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_⟩ <;>
    rw [shellAngle] <;> nlinarith [Real.pi_pos]

/-- At the start the vector points down along `e`. -/
theorem shell_start (a z : ℝ) : shellX 0 a z = 0 ∧ shellY 0 a z = -√(a ^ 2 + z ^ 2) := by
  have h1 : shellAngle 0 = 1 := shellTime_of_one_le (by norm_num)
  constructor
  · simp [shellX, h1, Real.cos_pi_div_two]
  · rw [shellY, h1, shellTime_of_one_le (by norm_num : (1 : ℝ) ≤ 1 - 4 * 0),
      shellTime_of_nonpos (by norm_num : 2 * (0 : ℝ) - 1 ≤ 0)]
    simp

/-- At the end the vector lies on the sphere, above the frame. -/
theorem shell_finish (a z : ℝ) : shellX 1 a z = a - z ∧ shellY 1 a z = √(2 * a * z) := by
  have h1 : shellAngle 1 = 0 := shellTime_of_nonpos (by norm_num)
  constructor
  · simp [shellX, h1]
  · rw [shellY, h1, shellTime_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1)]
    simp

/-- Without a new component the loop stays on the circle below the frame. -/
theorem shell_z_zero (ha : 0 ≤ a) :
    shellX u a 0 = a * Real.cos (shellAngle u * (Real.pi / 2)) ∧
      shellY u a 0 = -(a * Real.sin (shellAngle u * (Real.pi / 2))) := by
  constructor
  · simp [shellX]
  · simp [shellY, Real.sqrt_sq ha]
    ring

/-- Without a coefficient at `b₀` the loop has turned to the negative side above the frame, or
has not begun to turn. -/
theorem shell_a_zero :
    shellAngle u = 1 ∧ shellX u 0 z = 0 ∨
      shellX u 0 z = -(z * Real.cos (shellAngle u * (Real.pi / 2))) ∧
        shellY u 0 z = z * Real.sin (shellAngle u * (Real.pi / 2)) := by
  rcases shellAngle_eq_one_or u with h | h
  · exact Or.inl ⟨h, by simp [shellX, h, Real.cos_pi_div_two]⟩
  · refine Or.inr ⟨by simp [shellX], ?_⟩
    simp [shellY, h]
    ring

/-- The scale squared times the least possible square length is at least one. -/
theorem one_le_shellScale_sq_mul {l t : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (ht : (1 - l) ^ 2 + l ^ 2 ≤ t) : 1 ≤ shellScale l ^ 2 * t := by
  have h0 : 0 ≤ l * (1 - l) := mul_nonneg hl (sub_nonneg.2 hl')
  have hs : 0 ≤ shellScale l ^ 2 := sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hs)
  rw [shellScale]
  nlinarith [mul_nonneg h0 (mul_nonneg h0 h0), sq_nonneg (2 * l - 1)]

/-- Moving a negative coefficient to the other one loses at most half of the square length. -/
theorem one_le_push {l X Y s : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hs : 0 ≤ s)
    (hsum : s + X ^ 2 + Y ^ 2 = 1) (hY : X < 0 → 0 ≤ Y) :
    1 ≤ shellScale l ^ 2 * (s + (X + l * max (-X) 0) ^ 2 + (Y + l * max (-X) 0) ^ 2) := by
  refine one_le_shellScale_sq_mul hl hl' ?_
  have hk : (1 - l) ^ 2 + l ^ 2 ≤ 1 := by nlinarith [mul_nonneg hl (sub_nonneg.2 hl')]
  rcases lt_or_ge X 0 with hX | hX
  · rw [max_eq_left (neg_nonneg.2 hX.le)]
    nlinarith [mul_nonneg (mul_nonneg hl (hY hX)) (neg_nonneg.2 hX.le), sq_nonneg Y,
      mul_le_mul_of_nonneg_right hk hs, mul_le_mul_of_nonneg_right hk (sq_nonneg Y)]
  · rw [max_eq_right (neg_nonpos.2 hX)]
    simp only [mul_zero, add_zero]
    linarith

/-- A segment between two points outside the disc at an angle at most a right one, scaled, stays
outside. -/
theorem one_le_segment {l A B D : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hD : 0 ≤ D) :
    1 ≤ shellScale l ^ 2 * ((1 - l) ^ 2 * A + 2 * (1 - l) * l * D + l ^ 2 * B) := by
  refine one_le_shellScale_sq_mul hl hl' ?_
  nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg (1 - l)),
    mul_le_mul_of_nonneg_left hB (sq_nonneg l),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hl') hl) hD]

end Inequalities

/-- The first deformation is relative to the boundary and well defined on orbits. -/
theorem shellFirst_spec : IsShellFamily shellFirst := by
  refine ⟨?_, fun l u a z ha hz haz => ?_⟩
  · unfold shellFirst shellScale shellX shellY shellAngle shellTime
    fun_prop
  have hs : 0 ≤ 1 - a ^ 2 - z ^ 2 := by linarith
  have key : ∀ {X Y}, shellX u a z = X → shellY u a z = Y →
      (1 - a ^ 2 - z ^ 2) + X ^ 2 + Y ^ 2 = 1 → (X < 0 → 0 ≤ Y) →
      1 ≤ shellSq (shellFirst ((l, u), a, z)) a z := by
    intro X Y hX hY hsum hpos
    have h := one_le_push l.2.1 l.2.2 hs hsum hpos
    simp only [shellSq, shellFirst, hX, hY]
    linarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with rfl | rfl | rfl
    · refine key (shell_start a z).1 (shell_start a z).2 ?_ (fun h => absurd h (lt_irrefl 0))
      rw [neg_sq, Real.sq_sqrt (by positivity)]
      ring
    · refine key (shell_finish a z).1 (shell_finish a z).2 ?_ fun _ => Real.sqrt_nonneg _
      rw [Real.sq_sqrt (by positivity)]
      ring
    · obtain ⟨hc, -⟩ := shell_cos_sin_nonneg (u : ℝ)
      refine key (shell_z_zero ha).1 (shell_z_zero ha).2 ?_ fun h =>
        absurd h (not_lt.2 (mul_nonneg ha hc))
      linear_combination a ^ 2 * Real.cos_sq_add_sin_sq (shellAngle u * (Real.pi / 2))
  · subst h
    rcases shell_a_zero (u := (u : ℝ)) (z := z) with ⟨hr, hX⟩ | ⟨hX, hY⟩
    · exact Or.inr ⟨by simp [shellFirst, hr], by simp [shellFirst, hX]⟩
    · refine Or.inl (key hX hY ?_ fun _ => mul_nonneg hz (shell_cos_sin_nonneg _).2)
      linear_combination z ^ 2 * Real.cos_sq_add_sin_sq (shellAngle u * (Real.pi / 2))

/-- The second deformation is relative to the boundary and well defined on orbits. -/
theorem shellSecond_spec : IsShellFamily shellSecond := by
  refine ⟨?_, fun l u a z ha hz haz => ⟨fun h => ?_, fun h => Or.inr ?_⟩⟩
  · unfold shellSecond shellScale shellX shellY shellAngle shellTime
    fun_prop
  · have hs : 0 ≤ 1 - a ^ 2 - z ^ 2 := by linarith
    have ht : 0 ≤ 1 - (2 * (u : ℝ) - 1) ^ 2 := by nlinarith [u.2.1, u.2.2]
    have hm : 0 ≤ max (-shellX u a z) 0 := le_max_right _ _
    have e : shellSq (shellSecond ((l, u), a, z)) a z = shellScale l ^ 2 *
        ((1 - (l : ℝ)) ^ 2 * ((1 - a ^ 2 - z ^ 2) + max (shellX u a z) 0 ^ 2 +
            (shellY u a z + max (-shellX u a z) 0) ^ 2) +
          2 * (1 - (l : ℝ)) * l * (√(1 - (2 * (u : ℝ) - 1) ^ 2) * (1 - a ^ 2 - z ^ 2) +
            max (shellX u a z) 0 * (√(1 - (2 * (u : ℝ) - 1) ^ 2) * a) +
              (shellY u a z + max (-shellX u a z) 0) * (2 * (u : ℝ) - 1)) +
          (l : ℝ) ^ 2 * ((1 - (2 * (u : ℝ) - 1) ^ 2) * (1 - z ^ 2) + (2 * (u : ℝ) - 1) ^ 2)) := by
      simp only [shellSq, shellSecond]
      linear_combination (shellScale l ^ 2 * (l : ℝ) ^ 2 * (1 - z ^ 2)) * Real.sq_sqrt ht
    rw [e]
    rcases h with rfl | rfl | rfl
    · obtain ⟨hX, hY⟩ := shell_start a z
      simp only [Set.Icc.coe_zero] at *
      rw [hX, hY]
      refine one_le_segment l.2.1 l.2.2 ?_ (le_of_eq (by ring)) ?_
      · simp [Real.sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + z ^ 2 by positivity)]
      · simp
    · obtain ⟨hX, hY⟩ := shell_finish a z
      simp only [Set.Icc.coe_one] at *
      rw [hX, hY] at *
      refine one_le_segment l.2.1 l.2.2 ?_ (le_of_eq (by ring)) ?_
      · rcases le_total z a with hza | hza
        · rw [max_eq_left (sub_nonneg.2 hza), max_eq_right (by linarith)]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * a * z by positivity)]
        · rw [max_eq_right (sub_nonpos.2 hza), max_eq_left (by linarith)]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * a * z by positivity),
            mul_nonneg (Real.sqrt_nonneg (2 * a * z)) (sub_nonneg.2 hza)]
      · norm_num
        positivity
    · obtain ⟨hX, hY⟩ := shell_z_zero (u := (u : ℝ)) ha
      obtain ⟨hc, hsin⟩ := shell_cos_sin_nonneg (u : ℝ)
      rw [hX, hY, max_eq_left (mul_nonneg ha hc), max_eq_right (neg_nonpos.2 (mul_nonneg ha hc)),
        add_zero]
      refine one_le_segment l.2.1 l.2.2 ?_ (le_of_eq (by ring)) ?_
      · linear_combination (a ^ 2) * (Real.cos_sq_add_sin_sq (shellAngle u * (Real.pi / 2))).ge
      · have h1 : 0 ≤ -(a * Real.sin (shellAngle u * (Real.pi / 2))) * (2 * (u : ℝ) - 1) := by
          rcases le_total (u : ℝ) (1 / 2) with hu | hu
          · nlinarith [mul_nonneg ha hsin]
          · rw [shellAngle, shellTime_of_nonpos (by linarith)]
            simp
        have := mul_nonneg (Real.sqrt_nonneg (1 - (2 * (u : ℝ) - 1) ^ 2)) hs
        have := mul_nonneg (mul_nonneg ha hc) (mul_nonneg (Real.sqrt_nonneg
          (1 - (2 * (u : ℝ) - 1) ^ 2)) ha)
        linarith
  · subst h
    refine ⟨rfl, ?_⟩
    rcases shell_a_zero (u := (u : ℝ)) (z := z) with ⟨-, hX⟩ | ⟨hX, -⟩
    · simp [shellSecond, hX]
    · have : max (shellX u 0 z) 0 = 0 := by
        rw [hX]
        exact max_eq_right (neg_nonpos.2 (mul_nonneg hz (shell_cos_sin_nonneg _).1))
      simp [shellSecond, this]

section Map

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n q : ℕ} {P' P'' : Type} [MulAction Γ' P']
  [MulAction Γ' P''] {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}

namespace Disc

/-- The unclipped vector of a point of the shell with the given coefficients. -/
noncomputable def shellVec (C : ShellCoeff) (x : Disc P' false q n (n + 1)) :
    Fin q ⊕ Fin (n + 1) → ℝ :=
  cons (fun i => C.2.1 * (x.1.2.2 i - coef x 0 * x.1.2.1 i 0) + C.2.2.1 * x.1.2.1 i 0) C.2.2.2

/-- The square length of the unclipped vector. -/
theorem shellVec_dotProduct (C : ShellCoeff) (x : Disc P' false q n (n + 1)) :
    shellVec C x ⬝ᵥ shellVec C x =
      shellSq C (coef x 0) √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
  have hb : ∑ i, x.1.2.1 i 0 * x.1.2.1 i 0 = 1 := by
    have h := congrFun (congrFun x.2.1 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have ha : ∑ i, x.1.2.1 i 0 * x.1.2.2 i = coef x 0 := rfl
  rw [shellVec, cons_dotProduct, shellSq, Real.sq_sqrt (sub_nonneg.2 x.2.2.2)]
  simp only [dotProduct]
  have e : ∀ i, (C.2.1 * (x.1.2.2 i - coef x 0 * x.1.2.1 i 0) + C.2.2.1 * x.1.2.1 i 0) *
      (C.2.1 * (x.1.2.2 i - coef x 0 * x.1.2.1 i 0) + C.2.2.1 * x.1.2.1 i 0) =
      C.2.1 ^ 2 * (x.1.2.2 i * x.1.2.2 i) +
        2 * C.2.1 * (C.2.2.1 - C.2.1 * coef x 0) * (x.1.2.1 i 0 * x.1.2.2 i) +
          (C.2.2.1 - C.2.1 * coef x 0) ^ 2 * (x.1.2.1 i 0 * x.1.2.1 i 0) := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hb, ha]
  ring

/-- The point of the shell with the given coefficients, with its vector clipped to the disc. -/
noncomputable def shell (f : P' → P'') (C : ShellCoeff) (x : Disc P' false q n (n + 1)) :
    Disc P'' false q (n + 1) (n + 1) :=
  ⟨(f x.1.1,
    turnFrame (Real.cos (C.1 * (Real.pi / 2))) (Real.sin (C.1 * (Real.pi / 2))) x.1.2.1,
    (max 1 √(shellVec C x ⬝ᵥ shellVec C x))⁻¹ • shellVec C x), by
    refine ⟨transpose_turnFrame_mul_turnFrame (Real.cos_sq_add_sin_sq _) x.2.1,
      fun h => absurd h Bool.false_ne_true, ?_⟩
    dsimp only
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      inv_mul_le_one₀ (by positivity)]
    have h0 : 0 ≤ shellVec C x ⬝ᵥ shellVec C x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    calc _ = √(shellVec C x ⬝ᵥ shellVec C x) * √(shellVec C x ⬝ᵥ shellVec C x) :=
          (Real.mul_self_sqrt h0).symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _) (Real.sqrt_nonneg _)
          (by positivity)⟩

/-- A shell point outside the disc has a vector of length one. -/
theorem shell_dotProduct_eq_one (f : P' → P'') {C : ShellCoeff}
    {x : Disc P' false q n (n + 1)}
    (h : 1 ≤ shellSq C (coef x 0) √(1 - x.1.2.2 ⬝ᵥ x.1.2.2)) :
    (shell f C x).1.2.2 ⬝ᵥ (shell f C x).1.2.2 = 1 := by
  rw [← shellVec_dotProduct] at h
  change ((max 1 √(shellVec C x ⬝ᵥ shellVec C x))⁻¹ • shellVec C x) ⬝ᵥ
    ((max 1 √(shellVec C x ⬝ᵥ shellVec C x))⁻¹ • shellVec C x) = 1
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    max_eq_right (Real.one_le_sqrt.2 h), Real.mul_self_sqrt (zero_le_one.trans h),
    inv_mul_cancel₀ (zero_lt_one.trans_le h).ne']

/-- Shell points commute with the elements that fix the first basis vector. -/
theorem shell_smul (H : IsSphereQuotient ι ρ ρ') {f : P' → P''}
    (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p) (C : ShellCoeff) (γ : Γ)
    (x : Disc P' false q n (n + 1)) :
    shell f C (smul ρ' (ι γ) x) = smul ρ' (ι γ) (shell f C x) := by
  have hR : (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      succDiag (ρ γ⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← map_inv ι, H.map_eq]
  have hv : shellVec C (smul ρ' (ι γ) x) = shellVec C x := by
    unfold shellVec
    rw [coef_smul_map_zero H]
    congr 1
    funext i
    change C.2.1 * (x.1.2.2 i -
        coef x 0 * (x.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i 0) +
      C.2.2.1 * (x.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i 0 = _
    rw [hR, mul_succDiag_apply_zero]
  refine Subtype.ext (Prod.ext (hf _ _) (Prod.ext ?_ ?_))
  · change turnFrame _ _ (x.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      turnFrame _ _ x.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    rw [hR, turnFrame_mul_succDiag]
  · change (max 1 √(shellVec C (smul ρ' (ι γ) x) ⬝ᵥ _))⁻¹ • shellVec C (smul ρ' (ι γ) x) = _
    rw [hv]
    rfl

/-- Where the frame is straight, `b₀` does not occur and the vector is orthogonal to the frame,
shell points commute with the whole group. -/
theorem shell_smul_of_coef_eq_zero {f : P' → P''}
    (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p) {C : ShellCoeff} (h1 : C.1 = 1)
    (hX : C.2.2.1 = 0) (k : Γ') {x : Disc P' false q n (n + 1)} (hx : coef x = 0) :
    shell f C (smul ρ' k x) = smul ρ' k (shell f C x) := by
  have hv : shellVec C (smul ρ' k x) = shellVec C x := by
    unfold shellVec
    rw [show coef (smul ρ' k x) 0 = 0 by rw [coef_smul, hx, Matrix.mulVec_zero]; rfl, hx, hX]
    congr 1
    funext i
    simp [smul]
  refine Subtype.ext (Prod.ext (hf _ _) (Prod.ext ?_ ?_))
  · change turnFrame _ _ (x.1.2.1 * _) = turnFrame _ _ x.1.2.1 * _
    rw [h1, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, turnFrame_zero_one,
      turnFrame_zero_one, consRow_mul, Matrix.zero_vecMul]
  · change (max 1 √(shellVec C (smul ρ' k x) ⬝ᵥ _))⁻¹ • shellVec C (smul ρ' k x) = _
    rw [hv]
    rfl

end Disc

variable (H : IsSphereQuotient ι ρ ρ') {f : P' → P''}
  (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p) {F : (I × I) × ℝ × ℝ → ShellCoeff}
  (hF : IsShellFamily F)

variable (f F) in
/-- The value of a family of coefficients on an aligned point. -/
noncomputable def shellValue (y : {x : Disc P' false q n (n + 1) // Disc.IsAligned x})
    (p : I × I) : Space ρ' P'' false (n + 1) q :=
  Space.mk ρ' (Disc.shell f (F (p, Disc.coef y.1 0, √(1 - y.1.1.2.2 ⬝ᵥ y.1.1.2.2))) y.1)

/-- The coefficient and the new component of an aligned point lie in the quarter disc. -/
theorem aligned_bounds {y : Disc P' false q n (n + 1)} (hy : Disc.IsAligned y) :
    0 ≤ Disc.coef y 0 ∧ 0 ≤ √(1 - y.1.2.2 ⬝ᵥ y.1.2.2) ∧
      Disc.coef y 0 ^ 2 + √(1 - y.1.2.2 ⬝ᵥ y.1.2.2) ^ 2 ≤ 1 := by
  refine ⟨hy.1, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt (sub_nonneg.2 y.2.2.2)]
  have h : Disc.coef y ⬝ᵥ Disc.coef y = Disc.coef y 0 * Disc.coef y 0 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp [hy.2]
  have h' := perp_dotProduct y.2.1 y.1.2.2
  have h'' : 0 ≤ perp y.1.2.1 y.1.2.2 ⬝ᵥ perp y.1.2.1 y.1.2.2 :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e : Disc.coef y = y.1.2.1ᵀ *ᵥ y.1.2.2 := rfl
  rw [← e] at h'
  nlinarith

include H hf hF in
/-- Aligned points of one orbit have equal values. -/
theorem shellValue_smul (p : I × I) (k : Γ') {y : Disc P' false q n (n + 1)}
    (hy : Disc.IsAligned y) (hky : Disc.IsAligned (Disc.smul ρ' k y)) :
    shellValue (ρ' := ρ') f F ⟨Disc.smul ρ' k y, hky⟩ p =
      shellValue (ρ' := ρ') f F ⟨y, hy⟩ p := by
  rcases hy.1.lt_or_eq with hpos | hzero
  · have hk : (ρ' k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
      have h1 := hky
      unfold Disc.IsAligned at h1
      rw [Disc.coef_smul] at h1
      exact apply_zero_zero_eq_one (ρ' k).2 hpos hy.2 h1.1 h1.2
    obtain ⟨γ, rfl⟩ := H.mem_range k hk
    unfold shellValue
    rw [Disc.coef_smul_map_zero H, Disc.shell_smul H hf]
    exact Space.mk_smul _ _
  · have hc : Disc.coef y = 0 := by
      funext i
      induction i using Fin.cases with
      | zero => exact hzero.symm
      | succ j => exact hy.2 j
    have hc' : Disc.coef (Disc.smul ρ' k y) 0 = 0 := by
      rw [Disc.coef_smul, hc, Matrix.mulVec_zero]
      rfl
    obtain ⟨ha, hz, haz⟩ := aligned_bounds hy
    have hd : (Disc.smul ρ' k y).1.2.2 = y.1.2.2 := rfl
    unfold shellValue
    rw [← hzero] at haz ⊢
    simp only [hc', hd]
    rcases (hF.2 p.1 p.2 0 _ le_rfl hz haz).2 rfl with h | ⟨h1, hX⟩
    · rw [Space.mk_eq_base (Disc.shell_dotProduct_eq_one f (by rw [hc', hd]; exact h)),
        Space.mk_eq_base (Disc.shell_dotProduct_eq_one f (by rw [hc]; exact h))]
    · rw [Disc.shell_smul_of_coef_eq_zero hf h1 hX k hc]
      exact Space.mk_smul _ _

variable (f F) in
/-- The value of a family of coefficients on a point of the disc bundle, taken at an aligned
point of its orbit. -/
noncomputable def shellDisc (x : Disc P' false q n (n + 1)) (p : I × I) :
    Space ρ' P'' false (n + 1) q :=
  alignedLift H (fun y => shellValue f F y p) x

include hf hF in
/-- The value at an aligned point of the orbit. -/
theorem shellDisc_eq {x : Disc P' false q n (n + 1)} {g : Γ'}
    (hg : Disc.IsAligned (Disc.smul ρ' g x)) (p : I × I) :
    shellDisc H f F x p = shellValue f F ⟨Disc.smul ρ' g x, hg⟩ p := by
  set k := (H.exists_isAligned x).choose
  have hk := (H.exists_isAligned x).choose_spec
  have e : Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x) = Disc.smul ρ' k x := by
    rw [← Disc.smul_mul, inv_mul_cancel_right]
  rw [← shellValue_smul H hf hF p (k * g⁻¹) hg (e.symm ▸ hk)]
  exact congrArg (fun y => shellValue f F y p) (Subtype.ext e.symm)

variable [TopologicalSpace P'] [TopologicalSpace P''] [TopologicalSpace Γ'] [CompactSpace Γ']
  [ContinuousSMul Γ' P']
  (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (hfc : Continuous f)

omit [MulAction Γ' P'] [MulAction Γ' P''] [TopologicalSpace Γ'] [CompactSpace Γ']
  [ContinuousSMul Γ' P'] in
include hfc in
/-- Shell points depend continuously on continuous coefficients and the point. -/
theorem continuous_shell {Y : Type*} [TopologicalSpace Y] {C : Y → ShellCoeff}
    {x : Y → Disc P' false q n (n + 1)} (hC : Continuous C) (hx : Continuous x) :
    Continuous fun y => Disc.shell f (C y) (x y) := by
  have hval : Continuous fun y => (x y).1 := continuous_subtype_val.comp hx
  have hB : Continuous fun y => (x y).1.2.1 := hval.snd.fst
  have hang : Continuous fun y => (C y).1 * (Real.pi / 2) := hC.fst.mul continuous_const
  have hd : Continuous fun y =>
      (Fin.cons (Real.sin ((C y).1 * (Real.pi / 2))) fun _ => 1 : Fin (n + 1) → ℝ) := by
    refine continuous_pi fun k => ?_
    induction k using Fin.cases with
    | zero => simpa [Function.comp_def] using Real.continuous_sin.comp hang
    | succ k => simpa using continuous_const
  have hvec : Continuous fun y => Disc.shellVec (C y) (x y) := by
    refine continuous_cons (continuous_pi fun i => ?_) hC.snd.snd.snd
    exact (hC.snd.fst.mul (((continuous_apply i).comp hval.snd.snd).sub
      (((continuous_apply 0).comp (Disc.continuous_coef.comp hx)).mul (hB.matrix_elem i 0)))).add
        (hC.snd.snd.fst.mul (hB.matrix_elem i 0))
  refine Continuous.subtype_mk ((hfc.comp hval.fst).prodMk (Continuous.prodMk ?_ ?_)) _
  · exact continuous_consRow (hB.matrix_mul hd.matrix_diagonal)
      ((continuous_single 0).comp (Real.continuous_cos.comp hang))
  · exact ((continuous_const.max (Real.continuous_sqrt.comp (hvec.dotProduct hvec))).inv₀
      fun y => (lt_max_of_lt_left one_pos).ne').smul hvec

omit [MulAction Γ' P'] [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P'] in
include hF hfc in
/-- The values of a family of coefficients depend continuously on the aligned point and the
times. -/
theorem continuous_shellValue :
    Continuous fun p : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} × (I × I) =>
      shellValue (ρ' := ρ') f F p.1 p.2 := by
  have hx : Continuous fun p : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} × (I × I) =>
      p.1.1 := continuous_subtype_val.comp continuous_fst
  have hw : Continuous fun p : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} × (I × I) =>
      p.1.1.1.2.2 := (continuous_subtype_val.comp hx).snd.snd
  exact (Space.continuous_mk ρ').comp (continuous_shell hfc
    (hF.1.comp (continuous_snd.prodMk (((continuous_apply 0).comp
      (Disc.continuous_coef.comp hx)).prodMk
        (Real.continuous_sqrt.comp (continuous_const.sub (hw.dotProduct hw)))))) hx)

/-- The map on Thom spaces of a family of coefficients. -/
noncomputable def shellMap :
    C(Space ρ' P' false n q × (I × I), Space ρ' P'' false (n + 1) q) :=
  ⟨Space.liftFamily ρ' (shellDisc H f F) (Space.base ρ')
      (fun x p hx => by
        obtain ⟨k, hk⟩ := H.exists_isAligned x
        rw [shellDisc_eq H hf hF hk]
        obtain ⟨ha, hz, haz⟩ := aligned_bounds hk
        refine Space.mk_eq_base (Disc.shell_dotProduct_eq_one f ?_)
        refine (hF.2 p.1 p.2 _ _ ha hz haz).1 (Or.inr (Or.inr ?_))
        have hd : (Disc.smul ρ' k x).1.2.2 = x.1.2.2 := rfl
        rw [hd, hx, sub_self, Real.sqrt_zero])
      (fun g x p => by
        obtain ⟨k, hk⟩ := H.exists_isAligned x
        have e : Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x) = Disc.smul ρ' k x := by
          rw [← Disc.smul_mul, inv_mul_cancel_right]
        have hk' : Disc.IsAligned (Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x)) := by
          rw [e]
          exact hk
        rw [shellDisc_eq H hf hF hk', shellDisc_eq H hf hF hk]
        exact congrArg (fun y => shellValue f F y p) (Subtype.ext e)),
    Space.continuous_liftFamily ρ' _ _ (continuous_of_isAligned H hρ'
      (Φ' := fun p : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} × (I × I) =>
        shellValue (ρ' := ρ') f F p.1 p.2)
      (continuous_shellValue hF hfc)
      fun x p g hg => shellDisc_eq H hf hF hg p)⟩

/-- The map at the class of an aligned point. -/
theorem shellMap_mk {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x) (p : I × I) :
    shellMap H hf hF hρ' hfc (Space.mk ρ' x, p) =
      Space.mk ρ' (Disc.shell f (F (p, Disc.coef x 0, √(1 - x.1.2.2 ⬝ᵥ x.1.2.2))) x) := by
  have hx' : Disc.IsAligned (Disc.smul ρ' 1 x) := by rw [Disc.smul_one]; exact hx
  refine (shellDisc_eq H hf hF hx' p).trans ?_
  unfold shellValue
  simp only [Disc.smul_one]

/-- The map keeps the base point and is the base point at both ends of the loop. -/
theorem shellMap_fix (z : Space ρ' P' false n q) (l u : I)
    (h : u = 0 ∨ u = 1 ∨ z = Space.base ρ') :
    shellMap H hf hF hρ' hfc (z, (l, u)) = Space.base ρ' := by
  rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
  · rfl
  rcases or_assoc.2 h with hu | hz
  · rw [shellMap_mk H hf hF hρ' hfc hx]
    obtain ⟨ha, hz, haz⟩ := aligned_bounds hx
    exact Space.mk_eq_base (Disc.shell_dotProduct_eq_one f
      ((hF.2 l u _ _ ha hz haz).1 (hu.imp id Or.inl)))
  · rw [hz]
    rfl

end Map

end StiefelThom
