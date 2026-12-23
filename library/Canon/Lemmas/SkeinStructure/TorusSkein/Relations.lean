/-
All brackets on the lattice from the two families proved by crossing switches.
-/
import Canon.Lemmas.EllipticHall.BracketBases

/-!
# All commutation relations from few

For elements `P_x` of an algebra with `[P_x, P_y] = {det x y} P_(x+y)`, `{n} = s^n - s^(-n)`, it is
enough that generators on one line commute, that `SL₂(ℤ)` permutes the elements by endomorphisms,
that `[P_(1,0), P_(-1,k)] = {k} P_(0,k)` for `k > 0`, and that `[P_(1,0), P_(0,2)] = {2} P_(1,2)`.
An interior lattice point splits a triangle by the Jacobi identity.  Of the empty triangles those
with two primitive sides are the first family, and the others follow from it once the last
relation, which the first family does not imply, is given.

## Main results

* `SkeinStructure.SatisfiesBracket.of_basic`: the bracket of all pairs.
-/

noncomputable section

namespace SkeinStructure

open Matrix EllipticHall

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
variable {s : Kˣ} {P : ℤ × ℤ → A} {x y : ℤ × ℤ}

/-- The relation `[P_x, P_y] = {det x y} P_(x+y)` holds for the pair `x, y`. -/
def SatisfiesBracket (s : Kˣ) (P : ℤ × ℤ → A) (x y : ℤ × ℤ) : Prop :=
  P x * P y - P y * P x = qDiff s (EllipticHall.det x y) • P (x + y)

/-- The relation is antisymmetric. -/
theorem SatisfiesBracket.symm (h : SatisfiesBracket s P x y) : SatisfiesBracket s P y x := by
  have hd : EllipticHall.det y x = -EllipticHall.det x y := by simp [EllipticHall.det]; ring
  unfold SatisfiesBracket at *
  rw [hd, qDiff_neg, add_comm y x, neg_smul, ← h, neg_sub]

/-- Commuting elements on one line satisfy the relation. -/
theorem SatisfiesBracket.of_det_eq_zero
    (hline : ∀ x y, EllipticHall.det x y = 0 → Commute (P x) (P y))
    (h : EllipticHall.det x y = 0) : SatisfiesBracket s P x y := by
  simp [SatisfiesBracket, h, qDiff_zero, (hline x y h).eq]

/-- An endomorphism which moves the elements by a matrix transports the relation. -/
theorem SatisfiesBracket.move
    (hmove : ∀ γ : SpecialLinearGroup (Fin 2) ℤ, ∃ f : A →ₐ[K] A, ∀ x, f (P x) = P (moveVec γ x))
    (γ : SpecialLinearGroup (Fin 2) ℤ)
    (h : SatisfiesBracket s P (moveVec γ x) (moveVec γ y)) : SatisfiesBracket s P x y := by
  obtain ⟨f, hf⟩ := hmove γ⁻¹
  have := congrArg f h
  unfold SatisfiesBracket
  simpa [hf, det_moveVec, moveVec_add] using this

/-- By the Jacobi identity the relation passes to a sum of two vectors. -/
theorem SatisfiesBracket.of_split (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {a b : ℤ × ℤ}
    (hab : EllipticHall.det a b ≠ 0) (h1 : SatisfiesBracket s P a b)
    (h2 : SatisfiesBracket s P b y) (h3 : SatisfiesBracket s P a y)
    (h4 : SatisfiesBracket s P a (b + y)) (h5 : SatisfiesBracket s P b (a + y)) :
    SatisfiesBracket s P (a + b) y := by
  have jacobi : (P a * P b - P b * P a) * P y - P y * (P a * P b - P b * P a) =
      (P a * (P b * P y - P y * P b) - (P b * P y - P y * P b) * P a) -
        (P b * (P a * P y - P y * P a) - (P a * P y - P y * P a) * P b) := by
    noncomm_ring
  have q := EllipticHall.qDiff_jacobi s (EllipticHall.det a b) (EllipticHall.det b y)
    (EllipticHall.det a y)
  have e4 : EllipticHall.det a (b + y) = EllipticHall.det a b + EllipticHall.det a y :=
    det_add_right a b y
  have e5 : EllipticHall.det b (a + y) = EllipticHall.det b y - EllipticHall.det a b := by
    simp [EllipticHall.det]; ring
  have ey : EllipticHall.det (a + b) y = EllipticHall.det b y + EllipticHall.det a y := by
    simp [EllipticHall.det]; ring
  unfold SatisfiesBracket at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3] at jacobi
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, h4, h5, smul_smul,
    ← add_assoc, add_comm b a, e4, e5, ← sub_smul, q] at jacobi
  rw [← smul_smul (qDiff s (EllipticHall.det a b)), ← ey] at jacobi
  exact smul_right_injective A (qDiff_ne_zero s hs hab) jacobi

/-- An interior lattice point reduces the relation to smaller determinants. -/
theorem SatisfiesBracket.of_not_empty (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    (ih : ∀ a b, (EllipticHall.det a b).natAbs < (EllipticHall.det x y).natAbs →
      SatisfiesBracket s P a b)
    (hD : EllipticHall.det x y ≠ 0) (h : ¬ IsEmptyTriangle x y) : SatisfiesBracket s P x y := by
  simp only [IsEmptyTriangle, not_and, not_forall, not_not] at h
  obtain ⟨a, h1, h2, h3⟩ := h hD
  obtain ⟨b, rfl⟩ : ∃ b, x = a + b := ⟨x - a, by abel⟩
  have hlt : ∀ {e D : ℤ}, -(D * D) < e * D → e * D < D * D → e.natAbs < D.natAbs := by
    intro e D l r
    have hsq := sq_lt_sq.1 (show e ^ 2 < D ^ 2 by
      rcases lt_trichotomy D 0 with hD' | hD' | hD'
      · nlinarith
      · subst hD'; simp at l
      · nlinarith)
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hsq
    exact_mod_cast hsq
  have eD : EllipticHall.det (a + b) y = EllipticHall.det a y + EllipticHall.det b y :=
    det_add_left a b y
  have e1 : EllipticHall.det a (a + b + y) = EllipticHall.det a b + EllipticHall.det a y := by
    simp [EllipticHall.det]; ring
  have e2 : EllipticHall.det (a + b) a = -EllipticHall.det a b := by
    simp [EllipticHall.det]; ring
  have e4 : EllipticHall.det b (a + y) = -EllipticHall.det a b + EllipticHall.det b y := by
    simp [EllipticHall.det]; ring
  rw [e1, eD] at h1
  rw [e2, eD] at h2
  rw [e1, e2, eD] at h3
  refine .of_split hs (fun he => ?_) (ih _ _ (hlt ?_ ?_)) (ih _ _ (hlt ?_ ?_))
    (ih _ _ (hlt ?_ ?_)) (ih _ _ (hlt ?_ ?_)) (ih _ _ (hlt ?_ ?_))
  · simp [he] at h2
  all_goals (try simp only [e4, eD, det_add_right])
  all_goals linarith

section Basic

variable (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
  (hline : ∀ x y, EllipticHall.det x y = 0 → Commute (P x) (P y))
  (hmove : ∀ γ : SpecialLinearGroup (Fin 2) ℤ, ∃ f : A →ₐ[K] A, ∀ x, f (P x) = P (moveVec γ x))
  (ha : ∀ k : ℕ, 0 < k → SatisfiesBracket s P (1, 0) (-1, (k : ℤ)))
  (hb : SatisfiesBracket s P (1, 0) (0, 2))

include hmove in
/-- A primitive first vector becomes `(1, 0)`, and the first coordinate of the second may then be
changed by a multiple of the determinant. -/
theorem SatisfiesBracket.of_primitive (hx : deg x = 1) {r : ℤ}
    (hr : ∀ a : ℤ, deg (a, EllipticHall.det x y) = deg y →
      deg (1 + a, EllipticHall.det x y) = deg (x + y) → EllipticHall.det x y ∣ a - r)
    (h : SatisfiesBracket s P (1, 0) (r, EllipticHall.det x y)) : SatisfiesBracket s P x y := by
  obtain ⟨γ, hγ⟩ := exists_moveVec_eq_one_zero hx
  have hb' : (moveVec γ y).2 = EllipticHall.det x y := by
    rw [← det_moveVec γ x y, hγ]; simp [EllipticHall.det]
  set a := (moveVec γ y).1
  have hy : moveVec γ y = (a, EllipticHall.det x y) := Prod.ext rfl hb'
  obtain ⟨t, ht⟩ := hr a (by rw [← hy, deg_moveVec]) (by
    rw [show (1 + a, EllipticHall.det x y) = moveVec γ x + moveVec γ y by simp [hγ, hy],
      ← moveVec_add, deg_moveVec])
  let δ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, -t; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  refine .move hmove γ (.move hmove δ ?_)
  have h1 : moveVec δ (1, 0) = ((1 : ℤ), (0 : ℤ)) := by simp [moveVec, δ]
  have h2 : moveVec δ (a, EllipticHall.det x y) = (r, EllipticHall.det x y) := by
    simp only [moveVec, δ, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Prod.mk.injEq]
    constructor
    · linear_combination ht
    · ring
  rwa [hγ, hy, h1, h2]

include hmove ha in
/-- The relation in an empty triangle whose two sides at the origin are primitive. -/
theorem SatisfiesBracket.of_deg_sum (hD : EllipticHall.det x y ≠ 0) (hx : deg x = 1)
    (hy : deg y = 1) (hsum : deg (x + y) = (EllipticHall.det x y).natAbs) :
    SatisfiesBracket s P x y := by
  wlog hpos : 0 < EllipticHall.det x y generalizing x y
  · have e : EllipticHall.det y x = -EllipticHall.det x y := by simp [EllipticHall.det]; ring
    exact (this (by omega) hy hx (by rw [add_comm, hsum, e, Int.natAbs_neg]) (by omega)).symm
  refine .of_primitive hmove hx (r := -1) (fun a _ h => ?_) ?_
  · rw [hsum] at h
    have := Int.gcd_dvd_left (1 + a) (EllipticHall.det x y)
    rw [show Int.gcd (1 + a) (EllipticHall.det x y) = _ from h, Int.natAbs_dvd] at this
    rwa [sub_neg_eq_add, add_comm]
  · lift EllipticHall.det x y to ℕ using hpos.le with k hk
    exact ha k (by omega)

/-- A triangle with a primitive side and short other sides has an interior point. -/
theorem not_isEmptyTriangle_of_deg_le_two (hx : deg x = 1) (hy : deg y ≤ 2)
    (hsum : deg (x + y) ≤ 2) (hD : 3 ≤ (EllipticHall.det x y).natAbs) :
    ¬ IsEmptyTriangle x y := fun h => by
  rcases h.deg_cases hx with ⟨_, e⟩ | ⟨_, e⟩ <;> omega

include hs hline hmove ha hb in
/-- The relation of `P_(1,0)` and `P_(0,D)`, the relation for smaller determinants given: split
`(0, D)` as `(-1, 0) + (1, D)`. -/
theorem SatisfiesBracket.axes {D : ℤ} (hD : D ≠ 0)
    (ih : ∀ a b, (EllipticHall.det a b).natAbs < D.natAbs → SatisfiesBracket s P a b) :
    SatisfiesBracket s P (1, 0) (0, D) := by
  rcases (show D.natAbs = 1 ∨ 2 ≤ D.natAbs by omega) with h1 | h2
  · exact .of_deg_sum hmove ha (by simpa [EllipticHall.det] using hD) (by simp [deg])
      (by simpa [deg] using h1) (by simp [deg, EllipticHall.det, h1])
  rcases (show D = 2 ∨ D ≠ 2 by omega) with rfl | hne
  · exact hb
  have hz : ((0 : ℤ), D) = (-1, 0) + (1, D) := by simp
  rw [hz]
  refine (SatisfiesBracket.of_split (y := ((1 : ℤ), (0 : ℤ))) hs ?_ ?_ ?_ ?_ ?_ ?_).symm
  · simpa [EllipticHall.det] using hD
  · exact .of_deg_sum hmove ha (by simpa [EllipticHall.det] using hD) (by simp [deg])
      (by simp [deg]) (by simp [deg, EllipticHall.det])
  · -- the sum `(2, D)` has degree at most two
    have hdvd : deg ((2 : ℤ), D) ∣ 2 := Int.gcd_dvd_natAbs_left 2 D
    rcases (show D = -2 ∨ 3 ≤ D.natAbs by omega) with rfl | h3
    · exact .of_deg_sum hmove ha (by simp [EllipticHall.det]) (by simp [deg]) (by simp [deg])
        (by simp [deg, EllipticHall.det])
    · exact .of_not_empty hs (fun a b h => ih a b (by simpa [EllipticHall.det] using h))
        (by simpa [EllipticHall.det] using hD)
        (not_isEmptyTriangle_of_deg_le_two (by simp [deg]) (by simp [deg])
          (by simpa using Nat.le_of_dvd two_pos hdvd) (by simpa [EllipticHall.det] using h3))
  · exact .of_det_eq_zero hline (by simp [EllipticHall.det])
  · have hdvd : deg ((2 : ℤ), D) ∣ 2 := Int.gcd_dvd_natAbs_left 2 D
    rcases (show D = -2 ∨ 3 ≤ D.natAbs by omega) with rfl | h3
    · refine .of_primitive hmove (by simp [deg]) (r := 0) (fun a h _ => ?_)
        (by simpa [EllipticHall.det] using hb)
      have := Int.gcd_dvd_left a 2
      simp [deg, EllipticHall.det] at h this ⊢
      rw [h] at this
      exact this
    · exact .of_not_empty hs (fun a b h => ih a b (by simpa [EllipticHall.det] using h))
        (by simpa [EllipticHall.det] using hD)
        (not_isEmptyTriangle_of_deg_le_two (by simp [deg])
          (by simpa using Nat.le_of_dvd two_pos hdvd) (by simp [deg])
          (by simpa [EllipticHall.det] using h3))
  · exact .of_det_eq_zero hline (by simp [EllipticHall.det])

include hs hline hmove ha hb in
/-- The relation of a primitive vector, the relation for smaller determinants given. -/
theorem SatisfiesBracket.of_deg_eq_one (hx : deg x = 1)
    (ih : ∀ a b, (EllipticHall.det a b).natAbs < (EllipticHall.det x y).natAbs →
      SatisfiesBracket s P a b) : SatisfiesBracket s P x y := by
  by_cases hD : EllipticHall.det x y = 0
  · exact .of_det_eq_zero hline hD
  by_cases he : IsEmptyTriangle x y
  swap
  · exact .of_not_empty hs ih hD he
  rcases he.deg_cases hx with ⟨hy, hsum⟩ | ⟨-, hy⟩
  · exact .of_deg_sum hmove ha hD hx hy hsum
  refine .of_primitive hmove hx (r := 0) (fun a h _ => ?_)
    (.axes hs hline hmove ha hb hD ih)
  have := Int.gcd_dvd_left a (EllipticHall.det x y)
  rw [show Int.gcd a (EllipticHall.det x y) = _ from h.trans hy, Int.natAbs_dvd] at this
  rwa [sub_zero]

include hs hline hmove ha hb in
/-- The relation of two doubled vectors of determinant `±1`, that for smaller determinants
given. -/
theorem SatisfiesBracket.doubled {p q : ℤ × ℤ}
    (hk : EllipticHall.det p q = 1 ∨ EllipticHall.det p q = -1)
    (ih : ∀ a b, (EllipticHall.det a b).natAbs < 4 → SatisfiesBracket s P a b) :
    SatisfiesBracket s P ((2 : ℤ) • p) ((2 : ℤ) • q) := by
  rw [show (2 : ℤ) • p = (p + q) + (p - q) by module]
  have d1 : EllipticHall.det (p + q) (p - q) = -2 * EllipticHall.det p q := by
    simp [EllipticHall.det]; ring
  have d2 : EllipticHall.det (p - q) ((2 : ℤ) • q) = 2 * EllipticHall.det p q := by
    simp [EllipticHall.det]; ring
  have d3 : EllipticHall.det (p + q) ((2 : ℤ) • q) = 2 * EllipticHall.det p q := by
    simp [EllipticHall.det]; ring
  have d4 : EllipticHall.det (p + q) (p - q + (2 : ℤ) • q) = 0 := by
    simp [EllipticHall.det]; ring
  have d5 : EllipticHall.det (p - q) (p + q + (2 : ℤ) • q) = 4 * EllipticHall.det p q := by
    simp [EllipticHall.det]; ring
  have d6 : EllipticHall.det (p - q) q = EllipticHall.det p q := by
    simp [EllipticHall.det]; ring
  exact .of_split hs (by omega) (ih _ _ (by omega)) (ih _ _ (by omega)) (ih _ _ (by omega))
    (.of_det_eq_zero hline d4)
    (.of_deg_eq_one hs hline hmove ha hb (deg_eq_one_of_det (b := q) (by omega))
      fun a b hab => ih a b (by omega))

include hs hline hmove ha hb in
/-- Commutation on lines, the `SL₂(ℤ)` symmetry, `[P_(1,0), P_(-1,k)] = {k} P_(0,k)` and
`[P_(1,0), P_(0,2)] = {2} P_(1,2)` imply `[P_x, P_y] = {det x y} P_(x+y)` for all pairs. -/
theorem SatisfiesBracket.of_basic (x y : ℤ × ℤ) : SatisfiesBracket s P x y := by
  induction hn : (EllipticHall.det x y).natAbs using Nat.strong_induction_on generalizing x y with
  | _ n ihn =>
    have ih : ∀ a b, (EllipticHall.det a b).natAbs < (EllipticHall.det x y).natAbs →
        SatisfiesBracket s P a b := fun a b hab => ihn _ (hn ▸ hab) a b rfl
    by_cases hD : EllipticHall.det x y = 0
    · exact .of_det_eq_zero hline hD
    by_cases he : IsEmptyTriangle x y
    swap
    · exact .of_not_empty hs ih hD he
    by_cases h1 : deg x = 1
    · exact .of_deg_eq_one hs hline hmove ha hb h1 ih
    by_cases h2 : deg y = 1
    · refine (SatisfiesBracket.of_deg_eq_one hs hline hmove ha hb h2 fun a b hab => ih a b ?_).symm
      rwa [show EllipticHall.det y x = -EllipticHall.det x y by simp [EllipticHall.det]; ring,
        Int.natAbs_neg] at hab
    have hx : x ≠ 0 := fun hh => hD (by simp [hh, EllipticHall.det])
    have hy : y ≠ 0 := fun hh => hD (by simp [hh, EllipticHall.det])
    have := deg_pos hx
    have := deg_pos hy
    have hE := he
    rw [← deg_zsmul_primitivePart x, ← deg_zsmul_primitivePart y] at hE
    obtain ⟨hd, hg, hk⟩ := EllipticHall.eq_two_of_emptyTriangle (by omega) (by omega)
      (deg_primitivePart hx) hE
    rw [← deg_zsmul_primitivePart x, ← deg_zsmul_primitivePart y, hd, hg] at ih ⊢
    refine .doubled hs hline hmove ha hb hk fun a b hab => ih a b ?_
    rw [det_smul_left, det_smul_right]
    omega

end Basic

end SkeinStructure
