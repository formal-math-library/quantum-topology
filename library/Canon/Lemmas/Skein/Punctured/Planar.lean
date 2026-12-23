/-
Paths in the unit square which join linked points of its boundary meet.
-/
import Canon.Lemmas.Skein.Punctured.Arcs
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Skein.Punctured.Crossing

/-!
# Paths in the unit square with linked end points

The boundary of the unit square is parametrised by `Skein.Punctured.perimPoint`.  Two paths in the
square whose end points are linked on the boundary meet; two chords whose end points are not
linked, the first joining two different sides away from the corners, are disjoint.

## Main results

* `Skein.Punctured.perimPoint_add_one`: advancing by one side length is the quarter turn of the
  square.
* `Skein.Punctured.continuous_perimPoint`, `Skein.Punctured.exists_int_of_perimPoint_eq`: the
  parametrisation of the boundary is continuous, and injective up to its period `4`.
* `Skein.Punctured.exists_mem_inter_of_crossing`: two path connected sets of the plane meet if
  each of them lies between two points of the other one in one of the two coordinates (from
  Brouwer's fixed point theorem).
* `Skein.Punctured.exists_eq_of_linked`: paths with linked end points meet.
* `Skein.Punctured.disjoint_segment_perimPoint`: chords with unlinked end points are disjoint.

## Implementation notes

For `Skein.Punctured.exists_eq_of_linked` the two paths are prolonged outside the square.  Each
end point runs along the ray from the centre (`Skein.Punctured.collarPoint`) to a level at which
it is moved round the square, and then along a ray to the level `4`
(`Skein.Punctured.collarPath`): the end points of the first path turn at the level `2`, towards
the left and the right side, those of the second path at the level `3`, towards the bottom and
the top side.  After a suitable number of quarter turns (`Skein.Punctured.perimTurn`) these
moves do not cross the rays of the other path, so that the prolonged paths meet only where the
given paths meet; and they meet by the crossing lemma.
-/

noncomputable section

namespace Skein.Punctured

open Set

/-- The boundary point of a parameter in `[0, 4)`. -/
theorem perimPoint_of_lt_four {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 4) :
    perimPoint t = if t ≤ 1 then (t, 0) else if t ≤ 2 then (1, t - 1)
      else if t ≤ 3 then (3 - t, 1) else (0, 4 - t) := by
  have hq : ⌊t / 4⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith
  simp only [perimPoint, hq, Int.cast_zero, mul_zero, sub_zero]

/-- The bottom side of the unit square. -/
theorem perimPoint_bottom {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : perimPoint t = (t, 0) := by
  rw [perimPoint_of_lt_four ht.1 (by linarith [ht.2]), if_pos ht.2]

/-- The right side of the unit square. -/
theorem perimPoint_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : perimPoint (1 + t) = (1, t) := by
  rw [perimPoint_of_lt_four (by linarith [ht.1]) (by linarith [ht.2])]
  rcases ht.1.eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [if_neg (by linarith), if_pos (by linarith [ht.2])]
    simp

/-- The top side of the unit square. -/
theorem perimPoint_top {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : perimPoint (3 - t) = (t, 1) := by
  rw [perimPoint_of_lt_four (by linarith [ht.2]) (by linarith [ht.1]),
    if_neg (by linarith [ht.2])]
  rcases ht.2.eq_or_lt with h0 | h0
  · rw [h0]
    norm_num
  · rw [if_neg (by linarith), if_pos (by linarith [ht.1])]
    simp

/-- The parametrisation of the boundary of the unit square has the periods `4 q`, `q` an
integer. -/
theorem perimPoint_add_four_mul_intCast (t : ℝ) (q : ℤ) :
    perimPoint (t + 4 * q) = perimPoint t := by
  have hq : ⌊(t + 4 * q) / 4⌋ = ⌊t / 4⌋ + q := by
    rw [show (t + 4 * q) / 4 = t / 4 + (q : ℝ) by ring, Int.floor_add_intCast]
  have hu : t + 4 * q - 4 * ((⌊t / 4⌋ + q : ℤ) : ℝ) = t - 4 * ⌊t / 4⌋ := by
    push_cast
    ring
  simp only [perimPoint, hq, hu]

/-- The parametrisation of the boundary of the unit square has period `4`. -/
theorem perimPoint_add_four (t : ℝ) : perimPoint (t + 4) = perimPoint t := by
  simpa using perimPoint_add_four_mul_intCast t 1

/-- The left side of the unit square. -/
theorem perimPoint_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : perimPoint (4 - t) = (0, t) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, show (4 : ℝ) - 0 = 0 + 4 by norm_num, perimPoint_add_four,
      perimPoint_bottom (by simp)]
  rw [perimPoint_of_lt_four (by linarith [ht.2]) (by linarith), if_neg (by linarith [ht.2]),
    if_neg (by linarith [ht.2])]
  rcases ht.2.eq_or_lt with h3 | h3
  · rw [h3]
    norm_num
  · rw [if_neg (by linarith)]
    simp

/-- The right side of the unit square, in the parameter of the boundary. -/
theorem perimPoint_of_mem_Icc_one_two {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    perimPoint t = (1, t - 1) := by
  have h := perimPoint_right (t := t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rwa [add_sub_cancel] at h

/-- The top side of the unit square, in the parameter of the boundary. -/
theorem perimPoint_of_mem_Icc_two_three {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    perimPoint t = (3 - t, 1) := by
  have h := perimPoint_top (t := 3 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rwa [sub_sub_cancel] at h

/-- The left side of the unit square, in the parameter of the boundary. -/
theorem perimPoint_of_mem_Icc_three_four {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 4) :
    perimPoint t = (0, 4 - t) := by
  have h := perimPoint_left (t := 4 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rwa [sub_sub_cancel] at h

/-- The bottom side of the unit square, in the parameter of the boundary on its second turn. -/
theorem perimPoint_of_mem_Icc_four_five {t : ℝ} (ht : t ∈ Icc (4 : ℝ) 5) :
    perimPoint t = (t - 4, 0) := by
  have h := perimPoint_bottom (t := t - 4) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rwa [← perimPoint_add_four, sub_add_cancel] at h

/-- Every parameter of the boundary of the unit square differs from one in `[0, 4)` by an
integer multiple of `4`. -/
theorem exists_eq_add_four_mul_intCast (t : ℝ) :
    ∃ u : ℝ, ∃ q : ℤ, 0 ≤ u ∧ u < 4 ∧ t = u + 4 * q :=
  ⟨t - 4 * ⌊t / 4⌋, ⌊t / 4⌋, by linarith [Int.floor_le (t / 4)],
    by linarith [Int.lt_floor_add_one (t / 4)], by ring⟩

/-- Going on by one side length along the boundary of the unit square turns the point by a
quarter turn about the centre of the square. -/
theorem perimPoint_add_one (t : ℝ) :
    perimPoint (t + 1) = (1 - (perimPoint t).2, (perimPoint t).1) := by
  obtain ⟨u, q, h0, h4, rfl⟩ := exists_eq_add_four_mul_intCast t
  rw [add_right_comm, perimPoint_add_four_mul_intCast, perimPoint_add_four_mul_intCast]
  rcases le_total u 1 with h1 | h1
  · rw [perimPoint_bottom ⟨h0, h1⟩, add_comm, perimPoint_right ⟨h0, h1⟩]
    simp
  rcases le_total u 2 with h2 | h2
  · rw [perimPoint_of_mem_Icc_one_two ⟨h1, h2⟩,
      perimPoint_of_mem_Icc_two_three ⟨by linarith, by linarith⟩]
    ext <;> simp
    ring
  rcases le_total u 3 with h3 | h3
  · rw [perimPoint_of_mem_Icc_two_three ⟨h2, h3⟩,
      perimPoint_of_mem_Icc_three_four ⟨by linarith, by linarith⟩]
    ext <;> simp
    ring
  · rw [perimPoint_of_mem_Icc_three_four ⟨h3, h4.le⟩,
      perimPoint_of_mem_Icc_four_five ⟨by linarith, by linarith⟩]
    ext <;> simp
    ring

/-- The parametrisation of the boundary of the unit square is continuous. -/
theorem continuous_perimPoint : Continuous perimPoint := by
  set F : ℝ → ℝ × ℝ := fun u => if u ≤ 1 then (u, 0) else if u ≤ 2 then (1, u - 1)
    else if u ≤ 3 then (3 - u, 1) else (0, 4 - u) with hFdef
  have hF : Continuous F := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_)
      continuous_id continuous_const ?_) continuous_id continuous_const ?_
    · rintro u rfl
      norm_num
    · rintro u rfl
      norm_num
    · rintro u rfl
      norm_num
  have hG : Continuous ((fun v : ℝ => F (4 * v)) ∘ Int.fract) := by
    refine ContinuousOn.comp_fract'' (hF.comp (continuous_const.mul continuous_id)).continuousOn ?_
    norm_num [hFdef]
  have e : perimPoint = fun t => ((fun v : ℝ => F (4 * v)) ∘ Int.fract) (t / 4) := by
    funext t
    have h4 : 4 * Int.fract (t / 4) = t - 4 * ⌊t / 4⌋ := by
      rw [Int.fract]
      ring
    simp only [Function.comp, h4]
    rfl
  rw [e]
  exact hG.comp (continuous_id.div_const 4)

/-- Every boundary point of the unit square has the distance `1 / 2` from the centre of the
square, in the maximum norm. -/
theorem norm_perimPoint_sub (t : ℝ) : ‖perimPoint t - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ = 1 / 2 := by
  have key : ∀ x y : ℝ, (|x| ≤ 1 / 2 ∧ |y| = 1 / 2) ∨ (|x| = 1 / 2 ∧ |y| ≤ 1 / 2) →
      max |x| |y| = 1 / 2 := by
    rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rw [hy]
      exact max_eq_right hx
    · rw [hx]
      exact max_eq_left hy
  obtain ⟨u, q, h0, h4, rfl⟩ := exists_eq_add_four_mul_intCast t
  rw [perimPoint_add_four_mul_intCast, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  apply key
  rcases le_total u 1 with h1 | h1
  · rw [perimPoint_bottom ⟨h0, h1⟩]
    exact Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, by norm_num [abs_of_neg]⟩
  rcases le_total u 2 with h2 | h2
  · rw [perimPoint_of_mem_Icc_one_two ⟨h1, h2⟩]
    exact Or.inr ⟨by norm_num [abs_of_pos], abs_le.2 ⟨by dsimp only; linarith,
      by dsimp only; linarith⟩⟩
  rcases le_total u 3 with h3 | h3
  · rw [perimPoint_of_mem_Icc_two_three ⟨h2, h3⟩]
    exact Or.inl ⟨abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩,
      by norm_num [abs_of_pos]⟩
  · rw [perimPoint_of_mem_Icc_three_four ⟨h3, h4.le⟩]
    exact Or.inr ⟨by norm_num [abs_of_neg], abs_le.2 ⟨by dsimp only; linarith,
      by dsimp only; linarith⟩⟩

/-- The parametrisation of the boundary of the unit square is injective up to its period `4`. -/
theorem exists_int_of_perimPoint_eq {s t : ℝ} (h : perimPoint s = perimPoint t) :
    ∃ n : ℤ, s - t = 4 * n := by
  obtain ⟨u, q, hu0, hu4, rfl⟩ := exists_eq_add_four_mul_intCast s
  obtain ⟨v, q', hv0, hv4, rfl⟩ := exists_eq_add_four_mul_intCast t
  rw [perimPoint_add_four_mul_intCast, perimPoint_add_four_mul_intCast,
    perimPoint_of_lt_four hu0 hu4, perimPoint_of_lt_four hv0 hv4] at h
  have huv : u = v := by
    split_ifs at h <;>
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      linarith
  exact ⟨q - q', by rw [huv]; push_cast; ring⟩

/-- **Crossing sets.**  Let `K` and `L` be path connected sets of the plane such that every point
of `L` lies between two points of `K` in its first coordinate, and every point of `K` lies between
two points of `L` in its second coordinate.  Then `K` and `L` have a common point. -/
theorem exists_mem_inter_of_crossing {K L : Set (ℝ × ℝ)} (hK : IsPathConnected K)
    (hL : IsPathConnected L) {p₀ p₁ q₀ q₁ : ℝ × ℝ} (hp₀ : p₀ ∈ K) (hp₁ : p₁ ∈ K) (hq₀ : q₀ ∈ L)
    (hq₁ : q₁ ∈ L) (h1 : ∀ y ∈ L, p₀.1 ≤ y.1 ∧ y.1 ≤ p₁.1)
    (h2 : ∀ x ∈ K, q₀.2 ≤ x.2 ∧ x.2 ≤ q₁.2) : (K ∩ L).Nonempty := by
  obtain ⟨γ, hγ⟩ := hK.joinedIn p₀ hp₀ p₁ hp₁
  obtain ⟨δ, hδ⟩ := hL.joinedIn q₀ hq₀ q₁ hq₁
  have hγe : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t ∈ K := fun t ht => by
    rw [γ.extend_apply ht]
    exact hγ _
  have hδe : ∀ t ∈ Icc (0 : ℝ) 1, δ.extend t ∈ L := fun t ht => by
    rw [δ.extend_apply ht]
    exact hδ _
  obtain ⟨s, hs, t, ht, h⟩ := exists_eq_of_crossing γ.continuous_extend.continuousOn
    δ.continuous_extend.continuousOn
    (fun t ht => by rw [γ.extend_zero, γ.extend_one]; exact h1 _ (hδe t ht))
    (fun s hs => by rw [δ.extend_zero, δ.extend_one]; exact h2 _ (hγe s hs))
  exact ⟨γ.extend s, hγe s hs, h ▸ hδe t ht⟩

/-- The point at the level `r` on the ray from the centre of the unit square through the point
`perimPoint θ` of its boundary: the boundary of the square, scaled by the factor `r` from the
centre. -/
def collarPoint (r θ : ℝ) : ℝ × ℝ :=
  ((1 / 2 : ℝ), (1 / 2 : ℝ)) + r • (perimPoint θ - ((1 / 2 : ℝ), (1 / 2 : ℝ)))

/-- The level `1` is the boundary of the unit square. -/
theorem collarPoint_one (θ : ℝ) : collarPoint 1 θ = perimPoint θ := by
  rw [collarPoint, one_smul, add_sub_cancel]

/-- The points of the level `r` lie at the distance `r / 2` from the centre of the unit
square. -/
theorem norm_collarPoint_sub {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖collarPoint r θ - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ = r / 2 := by
  rw [collarPoint, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, norm_perimPoint_sub]
  ring

/-- A point outside the centre determines its level, and its parameter up to the period `4`. -/
theorem eq_of_collarPoint_eq {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r')
    (h : collarPoint r θ = collarPoint r' θ') : r = r' ∧ ∃ n : ℤ, θ - θ' = 4 * n := by
  have h1 : r = r' := by
    have h2 := congrArg (fun p : ℝ × ℝ => ‖p - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖) h
    simp only [norm_collarPoint_sub hr.le, norm_collarPoint_sub hr'] at h2
    linarith
  subst h1
  exact ⟨rfl, exists_int_of_perimPoint_eq
    (sub_left_injective (smul_right_injective _ hr.ne' (add_left_cancel h)))⟩

/-- The points of the closed unit square lie at a distance at most `1 / 2` from its centre. -/
theorem norm_sub_center_le_of_mem_Icc {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    ‖p - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ ≤ 1 / 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The path which leaves the unit square at the point `perimPoint θ₀` of its boundary along the
ray from the centre, up to the level `ρ`, runs at this level to the ray through `perimPoint θ₁`,
and follows this ray up to the level `4`; its parameter runs through `[0, 3]`. -/
def collarPath (ρ θ₀ θ₁ τ : ℝ) : ℝ × ℝ :=
  collarPoint (1 + (ρ - 1) * min τ 1 + (4 - ρ) * max (τ - 2) 0)
    (θ₀ + (θ₁ - θ₀) * max 0 (min (τ - 1) 1))

/-- The paths `collarPath` are continuous. -/
theorem continuous_collarPath (ρ θ₀ θ₁ : ℝ) : Continuous (collarPath ρ θ₀ θ₁) := by
  have h1 : Continuous fun τ : ℝ => 1 + (ρ - 1) * min τ 1 + (4 - ρ) * max (τ - 2) 0 := by
    fun_prop
  have h2 : Continuous fun τ : ℝ => θ₀ + (θ₁ - θ₀) * max 0 (min (τ - 1) 1) := by fun_prop
  exact continuous_const.add (h1.smul ((continuous_perimPoint.comp h2).sub continuous_const))

/-- The path `collarPath` starts on the boundary of the unit square. -/
theorem collarPath_zero (ρ θ₀ θ₁ : ℝ) : collarPath ρ θ₀ θ₁ 0 = perimPoint θ₀ := by
  rw [collarPath, ← collarPoint_one]
  congr 1 <;> norm_num

/-- The path `collarPath` ends at the level `4`. -/
theorem collarPath_three (ρ θ₀ θ₁ : ℝ) : collarPath ρ θ₀ θ₁ 3 = collarPoint 4 θ₁ := by
  rw [collarPath]
  congr 1 <;> norm_num

/-- The levels and the parameters of the points of the path `collarPath`: below the level `ρ` the
parameter is that of the first ray, above it that of the second ray. -/
theorem exists_collarPath_eq {ρ : ℝ} (hρ : 1 < ρ) (hρ' : ρ < 4) (θ₀ θ₁ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 3) :
    ∃ r θ, collarPath ρ θ₀ θ₁ τ = collarPoint r θ ∧ 1 ≤ r ∧ r ≤ 4 ∧ θ ∈ uIcc θ₀ θ₁ ∧
      (r < ρ → θ = θ₀) ∧ (ρ < r → θ = θ₁) := by
  obtain ⟨h0, h3⟩ := hτ
  refine ⟨_, _, rfl, ?_⟩
  rcases le_total τ 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : τ - 2 ≤ 0),
      min_eq_left (by linarith : τ - 1 ≤ 1), max_eq_left (by linarith : τ - 1 ≤ 0)]
    exact ⟨by nlinarith, by nlinarith, by simp, fun _ => by ring,
      fun h' => absurd h' (by nlinarith)⟩
  · rcases le_total τ 2 with h' | h'
    · rw [min_eq_right h, max_eq_right (by linarith : τ - 2 ≤ 0),
        min_eq_left (by linarith : τ - 1 ≤ 1), max_eq_right (by linarith : 0 ≤ τ - 1)]
      refine ⟨by linarith, by linarith, ?_, fun h'' => absurd h'' (by linarith),
        fun h'' => absurd h'' (by linarith)⟩
      rcases le_total θ₀ θ₁ with hθ | hθ
      · exact mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)
    · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ τ - 2),
        min_eq_right (by linarith : 1 ≤ τ - 1), max_eq_right zero_le_one]
      exact ⟨by nlinarith, by nlinarith, by simp, fun h'' => absurd h'' (by nlinarith),
        fun _ => by ring⟩

/-- A point of the path `collarPath` which lies in the closed unit square is the starting
point. -/
theorem collarPath_eq_of_mem_Icc {ρ : ℝ} (hρ : 1 < ρ) (hρ' : ρ < 4) (θ₀ θ₁ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 3) (h : collarPath ρ θ₀ θ₁ τ ∈ Icc (0 : ℝ × ℝ) 1) :
    collarPath ρ θ₀ θ₁ τ = perimPoint θ₀ := by
  obtain ⟨r, θ, e, hr1, -, -, hlt, -⟩ := exists_collarPath_eq hρ hρ' θ₀ θ₁ hτ
  rw [e] at h ⊢
  have h' := norm_sub_center_le_of_mem_Icc h
  rw [norm_collarPoint_sub (by linarith)] at h'
  have hr : r = 1 := by linarith
  rw [hlt (by linarith), hr, collarPoint_one]

/-- The path `collarPath` stays within the distance `2` from the centre of the unit square. -/
theorem norm_collarPath_sub_le {ρ : ℝ} (hρ : 1 < ρ) (hρ' : ρ < 4) (θ₀ θ₁ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 3) : ‖collarPath ρ θ₀ θ₁ τ - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ ≤ 2 := by
  obtain ⟨r, θ, e, hr1, hr4, -⟩ := exists_collarPath_eq hρ hρ' θ₀ θ₁ hτ
  rw [e, norm_collarPoint_sub (by linarith)]
  linarith

/-- Two paths `collarPath` which turn at different levels are disjoint, if the parameters of the
rays of the lower one differ from the first parameter of the upper one by less than a period, to
the same side, and the parameters of the rays of the upper one differ from the second parameter of
the lower one by less than a period, to the same side. -/
theorem collarPath_ne {ρ ρ' θ₀ θ₁ φ₀ φ₁ : ℝ} (hρ : 1 < ρ) (hρρ' : ρ < ρ') (hρ' : ρ' < 4)
    (h₁ : θ₀ ∈ Ioo (φ₀ - 4) φ₀ ∧ θ₁ ∈ Ioo (φ₀ - 4) φ₀ ∨
      θ₀ ∈ Ioo φ₀ (φ₀ + 4) ∧ θ₁ ∈ Ioo φ₀ (φ₀ + 4))
    (h₂ : φ₀ ∈ Ioo (θ₁ - 4) θ₁ ∧ φ₁ ∈ Ioo (θ₁ - 4) θ₁ ∨
      φ₀ ∈ Ioo θ₁ (θ₁ + 4) ∧ φ₁ ∈ Ioo θ₁ (θ₁ + 4))
    {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 3) (hτ' : τ' ∈ Icc (0 : ℝ) 3) :
    collarPath ρ θ₀ θ₁ τ ≠ collarPath ρ' φ₀ φ₁ τ' := by
  obtain ⟨r, θ, e, hr1, -, hθ, hlt, hgt⟩ :=
    exists_collarPath_eq hρ (hρρ'.trans hρ') θ₀ θ₁ hτ
  obtain ⟨r', θ', e', hr1', -, hθ', hlt', hgt'⟩ :=
    exists_collarPath_eq (hρ.trans hρρ') hρ' φ₀ φ₁ hτ'
  rw [e, e']
  intro h
  obtain ⟨rfl, n, hn⟩ := eq_of_collarPoint_eq (by linarith) (by linarith) h
  -- two parameters which differ by a multiple of `4` and by less than `4` are equal
  have key : ∀ x y : ℝ, x - y = 4 * n → -4 < x - y → x - y < 4 → x = y := by
    intro x y hxy hlo hhi
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    have h0 : n = 0 := by omega
    rw [h0, Int.cast_zero, mul_zero] at hxy
    exact sub_eq_zero.mp hxy
  rw [mem_uIcc] at hθ hθ'
  simp only [mem_Ioo] at h₁ h₂
  rcases le_or_gt r ρ with hr | hr
  · have e1 : θ' = φ₀ := hlt' (by linarith)
    subst e1
    rcases h₁ with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩ <;>
      rcases hθ with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      linarith [key θ θ' hn (by linarith) (by linarith)]
  · have e1 : θ = θ₁ := hgt hr
    subst e1
    rcases h₂ with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩ <;>
      rcases hθ' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      linarith [key θ θ' hn (by linarith) (by linarith)]

/-- Paths with linked end points meet, in the case where the end points of the first path can be
moved along the boundary of the square to its left and to its right side without passing an end
point of the second path. -/
theorem exists_eq_of_linked_of_mem {P Q : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1)) (hPs : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Icc (0 : ℝ × ℝ) 1)
    (hQs : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ × ℝ) 1) {a a' b b' α α' : ℝ}
    (ha : P 0 = perimPoint a) (ha' : P 1 = perimPoint a') (hb : Q 0 = perimPoint b)
    (hb' : Q 1 = perimPoint b') (h1 : a < b) (h2 : b < a') (h3 : a' < b') (h4 : b' < a + 4)
    (hα : α ∈ Icc (-1 : ℝ) 0) (hα' : α' ∈ Icc (1 : ℝ) 2) (h5 : b' - 4 < α) (h6 : α < b)
    (h7 : b < α') (h8 : α' < b') :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, P t = Q t' := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hα'0, hα'1⟩ := hα'
  -- the paths, prolonged outside the square: the first one to the far left and the far right,
  -- the second one to the far bottom and the far top
  set K : Set (ℝ × ℝ) :=
    P '' Icc 0 1 ∪ collarPath 2 a α '' Icc 0 3 ∪ collarPath 2 a' α' '' Icc 0 3 with hK
  set L : Set (ℝ × ℝ) :=
    Q '' Icc 0 1 ∪ collarPath 3 b (1 / 2) '' Icc 0 3 ∪ collarPath 3 b' (5 / 2) '' Icc 0 3 with hL
  have hI : IsPathConnected (Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).isPathConnected (nonempty_Icc.2 zero_le_one)
  have hI3 : IsPathConnected (Icc (0 : ℝ) 3) :=
    (convex_Icc 0 3).isPathConnected (nonempty_Icc.2 (by norm_num))
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have n0 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have n3 : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hKc : IsPathConnected K := by
    refine ((hI.image' hP).union (hI3.image' (continuous_collarPath 2 a α).continuousOn)
      ⟨P 0, ⟨0, m0, rfl⟩, ⟨0, n0, ?_⟩⟩).union
      (hI3.image' (continuous_collarPath 2 a' α').continuousOn)
      ⟨P 1, Or.inl ⟨1, m1, rfl⟩, ⟨0, n0, ?_⟩⟩
    · rw [collarPath_zero, ha]
    · rw [collarPath_zero, ha']
  have hLc : IsPathConnected L := by
    refine ((hI.image' hQ).union (hI3.image' (continuous_collarPath 3 b (1 / 2)).continuousOn)
      ⟨Q 0, ⟨0, m0, rfl⟩, ⟨0, n0, ?_⟩⟩).union
      (hI3.image' (continuous_collarPath 3 b' (5 / 2)).continuousOn)
      ⟨Q 1, Or.inl ⟨1, m1, rfl⟩, ⟨0, n0, ?_⟩⟩
    · rw [collarPath_zero, hb]
    · rw [collarPath_zero, hb']
  -- both sets lie in the square of the level `4`
  have hbd : ∀ x : ℝ × ℝ, ‖x - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ ≤ 2 →
      (-3 / 2 ≤ x.1 ∧ x.1 ≤ 5 / 2) ∧ -3 / 2 ≤ x.2 ∧ x.2 ≤ 5 / 2 := by
    intro x hx
    have hx1 := abs_le.1 ((norm_fst_le (x - ((1 / 2 : ℝ), (1 / 2 : ℝ)))).trans hx)
    have hx2 := abs_le.1 ((norm_snd_le (x - ((1 / 2 : ℝ), (1 / 2 : ℝ)))).trans hx)
    simp only [Prod.fst_sub, Prod.snd_sub] at hx1 hx2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hKb : ∀ x ∈ K, ‖x - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ ≤ 2 := by
    rintro x ((⟨s, hs, rfl⟩ | ⟨τ, hτ, rfl⟩) | ⟨τ, hτ, rfl⟩)
    · exact (norm_sub_center_le_of_mem_Icc (hPs s hs)).trans (by norm_num)
    · exact norm_collarPath_sub_le (by norm_num) (by norm_num) _ _ hτ
    · exact norm_collarPath_sub_le (by norm_num) (by norm_num) _ _ hτ
  have hLb : ∀ x ∈ L, ‖x - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ ≤ 2 := by
    rintro x ((⟨s, hs, rfl⟩ | ⟨τ, hτ, rfl⟩) | ⟨τ, hτ, rfl⟩)
    · exact (norm_sub_center_le_of_mem_Icc (hQs s hs)).trans (by norm_num)
    · exact norm_collarPath_sub_le (by norm_num) (by norm_num) _ _ hτ
    · exact norm_collarPath_sub_le (by norm_num) (by norm_num) _ _ hτ
  -- the four ends of the prolonged paths lie on the four sides of that square
  have e₀ : (collarPoint 4 α).1 = -3 / 2 := by
    have h := perimPoint_left (t := -α) ⟨by linarith, by linarith⟩
    rw [show (4 : ℝ) - -α = α + 4 by ring, perimPoint_add_four] at h
    simp only [collarPoint, h, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    norm_num
  have e₁ : (collarPoint 4 α').1 = 5 / 2 := by
    simp only [collarPoint, perimPoint_of_mem_Icc_one_two ⟨hα'0, hα'1⟩, Prod.fst_add,
      Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    norm_num
  have e₂ : (collarPoint 4 (1 / 2)).2 = -3 / 2 := by
    simp only [collarPoint, perimPoint_bottom (t := 1 / 2) ⟨by norm_num, by norm_num⟩,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    norm_num
  have e₃ : (collarPoint 4 (5 / 2)).2 = 5 / 2 := by
    simp only [collarPoint, perimPoint_of_mem_Icc_two_three (t := 5 / 2) ⟨by norm_num, by norm_num⟩,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    norm_num
  obtain ⟨x, hxK, hxL⟩ := exists_mem_inter_of_crossing hKc hLc
    (p₀ := collarPoint 4 α) (p₁ := collarPoint 4 α') (q₀ := collarPoint 4 (1 / 2))
    (q₁ := collarPoint 4 (5 / 2))
    (Or.inl (Or.inr ⟨3, n3, collarPath_three _ _ _⟩)) (Or.inr ⟨3, n3, collarPath_three _ _ _⟩)
    (Or.inl (Or.inr ⟨3, n3, collarPath_three _ _ _⟩)) (Or.inr ⟨3, n3, collarPath_three _ _ _⟩)
    (fun y hy => by rw [e₀, e₁]; exact (hbd y (hLb y hy)).1)
    (fun x hx => by rw [e₂, e₃]; exact (hbd x (hKb x hx)).2)
  -- a common point of the prolonged paths is a common point of the paths
  rcases hxK with (⟨s, hs, rfl⟩ | ⟨τ, hτ, rfl⟩) | ⟨τ, hτ, rfl⟩ <;>
    rcases hxL with (⟨t, ht, e⟩ | ⟨τ', hτ', e⟩) | ⟨τ', hτ', e⟩
  · exact ⟨s, hs, t, ht, e.symm⟩
  · refine ⟨s, hs, 0, m0, ?_⟩
    rw [← e, hb]
    exact collarPath_eq_of_mem_Icc (by norm_num) (by norm_num) _ _ hτ' (e ▸ hPs s hs)
  · refine ⟨s, hs, 1, m1, ?_⟩
    rw [← e, hb']
    exact collarPath_eq_of_mem_Icc (by norm_num) (by norm_num) _ _ hτ' (e ▸ hPs s hs)
  · refine ⟨0, m0, t, ht, ?_⟩
    rw [e, ha]
    exact (collarPath_eq_of_mem_Icc (by norm_num) (by norm_num) _ _ hτ (e ▸ hQs t ht)).symm
  · exact absurd e.symm (collarPath_ne (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) hτ hτ')
  · exact absurd e.symm (collarPath_ne (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) hτ hτ')
  · refine ⟨1, m1, t, ht, ?_⟩
    rw [e, ha']
    exact (collarPath_eq_of_mem_Icc (by norm_num) (by norm_num) _ _ hτ (e ▸ hQs t ht)).symm
  · exact absurd e.symm (collarPath_ne (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) hτ hτ')
  · exact absurd e.symm (collarPath_ne (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) hτ hτ')

/-- The quarter turn of the plane about the centre of the unit square. -/
def perimTurn (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - p.2, p.1)

/-- The quarter turn is continuous. -/
theorem continuous_perimTurn : Continuous perimTurn := by
  unfold perimTurn
  fun_prop

/-- The quarter turn is injective. -/
theorem perimTurn_injective : Function.Injective perimTurn := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [perimTurn] at h1 h2
  exact Prod.ext h2 (by linarith)

/-- The quarter turn maps the closed unit square to itself. -/
theorem perimTurn_mem_Icc {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    perimTurn p ∈ Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [perimTurn, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_one, Prod.snd_one] <;> linarith

/-- The quarter turns move the points of the boundary of the unit square on by the side
length. -/
theorem iterate_perimTurn_perimPoint (n : ℕ) (t : ℝ) :
    perimTurn^[n] (perimPoint t) = perimPoint (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, perimTurn, ← perimPoint_add_one]
    congr 1
    push_cast
    ring

/-- **Linked end points.**  Two paths in the closed unit square whose end points lie on the
boundary of the square and are linked there (going round the boundary one meets an end point of
the first path, one of the second, the other one of the first, the other one of the second)
have a common point. -/
theorem exists_eq_of_linked {P Q : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1)) (hPs : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Icc (0 : ℝ × ℝ) 1)
    (hQs : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ × ℝ) 1) {a a' b b' : ℝ}
    (ha : P 0 = perimPoint a) (ha' : P 1 = perimPoint a') (hb : Q 0 = perimPoint b)
    (hb' : Q 1 = perimPoint b') (h1 : a < b) (h2 : b < a') (h3 : a' < b') (h4 : b' < a + 4) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, P t = Q t' := by
  -- a side of the square, of number `j`, which meets the arc of the boundary from `b` to `b'`,
  -- while the opposite side meets the arc from `b' - 4` to `b`
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ :
      ∃ j : ℤ, b - 1 < j ∧ b' - 3 < j ∧ (j : ℝ) < b + 2 ∧ (j : ℝ) < b' := by
    have hlt := Int.lt_floor_add_one (max (b - 1) (b' - 3))
    have hle := Int.floor_le (max (b - 1) (b' - 3))
    have hM1 : max (b - 1) (b' - 3) < b + 1 := max_lt (by linarith) (by linarith)
    have hM2 : max (b - 1) (b' - 3) < b' - 1 := max_lt (by linarith) (by linarith)
    refine ⟨⌊max (b - 1) (b' - 3)⌋ + 1, ?_, ?_, ?_, ?_⟩ <;> push_cast
    · linarith [le_max_left (b - 1) (b' - 3)]
    · linarith [le_max_right (b - 1) (b' - 3)]
    · linarith
    · linarith
  -- after `n` quarter turns this is the right side
  obtain ⟨n, k, hnk⟩ : ∃ n : ℕ, ∃ k : ℤ, j + n = 1 + 4 * k :=
    ⟨((1 - j) % 4).toNat, (j + (1 - j) % 4 - 1) / 4, by omega⟩
  have hnk' : (j : ℝ) + n = 1 + 4 * k := by exact_mod_cast hnk
  have hRp : ∀ t, perimTurn^[n] (perimPoint t) = perimPoint (t + n - 4 * k) := fun t => by
    rw [iterate_perimTurn_perimPoint, ← perimPoint_add_four_mul_intCast (t + n) (-k)]
    congr 1
    push_cast
    ring
  have hRs : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, perimTurn^[n] p ∈ Icc (0 : ℝ × ℝ) 1 := fun p hp =>
    Function.Iterate.rec (fun q => q ∈ Icc (0 : ℝ × ℝ) 1) hp (fun _ => perimTurn_mem_Icc) n
  have hlt1 : max (b' + n - 4 * k - 4) (-1) < min (b + n - 4 * k) 0 :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num))
  have hlt2 : max (b + n - 4 * k) 1 < min (b' + n - 4 * k) 2 :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num))
  obtain ⟨s, hs, t, ht, h⟩ := exists_eq_of_linked_of_mem (P := perimTurn^[n] ∘ P)
    (Q := perimTurn^[n] ∘ Q) (a := a + n - 4 * k) (a' := a' + n - 4 * k) (b := b + n - 4 * k)
    (b' := b' + n - 4 * k) (α := (max (b' + n - 4 * k - 4) (-1) + min (b + n - 4 * k) 0) / 2)
    (α' := (max (b + n - 4 * k) 1 + min (b' + n - 4 * k) 2) / 2)
    ((continuous_perimTurn.iterate n).comp_continuousOn hP)
    ((continuous_perimTurn.iterate n).comp_continuousOn hQ)
    (fun t ht => hRs _ (hPs t ht)) (fun t ht => hRs _ (hQs t ht))
    (by rw [Function.comp_apply, ha, hRp]) (by rw [Function.comp_apply, ha', hRp])
    (by rw [Function.comp_apply, hb, hRp]) (by rw [Function.comp_apply, hb', hRp])
    (by linarith) (by linarith) (by linarith) (by linarith)
    ⟨by linarith [le_max_right (b' + n - 4 * k - 4) (-1)],
      by linarith [min_le_right (b + n - 4 * k) 0]⟩
    ⟨by linarith [le_max_right (b + n - 4 * k) 1], by linarith [min_le_right (b' + n - 4 * k) 2]⟩
    (by linarith [le_max_left (b' + n - 4 * k - 4) (-1)])
    (by linarith [min_le_left (b + n - 4 * k) 0])
    (by linarith [le_max_left (b + n - 4 * k) 1])
    (by linarith [min_le_left (b' + n - 4 * k) 2])
  exact ⟨s, hs, t, ht, perimTurn_injective.iterate n h⟩

/-- The determinant of `p' - p` and `x - p`: it vanishes for `x` on the line through `p` and
`p'` and is positive for `x` to the left of this line, seen from `p` in the direction of `p'`. -/
def chordSide (p p' x : ℝ × ℝ) : ℝ :=
  (p'.1 - p.1) * (x.2 - p.2) - (p'.2 - p.2) * (x.1 - p.1)

/-- The side of a boundary point of the unit square with respect to a chord does not change when
the three parameters advance by one side length. -/
theorem chordSide_perimPoint_add_one (a a' b : ℝ) :
    chordSide (perimPoint (a + 1)) (perimPoint (a' + 1)) (perimPoint (b + 1)) =
      chordSide (perimPoint a) (perimPoint a') (perimPoint b) := by
  simp only [perimPoint_add_one, chordSide]
  ring

/-- The side of a boundary point of the unit square with respect to a chord does not change when
the three parameters advance by the same integer. -/
theorem chordSide_perimPoint_add_intCast (a a' b : ℝ) (n : ℤ) :
    chordSide (perimPoint (a + n)) (perimPoint (a' + n)) (perimPoint (b + n)) =
      chordSide (perimPoint a) (perimPoint a') (perimPoint b) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e := chordSide_perimPoint_add_one (a + (n : ℤ)) (a' + (n : ℤ)) (b + (n : ℤ))
    rw [ih] at e
    rw [← e]
    push_cast
    simp only [add_assoc]
  | pred n ih =>
    have e := chordSide_perimPoint_add_one (a + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      (a' + ((-(n : ℤ) - 1 : ℤ) : ℝ)) (b + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [← ih, ← e]
    push_cast
    simp only [add_assoc, sub_add_cancel]

/-- A chord of the unit square from a point `a` of the bottom side to a point `a'` of another
side, neither of them a corner: the boundary points between `a` and `a'` lie strictly to its
right, those between `a'` and `a + 4` strictly to its left. -/
theorem chordSide_perimPoint_of_mem_Ioo {a a' b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (h1 : 1 < a') (h4 : a' < 4) (h2 : a' ≠ 2) (h3 : a' ≠ 3) (hb : a < b) (hb' : b < a + 4) :
    (b < a' → chordSide (perimPoint a) (perimPoint a') (perimPoint b) < 0) ∧
      (a' < b → 0 < chordSide (perimPoint a) (perimPoint a') (perimPoint b)) := by
  have hA' : ∃ x' y', perimPoint a' = (x', y') ∧ ((x' = 1 ∧ y' = a' - 1 ∧ a' < 2) ∨
      (x' = 3 - a' ∧ y' = 1 ∧ 2 < a' ∧ a' < 3) ∨ (x' = 0 ∧ y' = 4 - a' ∧ 3 < a')) := by
    rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨_, _, perimPoint_of_mem_Icc_one_two ⟨h1.le, h.le⟩, Or.inl ⟨rfl, rfl, h⟩⟩
    rcases lt_or_gt_of_ne h3 with h' | h'
    · exact ⟨_, _, perimPoint_of_mem_Icc_two_three ⟨h.le, h'.le⟩,
        Or.inr (Or.inl ⟨rfl, rfl, h, h'⟩)⟩
    · exact ⟨_, _, perimPoint_of_mem_Icc_three_four ⟨h'.le, h4.le⟩,
        Or.inr (Or.inr ⟨rfl, rfl, h'⟩)⟩
  have hB : ∃ x y, perimPoint b = (x, y) ∧ ((x = b ∧ y = 0 ∧ b ≤ 1) ∨
      (x = 1 ∧ y = b - 1 ∧ 1 ≤ b ∧ b ≤ 2) ∨ (x = 3 - b ∧ y = 1 ∧ 2 ≤ b ∧ b ≤ 3) ∨
      (x = 0 ∧ y = 4 - b ∧ 3 ≤ b ∧ b ≤ 4) ∨ (x = b - 4 ∧ y = 0 ∧ 4 ≤ b)) := by
    rcases le_total b 1 with h | h
    · exact ⟨_, _, perimPoint_bottom ⟨by linarith, h⟩, Or.inl ⟨rfl, rfl, h⟩⟩
    rcases le_total b 2 with h' | h'
    · exact ⟨_, _, perimPoint_of_mem_Icc_one_two ⟨h, h'⟩,
        Or.inr (Or.inl ⟨rfl, rfl, h, h'⟩)⟩
    rcases le_total b 3 with h'' | h''
    · exact ⟨_, _, perimPoint_of_mem_Icc_two_three ⟨h', h''⟩,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h', h''⟩))⟩
    rcases le_total b 4 with h''' | h'''
    · exact ⟨_, _, perimPoint_of_mem_Icc_three_four ⟨h'', h'''⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h'', h'''⟩)))⟩
    · exact ⟨_, _, perimPoint_of_mem_Icc_four_five ⟨h''', by linarith⟩,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h'''⟩)))⟩
  obtain ⟨x', y', eA', hA'⟩ := hA'
  obtain ⟨x, y, eB, hB⟩ := hB
  rw [perimPoint_bottom ⟨ha0.le, ha1.le⟩, eA', eB]
  simp only [chordSide]
  rcases hA' with ⟨rfl, rfl, hA'⟩ | ⟨rfl, rfl, hA', hA''⟩ | ⟨rfl, rfl, hA'⟩
  · rcases hB with ⟨rfl, rfl, hB⟩ | ⟨rfl, rfl, hB, hB'⟩ | ⟨rfl, rfl, hB, hB'⟩ |
      ⟨rfl, rfl, hB, hB'⟩ | ⟨rfl, rfl, hB⟩ <;> constructor <;> intro hlt <;> nlinarith
  · rcases hB with ⟨rfl, rfl, hB⟩ | ⟨rfl, rfl, hB, hB'⟩ | ⟨rfl, rfl, hB, hB'⟩ |
      ⟨rfl, rfl, hB, hB'⟩ | ⟨rfl, rfl, hB⟩
    · constructor <;> intro hlt <;> nlinarith
    · refine ⟨fun _ => ?_, fun hlt => by linarith⟩
      rcases le_total b (3 / 2) with h | h <;>
        nlinarith [mul_nonneg (sub_pos.2 ha1).le (sub_nonneg.2 hB'),
          mul_nonneg (sub_pos.2 hA').le (sub_nonneg.2 hB),
          mul_nonneg (sub_pos.2 ha1).le (sub_nonneg.2 h),
          mul_nonneg (sub_pos.2 hA').le (sub_nonneg.2 h)]
    · constructor <;> intro hlt <;> nlinarith
    · refine ⟨fun hlt => by linarith, fun _ => ?_⟩
      rcases le_total b (7 / 2) with h | h <;>
        nlinarith [mul_nonneg (sub_pos.2 hA'').le (sub_nonneg.2 hB'),
          mul_nonneg ha0.le (sub_nonneg.2 hB), mul_nonneg (sub_pos.2 hA'').le (sub_nonneg.2 h),
          mul_nonneg ha0.le (sub_nonneg.2 h)]
    · constructor <;> intro hlt <;> nlinarith
  · rcases hB with ⟨rfl, rfl, hB⟩ | ⟨rfl, rfl, hB, hB'⟩ | ⟨rfl, rfl, hB, hB'⟩ |
      ⟨rfl, rfl, hB, hB'⟩ | ⟨rfl, rfl, hB⟩ <;> constructor <;> intro hlt <;> nlinarith

/-- A chord of the unit square whose end points `a` and `a'` are not corners and lie on
different sides: the boundary points between `a` and `a'` lie strictly to its right, those
between `a'` and `a + 4` strictly to its left. -/
theorem chordSide_perimPoint {a a' b : ℝ} (ha : a < a') (ha' : a' < a + 4)
    (hside : ⌊a⌋ ≠ ⌊a'⌋) (hside' : ⌊a'⌋ ≠ ⌊a⌋ + 4) (hna : ∀ m : ℤ, a ≠ m)
    (hna' : ∀ m : ℤ, a' ≠ m) (hb : a < b) (hb' : b < a + 4) :
    (b < a' → chordSide (perimPoint a) (perimPoint a') (perimPoint b) < 0) ∧
      (a' < b → 0 < chordSide (perimPoint a) (perimPoint a') (perimPoint b)) := by
  have e := chordSide_perimPoint_add_intCast (a - ⌊a⌋) (a' - ⌊a⌋) (b - ⌊a⌋) ⌊a⌋
  simp only [sub_add_cancel] at e
  rw [e]
  have h0 : 0 < a - ⌊a⌋ := sub_pos.2 (lt_of_le_of_ne (Int.floor_le a) (Ne.symm (hna _)))
  have h1 : a - ⌊a⌋ < 1 := by linarith [Int.lt_floor_add_one a]
  have hle : ⌊a⌋ + 1 ≤ ⌊a'⌋ := by
    have := Int.floor_le_floor ha.le
    omega
  have hle' : ⌊a'⌋ ≤ ⌊a⌋ + 3 := by
    have : ⌊a'⌋ < ⌊a⌋ + 5 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Int.floor_le a]
    omega
  have h2 : 1 < a' - ⌊a⌋ := by
    have h : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ a' := le_trans (by exact_mod_cast hle) (Int.floor_le a')
    have h' := lt_of_le_of_ne h (Ne.symm (hna' _))
    push_cast at h'
    linarith
  have h3 : a' - ⌊a⌋ < 4 := by
    have h : (⌊a'⌋ : ℝ) ≤ ((⌊a⌋ + 3 : ℤ) : ℝ) := by exact_mod_cast hle'
    push_cast at h
    linarith [Int.lt_floor_add_one a']
  have h4 : a' - ⌊a⌋ ≠ 2 := fun h => hna' (⌊a⌋ + 2) (by push_cast; linarith)
  have h5 : a' - ⌊a⌋ ≠ 3 := fun h => hna' (⌊a⌋ + 3) (by push_cast; linarith)
  have key := chordSide_perimPoint_of_mem_Ioo (b := b - ⌊a⌋) h0 h1 h2 h3 h4 h5 (by linarith)
    (by linarith)
  exact ⟨fun h => key.1 (by linarith), fun h => key.2 (by linarith)⟩

/-- The chord from `p` to `p'` lies on the line through `p` and `p'`. -/
theorem chordSide_eq_zero_of_mem_segment {p p' x : ℝ × ℝ} (hx : x ∈ segment ℝ p p') :
    chordSide p p' x = 0 := by
  obtain ⟨s, s', -, -, hss, rfl⟩ := hx
  obtain rfl : s = 1 - s' := by linarith
  simp only [chordSide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- Two points strictly to the right of a line: so is the segment between them. -/
theorem chordSide_neg_of_mem_segment {p p' q q' x : ℝ × ℝ} (hq : chordSide p p' q < 0)
    (hq' : chordSide p p' q' < 0) (hx : x ∈ segment ℝ q q') : chordSide p p' x < 0 := by
  obtain ⟨s, s', hs, hs', hss, rfl⟩ := hx
  have e : chordSide p p' (s • q + s' • q') =
      s * chordSide p p' q + s' * chordSide p p' q' := by
    obtain rfl : s = 1 - s' := by linarith
    simp only [chordSide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [e]
  rcases hs.eq_or_lt with h | h
  · obtain rfl : s' = 1 := by linarith
    rw [← h]
    linarith
  · nlinarith [mul_nonneg hs' (neg_pos.2 hq').le, mul_pos h (neg_pos.2 hq)]

/-- Two points strictly to the left of a line: so is the segment between them. -/
theorem chordSide_pos_of_mem_segment {p p' q q' x : ℝ × ℝ} (hq : 0 < chordSide p p' q)
    (hq' : 0 < chordSide p p' q') (hx : x ∈ segment ℝ q q') : 0 < chordSide p p' x := by
  obtain ⟨s, s', hs, hs', hss, rfl⟩ := hx
  have e : chordSide p p' (s • q + s' • q') =
      s * chordSide p p' q + s' * chordSide p p' q' := by
    obtain rfl : s = 1 - s' := by linarith
    simp only [chordSide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [e]
  rcases hs.eq_or_lt with h | h
  · obtain rfl : s' = 1 := by linarith
    rw [← h]
    linarith
  · nlinarith [mul_nonneg hs' hq'.le, mul_pos h hq]

/-- **Chords with unlinked end points.**  Let a chord of the unit square join two points of its
boundary which are not corners and lie on different sides.  A second chord whose end points both
lie on the same of the two arcs into which the end points of the first cut the boundary is
disjoint from the first. -/
theorem disjoint_segment_perimPoint {a a' b b' : ℝ} (ha : a < a') (ha' : a' < a + 4)
    (hside : ⌊a⌋ ≠ ⌊a'⌋) (hside' : ⌊a'⌋ ≠ ⌊a⌋ + 4) (hna : ∀ m : ℤ, a ≠ m) (hna' : ∀ m : ℤ, a' ≠ m)
    (h : (a < b ∧ b < a' ∧ a < b' ∧ b' < a') ∨ (a' < b ∧ b < a + 4 ∧ a' < b' ∧ b' < a + 4)) :
    Disjoint (segment ℝ (perimPoint a) (perimPoint a'))
      (segment ℝ (perimPoint b) (perimPoint b')) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h0 := chordSide_eq_zero_of_mem_segment hx
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have hb := (chordSide_perimPoint ha ha' hside hside' hna hna' h1 (by linarith)).1 h2
    have hb' := (chordSide_perimPoint ha ha' hside hside' hna hna' h3 (by linarith)).1 h4
    exact (chordSide_neg_of_mem_segment hb hb' hx').ne h0
  · have hb := (chordSide_perimPoint ha ha' hside hside' hna hna' (by linarith) h2).2 h1
    have hb' := (chordSide_perimPoint ha ha' hside hside' hna hna' (by linarith) h4).2 h3
    exact (chordSide_pos_of_mem_segment hb hb' hx').ne' h0

end Skein.Punctured
