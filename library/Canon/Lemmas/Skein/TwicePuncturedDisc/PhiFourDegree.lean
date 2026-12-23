/-
The degree of the values of `Φ₄` at the monomials in `x₂` and `y`.
-/
import Canon.Lemmas.Skein.ThickenedImages
import Canon.Lemmas.Skein.TwicePuncturedDisc.CircleShadow
import Canon.Lemmas.Skein.TwicePuncturedDisc.LinkDegree
import Canon.Skein.TwicePuncturedDisc.PhiFour

/-!
# The degree of the operator `Φ₄`

The monomial `x₂ ^ b y ^ c` is the class of a stack of `b` circles around the right hole and `c`
circles around both holes.  The circles are chosen so that the shrinking of the thickened disc
moves them only vertically.  The curve `Φ₄` meets the arc `α₁` once and does not meet the arc `α₂`,
so that the degree of `Φ₄(x₂ ^ b y ^ c)` can be read off.

## Main definitions and results

* `Skein.TwicePuncturedDisc.circleBand`: the circles of the stack.
* `Skein.TwicePuncturedDisc.mk_mem_degreeSpan_of_circleBand`: the degree of the stack together with
  the curve `Φ₄`.
-/

open Set Function Real TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

open Fibred

/-! ### The circles -/

/-- The centre of the `i`-th circle: the centre of the right hole for the first `b` circles, and the
centre of the disc for the others. -/
def circleCentre (b i : ℕ) : ℝ := if i < b then 2 else 0

/-- The radius of the `i`-th circle. -/
def circleRadius (b i : ℕ) : ℝ := (if i < b then 17 / 10 else 33 / 10) + 1 / (20 * (i + 2))

/-- The `i`-th circle, at the height `-i`. -/
def circleBand (b i : ℕ) : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ellipseKnot (circleCentre b i) (circleRadius b i) (circleRadius b i) fun _ => -i

/-- The bounds for the radii. -/
theorem circle_cases (b i : ℕ) :
    i < b ∧ circleCentre b i = 2 ∧ circleRadius b i ∈ Ioc (17 / 10 : ℝ) (69 / 40) ∨
      b ≤ i ∧ circleCentre b i = 0 ∧ circleRadius b i ∈ Ioc (33 / 10 : ℝ) (133 / 40) := by
  have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have h1 : (0 : ℝ) < 1 / (20 * (i + 2)) := by positivity
  have h2 : 1 / (20 * ((i : ℝ) + 2)) ≤ 1 / 40 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold circleCentre circleRadius
  rcases lt_or_ge i b with h | h
  · rw [if_pos h, if_pos h]
    exact Or.inl ⟨h, rfl, by linarith, by linarith⟩
  · rw [if_neg h.not_gt, if_neg h.not_gt]
    exact Or.inr ⟨h, rfl, by linarith, by linarith⟩

/-- The radii are positive. -/
theorem circleRadius_pos (b i : ℕ) : 0 < circleRadius b i := by
  rcases circle_cases b i with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> linarith

/-- Concentric circles have different radii. -/
theorem circleRadius_ne {b i j : ℕ} (hij : i ≠ j) (h : circleCentre b i = circleCentre b j) :
    circleRadius b i ≠ circleRadius b j := by
  intro h'
  have h1 : (i < b) ↔ (j < b) := by
    unfold circleCentre at h
    split_ifs at h with h1 h2 h2
    exacts [iff_of_true h1 h2, by norm_num at h, by norm_num at h, iff_of_false h1 h2]
  unfold circleRadius at h'
  simp only [h1, add_right_inj, one_div, inv_inj] at h'
  exact hij (by exact_mod_cast (by linarith : (i : ℝ) = j))

/-- The circles lie in the interior of the twice-punctured disc. -/
theorem circleBand_mem (b i : ℕ) (θ : ℝ) :
    !₂[circleCentre b i + circleRadius b i * cos θ, circleRadius b i * sin θ] ∈
      Opens.interior twicePuncturedDisc := by
  have h0 := circleRadius_pos b i
  have hcs := sin_sq_add_cos_sq θ
  have h3 := mul_le_mul_of_nonneg_left (neg_one_le_cos θ) h0.le
  have h4 := mul_le_mul_of_nonneg_left (cos_le_one θ) h0.le
  have h5 : (circleRadius b i * cos θ) ^ 2 + (circleRadius b i * sin θ) ^ 2 =
      circleRadius b i ^ 2 := by linear_combination circleRadius b i ^ 2 * hcs
  rcases circle_cases b i with ⟨-, ha, h1, h2⟩ | ⟨-, ha, h1, h2⟩
  all_goals
    have h6 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
    have h7 := pow_le_pow_left₀ h0.le h2 2
    rw [ha]
    refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> linarith

/-- The pushes of the plane by the profile of the curve `Φ₄` fix the circles. -/
theorem stripPush_circleBand (b i : ℕ) (u θ : ℝ) :
    stripPush phiFourProfile
        (u, !₂[circleCentre b i + circleRadius b i * cos θ, circleRadius b i * sin θ]) =
      !₂[circleCentre b i + circleRadius b i * cos θ, circleRadius b i * sin θ] := by
  have hcs := sin_sq_add_cos_sq θ
  set r := circleRadius b i with hr
  rcases le_or_gt (3 / 4) |r * sin θ| with hy | hy
  · exact stripPush_of_le_abs _ _ hy
  have hy2 : (r * sin θ) ^ 2 < 9 / 16 := by
    have := sq_lt_sq' (by linarith [(abs_lt.1 hy).1]) (abs_lt.1 hy).2
    linarith
  have hx2 : r ^ 2 - 9 / 16 < (r * cos θ) ^ 2 := by
    have : (r * cos θ) ^ 2 = r ^ 2 - (r * sin θ) ^ 2 := by linear_combination r ^ 2 * hcs
    linarith
  have hx3 : |r * cos θ| ≤ r := by
    rw [abs_mul, abs_of_pos (circleRadius_pos b i)]
    exact mul_le_of_le_one_right (circleRadius_pos b i).le (abs_cos_le_one θ)
  have key : circleCentre b i + r * cos θ ∈ Icc (-7 / 2 : ℝ) (1 / 2) ∨
      5 / 2 ≤ circleCentre b i + r * cos θ := by
    obtain ⟨h3, h4⟩ := abs_le.1 hx3
    rcases circle_cases b i with ⟨-, ha, h1, h2⟩ | ⟨-, ha, h1, h2⟩ <;> rw [← hr] at h1 h2 <;>
      rw [ha] <;> rcases le_total (r * cos θ) 0 with h | h
    · exact Or.inl ⟨by linarith, by nlinarith⟩
    · exact Or.inr (by nlinarith)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (by nlinarith)
  rcases key with h | h
  · exact stripPush_phiFourProfile_of_mem u h
  · refine stripPush_of_eq u ?_
    change phiFourProfile (circleCentre b i + r * cos θ) = circleCentre b i + r * cos θ
    rw [phiFourProfile_of_ge (by linarith), pushLeft_of_ge (by linarith)]

/-- The heights of the points of the `i`-th band. -/
theorem circleBand_snd (b i : ℕ) (s t : ℝ) : (circleBand b i (s, t)).2 = -i + 1 / 4 * t := rfl

/-- The stack of `n + 1` circles is the stack of `n` circles together with one circle more. -/
theorem append_circleBand (b n : ℕ) :
    Fin.append (fun i : Fin n => circleBand b i) (fun _ : Fin 1 => circleBand b n) =
      fun i : Fin (n + 1) => circleBand b i := by
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.val_castAdd]
  | right i =>
    rw [Fin.append_right, Fin.val_natAdd, Subsingleton.elim i 0]
    rfl

/-- Every circle lies below the circles before it. -/
theorem circleBand_above (b n : ℕ) (i : Fin n) (_ : Fin 1) (s t s' t' : ℝ) (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (_ : (circleBand b i (s, t)).1 = (circleBand b n (s', t')).1) :
    (circleBand b n (s', t')).2 < (circleBand b i (s, t)).2 := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  rw [circleBand_snd, circleBand_snd]
  linarith [(abs_le.1 ht).1, (abs_le.1 ht').2]

/-- Each circle carries a band. -/
theorem isBandFamily_circleBand_one (b i : ℕ) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => circleBand b i :=
  isBandFamily_ellipseKnot (circleRadius_pos b i).ne' (circleRadius_pos b i).ne' contDiff_const
    (fun _ => rfl) (circleBand_mem b i)

/-- The stack of the circles is a family of bands. -/
theorem isBandFamily_circleBand (b n : ℕ) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun i : Fin n => circleBand b i := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    rw [← append_circleBand]
    exact ih.append_of_above (isBandFamily_circleBand_one b n) (circleBand_above b n)

/-! ### The circles together with the curve `Φ₄` -/

/-- The shrunk stack of the circles together with the pushed-in curve `Φ₄`. -/
def phiFourStack (b n : ℕ) : Fin (n + 1) → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  Fin.append (fun (i : Fin n) p => phiFourShrink (circleBand b i p)) fun _ : Fin 1 => phiFourBand

/-- The centres of the circles under the link. -/
def phiFourCentre (b n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.append (fun i : Fin n => circleCentre b i) fun _ : Fin 1 => -3 / 2

/-- The radii of the circles under the link. -/
def phiFourRadius (b n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.append (fun i : Fin n => circleRadius b i) fun _ : Fin 1 => 39 / 16

/-- The link lies over the circles. -/
theorem coe_phiFourStack_fst (b n : ℕ) (i : Fin (n + 1)) (t s : ℝ) :
    ((phiFourStack b n i (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[phiFourCentre b n i + phiFourRadius b n i * cos (2 * π * t),
        phiFourRadius b n i * sin (2 * π * t)] := by
  unfold phiFourStack phiFourCentre phiFourRadius
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left, Fin.append_left, coe_phiFourShrink_fst, circleBand,
      coe_ellipseKnot_fst _ (circleBand_mem b i), stripPush_circleBand]
  | right i => rw [Fin.append_right, Fin.append_right, Fin.append_right, coe_phiFourBand_fst]

/-- The link is a family of bands. -/
theorem isBandFamily_phiFourStack (b n : ℕ) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) (phiFourStack b n) :=
  ((isBandFamily_circleBand b n).comp_of_preserves contMDiff_phiFourShrink
    injective_phiFourShrink preserves_phiFourShrink).append isBandFamily_phiFourBand (by
      rw [bandSet_comp]
      exact disjoint_range_phiFourShrink.mono_left (image_subset_range _ _))

/-- The three kinds of circles. -/
theorem phiFourStack_cases (b n : ℕ) (i : Fin (n + 1)) :
    (i : ℕ) < n ∧ phiFourCentre b n i = 2 ∧ phiFourRadius b n i ∈ Ioc (17 / 10 : ℝ) (69 / 40) ∨
      (i : ℕ) < n ∧ b ≤ i ∧ phiFourCentre b n i = 0 ∧
          phiFourRadius b n i ∈ Ioc (33 / 10 : ℝ) (133 / 40) ∨
        (i : ℕ) = n ∧ phiFourCentre b n i = -3 / 2 ∧ phiFourRadius b n i = 39 / 16 := by
  unfold phiFourCentre phiFourRadius
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left, Fin.val_castAdd]
    rcases circle_cases b i with ⟨-, h⟩ | h
    exacts [Or.inl ⟨i.2, h⟩, Or.inr (Or.inl ⟨i.2, h⟩)]
  | right i =>
    rw [Fin.append_right, Fin.append_right, Fin.val_natAdd, Subsingleton.elim i 0]
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- The radii are positive. -/
theorem phiFourRadius_pos (b n : ℕ) (i : Fin (n + 1)) : 0 < phiFourRadius b n i := by
  rcases phiFourStack_cases b n i with ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, h⟩ <;> linarith

/-- Concentric circles have different radii. -/
theorem phiFourRadius_ne {b n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j)
    (h : phiFourCentre b n i = phiFourCentre b n j) :
    phiFourRadius b n i ≠ phiFourRadius b n j := by
  unfold phiFourCentre at h
  unfold phiFourRadius
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left] at h ⊢
      exact circleRadius_ne (fun e => hij (congrArg _ (Fin.ext e))) h
    | right j =>
      rw [Fin.append_left, Fin.append_right] at h
      rcases circle_cases b i with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;> rw [ha] at h <;> norm_num at h
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_right] at h
      rcases circle_cases b j with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;> rw [ha] at h <;> norm_num at h
    | right j => exact absurd (congrArg _ (Subsingleton.elim i j)) hij

/-- Two of the circles have different centres if they meet, and do not meet on the axis. -/
theorem phiFourStack_pair {b n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) {x y : ℝ}
    (hi : (x - phiFourCentre b n i) ^ 2 + y ^ 2 = phiFourRadius b n i ^ 2)
    (hj : (x - phiFourCentre b n j) ^ 2 + y ^ 2 = phiFourRadius b n j ^ 2) :
    phiFourCentre b n i ≠ phiFourCentre b n j ∧ y ≠ 0 := by
  have hi0 := phiFourRadius_pos b n i
  have hj0 := phiFourRadius_pos b n j
  have ha : phiFourCentre b n i ≠ phiFourCentre b n j := fun h =>
    phiFourRadius_ne hij h ((sq_eq_sq₀ hi0.le hj0.le).1 (by rw [← hi, ← hj, h]))
  refine ⟨ha, fun hy => ?_⟩
  subst hy
  rw [zero_pow two_ne_zero, add_zero, sq_eq_sq_iff_eq_or_eq_neg] at hi hj
  rcases phiFourStack_cases b n i with ⟨-, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩ | ⟨-, h1, h2⟩ <;>
    rcases phiFourStack_cases b n j with ⟨-, k1, k2, k3⟩ | ⟨-, -, k1, k2, k3⟩ | ⟨-, k1, k2⟩ <;>
      first
        | exact ha (h1.trans k1.symm)
        | (rw [h1] at hi
           rw [k1] at hj
           rcases hi with hi | hi <;> rcases hj with hj | hj <;> linarith)

/-- No three of the circles meet. -/
theorem phiFourStack_triple {b n : ℕ} {i j k : Fin (n + 1)} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {x y : ℝ}
    (hi : (x - phiFourCentre b n i) ^ 2 + y ^ 2 = phiFourRadius b n i ^ 2)
    (hj : (x - phiFourCentre b n j) ^ 2 + y ^ 2 = phiFourRadius b n j ^ 2) :
    (x - phiFourCentre b n k) ^ 2 + y ^ 2 ≠ phiFourRadius b n k ^ 2 := by
  intro hk
  have h12 := (phiFourStack_pair hij hi hj).1
  have h23 := (phiFourStack_pair hjk hj hk).1
  have h13 := (phiFourStack_pair hik hi hk).1
  -- one circle of each kind
  have key : ∀ r s : ℝ, r ≤ 69 / 40 → 0 ≤ r → 33 / 10 < s → (x - 2) ^ 2 + y ^ 2 = r ^ 2 →
      (x - 0) ^ 2 + y ^ 2 = s ^ 2 → (x - -3 / 2) ^ 2 + y ^ 2 = (39 / 16) ^ 2 → False := by
    intro r s h1 h2 h3 e1 e2 e3
    have h4 := pow_le_pow_left₀ h2 h1 2
    have h5 := pow_lt_pow_left₀ h3 (by norm_num) two_ne_zero
    nlinarith
  rcases phiFourStack_cases b n i with ⟨-, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩ | ⟨-, h1, h2⟩ <;>
    rcases phiFourStack_cases b n j with ⟨-, k1, k2, k3⟩ | ⟨-, -, k1, k2, k3⟩ | ⟨-, k1, k2⟩ <;>
      first
        | exact h12 (h1.trans k1.symm)
        | rcases phiFourStack_cases b n k with
              ⟨-, l1, l2, l3⟩ | ⟨-, -, l1, l2, l3⟩ | ⟨-, l1, l2⟩ <;>
            first
              | exact h23 (k1.trans l1.symm)
              | exact h13 (h1.trans l1.symm)
              | (rw [h1] at hi
                 rw [k1] at hj
                 rw [l1] at hk
                 exact key _ _ ‹_› (phiFourRadius_pos b n _).le ‹_› ‹_› ‹_› (by simp_all))

/-- A point of the link over the axis lies over the first or the last point of its circle. -/
theorem phiFourStack_axis {b n : ℕ} {i : Fin (n + 1)} {s : ℝ}
    (h : ((phiFourStack b n i (s, 0)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0) :
    (phiFourStack b n i (0, 0)).1 = (phiFourStack b n i (s, 0)).1 ∧
        ((phiFourStack b n i (s, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 =
          phiFourCentre b n i + phiFourRadius b n i ∨
      (phiFourStack b n i (1 / 2, 0)).1 = (phiFourStack b n i (s, 0)).1 ∧
        ((phiFourStack b n i (s, 0)).1 : EuclideanSpace ℝ (Fin 2)) 0 =
          phiFourCentre b n i - phiFourRadius b n i := by
  rw [coe_phiFourStack_fst] at h
  have hs : sin (2 * π * s) = 0 :=
    (mul_eq_zero.1 (show phiFourRadius b n i * sin (2 * π * s) = 0 from h)).resolve_left
      (phiFourRadius_pos b n i).ne'
  have hc := sin_sq_add_cos_sq (2 * π * s)
  rw [hs, zero_pow two_ne_zero, zero_add] at hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans (one_pow 2).symm) with hc | hc
  · refine Or.inl ⟨Subtype.ext ?_, ?_⟩
    · rw [coe_phiFourStack_fst, coe_phiFourStack_fst, hs, hc, mul_zero, cos_zero, sin_zero]
    · rw [coe_phiFourStack_fst, hc, mul_one]
      rfl
  · refine Or.inr ⟨Subtype.ext ?_, ?_⟩
    · rw [coe_phiFourStack_fst, coe_phiFourStack_fst, hs, hc,
        show 2 * π * (1 / 2) = π by ring, cos_pi, sin_pi]
    · rw [coe_phiFourStack_fst, hc, mul_neg_one]
      rfl

/-- The link meets the arc `α₁` at most once for every circle around both holes, and once more. -/
theorem encard_phiFourStack_arc_one (b c : ℕ) :
    {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 1 ∧
      ∃ i s, (phiFourStack b (b + c) i (s, 0)).1 = y}.encard ≤ (c + 1 : ℕ) := by
  have hsub : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈
      standardArc 1 ∧ ∃ i s, (phiFourStack b (b + c) i (s, 0)).1 = y} ⊆
        (fun k : Fin (c + 1) =>
          (phiFourStack b (b + c) (Fin.natAdd b k) (1 / 2, 0)).1) '' univ := by
    rintro _ ⟨⟨-, hy, hx⟩, i, s, rfl⟩
    have hi : b ≤ i ∧ -3 < phiFourCentre b (b + c) i + phiFourRadius b (b + c) i := by
      rcases phiFourStack_axis hy with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hx <;>
        rcases phiFourStack_cases b (b + c) i with ⟨-, h1, h2, h3⟩ | ⟨-, h4, h1, h2, h3⟩ |
            ⟨h4, h1, h2⟩ <;>
          constructor <;> first | omega | linarith
    rcases phiFourStack_axis hy with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd (h ▸ hx) hi.2.not_ge
    · have e : (Fin.natAdd b (⟨i - b, by omega⟩ : Fin (c + 1)) : Fin (b + c + 1)) = i :=
        Fin.ext (Nat.add_sub_cancel' hi.1)
      exact ⟨⟨i - b, by omega⟩, mem_univ _, (congrArg
        (fun j => (phiFourStack b (b + c) j (1 / 2, 0)).1) e).trans h⟩
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
  rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- The link meets the arc `α₂` at most once for every circle, and not over the curve `Φ₄`. -/
theorem encard_phiFourStack_arc_two (b n : ℕ) :
    {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 2 ∧
      ∃ i s, (phiFourStack b n i (s, 0)).1 = y}.encard ≤ n := by
  have hsub : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈
      standardArc 2 ∧ ∃ i s, (phiFourStack b n i (s, 0)).1 = y} ⊆
        (fun k : Fin n => (phiFourStack b n k.castSucc (0, 0)).1) '' univ := by
    rintro _ ⟨⟨-, hy, hx⟩, i, s, rfl⟩
    rcases phiFourStack_axis hy with ⟨h, h'⟩ | ⟨-, h'⟩ <;> rw [h'] at hx <;>
      rcases phiFourStack_cases b n i with ⟨h4, h1, h2, h3⟩ | ⟨h4, -, h1, h2, h3⟩ | ⟨-, h1, h2⟩ <;>
        first
          | (exfalso; linarith)
          | exact ⟨⟨i, h4⟩, mem_univ _, h⟩
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
  rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- **The degree of the circles together with the curve `Φ₄`.** -/
theorem mk_mem_degreeSpan_of_circleBand (R : Type*) [CommRing R] (A : Rˣ) (b c : ℕ)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet (phiFourStack b (b + c))) :
    SkeinModule.mk (thickenedOrientation orientation) R A L ∈ degreeSpan R A (c + 1) (b + c) := by
  have hb := isBandFamily_phiFourStack b (b + c)
  have hform : ∀ (i : Fin (b + c + 1)) (t : ℝ),
      (((fun i t => phiFourStack b (b + c) i (t, 0)) i t).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[phiFourCentre b (b + c) i + phiFourRadius b (b + c) i * cos (2 * π * t),
        phiFourRadius b (b + c) i * sin (2 * π * t)] := fun i t => coe_phiFourStack_fst b _ i t 0
  refine coreSpan_le_degreeSpan R A (isCoreSystem_of_isBandFamily hb)
    (isRegularOver_of_circles (isCoreSystem_of_isBandFamily hb) (phiFourRadius_pos b _) hform
      (fun i j hij x y => phiFourStack_pair hij)
      fun i j k hij hjk hik x y => phiFourStack_triple hij hjk hik)
    (fun y hy => ?_) (encard_phiFourStack_arc_one b c) (encard_phiFourStack_arc_two b (b + c))
    (mk_mem_coreSpan _ R A hb hL)
  have h1 := apply_one_ne_zero_of_mem_crossingSet (phiFourRadius_pos b _) hform
    (fun i j hij x y h h' => (phiFourStack_pair hij h h').2) hy
  exact ⟨fun h => h1 h.2.1, fun h => h1 h.2.1⟩

end Skein.TwicePuncturedDisc
