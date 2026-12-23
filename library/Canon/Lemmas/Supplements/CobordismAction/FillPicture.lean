import Canon.HigherFusion.Ribbon.Tube
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Supplements.CobordismAction.Fillings
import Canon.Lemmas.Supplements.CobordismAction.LevelPicture
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The pictures on the fillings of strands and beads

The discs that fill the strands and the balls that fill the beads have a map to the standard cell:
near the core of the disc with the position `exp r * p`, four times enlarged, round the centre of
the gap that the label of the strand names.  The height is that of an interval on a strand; in the
ball of a bead it goes over from one interval to the next.

## Main definitions

* `Supplements.capPlace`, `Supplements.ballPlace`: the maps.

## Main results

* `Supplements.isPicture_caps`, `Supplements.isPicture_balls`: they give pictures.
-/

open CobordismSingularities HigherBord HigherFusion Real
open scoped ContDiff

noncomputable section

namespace Supplements

variable {l r w : ℕ} {len K : Fin 3 → ℕ}

/-! ### The gaps and intervals of the standard cell -/

/-- Less than one away from the centre of a gap of the standard cell there is no interval. -/
private theorem not_inSlab {i : Fin 3} {x : Fin 3 → ℝ} {y : ExtSimplex 0} {t : ℝ} (a : Fin (len i))
    (hx : x i = 4 * ((a : ℕ) : ℝ) + t) (ht : |t| < 1) : ¬(Cell.standard len).InSlab i (x, y) := by
  rintro ⟨j, h₁, h₂⟩
  replace h₁ : 4 * ((j : ℕ) : ℝ) - 3 ≤ x i := h₁
  replace h₂ : x i ≤ 4 * ((j : ℕ) : ℝ) - 1 := h₂
  obtain ⟨t₀, t₁⟩ := abs_lt.1 ht
  have h₃ : ((j : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h₄ : ((a : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by linarith
  have h₅ := Nat.cast_lt.1 h₃
  have h₆ := Nat.cast_lt.1 h₄
  lia

/-- One away from the centre of a gap of the standard cell there is an interval. -/
private theorem inSlab_of_abs_eq {i : Fin 3} {x : Fin 3 → ℝ} {y : ExtSimplex 0} {t : ℝ}
    (a : Fin (len i)) (hx : x i = 4 * ((a : ℕ) : ℝ) + t) (ht : |t| = 1) :
    (Cell.standard len).InSlab i (x, y) := by
  rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
  · refine ⟨a.succ, ?_, ?_⟩
    · show 4 * ((a.succ : ℕ) : ℝ) - 3 ≤ x i
      rw [hx, Fin.val_succ]
      push_cast
      linarith
    · show x i ≤ 4 * ((a.succ : ℕ) : ℝ) - 1
      rw [hx, Fin.val_succ]
      push_cast
      linarith
  · refine ⟨a.castSucc, ?_, ?_⟩
    · show 4 * ((a.castSucc : ℕ) : ℝ) - 3 ≤ x i
      rw [hx, Fin.val_castSucc]
      linarith
    · show x i ≤ 4 * ((a.castSucc : ℕ) : ℝ) - 1
      rw [hx, Fin.val_castSucc]
      linarith

/-- The middle of an interval of the standard cell lies in it. -/
private theorem inSlab_of_eq {i : Fin 3} {x : Fin 3 → ℝ} {y : ExtSimplex 0} (a : Fin (len i + 1))
    (hx : x i = 4 * ((a : ℕ) : ℝ) - 2) : (Cell.standard len).InSlab i (x, y) := by
  refine ⟨a, ?_, ?_⟩
  · show 4 * ((a : ℕ) : ℝ) - 3 ≤ x i
    linarith
  · show x i ≤ 4 * ((a : ℕ) : ℝ) - 1
    linarith

/-- A point up to one away from the centres of gaps in the first two directions, with the height
between the middles of the first and the last interval, lies in the box of the standard cell. -/
private theorem mem_boxFamily {x : Fin 3 → ℝ} {y : ExtSimplex 0} {t u : ℝ}
    (a : Fin (len 0) × Fin (len 1)) (hx : x 0 = 4 * ((a.1 : ℕ) : ℝ) + t) (ht : |t| ≤ 1)
    (hx' : x 1 = 4 * ((a.2 : ℕ) : ℝ) + u) (hu : |u| ≤ 1) (h₀ : -2 ≤ x 2)
    (h₁ : x 2 ≤ 4 * (len 2 : ℝ) - 2) : (x, y) ∈ boxFamily (Cell.standard len).I := by
  obtain ⟨t₀, t₁⟩ := abs_le.1 ht
  obtain ⟨u₀, u₁⟩ := abs_le.1 hu
  have ha : ((a.1 : ℕ) : ℝ) + 1 ≤ len 0 := by exact_mod_cast a.1.2
  have hb : ((a.2 : ℕ) : ℝ) + 1 ≤ len 1 := by exact_mod_cast a.2.2
  have ha' : (0 : ℝ) ≤ ((a.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb' : (0 : ℝ) ≤ ((a.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  intro i
  show 4 * (((0 : Fin (len i + 1)) : ℕ) : ℝ) - 3 < x i ∧
    x i < 4 * ((Fin.last (len i) : ℕ) : ℝ) - 1
  rw [Fin.val_zero, Fin.val_last, Nat.cast_zero]
  fin_cases i
  · show 4 * 0 - 3 < x 0 ∧ x 0 < 4 * (len 0 : ℝ) - 1
    constructor <;> linarith
  · show 4 * 0 - 3 < x 1 ∧ x 1 < 4 * (len 1 : ℝ) - 1
    constructor <;> linarith
  · show 4 * 0 - 3 < x 2 ∧ x 2 < 4 * (len 2 : ℝ) - 1
    constructor <;> linarith

/-- The circle at the parameter `-1` leaves the square of a gap. -/
private theorem false_of_abs_le {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) (hp : |4 * (exp (-1) * p)| ≤ 1)
    (hq : |4 * (exp (-1) * q)| ≤ 1) : False := by
  have h₁ := (sq_le_one_iff_abs_le_one _).2 hp
  have h₂ := (sq_le_one_iff_abs_le_one _).2 hq
  have h₃ : exp (-1) * exp 1 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h₄ := exp_one_lt_d9
  have h₅ := exp_pos (-1)
  have h₆ := exp_pos 1
  have h₇ : 16 * exp (-1) ^ 2 ≤ 2 := by
    have : (4 * (exp (-1) * p)) ^ 2 + (4 * (exp (-1) * q)) ^ 2 =
      16 * exp (-1) ^ 2 * (p ^ 2 + q ^ 2) := by ring
    rw [h, mul_one] at this
    linarith
  have h₈ : (1 : ℝ) / 2.75 < exp (-1) := by
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  nlinarith

/-! ### The discs -/

/-- The map of the disc of a strand with the label `a` to space: round the centre of the gap `a.1`,
at the height of the interval `a.2`. -/
def capPlace (a : (Fin (len 0) × Fin (len 1)) × Fin (len 2 + 1)) (s : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![4 * ((a.1.1 : ℕ) : ℝ) + 4 * (exp (s 0) * s 2), 4 * ((a.1.2 : ℕ) : ℝ) + 4 * (exp (s 0) * s 3),
    4 * ((a.2 : ℕ) : ℝ) - 2]

/-- The derivative of the map of the disc, in the framing. -/
def capScale (s : Fin 4 → ℝ) : Fin 3 → ℝ := ![4 * exp (s 0), 4 * exp (s 0), 0]

/-- The part of the disc that is mapped to the gap. -/
def capTube : Set (Fin 4 → ℝ) :=
  {s | s 0 < -1 ∧ |4 * (exp (s 0) * s 2)| < 1 ∧ |4 * (exp (s 0) * s 3)| < 1}

/-- A coordinate along a line. -/
private theorem hasDerivAt_line {q : ℕ} (s u : Fin q → ℝ) (p : Fin q) :
    HasDerivAt (fun t : ℝ => (s + t • u) p) (u p) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (s p)

/-- The distance of the enlarged position from the centre is continuous. -/
private theorem continuous_abs_place {q : ℕ} (i j : Fin q) :
    Continuous fun s : Fin q → ℝ => |4 * (exp (s i) * s j)| := by
  fun_prop

/-- The enlarged position, seen along a line. -/
private theorem hasDerivAt_place {q : ℕ} (s u : Fin q → ℝ) (i j : Fin q) (c : ℝ) :
    HasDerivAt (fun t : ℝ => c + 4 * (exp ((s + t • u) i) * (s + t • u) j))
      (4 * exp (s i) * (u j + u i * s j)) 0 :=
  ((((hasDerivAt_line s u i).exp.mul (hasDerivAt_line s u j)).const_mul 4).const_add c).congr_deriv
    (by simp; ring)

/-- The map of the disc is smooth. -/
private theorem contDiff_capPlace (a : (Fin (len 0) × Fin (len 1)) × Fin (len 2 + 1)) :
    ContDiff ℝ ∞ (capPlace a) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul
      ((contDiff_apply ℝ ℝ 0).exp.mul (contDiff_apply ℝ ℝ 2)))
  · exact contDiff_const.add (contDiff_const.mul
      ((contDiff_apply ℝ ℝ 0).exp.mul (contDiff_apply ℝ ℝ 3)))
  · exact contDiff_const

/-- The derivative of the map of the disc. -/
private theorem fderiv_capPlace (a : (Fin (len 0) × Fin (len 1)) × Fin (len 2 + 1))
    (s u : Fin 4 → ℝ) : fderiv ℝ (capPlace a) s u =
      ![4 * exp (s 0) * (u 2 + u 0 * s 2), 4 * exp (s 0) * (u 3 + u 0 * s 3), 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_capPlace a).differentiable (by simp) s) fun i => ?_
  fin_cases i
  · exact hasDerivAt_place s u 0 2 _
  · exact hasDerivAt_place s u 0 3 _
  · exact hasDerivAt_const (0 : ℝ) (4 * ((a.2 : ℕ) : ℝ) - 2)

/-- On the disc the vectors of the plane are images of tangent vectors. -/
private theorem exists_capFrame_eq {s : Fin 4 → ℝ} (hs : s 0 < 1) (h : capEquation s = 0)
    (f : Fin 2 → ℝ) : ∃ u, fderiv ℝ capEquation s u = 0 ∧ capFrame s (u, 0) 0 = f 0 ∧
      capFrame s (u, 0) 1 = f 1 := by
  obtain ⟨-, h1⟩ := (capEquation_eq_zero_iff s).1 h
  have hneg := coneRise_mul_deriv_nonpos hs.le
  have hpos : 0 < s 2 ^ 2 + s 3 ^ 2 - coneRise (s 0) * deriv coneRise (s 0) := by
    by_cases h0 : coneRise (s 0) = 0
    · rw [h0, zero_pow two_ne_zero, zero_add] at h1
      linarith
    · have := hneg.lt_of_ne (mul_ne_zero h0 (deriv_coneRise_pos_of_ne_zero h0).ne')
      linarith [sq_nonneg (s 2), sq_nonneg (s 3)]
  set D := s 2 ^ 2 + s 3 ^ 2 - coneRise (s 0) * deriv coneRise (s 0) with hD
  set c := (s 2 * f 0 + s 3 * f 1) / D with hc
  have hcD : c * D = s 2 * f 0 + s 3 * f 1 := div_mul_cancel₀ _ hpos.ne'
  refine ⟨![c, 0, f 0 - c * s 2, f 1 - c * s 3], ?_, ?_, ?_⟩
  · rw [fderiv_capEquation]
    funext q
    fin_cases q
    · rfl
    · show 2 * (coneRise (s 0) * deriv coneRise (s 0) * c + s 2 * (f 0 - c * s 2) +
        s 3 * (f 1 - c * s 3)) = 0
      linear_combination 2 * c * hD - 2 * hcD
  · show f 0 - c * s 2 + c * s 2 = f 0
    ring
  · show f 1 - c * s 3 + c * s 3 = f 1
    ring

/-- The discs of the strands have a picture to the standard cell. -/
theorem isPicture_caps {θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)}
    {G : Set (StratumGraph 3 2 ((Fin (len 0) × Fin (len 1)) × Fin (len 2 + 1)) l)}
    (σ : PBordSimplex r 1 3 K l) (hG : IsFramedGraph (j := 2) σ w G)
    (hσ : ∀ x ∈ σ.M, ∀ p : Fin 4, extendZero r x.1 (![1, 2, 3, 4] p) = 0) :
    IsPicture (Cell.standard len) θ σ.I
      {z | z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame G ∧ z.1.1.1 1 < 1}
      (levelPicture ![1, 2, 3, 4] capEquation capTube capPlace (fun _ => capScale) G) := by
  have hheight (a : Fin (len 2 + 1)) : (-2 : ℝ) ≤ 4 * ((a : ℕ) : ℝ) - 2 ∧
      4 * ((a : ℕ) : ℝ) - 2 ≤ 4 * (len 2 : ℝ) - 2 := by
    have h₀ : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have h₁ : ((a : ℕ) : ℝ) ≤ len 2 := by exact_mod_cast Nat.lt_succ_iff.1 a.2
    constructor <;> linarith
  refine isPicture_levelPicture (j := 2) (U := {s | s 0 < 1}) σ hG (by decide) hσ
    ?isOpen ?subset contDiff_capPlace ?scale ?deriv ?mem ?pos ?rest ?span ?edge
  case isOpen =>
    exact (isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt (continuous_abs_place 0 2) continuous_const).inter
        (isOpen_lt (continuous_abs_place 0 3) continuous_const))
  case subset => exact fun s hs => lt_trans hs.1 (by norm_num)
  case scale =>
    refine fun _ => continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (continuous_exp.comp (continuous_apply 0))
    · exact continuous_const.mul (continuous_exp.comp (continuous_apply 0))
    · exact continuous_const
  case deriv =>
    intro a s _ _ u _ v i
    rw [fderiv_capPlace]
    fin_cases i
    · rfl
    · rfl
    · exact (zero_mul _).symm
  case mem =>
    exact fun a s hs _ y => ⟨mem_boxFamily a.1 rfl hs.2.1.le rfl hs.2.2.le (hheight a.2).1
      (hheight a.2).2, not_inSlab a.1.1 rfl hs.2.1, not_inSlab a.1.2 rfl hs.2.2⟩
  case pos =>
    exact fun _ s _ _ => ⟨mul_pos four_pos (exp_pos _), mul_pos four_pos (exp_pos _), le_rfl⟩
  case rest => exact fun a _ _ _ _ _ => inSlab_of_eq a.2 rfl
  case span =>
    exact Or.inr ⟨rfl, fun _ _ => rfl, fun s hs h f =>
      exists_capFrame_eq (lt_trans hs.1 (by norm_num)) h f⟩
  case edge =>
    intro a s hs _ hsO h y
    have hcl : s 0 ≤ -1 ∧ |4 * (exp (s 0) * s 2)| ≤ 1 ∧ |4 * (exp (s 0) * s 3)| ≤ 1 :=
      closure_minimal (s := capTube) (fun s hs => And.intro hs.1.le ⟨hs.2.1.le, hs.2.2.le⟩)
        ((isClosed_le (continuous_apply 0) continuous_const).inter
          ((isClosed_le (continuous_abs_place 0 2) continuous_const).inter
            (isClosed_le (continuous_abs_place 0 3) continuous_const))) hs
    refine ⟨mem_boxFamily a.1 rfl hcl.2.1 rfl hcl.2.2 (hheight a.2).1 (hheight a.2).2, ?_⟩
    by_contra hne
    rw [not_or] at hne
    have h₂ := hcl.2.1.lt_of_ne fun h => hne.1 (inSlab_of_abs_eq a.1.1 rfl h)
    have h₃ := hcl.2.2.lt_of_ne fun h => hne.2 (inSlab_of_abs_eq a.1.2 rfl h)
    have h₀ : s 0 = -1 := hcl.1.eq_of_not_lt fun h => hsO ⟨h, h₂, h₃⟩
    have h₄ := ((capEquation_eq_zero_iff s).1 h).2
    rw [h₀, coneRise_eq_zero (by norm_num), zero_pow two_ne_zero, zero_add] at h₄
    exact false_of_abs_le h₄ (h₀ ▸ h₂.le) (h₀ ▸ h₃.le)

/-! ### The balls -/

/-- The map of the ball of a bead with the label `a` to space: round the centre of the gap `a.1`,
from the height of the interval `a.2` to that of the next. -/
def ballPlace (a : (Fin (len 0) × Fin (len 1)) × Fin (len 2)) (s : Fin 7 → ℝ) : Fin 3 → ℝ :=
  ![4 * ((a.1.1 : ℕ) : ℝ) + 4 * (exp (s 1) * s 3), 4 * ((a.1.2 : ℕ) : ℝ) + 4 * (exp (s 1) * s 4),
    4 * ((a.2 : ℕ) : ℝ) - 2 + 4 * smoothTransition ((1 + 3 * (exp (s 0) * s 6)) / 2)]

/-- The derivative of the map of the ball, in the framing. -/
def ballScale (s : Fin 7 → ℝ) : Fin 3 → ℝ :=
  ![4 * exp (s 1), 4 * exp (s 1),
    6 * (deriv smoothTransition ((1 + 3 * (exp (s 0) * s 6)) / 2) * exp (s 0))]

/-- The part of the ball that is mapped to the gap. -/
def ballTube : Set (Fin 7 → ℝ) :=
  {s | s 0 < 1 ∧ s 1 < -1 ∧ |4 * (exp (s 1) * s 3)| < 1 ∧ |4 * (exp (s 1) * s 4)| < 1}

/-- The map of the ball is smooth. -/
private theorem contDiff_ballPlace (a : (Fin (len 0) × Fin (len 1)) × Fin (len 2)) :
    ContDiff ℝ ∞ (ballPlace a) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul
      ((contDiff_apply ℝ ℝ 1).exp.mul (contDiff_apply ℝ ℝ 3)))
  · exact contDiff_const.add (contDiff_const.mul
      ((contDiff_apply ℝ ℝ 1).exp.mul (contDiff_apply ℝ ℝ 4)))
  · exact contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.add (contDiff_const.mul
        ((contDiff_apply ℝ ℝ 0).exp.mul (contDiff_apply ℝ ℝ 6)))).div_const 2)))

/-- The derivative of the map of the ball. -/
private theorem fderiv_ballPlace (a : (Fin (len 0) × Fin (len 1)) × Fin (len 2))
    (s u : Fin 7 → ℝ) : fderiv ℝ (ballPlace a) s u =
      ![4 * exp (s 1) * (u 3 + u 1 * s 3), 4 * exp (s 1) * (u 4 + u 1 * s 4),
        6 * (deriv smoothTransition ((1 + 3 * (exp (s 0) * s 6)) / 2) * exp (s 0)) *
          (u 6 + s 6 * u 0)] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_ballPlace a).differentiable (by simp) s) fun i => ?_
  fin_cases i
  · exact hasDerivAt_place s u 1 3 _
  · exact hasDerivAt_place s u 1 4 _
  · have h : HasDerivAt smoothTransition (deriv smoothTransition
        ((1 + 3 * (exp ((s + (0 : ℝ) • u) 0) * (s + (0 : ℝ) • u) 6)) / 2))
        ((1 + 3 * (exp ((s + (0 : ℝ) • u) 0) * (s + (0 : ℝ) • u) 6)) / 2) :=
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    exact (((h.comp (0 : ℝ) (((((hasDerivAt_line s u 0).exp.mul (hasDerivAt_line s u 6)).const_mul
      3).const_add 1).div_const 2)).const_mul 4).const_add (4 * ((a.2 : ℕ) : ℝ) - 2)).congr_deriv
        (by simp; ring)

/-- The balls of the beads have a picture to the standard cell. -/
theorem isPicture_balls {θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)}
    {G : Set (StratumGraph 3 3 ((Fin (len 0) × Fin (len 1)) × Fin (len 2)) l)}
    (σ : PBordSimplex r 0 3 K l) (hG : IsFramedGraph (j := 3) σ w G)
    (hσ : ∀ x ∈ σ.M, ∀ p : Fin 7, extendZero r x.1 p = 0) :
    IsPicture (Cell.standard len) θ σ.I
      {z | z ∈ levelProduct Fin.val ballEquation ballFrame G ∧ z.1.1.1 0 < 1}
      (levelPicture Fin.val ballEquation ballTube ballPlace (fun _ => ballScale) G) := by
  have hheight (a : Fin (len 2)) (t : ℝ) : (-2 : ℝ) ≤ 4 * ((a : ℕ) : ℝ) - 2 +
      4 * smoothTransition t ∧ 4 * ((a : ℕ) : ℝ) - 2 + 4 * smoothTransition t ≤
        4 * (len 2 : ℝ) - 2 := by
    have h₀ : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have h₁ : ((a : ℕ) : ℝ) + 1 ≤ len 2 := by exact_mod_cast a.2
    have h₂ := smoothTransition.nonneg t
    have h₃ := smoothTransition.le_one t
    constructor <;> linarith
  refine isPicture_levelPicture (j := 3) (U := {s | s 0 < 1}) σ hG Fin.val_injective hσ
    ?isOpen ?subset contDiff_ballPlace ?scale ?deriv ?mem ?pos ?rest (Or.inl rfl) ?edge
  case isOpen =>
    exact (isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt (continuous_apply 1) continuous_const).inter
        ((isOpen_lt (continuous_abs_place 1 3) continuous_const).inter
          (isOpen_lt (continuous_abs_place 1 4) continuous_const)))
  case subset => exact fun s hs => hs.1
  case scale =>
    refine fun _ => continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (continuous_exp.comp (continuous_apply 1))
    · exact continuous_const.mul (continuous_exp.comp (continuous_apply 1))
    · have h : Continuous (deriv smoothTransition) :=
        (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
      exact continuous_const.mul ((h.comp (by fun_prop)).mul
        (continuous_exp.comp (continuous_apply 0)))
  case deriv =>
    intro a s hs _ u _ v i
    rw [fderiv_ballPlace]
    have h : upperRise (s 1) = 0 := upperRise_eq_zero (by linarith [hs.2.1])
    fin_cases i
    · show _ = 4 * exp (s 1) * (u 3 + (u 1 + upperRise (s 1) * u 0) * s 3)
      rw [h, zero_mul, add_zero]
      rfl
    · show _ = 4 * exp (s 1) * (u 4 + (u 1 + upperRise (s 1) * u 0) * s 4)
      rw [h, zero_mul, add_zero]
      rfl
    · rfl
  case mem =>
    exact fun a s hs _ y => ⟨mem_boxFamily a.1 rfl hs.2.2.1.le rfl hs.2.2.2.le (hheight a.2 _).1
      (hheight a.2 _).2, not_inSlab a.1.1 rfl hs.2.2.1, not_inSlab a.1.2 rfl hs.2.2.2⟩
  case pos =>
    exact fun _ s _ _ => ⟨mul_pos four_pos (exp_pos _), mul_pos four_pos (exp_pos _),
      mul_nonneg (by norm_num) (mul_nonneg smoothTransition.monotone.deriv_nonneg (exp_pos _).le)⟩
  case rest =>
    intro a s _ _ h y
    replace h : 6 * (deriv smoothTransition ((1 + 3 * (exp (s 0) * s 6)) / 2) * exp (s 0)) = 0 := h
    replace h := (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by norm_num))).resolve_right
      (exp_pos _).ne'
    rcases le_or_gt ((1 + 3 * (exp (s 0) * s 6)) / 2) 0 with h₀ | h₀
    · refine inSlab_of_eq a.2.castSucc ?_
      show 4 * ((a.2 : ℕ) : ℝ) - 2 + 4 * smoothTransition ((1 + 3 * (exp (s 0) * s 6)) / 2) = _
      rw [smoothTransition.zero_of_nonpos h₀, mul_zero, add_zero, Fin.val_castSucc]
    · refine inSlab_of_eq a.2.succ ?_
      show 4 * ((a.2 : ℕ) : ℝ) - 2 + 4 * smoothTransition ((1 + 3 * (exp (s 0) * s 6)) / 2) = _
      rw [smoothTransition.one_of_one_le (not_lt.1 fun h₁ => (deriv_smoothTransition_pos h₀ h₁).ne'
        h), Fin.val_succ]
      push_cast
      ring
  case edge =>
    intro a s hs hU hsO h y
    have hcl : s 1 ≤ -1 ∧ |4 * (exp (s 1) * s 3)| ≤ 1 ∧ |4 * (exp (s 1) * s 4)| ≤ 1 :=
      closure_minimal (s := ballTube)
        (fun s hs => And.intro hs.2.1.le ⟨hs.2.2.1.le, hs.2.2.2.le⟩)
        ((isClosed_le (continuous_apply 1) continuous_const).inter
          ((isClosed_le (continuous_abs_place 1 3) continuous_const).inter
            (isClosed_le (continuous_abs_place 1 4) continuous_const))) hs
    refine ⟨mem_boxFamily a.1 rfl hcl.2.1 rfl hcl.2.2 (hheight a.2 _).1 (hheight a.2 _).2, ?_⟩
    by_contra hne
    rw [not_or] at hne
    have h₃ := hcl.2.1.lt_of_ne fun h => hne.1 (inSlab_of_abs_eq a.1.1 rfl h)
    have h₄ := hcl.2.2.lt_of_ne fun h => hne.2 (inSlab_of_abs_eq a.1.2 rfl h)
    have h₁ : s 1 = -1 := hcl.1.eq_of_not_lt fun h => hsO ⟨hU, h, h₃, h₄⟩
    have h₂ := ((ballEquation_eq_zero_iff s).1 h).2.2.1
    rw [h₁, lowerRise_eq_zero le_rfl, zero_pow two_ne_zero, zero_add] at h₂
    exact false_of_abs_le h₂ (h₁ ▸ h₃.le) (h₁ ▸ h₄.le)

end Supplements
