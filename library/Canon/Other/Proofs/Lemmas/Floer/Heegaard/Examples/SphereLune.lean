import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Lunes of the round sphere

The four lunes cut out of the round sphere by the planes `x₀ = 0` and `x₂ = 0`, each homeomorphic
to the disc by the projection `z ↦ (z₁, ± z₂ ∓ z₀)`.
-/

noncomputable section

open Metric Set

namespace Canon.Floer.Heegaard.Examples

/-- The round sphere. -/
abbrev S2 : Type := UnitSphere 2

/-- The sign of a Boolean. -/
def sign' (s : Bool) : ℝ := if s then 1 else -1

theorem sign'_mul_self (s : Bool) : sign' s * sign' s = 1 := by
  cases s <;> simp [sign']

theorem sign'_ne_zero (s : Bool) : sign' s ≠ 0 := by
  cases s <;> simp [sign']

/-- The open lune on which `z₀` and `z₂` have the given signs. -/
def openLune (s : Bool × Bool) : Set S2 :=
  {z | 0 < sign' s.1 * z.1 0 ∧ 0 < sign' s.2 * z.1 2}

/-- The closed lune on which `z₀` and `z₂` have the given signs or vanish. -/
def closedLune (s : Bool × Bool) : Set S2 :=
  {z | 0 ≤ sign' s.1 * z.1 0 ∧ 0 ≤ sign' s.2 * z.1 2}

theorem sum_sq (z : S2) : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
  have h : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 z.2]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa using h

theorem isOpen_openLune (s : Bool × Bool) : IsOpen (openLune s) :=
  have h : ∀ i : Fin 3, Continuous fun z : S2 => z.1 i := fun i => by fun_prop
  (isOpen_lt continuous_const (continuous_const.mul (h 0))).inter
    (isOpen_lt continuous_const (continuous_const.mul (h 2)))

theorem isClosed_closedLune (s : Bool × Bool) : IsClosed (closedLune s) :=
  have h : ∀ i : Fin 3, Continuous fun z : S2 => z.1 i := fun i => by fun_prop
  (isClosed_le continuous_const (continuous_const.mul (h 0))).inter
    (isClosed_le continuous_const (continuous_const.mul (h 2)))

/-- The projection of the sphere to the coordinates of a lune. -/
def luneProj (s : Bool × Bool) (z : S2) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z.1 1, sign' s.2 * z.1 2 - sign' s.1 * z.1 0]

theorem continuous_luneProj (s : Bool × Bool) : Continuous (luneProj s) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The sum of the distances to the two planes, in the coordinates of a lune. -/
def luneHeight (u : EuclideanSpace ℝ (Fin 2)) : ℝ := √(2 * (1 - u 0 ^ 2) - u 1 ^ 2)

theorem norm_sq_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

theorem luneHeight_sq {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) :
    luneHeight u ^ 2 = 2 * (1 - u 0 ^ 2) - u 1 ^ 2 := by
  have := norm_sq_two u
  have h1 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  exact Real.sq_sqrt (by nlinarith [sq_nonneg (u 1)])

theorem abs_le_luneHeight {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) :
    |u 1| ≤ luneHeight u := by
  have := norm_sq_two u
  have h1 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)

theorem abs_lt_luneHeight {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 1) :
    |u 1| < luneHeight u := by
  have := norm_sq_two u
  have h1 : ‖u‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg u) hu two_ne_zero
  rw [luneHeight, Real.lt_sqrt (abs_nonneg _), sq_abs]
  linarith

/-- The point of the closed lune above a point of the disc. -/
def lunePoint (s : Bool × Bool) (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : S2 :=
  ⟨!₂[sign' s.1 * ((luneHeight u.1 - u.1 1) / 2), u.1 0,
      sign' s.2 * ((luneHeight u.1 + u.1 1) / 2)], mem_sphere_zero_iff_norm.2 <| by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [sq (sign' s.1), sq (sign' s.2), sign'_mul_self, sign'_mul_self]
    have h := luneHeight_sq (mem_closedBall_zero_iff.1 u.2)
    rw [Real.sqrt_eq_one]
    linear_combination h / 2⟩

theorem continuous_lunePoint (s : Bool × Bool) : Continuous (lunePoint s) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have : Continuous fun u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => luneHeight u.1 := by
    unfold luneHeight; fun_prop
  fin_cases i <;> simp <;> fun_prop

theorem luneProj_lunePoint (s : Bool × Bool) (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    luneProj s (lunePoint s u) = u.1 := by
  ext i
  fin_cases i <;> simp [luneProj, lunePoint, ← mul_assoc, sign'_mul_self]
  ring

theorem lunePoint_mem (s : Bool × Bool) (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    lunePoint s u ∈ closedLune s := by
  have h := abs_le.1 (abs_le_luneHeight (mem_closedBall_zero_iff.1 u.2))
  constructor <;> simp [lunePoint, ← mul_assoc, sign'_mul_self] <;> linarith

theorem lunePoint_mem_open (s : Bool × Bool) (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu : ‖u.1‖ < 1) : lunePoint s u ∈ openLune s := by
  have h := abs_lt.1 (abs_lt_luneHeight hu)
  constructor <;> simp [lunePoint, ← mul_assoc, sign'_mul_self] <;> linarith

theorem norm_luneProj_le {s : Bool × Bool} {z : S2} (hz : z ∈ closedLune s) :
    ‖luneProj s z‖ ≤ 1 := by
  have h := sum_sq z
  have h1 := mul_nonneg hz.1 hz.2
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_two]
  simp only [luneProj, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha : (sign' s.1) ^ 2 = 1 := by rw [sq, sign'_mul_self]
  have hb : (sign' s.2) ^ 2 = 1 := by rw [sq, sign'_mul_self]
  nlinarith

theorem norm_luneProj_lt {s : Bool × Bool} {z : S2} (hz : z ∈ openLune s) :
    ‖luneProj s z‖ < 1 := by
  have h := sum_sq z
  have h1 := mul_pos hz.1 hz.2
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_two]
  simp only [luneProj, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ha : (sign' s.1) ^ 2 = 1 := by rw [sq, sign'_mul_self]
  have hb : (sign' s.2) ^ 2 = 1 := by rw [sq, sign'_mul_self]
  nlinarith

theorem lunePoint_luneProj {s : Bool × Bool} {z : S2} (hz : z ∈ closedLune s) :
    lunePoint s ⟨luneProj s z, mem_closedBall_zero_iff.2 (norm_luneProj_le hz)⟩ = z := by
  have h := sum_sq z
  have ha : (sign' s.1) ^ 2 = 1 := by rw [sq, sign'_mul_self]
  have hb : (sign' s.2) ^ 2 = 1 := by rw [sq, sign'_mul_self]
  have hs : luneHeight (luneProj s z) = sign' s.2 * z.1 2 + sign' s.1 * z.1 0 := by
    have hsq := luneHeight_sq (norm_luneProj_le hz)
    have h0 : 0 ≤ luneHeight (luneProj s z) := Real.sqrt_nonneg _
    refine (pow_left_inj₀ h0 (add_nonneg hz.2 hz.1) two_ne_zero).1 (hsq.trans ?_)
    simp only [luneProj, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -2 * h - 2 * z.1 2 ^ 2 * hb - 2 * z.1 0 ^ 2 * ha
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp only [lunePoint, hs] <;> simp [luneProj]
  · linear_combination z.1 0 * ha
  · linear_combination z.1 2 * hb

theorem range_lunePoint (s : Bool × Bool) : range (lunePoint s) = closedLune s :=
  Subset.antisymm (range_subset_iff.2 (lunePoint_mem s))
    fun _ hz => ⟨_, lunePoint_luneProj hz⟩

theorem injective_lunePoint (s : Bool × Bool) : Function.Injective (lunePoint s) := fun u v h =>
  Subtype.ext (by rw [← luneProj_lunePoint s u, ← luneProj_lunePoint s v, h])

theorem openLune_subset_closedLune (s : Bool × Bool) : openLune s ⊆ closedLune s :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

/-- An open lune is an open disc. -/
def openLuneHomeomorph (s : Bool × Bool) :
    openLune s ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨luneProj s z, mem_ball_zero_iff.2 (norm_luneProj_lt z.2)⟩
  invFun u := ⟨lunePoint s ⟨u, ball_subset_closedBall u.2⟩,
    lunePoint_mem_open s _ (mem_ball_zero_iff.1 u.2)⟩
  left_inv z := Subtype.ext (lunePoint_luneProj (openLune_subset_closedLune s z.2))
  right_inv _ := Subtype.ext (luneProj_lunePoint s _)
  continuous_toFun := ((continuous_luneProj s).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_lunePoint s).comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

theorem closure_openLune (s : Bool × Bool) : closure (openLune s) = closedLune s := by
  refine Subset.antisymm
    (closure_minimal (openLune_subset_closedLune s) (isClosed_closedLune s)) fun z hz => ?_
  have hd : Dense (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    intro u
    rw [closure_subtype, Subtype.image_preimage_coe,
      inter_eq_right.2 ball_subset_closedBall, closure_ball _ one_ne_zero]
    exact u.2
  rw [← lunePoint_luneProj hz]
  exact map_mem_closure (continuous_lunePoint s) (hd _)
    fun u hu => lunePoint_mem_open s u (mem_ball_zero_iff.1 hu)

theorem isPreconnected_openLune (s : Bool × Bool) : IsPreconnected (openLune s) := by
  have : PreconnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have hr := isPreconnected_range
    (continuous_subtype_val.comp (openLuneHomeomorph s).symm.continuous)
  rwa [range_comp, (openLuneHomeomorph s).symm.range_coe, image_univ, Subtype.range_coe] at hr

end Canon.Floer.Heegaard.Examples

end
