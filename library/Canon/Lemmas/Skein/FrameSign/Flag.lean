/-
The frame of a pair of independent vectors of three-space.
-/
import Canon.Lemmas.Skein.FrameSign.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The frame of a pair of independent vectors

Two linearly independent vectors `u` and `v` of `ℝ³` determine a positively oriented orthonormal
frame `Skein.FrameSign.flagFrame u v`: its first vector is `u` divided by its length, its third
vector is the cross product `u × v` divided by its length, and its second vector is the cross
product of the third with the first, so that the first two span the plane of `u` and `v` with
its orientation.  The frame depends continuously on the pair, and it only depends on the ray of
`u` and on the half-plane of `v` beyond the line of `u`.

## Main definitions and results

* `Skein.FrameSign.flagFrame u v`: the frame of the pair `(u, v)`.
* `Skein.FrameSign.continuousOn_flagFrame`: continuity on the independent pairs.
* `Skein.FrameSign.flagFrame_smul_add`: the frame of `(α u, β u + γ v)`, `α, γ > 0`.
* `Skein.FrameSign.flagFrame_neg_neg`, `Skein.FrameSign.flagFrame_neg_left`,
  `Skein.FrameSign.flagFrame_neg_right`: changes of sign turn the frame by a half turn.
* `Skein.FrameSign.seg_flagFrame_turn`: if the first vector turns once around in a plane
  transverse to the second, the sign of the curve of frames is `-1`.
* `Skein.FrameSign.seg_flagFrame_halfTurn`: the half turn of a pair in its plane has the sign of
  the half turn of its frame.
-/

open Matrix Set FundamentalGroup

noncomputable section

namespace Skein

namespace FrameSign

/-- The vector `u` of `ℝ³` divided by its Euclidean length; `0` for `u = 0`. -/
def unit (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (u ⬝ᵥ u))⁻¹ • u

/-- The square of the length of a nonzero vector is positive. -/
theorem dotProduct_self_pos {u : Fin 3 → ℝ} (h : u ≠ 0) : 0 < u ⬝ᵥ u := by
  refine lt_of_le_of_ne ?_ fun h0 => h (dotProduct_self_eq_zero.1 h0.symm)
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- A nonzero vector divided by its length has length `1`. -/
theorem unit_dotProduct_unit {u : Fin 3 → ℝ} (h : u ≠ 0) : unit u ⬝ᵥ unit u = 1 := by
  have hpos := dotProduct_self_pos h
  have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [unit, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Multiplying a vector by a positive number does not change its direction. -/
theorem unit_smul {c : ℝ} (hc : 0 < c) (u : Fin 3 → ℝ) : unit (c • u) = unit u := by
  have h1 : (c • u) ⬝ᵥ (c • u) = c ^ 2 * (u ⬝ᵥ u) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [unit, unit, h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- The direction of the opposite vector is the opposite direction. -/
theorem unit_neg (u : Fin 3 → ℝ) : unit (-u) = -unit u := by
  rw [unit, unit, neg_dotProduct_neg, smul_neg]

/-- The direction of a vector depends continuously on the vector, away from `0`. -/
theorem continuousOn_unit : ContinuousOn unit {u | u ≠ 0} := by
  have h : Continuous fun u : Fin 3 → ℝ => u ⬝ᵥ u :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have h1 : ContinuousOn (fun u : Fin 3 → ℝ => (Real.sqrt (u ⬝ᵥ u))⁻¹) {u | u ≠ 0} :=
    (Real.continuous_sqrt.comp h).continuousOn.inv₀ fun u hu =>
      (Real.sqrt_pos.2 (dotProduct_self_pos hu)).ne'
  exact h1.smul continuousOn_id

/-- The cross product is continuous. -/
theorem continuous_cross :
    Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 ⨯₃ p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [cross_apply] <;> simp <;> fun_prop

/-- The matrix whose columns are the direction of `u`, the cross product of the direction of
`u × v` with the direction of `u`, and the direction of `u × v`. -/
def flagMatrix (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l k => ![unit u, unit (u ⨯₃ v) ⨯₃ unit u, unit (u ⨯₃ v)] k l

/-- The first column of the matrix of a pair. -/
theorem flagMatrix_apply_zero (u v : Fin 3 → ℝ) (l : Fin 3) : flagMatrix u v l 0 = unit u l :=
  rfl

/-- The second column of the matrix of a pair. -/
theorem flagMatrix_apply_one (u v : Fin 3 → ℝ) (l : Fin 3) :
    flagMatrix u v l 1 = (unit (u ⨯₃ v) ⨯₃ unit u) l :=
  rfl

/-- The third column of the matrix of a pair. -/
theorem flagMatrix_apply_two (u v : Fin 3 → ℝ) (l : Fin 3) :
    flagMatrix u v l 2 = unit (u ⨯₃ v) l :=
  rfl

/-- The first factor of a nonzero cross product is nonzero. -/
theorem ne_zero_of_cross_ne_zero {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact h (by simp)

/-- The matrix of a pair of independent vectors has determinant `1`. -/
theorem det_flagMatrix {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) : (flagMatrix u v).det = 1 := by
  have hu := ne_zero_of_cross_ne_zero h
  have h13 : unit (u ⨯₃ v) ⬝ᵥ unit u = 0 := by
    rw [unit, unit, smul_dotProduct, dotProduct_smul, dotProduct_comm (u ⨯₃ v) u,
      dot_self_cross, smul_zero, smul_zero]
  have h1 : (flagMatrix u v).det =
      unit u ⬝ᵥ (unit (u ⨯₃ v) ⨯₃ unit u) ⨯₃ unit (u ⨯₃ v) :=
    calc (flagMatrix u v).det
        = (Matrix.transpose (![unit u, unit (u ⨯₃ v) ⨯₃ unit u, unit (u ⨯₃ v)] :
            Matrix (Fin 3) (Fin 3) ℝ)).det := rfl
      _ = Matrix.det ![unit u, unit (u ⨯₃ v) ⨯₃ unit u, unit (u ⨯₃ v)] := det_transpose _
      _ = _ := (triple_product_eq_det _ _ _).symm
  rw [h1, cross_cross_eq_smul_sub_smul, unit_dotProduct_unit h,
    dotProduct_comm (unit u) (unit (u ⨯₃ v)), h13, one_smul, zero_smul, sub_zero,
    unit_dotProduct_unit hu]

/-- The **frame of a pair** `(u, v)` of linearly independent vectors of `ℝ³`: the positively
oriented orthonormal frame whose first vector is the direction of `u`, whose third vector is the
direction of the cross product `u × v`, and whose second vector is the cross product of the
third with the first.  For a dependent pair it is the identity matrix. -/
def flagFrame (u v : Fin 3 → ℝ) : Frame :=
  open Classical in
  if h : u ⨯₃ v ≠ 0 then ⟨flagMatrix u v, by
    change 0 < (flagMatrix u v).det
    rw [det_flagMatrix h]
    exact one_pos⟩
  else 1

/-- The underlying matrix of the frame of an independent pair. -/
theorem coe_flagFrame {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) :
    (flagFrame u v : Matrix (Fin 3) (Fin 3) ℝ) = flagMatrix u v := by
  rw [flagFrame, dif_pos h]

/-- Two pairs with the same matrix, both independent or both dependent, have the same frame. -/
theorem flagFrame_congr {u v u' v' : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0 ↔ u' ⨯₃ v' ≠ 0)
    (hm : flagMatrix u v = flagMatrix u' v') : flagFrame u v = flagFrame u' v' := by
  by_cases h0 : u ⨯₃ v ≠ 0
  · exact Subtype.ext (by rw [coe_flagFrame h0, coe_flagFrame (h.1 h0), hm])
  · rw [flagFrame, flagFrame, dif_neg h0, dif_neg (fun h1 => h0 (h.2 h1))]

/-- The frame of a pair depends continuously on the pair, on the independent pairs. -/
theorem continuousOn_flagFrame :
    ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => flagFrame p.1 p.2)
      {p | p.1 ⨯₃ p.2 ≠ 0} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => flagMatrix p.1 p.2) ?_
    fun p hp => coe_flagFrame hp
  have h1 : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => unit p.1)
      {p | p.1 ⨯₃ p.2 ≠ 0} :=
    continuousOn_unit.comp continuous_fst.continuousOn fun p hp => ne_zero_of_cross_ne_zero hp
  have h3 : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => unit (p.1 ⨯₃ p.2))
      {p | p.1 ⨯₃ p.2 ≠ 0} :=
    continuousOn_unit.comp continuous_cross.continuousOn fun p hp => hp
  have h2 : ContinuousOn
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => unit (p.1 ⨯₃ p.2) ⨯₃ unit p.1)
      {p | p.1 ⨯₃ p.2 ≠ 0} :=
    continuous_cross.comp_continuousOn (h3.prodMk h1)
  refine continuousOn_pi.2 fun l => continuousOn_pi.2 fun k => ?_
  fin_cases k
  · exact (continuous_apply l).comp_continuousOn h1
  · exact (continuous_apply l).comp_continuousOn h2
  · exact (continuous_apply l).comp_continuousOn h3

/-- The frame of a pair of continuous families of vectors that are independent on a set is
continuous on the set. -/
theorem continuousOn_flagFrame_comp {X : Type*} [TopologicalSpace X] {f g : X → Fin 3 → ℝ}
    {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, f x ⨯₃ g x ≠ 0) : ContinuousOn (fun x => flagFrame (f x) (g x)) s :=
  continuousOn_flagFrame.comp (hf.prodMk hg) h

/-- The frame of the pair `(α u, β u + γ v)` with `α, γ > 0` is the frame of `(u, v)`: the
frame only depends on the ray of the first vector and on the half-plane of the second. -/
theorem flagFrame_smul_add (u v : Fin 3 → ℝ) {α γ : ℝ} (hα : 0 < α) (β : ℝ) (hγ : 0 < γ) :
    flagFrame (α • u) (β • u + γ • v) = flagFrame u v := by
  have hc : (α • u) ⨯₃ (β • u + γ • v) = (α * γ) • (u ⨯₃ v) := by
    rw [LinearMap.map_smul₂, map_add, map_smul, map_smul, cross_self, smul_zero, zero_add,
      smul_smul]
  refine flagFrame_congr ?_ ?_
  · rw [hc, Ne, smul_eq_zero, not_or]
    exact ⟨fun h => h.2, fun h => ⟨(mul_pos hα hγ).ne', h⟩⟩
  · rw [flagMatrix, flagMatrix, hc, unit_smul (mul_pos hα hγ), unit_smul hα]

/-- The half turn in the plane of the `i`-th and `j`-th vectors of a frame changes the signs of
these two vectors. -/
theorem coe_rot_pi (F : Frame) (i j : Fin 3) (h : i ≠ j) (l k : Fin 3) :
    (rot F i j h Real.pi : Matrix (Fin 3) (Fin 3) ℝ) l k =
      if k = i ∨ k = j then -F.1 l k else F.1 l k := by
  rw [coe_rot, Circle.coe_exp]
  have hz : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  rw [hz, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [planeRotation_apply, Complex.neg_re, Complex.one_re, Complex.neg_im,
    Complex.one_im, neg_zero, zero_mul, sub_zero, zero_add]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢

/-- Changing the signs of both vectors of a pair turns its frame by a half turn in the plane of
its first two vectors. -/
theorem flagFrame_neg_neg {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) :
    flagFrame (-u) (-v) = rot (flagFrame u v) 0 1 (by decide) Real.pi := by
  have hc : (-u) ⨯₃ (-v) = u ⨯₃ v := by
    rw [map_neg (crossProduct (-u)) v, map_neg crossProduct u, LinearMap.neg_apply, neg_neg]
  apply Subtype.ext
  ext l k
  rw [coe_rot_pi, coe_flagFrame (by rwa [hc]), coe_flagFrame h]
  have h0 : flagMatrix (-u) (-v) l 0 = -flagMatrix u v l 0 := by
    rw [flagMatrix_apply_zero, flagMatrix_apply_zero, unit_neg, Pi.neg_apply]
  have h1 : flagMatrix (-u) (-v) l 1 = -flagMatrix u v l 1 := by
    rw [flagMatrix_apply_one, flagMatrix_apply_one, hc, unit_neg, map_neg, Pi.neg_apply]
  have h2 : flagMatrix (-u) (-v) l 2 = flagMatrix u v l 2 := by
    rw [flagMatrix_apply_two, flagMatrix_apply_two, hc]
  fin_cases k
  · rw [if_pos (by decide)]
    exact h0
  · rw [if_pos (by decide)]
    exact h1
  · rw [if_neg (by decide)]
    exact h2

/-- Changing the sign of the first vector of a pair turns its frame by a half turn in the plane
of its first and third vectors. -/
theorem flagFrame_neg_left {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) :
    flagFrame (-u) v = rot (flagFrame u v) 0 2 (by decide) Real.pi := by
  have hc : (-u) ⨯₃ v = -(u ⨯₃ v) := by
    rw [map_neg crossProduct u, LinearMap.neg_apply]
  apply Subtype.ext
  ext l k
  rw [coe_rot_pi, coe_flagFrame (by rwa [hc, Ne, neg_eq_zero]), coe_flagFrame h]
  have h0 : flagMatrix (-u) v l 0 = -flagMatrix u v l 0 := by
    rw [flagMatrix_apply_zero, flagMatrix_apply_zero, unit_neg, Pi.neg_apply]
  have h1 : flagMatrix (-u) v l 1 = flagMatrix u v l 1 := by
    rw [flagMatrix_apply_one, flagMatrix_apply_one, hc, unit_neg, unit_neg, map_neg,
      map_neg crossProduct, LinearMap.neg_apply, neg_neg]
  have h2 : flagMatrix (-u) v l 2 = -flagMatrix u v l 2 := by
    rw [flagMatrix_apply_two, flagMatrix_apply_two, hc, unit_neg, Pi.neg_apply]
  fin_cases k
  · rw [if_pos (by decide)]
    exact h0
  · rw [if_neg (by decide)]
    exact h1
  · rw [if_pos (by decide)]
    exact h2

/-- Changing the sign of the second vector of a pair turns its frame by a half turn in the plane
of its second and third vectors. -/
theorem flagFrame_neg_right {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) :
    flagFrame u (-v) = rot (flagFrame u v) 1 2 (by decide) Real.pi := by
  have hc : u ⨯₃ (-v) = -(u ⨯₃ v) := map_neg (crossProduct u) v
  apply Subtype.ext
  ext l k
  rw [coe_rot_pi, coe_flagFrame (by rwa [hc, Ne, neg_eq_zero]), coe_flagFrame h]
  have h0 : flagMatrix u (-v) l 0 = flagMatrix u v l 0 := by
    rw [flagMatrix_apply_zero, flagMatrix_apply_zero]
  have h1 : flagMatrix u (-v) l 1 = -flagMatrix u v l 1 := by
    rw [flagMatrix_apply_one, flagMatrix_apply_one, hc, unit_neg, map_neg crossProduct,
      LinearMap.neg_apply, Pi.neg_apply]
  have h2 : flagMatrix u (-v) l 2 = -flagMatrix u v l 2 := by
    rw [flagMatrix_apply_two, flagMatrix_apply_two, hc, unit_neg, Pi.neg_apply]
  fin_cases k
  · rw [if_neg (by decide)]
    exact h0
  · rw [if_pos (by decide)]
    exact h1
  · rw [if_pos (by decide)]
    exact h2

/-! ### A vector turning in a plane -/

/-- A vector of length `1` is its own direction. -/
theorem unit_eq_self {u : Fin 3 → ℝ} (h : u ⬝ᵥ u = 1) : unit u = u := by
  rw [unit, h, Real.sqrt_one, inv_one, one_smul]

/-- The frame of the pair of the vector `(cos φ, 0, sin φ)` and the second coordinate vector is
the identity matrix turned by the angle `φ` in the plane of the first and third coordinates. -/
theorem flagFrame_cos_sin (φ : ℝ) :
    flagFrame ![Real.cos φ, 0, Real.sin φ] ![0, 1, 0] = rot 1 0 2 (by decide) φ := by
  have hcs := Real.cos_sq_add_sin_sq φ
  have hc : ![Real.cos φ, 0, Real.sin φ] ⨯₃ ![0, 1, 0] = ![-Real.sin φ, 0, Real.cos φ] := by
    simp [cross_apply]
  have hu : unit ![Real.cos φ, 0, Real.sin φ] = ![Real.cos φ, 0, Real.sin φ] :=
    unit_eq_self (by simp only [dotProduct, Fin.sum_univ_three]; simp; nlinarith)
  have hw : unit ![-Real.sin φ, 0, Real.cos φ] = ![-Real.sin φ, 0, Real.cos φ] :=
    unit_eq_self (by simp only [dotProduct, Fin.sum_univ_three]; simp; nlinarith)
  have hne : ![Real.cos φ, 0, Real.sin φ] ⨯₃ ![0, 1, 0] ≠ 0 := by
    rw [hc]
    intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 2
    simp at h1 h2
    rw [h1, h2] at hcs
    norm_num at hcs
  have e0 : ∀ l, flagMatrix ![Real.cos φ, 0, Real.sin φ] ![0, 1, 0] l 0 =
      ![Real.cos φ, 0, Real.sin φ] l := fun l => by
    rw [flagMatrix_apply_zero, hu]
  have e1 : ∀ l, flagMatrix ![Real.cos φ, 0, Real.sin φ] ![0, 1, 0] l 1 =
      ![0, 1, 0] l := fun l => by
    rw [flagMatrix_apply_one, hc, hu, hw]
    fin_cases l <;> simp [cross_apply]
    nlinarith
  have e2 : ∀ l, flagMatrix ![Real.cos φ, 0, Real.sin φ] ![0, 1, 0] l 2 =
      ![-Real.sin φ, 0, Real.cos φ] l := fun l => by
    rw [flagMatrix_apply_two, hc, hw]
  apply Subtype.ext
  ext l k
  rw [coe_flagFrame hne, coe_rot, DetPos.coe_one, one_mul, planeRotation_apply, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  fin_cases k <;> fin_cases l <;> simp [e0, e1, e2]

/-- If three vectors `a`, `b`, `c` have a nonzero triple product, then every nontrivial
combination of `a` and `b` has a nonzero cross product with `c`. -/
theorem cross_ne_zero_of_triple {a b c : Fin 3 → ℝ} (hd : a ⬝ᵥ b ⨯₃ c ≠ 0) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : (x • a + y • b) ⨯₃ c ≠ 0 := by
  intro h0
  have h1 : (x • a + y • b) ⨯₃ c = x • (a ⨯₃ c) + y • (b ⨯₃ c) := by
    rw [map_add, LinearMap.add_apply, LinearMap.map_smul₂, LinearMap.map_smul₂]
  rw [h1] at h0
  have ha : a ⬝ᵥ (x • (a ⨯₃ c) + y • (b ⨯₃ c)) = y * (a ⬝ᵥ b ⨯₃ c) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dot_self_cross, smul_zero, zero_add,
      smul_eq_mul]
  have hb : b ⬝ᵥ (x • (a ⨯₃ c) + y • (b ⨯₃ c)) = -(x * (a ⬝ᵥ b ⨯₃ c)) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dot_self_cross, smul_zero, add_zero,
      smul_eq_mul, triple_product_permutation a b c, ← cross_anticomm c a, dotProduct_neg,
      mul_neg]
  rw [h0, dotProduct_zero] at ha hb
  rcases hxy with hx | hy
  · exact hx ((mul_eq_zero.1 (neg_eq_zero.1 hb.symm)).resolve_right hd)
  · exact hy ((mul_eq_zero.1 ha.symm).resolve_right hd)

/-- The matrix with columns `a`, `b` and `c`. -/
def columns (a b c : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l k => ![a, b, c] k l

/-- The determinant of the matrix of three columns is their triple product. -/
theorem det_columns (a b c : Fin 3 → ℝ) : (columns a b c).det = a ⬝ᵥ b ⨯₃ c :=
  calc (columns a b c).det
      = (Matrix.transpose (![a, b, c] : Matrix (Fin 3) (Fin 3) ℝ)).det := rfl
    _ = Matrix.det ![a, b, c] := det_transpose _
    _ = _ := (triple_product_eq_det _ _ _).symm

/-- A matrix is the matrix of its columns. -/
theorem columns_col (B : Matrix (Fin 3) (Fin 3) ℝ) :
    columns (B.col 0) (B.col 1) (B.col 2) = B := by
  ext l k
  fin_cases k <;> rfl

/-- The frame of the pair of the vector `cos θ a + sin θ b` of the plane of the first two
columns `a` and `b` of a matrix and the third column of the matrix. -/
def turnFrame (B : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) : Frame :=
  flagFrame (Real.cos θ • B.col 0 + Real.sin θ • B.col 1) (B.col 2)

/-- The frames of a turning vector for the matrix with columns `a`, `b` and `c`. -/
theorem turnFrame_columns (a b c : Fin 3 → ℝ) (θ : ℝ) :
    turnFrame (columns a b c) θ = flagFrame (Real.cos θ • a + Real.sin θ • b) c :=
  rfl

/-- The frames of a turning vector close up after a full turn. -/
theorem turnFrame_add_two_pi (B : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    turnFrame B (θ + 2 * Real.pi) = turnFrame B θ := by
  rw [turnFrame, turnFrame, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The frame of a turning vector depends continuously on the angle and on the matrix, for
matrices of nonzero determinant. -/
theorem continuous_turnFrame {X : Type*} [TopologicalSpace X]
    {B : X → Matrix (Fin 3) (Fin 3) ℝ} (hB : Continuous B) (hd : ∀ x, (B x).det ≠ 0) :
    Continuous fun p : ℝ × X => turnFrame (B p.2) p.1 := by
  have hcol : ∀ k : Fin 3, Continuous fun p : ℝ × X => (B p.2).col k := fun k =>
    continuous_pi fun l =>
      (continuous_apply k).comp ((continuous_apply l).comp (hB.comp continuous_snd))
  rw [← continuousOn_univ]
  refine continuousOn_flagFrame_comp (Continuous.continuousOn ?_) (hcol 2).continuousOn
    fun p _ => ?_
  · exact ((Real.continuous_cos.comp continuous_fst).smul (hcol 0)).add
      ((Real.continuous_sin.comp continuous_fst).smul (hcol 1))
  · refine cross_ne_zero_of_triple ?_ ?_
    · rw [← det_columns, columns_col]
      exact hd p.2
    · by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have := Real.cos_sq_add_sin_sq p.1
      rw [hcon.1, hcon.2] at this
      norm_num at this

/-- The sign of a full turn of the frames of a turning vector is the same for all matrices of
positive determinant. -/
theorem seg_turnFrame_eq (T T' : Frame) (θ₀ : ℝ) :
    seg (turnFrame T.1) θ₀ (θ₀ + 2 * Real.pi) = seg (turnFrame T'.1) θ₀ (θ₀ + 2 * Real.pi) := by
  have Q : Path T T' := PathConnectedSpace.somePath T T'
  have hG : Continuous fun p : ℝ × ℝ => turnFrame (Q.extend p.2).1 p.1 :=
    continuous_turnFrame (B := fun x : ℝ => (Q.extend x).1)
      (continuous_subtype_val.comp Q.continuous_extend) fun x => (Q.extend x).2.ne'
  have h : seg (fun θ => turnFrame (Q.extend 0).1 θ) θ₀ (θ₀ + 2 * Real.pi) =
      seg (fun θ => turnFrame (Q.extend 1).1 θ) θ₀ (θ₀ + 2 * Real.pi) :=
    segValue_eq_of_homotopy_loop (φ := spin) (η := spider)
      (G := fun p : ℝ × ℝ => turnFrame (Q.extend p.2).1 p.1) hG.continuousOn
      (fun u _ => (turnFrame_add_two_pi _ _).symm)
  rw [Path.extend_zero, Path.extend_one] at h
  exact h

/-- The frame of a turning vector depends continuously on the angle, for a matrix of nonzero
determinant. -/
theorem continuous_turnFrame_of_det_ne_zero {B : Matrix (Fin 3) (Fin 3) ℝ} (hd : B.det ≠ 0) :
    Continuous (turnFrame B) := by
  have h2 : Continuous fun p : ℝ × Unit => turnFrame B p.1 :=
    continuous_turnFrame (B := fun _ : Unit => B) continuous_const fun _ => hd
  have h3 : Continuous fun θ : ℝ => (θ, ()) := by fun_prop
  have h4 : turnFrame B = (fun p : ℝ × Unit => turnFrame B p.1) ∘ fun θ : ℝ => (θ, ()) := by
    funext θ
    rfl
  rw [h4]
  exact h2.comp h3

/-- The sign of a curve run along a segment with the opposite parameter. -/
theorem seg_comp_neg {F : ℝ → Frame} (hF : Continuous F) (a b : ℝ) :
    seg (fun θ => F (-θ)) a b = seg F (-a) (-b) :=
  segValue_comp (φ := spin) (η := spider) (s := univ) ordConnected_univ hF.continuousOn
    (θ := fun θ => -θ) (by fun_prop) (mapsTo_univ _ _)

/-- The sign of the frame of a pair whose first vector turns once around in a plane transverse
to the second vector is `-1`, for a positively oriented triple. -/
theorem seg_flagFrame_turn_of_pos {u₁ u₂ n : Fin 3 → ℝ} (hd : 0 < u₁ ⬝ᵥ u₂ ⨯₃ n) (θ₀ : ℝ) :
    seg (fun θ => flagFrame (Real.cos θ • u₁ + Real.sin θ • u₂) n) θ₀ (θ₀ + 2 * Real.pi) =
      -1 := by
  have hT : columns u₁ u₂ n ∈ Matrix.DetPos (Fin 3) := by
    change 0 < (columns u₁ u₂ n).det
    rwa [det_columns]
  have hT₀ : columns ![1, 0, 0] ![0, 0, -1] ![0, 1, 0] ∈ Matrix.DetPos (Fin 3) := by
    change 0 < (columns ![1, 0, 0] ![0, 0, -1] ![0, 1, 0]).det
    rw [det_columns]
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
  have h := seg_turnFrame_eq ⟨_, hT⟩ ⟨_, hT₀⟩ θ₀
  have h0 : turnFrame (columns ![1, 0, 0] ![0, 0, -1] ![0, 1, 0]) =
      fun θ => rot 1 0 2 (by decide) (-θ) := by
    funext θ
    rw [turnFrame_columns, ← flagFrame_cos_sin, Real.cos_neg, Real.sin_neg]
    congr 1
    ext l
    fin_cases l <;> simp
  change seg (turnFrame (columns u₁ u₂ n)) θ₀ (θ₀ + 2 * Real.pi) = -1
  rw [h, h0, seg_comp_neg (continuous_rot _ _ _ _), seg_symm]
  have h2 := seg_rot 1 0 2 (by decide) (-(θ₀ + 2 * Real.pi))
  have e : -(θ₀ + 2 * Real.pi) + 2 * Real.pi = -θ₀ := by ring
  rwa [e] at h2

/-- **The turning lemma.**  Let `u₁`, `u₂` and `n` be linearly independent vectors of `ℝ³`.  The
curve of the frames of the pairs `(cos θ u₁ + sin θ u₂, n)`, whose first vector turns once
around in the plane of `u₁` and `u₂`, has sign `-1` along every full turn. -/
theorem seg_flagFrame_turn {u₁ u₂ n : Fin 3 → ℝ} (h : LinearIndependent ℝ ![u₁, u₂, n])
    (θ₀ : ℝ) :
    seg (fun θ => flagFrame (Real.cos θ • u₁ + Real.sin θ • u₂) n) θ₀ (θ₀ + 2 * Real.pi) =
      -1 := by
  have hd : u₁ ⬝ᵥ u₂ ⨯₃ n ≠ 0 := by
    have h' : LinearIndependent ℝ (Matrix.of ![u₁, u₂, n]).row := h
    have h1 : IsUnit (Matrix.of ![u₁, u₂, n]) := Matrix.linearIndependent_rows_iff_isUnit.1 h'
    rw [triple_product_eq_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h1).ne_zero
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · -- the triple `(u₁, -u₂, n)` is positively oriented, and its curve runs backwards
    have hd' : 0 < u₁ ⬝ᵥ (-u₂) ⨯₃ n := by
      rw [map_neg crossProduct, LinearMap.neg_apply, dotProduct_neg]
      linarith
    have hc : Continuous (turnFrame (columns u₁ (-u₂) n)) :=
      continuous_turnFrame_of_det_ne_zero (by rw [det_columns]; exact hd'.ne')
    have h3 : (fun θ => flagFrame (Real.cos θ • u₁ + Real.sin θ • u₂) n) =
        fun θ => turnFrame (columns u₁ (-u₂) n) (-θ) := by
      funext θ
      rw [turnFrame_columns, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg]
    rw [h3, seg_comp_neg hc, seg_symm]
    have h4 := seg_flagFrame_turn_of_pos hd' (-(θ₀ + 2 * Real.pi))
    have e : -(θ₀ + 2 * Real.pi) + 2 * Real.pi = -θ₀ := by ring
    rw [e] at h4
    exact h4
  · exact seg_flagFrame_turn_of_pos hpos θ₀

/-! ### The half turn of a pair -/

/-- The entries of a frame turned in the plane of its first two vectors. -/
theorem coe_rot_zero_one (F : Frame) (ψ : ℝ) (l k : Fin 3) :
    (rot F 0 1 (by decide) ψ : Matrix (Fin 3) (Fin 3) ℝ) l k =
      ![Real.cos ψ * F.1 l 0 + Real.sin ψ * F.1 l 1,
        -Real.sin ψ * F.1 l 0 + Real.cos ψ * F.1 l 1, F.1 l 2] k := by
  rw [coe_rot, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [planeRotation_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  fin_cases k <;> simp <;> ring

/-- The cross product of a pair turned in its plane is the cross product of the pair. -/
theorem cross_turn (x y : Fin 3 → ℝ) (ψ : ℝ) :
    (Real.cos ψ • x + Real.sin ψ • y) ⨯₃ (-Real.sin ψ • x + Real.cos ψ • y) = x ⨯₃ y := by
  have hcs := Real.cos_sq_add_sin_sq ψ
  ext i
  fin_cases i <;> simp [cross_apply]
  · linear_combination (x 1 * y 2 - x 2 * y 1) * hcs
  · linear_combination (x 2 * y 0 - x 0 * y 2) * hcs
  · linear_combination (x 0 * y 1 - x 1 * y 0) * hcs

/-- The frame of the pair of the first two vectors of the frame of a pair `(a, b)`, turned by
the angle `ψ` in their plane, is the frame of `(a, b)` turned by `ψ` in the plane of its first
two vectors. -/
theorem flagFrame_turn_columns {a b : Fin 3 → ℝ} (h : a ⨯₃ b ≠ 0) (ψ : ℝ) :
    flagFrame (Real.cos ψ • unit a + Real.sin ψ • unit (a ⨯₃ b) ⨯₃ unit a)
        (-Real.sin ψ • unit a + Real.cos ψ • unit (a ⨯₃ b) ⨯₃ unit a) =
      rot (flagFrame a b) 0 1 (by decide) ψ := by
  have hcs := Real.cos_sq_add_sin_sq ψ
  have ha := ne_zero_of_cross_ne_zero h
  set e₁ := unit a with he₁
  set e₃ := unit (a ⨯₃ b) with he₃
  have h11 : e₁ ⬝ᵥ e₁ = 1 := unit_dotProduct_unit ha
  have h33 : e₃ ⬝ᵥ e₃ = 1 := unit_dotProduct_unit h
  have h31 : e₃ ⬝ᵥ e₁ = 0 := by
    rw [he₁, he₃, unit, unit, smul_dotProduct, dotProduct_smul, dotProduct_comm (a ⨯₃ b) a,
      dot_self_cross, smul_zero, smul_zero]
  have h12 : e₁ ⬝ᵥ e₃ ⨯₃ e₁ = 0 := dot_cross_self e₃ e₁
  have h22 : e₃ ⨯₃ e₁ ⬝ᵥ e₃ ⨯₃ e₁ = 1 := by
    rw [cross_dot_cross, h33, h11, h31, dotProduct_comm e₁ e₃, h31]
    norm_num
  have hc12 : e₁ ⨯₃ (e₃ ⨯₃ e₁) = e₃ := by
    rw [cross_cross_eq_smul_sub_smul', h11, h31, one_smul, zero_smul, sub_zero]
  have hc32 : e₃ ⨯₃ (e₃ ⨯₃ e₁) = -e₁ := by
    rw [cross_cross_eq_smul_sub_smul', h31, h33, one_smul, zero_smul, zero_sub]
  have hcross : (Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁) ⨯₃
      (-Real.sin ψ • e₁ + Real.cos ψ • e₃ ⨯₃ e₁) = e₃ := by
    rw [cross_turn, hc12]
  have hu : unit (Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁) =
      Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁ := by
    refine unit_eq_self ?_
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, h11, h22, h12, dotProduct_comm (e₃ ⨯₃ e₁) e₁, h12]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [hcs]
  have hne : (Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁) ⨯₃
      (-Real.sin ψ • e₁ + Real.cos ψ • e₃ ⨯₃ e₁) ≠ 0 := by
    rw [hcross]
    intro h0
    rw [h0, zero_dotProduct] at h33
    exact zero_ne_one h33
  have h2 : e₃ ⨯₃ (Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁) =
      -Real.sin ψ • e₁ + Real.cos ψ • e₃ ⨯₃ e₁ := by
    rw [map_add, map_smul, map_smul, hc32, smul_neg, neg_smul, add_comm]
  apply Subtype.ext
  ext l k
  rw [coe_rot_zero_one, coe_flagFrame hne, coe_flagFrame h]
  have e0 : flagMatrix (Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁)
      (-Real.sin ψ • e₁ + Real.cos ψ • e₃ ⨯₃ e₁) l 0 =
      Real.cos ψ * flagMatrix a b l 0 + Real.sin ψ * flagMatrix a b l 1 := by
    rw [flagMatrix_apply_zero, hu, flagMatrix_apply_zero, flagMatrix_apply_one]
    rfl
  have e1 : flagMatrix (Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁)
      (-Real.sin ψ • e₁ + Real.cos ψ • e₃ ⨯₃ e₁) l 1 =
      -Real.sin ψ * flagMatrix a b l 0 + Real.cos ψ * flagMatrix a b l 1 := by
    rw [flagMatrix_apply_one, hcross, hu, unit_eq_self h33, h2, flagMatrix_apply_zero,
      flagMatrix_apply_one]
    rfl
  have e2 : flagMatrix (Real.cos ψ • e₁ + Real.sin ψ • e₃ ⨯₃ e₁)
      (-Real.sin ψ • e₁ + Real.cos ψ • e₃ ⨯₃ e₁) l 2 = flagMatrix a b l 2 := by
    rw [flagMatrix_apply_two, hcross, unit_eq_self h33, flagMatrix_apply_two]
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-- **The half turn of a pair.**  Turning an independent pair `(a, b)` by a half turn in its
plane gives a curve of frames with the same sign as turning the frame of `(a, b)` by a half
turn in the plane of its first two vectors: the two curves have the same ends, and they coincide
when the pair is orthonormal. -/
theorem seg_flagFrame_halfTurn {a b : Fin 3 → ℝ} (h : a ⨯₃ b ≠ 0) :
    seg (fun ψ => flagFrame (Real.cos ψ • a + Real.sin ψ • b)
        (-Real.sin ψ • a + Real.cos ψ • b)) 0 Real.pi =
      seg (rot (flagFrame a b) 0 1 (by decide)) 0 Real.pi := by
  have ha := ne_zero_of_cross_ne_zero h
  have hsa : 0 < (Real.sqrt (a ⬝ᵥ a))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos ha))
  have hsw : 0 < (Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos h))
  -- the second vector of the frame is a combination of `a` and `b`, positive in `b`
  obtain ⟨β, γ, hγ, he₂⟩ : ∃ β γ : ℝ, 0 < γ ∧
      unit (a ⨯₃ b) ⨯₃ unit a = β • a + γ • b := by
    refine ⟨-((Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)))⁻¹ * (Real.sqrt (a ⬝ᵥ a))⁻¹ * (b ⬝ᵥ a)),
      (Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)))⁻¹ * (Real.sqrt (a ⬝ᵥ a))⁻¹ * (a ⬝ᵥ a),
      mul_pos (mul_pos hsw hsa) (dotProduct_self_pos ha), ?_⟩
    rw [unit, unit, LinearMap.map_smul₂, map_smul, cross_cross_eq_smul_sub_smul, smul_sub,
      smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, neg_smul, sub_eq_neg_add]
  -- the deformation of the pair to the first two vectors of its frame
  let A : ℝ → Fin 3 → ℝ := fun u => (1 - u) • a + u • unit a
  let B : ℝ → Fin 3 → ℝ := fun u => (1 - u) • b + u • unit (a ⨯₃ b) ⨯₃ unit a
  have hA : ∀ u, A u = ((1 - u) + u * (Real.sqrt (a ⬝ᵥ a))⁻¹) • a := fun u => by
    simp only [A, unit, smul_smul, add_smul]
  have hB : ∀ u, B u = (u * β) • a + ((1 - u) + u * γ) • b := fun u => by
    simp only [B, he₂, smul_add, smul_smul, add_smul]
    abel
  have hpos1 : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < (1 - u) + u * (Real.sqrt (a ⬝ᵥ a))⁻¹ := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · norm_num
    · have := mul_pos h0 hsa
      linarith [hu.2]
  have hpos2 : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < (1 - u) + u * γ := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · norm_num
    · have := mul_pos h0 hγ
      linarith [hu.2]
  have hflag : ∀ u ∈ uIcc (0 : ℝ) 1, flagFrame (A u) (B u) = flagFrame a b := fun u hu => by
    rw [hA, hB]
    exact flagFrame_smul_add a b (hpos1 u hu) _ (hpos2 u hu)
  have hcrossAB : ∀ u ∈ uIcc (0 : ℝ) 1, A u ⨯₃ B u ≠ 0 := fun u hu => by
    rw [hA, hB, LinearMap.map_smul₂, map_add, map_smul, map_smul, cross_self, smul_zero,
      zero_add, smul_smul]
    exact smul_ne_zero (mul_pos (hpos1 u hu) (hpos2 u hu)).ne' h
  let G : ℝ × ℝ → Frame := fun p => flagFrame (Real.cos p.1 • A p.2 + Real.sin p.1 • B p.2)
    (-Real.sin p.1 • A p.2 + Real.cos p.1 • B p.2)
  have hAc : Continuous A := by fun_prop
  have hBc : Continuous B := by fun_prop
  have hG : ContinuousOn G (uIcc (0 : ℝ) Real.pi ×ˢ uIcc (0 : ℝ) 1) := by
    refine continuousOn_flagFrame_comp (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
      fun p hp => ?_
    · exact ((Real.continuous_cos.comp continuous_fst).smul (hAc.comp continuous_snd)).add
        ((Real.continuous_sin.comp continuous_fst).smul (hBc.comp continuous_snd))
    · exact ((Real.continuous_sin.comp continuous_fst).neg.smul (hAc.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).smul (hBc.comp continuous_snd))
    · rw [cross_turn]
      exact hcrossAB p.2 hp.2
  have hG0 : ∀ u ∈ uIcc (0 : ℝ) 1, G (0, u) = G (0, 0) := fun u hu => by
    simp only [G, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero,
      zero_add]
    rw [hflag u hu, hflag 0 left_mem_uIcc]
  have hGpi : ∀ u ∈ uIcc (0 : ℝ) 1, G (Real.pi, u) = G (Real.pi, 0) := fun u hu => by
    simp only [G, Real.cos_pi, Real.sin_pi, neg_smul, one_smul, zero_smul, add_zero, neg_zero,
      zero_add]
    rw [flagFrame_neg_neg (hcrossAB u hu), flagFrame_neg_neg (hcrossAB 0 left_mem_uIcc),
      hflag u hu, hflag 0 left_mem_uIcc]
  have hhom := segValue_eq_of_homotopy (φ := spin) (η := spider) hG hG0 hGpi
  have h0 : (fun ψ => G (ψ, 0)) = fun ψ => flagFrame (Real.cos ψ • a + Real.sin ψ • b)
      (-Real.sin ψ • a + Real.cos ψ • b) := by
    funext ψ
    simp [G, A, B]
  have h1 : (fun ψ => G (ψ, 1)) = rot (flagFrame a b) 0 1 (by decide) := by
    funext ψ
    simp only [G, A, B, sub_self, zero_smul, one_smul, zero_add]
    exact flagFrame_turn_columns h ψ
  rw [h0, h1] at hhom
  exact hhom

end FrameSign

end Skein
