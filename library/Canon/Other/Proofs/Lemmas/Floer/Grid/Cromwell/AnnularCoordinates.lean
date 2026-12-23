import Canon.Other.Proofs.Lemmas.Floer.Grid.Components
import Canon.Other.Proofs.Lemmas.Floer.Grid.Link
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Active
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Tilt
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PolarDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The coordinates of the annular curves of a grid diagram

Within one unit of time a curve first stays within a fifth of a column of its column, its row
running strictly from the `X`-marking to the `O`-marking, and then stays in that row. Its column
coordinate increases all the time. So the row of a horizontal piece is met by the vertical piece of
a column exactly when the column is strictly inside the arc of the row, and nothing else meets.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n) {κ : ℝ}

/-- The column coordinate, unrolled from the column that a unit of time starts in. -/
def annularX (κ : ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  i + ((G.componentPerm i - i : Fin n) : ℕ) * horizontalTime u + κ * annularTilt u

/-- The row coordinate within a unit of time. -/
def annularY (i : Fin n) (u : ℝ) : ℝ :=
  G.X i + ((G.O i : ℝ) - G.X i) * smoothTransition (2 * u)

theorem step_pos (i : Fin n) : 0 < ((G.componentPerm i - i : Fin n) : ℕ) := by
  have : NeZero n := ⟨G.pos.ne'⟩
  refine Nat.pos_of_ne_zero fun h => G.componentPerm_ne i ?_
  rw [← sub_eq_zero]
  exact Fin.ext h

theorem annularX_of_le_half (i : Fin n) {u : ℝ} (hu : u ≤ 1 / 2) :
    G.annularX κ i u = i + κ * annularTilt u := by
  simp [annularX, horizontalTime_of_le_half hu]

theorem annularX_one (i : Fin n) :
    G.annularX κ i 1 = i + ((G.componentPerm i - i : Fin n) : ℕ) + κ * annularTilt 0 := by
  norm_num [annularX, annularTilt_one, horizontalTime_of_one_le le_rfl]

theorem annularY_of_half_le (i : Fin n) {u : ℝ} (hu : 1 / 2 ≤ u) : G.annularY i u = G.O i := by
  simp [annularY, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * u)]

theorem annularY_of_nonpos (i : Fin n) {u : ℝ} (hu : u ≤ 0) : G.annularY i u = G.X i := by
  simp [annularY, smoothTransition.zero_of_nonpos (by linarith : 2 * u ≤ 0)]

theorem annularY_lt (i : Fin n) (u : ℝ) : G.annularY i u < n := by
  have hX : (G.X i : ℝ) + 1 ≤ n := by exact_mod_cast (G.X i).isLt
  have hO : (G.O i : ℝ) + 1 ≤ n := by exact_mod_cast (G.O i).isLt
  have h₀ := smoothTransition.nonneg (2 * u)
  have h₁ := smoothTransition.le_one (2 * u)
  simp only [annularY]
  nlinarith

theorem annularX_contDiff (i : Fin n) : ContDiff ℝ ∞ (G.annularX κ i) :=
  (contDiff_const.add (contDiff_const.mul horizontalTime_contDiff)).add
    (contDiff_const.mul annularTilt_contDiff)

theorem annularY_contDiff (i : Fin n) : ContDiff ℝ ∞ (G.annularY i) := by
  unfold annularY
  exact contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

theorem hasDerivAt_annularX (κ : ℝ) (i : Fin n) (u : ℝ) : HasDerivAt (G.annularX κ i)
    (((G.componentPerm i - i : Fin n) : ℕ) * deriv horizontalTime u +
      κ * (sin (2 * π * u) + cos (4 * π * u) / 2)) u :=
  (((hasDerivAt_horizontalTime u).const_mul _).const_add _).fun_add
    ((hasDerivAt_annularTilt u).const_mul κ)

theorem hasDerivAt_annularY (i : Fin n) (u : ℝ) :
    HasDerivAt (G.annularY i) (deriv (G.annularY i) u) u :=
  ((G.annularY_contDiff i).differentiable (by simp) u).hasDerivAt

theorem deriv_annularY (i : Fin n) (u : ℝ) :
    deriv (G.annularY i) u = ((G.O i : ℝ) - G.X i) * (2 * deriv smoothTransition (2 * u)) := by
  have h : HasDerivAt (fun v : ℝ => smoothTransition (2 * v))
      (deriv smoothTransition (2 * u) * 2) u := by
    refine HasDerivAt.comp u (h₂ := smoothTransition) ?_
      (by simpa using (hasDerivAt_id' u).const_mul (2 : ℝ))
    exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  rw [show G.annularY i = fun v => (G.X i : ℝ) + ((G.O i : ℝ) - G.X i) * smoothTransition (2 * v)
    from rfl, ((h.const_mul _).const_add _).deriv]
  ring

theorem deriv_annularY_quarter (i : Fin n) : deriv (G.annularY i) (1 / 4) ≠ 0 := by
  rw [deriv_annularY]
  exact mul_ne_zero (sub_ne_zero.2 fun e => G.O_ne_X i (natCast_fin_inj.1 e))
    (mul_pos two_pos (deriv_smoothTransition_pos (by norm_num) (by norm_num))).ne'

theorem deriv_annularX_pos (hk : IsSmallTilt κ) (i : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < deriv (G.annularX κ i) u := by
  have hd : (1 : ℝ) ≤ ((G.componentPerm i - i : Fin n) : ℕ) := by exact_mod_cast G.step_pos i
  rw [(G.hasDerivAt_annularX κ i u).deriv]
  nlinarith [hk.speed_pos hu, deriv_horizontalTime_nonneg u]

theorem annularX_strictMonoOn (hk : IsSmallTilt κ) (i : Fin n) :
    StrictMonoOn (G.annularX κ i) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (G.annularX_contDiff i).continuous.continuousOn
    fun _ hu => G.deriv_annularX_pos hk i (interior_subset hu)

theorem annularY_injOn (i : Fin n) : InjOn (G.annularY i) (Icc 0 (1 / 2)) := fun u hu v hv h => by
  have hne : (G.O i : ℝ) - G.X i ≠ 0 :=
    sub_ne_zero.2 fun e => G.O_ne_X i (natCast_fin_inj.1 e)
  have := smoothTransition_strictMonoOn.injOn
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
    (mul_left_cancel₀ hne (add_left_cancel h))
  linarith

/-! ### Which pieces meet a ray -/

/-- The residue of a difference of columns is the only lift below `n`. -/
theorem sub_val_eq_iff (a t : Fin n) {m : ℤ} :
    (m = ((t - a : Fin n) : ℕ)) ↔ (0 ≤ m ∧ m < n) ∧ ∃ k : ℤ, (a : ℤ) + m = t + k * n := by
  have hv := (t - a).isLt
  have hc : ∃ k : ℤ, (a : ℤ) + ((t - a : Fin n) : ℕ) = t + k * n := by
    rw [val_sub_eq]
    split_ifs with h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  constructor
  · rintro rfl
    exact ⟨⟨by positivity, by exact_mod_cast hv⟩, hc⟩
  · rintro ⟨⟨h₀, h₁⟩, k, hk⟩
    obtain ⟨l, hl⟩ := hc
    have hd : (n : ℤ) ∣ m - ((t - a : Fin n) : ℕ) := ⟨k - l, by linarith⟩
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega

/-- Less than a column apart only one column is congruent to a given one. -/
theorem column_eq_of_congr {i j : Fin n} {x y : ℝ} (hxy : |x - y| < 1) {k : ℤ}
    (h : (i : ℝ) + x = j + y + k * n) : i = j ∧ k = 0 := by
  have hb := abs_lt.1 hxy
  have e : (((i : ℤ) - j - k * n : ℤ) : ℝ) = y - x := by push_cast; linarith
  have h₁ : (i : ℤ) - j - k * n < 1 := by
    exact_mod_cast (show (((i : ℤ) - j - k * n : ℤ) : ℝ) < 1 by rw [e]; linarith)
  have h₂ : -1 < (i : ℤ) - j - k * n := by
    exact_mod_cast (show (-1 : ℝ) < (((i : ℤ) - j - k * n : ℤ) : ℝ) by rw [e]; linarith)
  have := Int.eq_zero_of_abs_lt_dvd (show (n : ℤ) ∣ (i : ℤ) - j from ⟨k, by linarith⟩)
    (abs_lt.2 ⟨by omega, by omega⟩)
  obtain rfl : i = j := Fin.ext (by omega)
  exact ⟨rfl, (mul_eq_zero.1 (show k * (n : ℤ) = 0 by omega)).resolve_right
    (Int.natCast_ne_zero.2 i.pos.ne')⟩

theorem exists_horizontal_iff (hk : IsSmallTilt κ) (a : Fin n) (x : ℝ) :
    (∃ u ∈ Ico (1 / 2 : ℝ) 1, G.annularX κ a u = a + x) ↔
      κ * annularTilt (1 / 2) ≤ x ∧
        x < ((G.componentPerm a - a : Fin n) : ℕ) + κ * annularTilt 0 := by
  have hm := G.annularX_strictMonoOn hk a
  have h₀ := G.annularX_of_le_half (κ := κ) a (le_refl (1 / 2 : ℝ))
  have h₁ := G.annularX_one (κ := κ) a
  constructor
  · rintro ⟨u, ⟨hu₀, hu₁⟩, hu⟩
    have hmem : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hu₁.le⟩
    have := hm.monotoneOn ⟨by norm_num, by norm_num⟩ hmem hu₀
    have := hm hmem ⟨by norm_num, le_rfl⟩ hu₁
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    obtain ⟨u, hu, e⟩ := intermediate_value_Ico (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (G.annularX_contDiff (κ := κ) a).continuous.continuousOn
      (show (a : ℝ) + x ∈ Ico (G.annularX κ a (1 / 2)) (G.annularX κ a 1) from
        ⟨by linarith, by linarith⟩)
    exact ⟨u, hu, e⟩

/-- The horizontal piece from the column `a` meets the ray at `x` from the column `t` exactly when
the column lies far enough inside its arc. -/
theorem exists_horizontal_congr_iff (hk : IsSmallTilt κ) (a t : Fin n) {x : ℝ}
    (hx : |x| ≤ 1 / 2) :
    (∃ u ∈ Ico (1 / 2 : ℝ) 1, ∃ k : ℤ, G.annularX κ a u = t + x + k * n) ↔
      κ * annularTilt (1 / 2) ≤ ((t - a : Fin n) : ℕ) + x ∧
        ((t - a : Fin n) : ℕ) + x < ((G.componentPerm a - a : Fin n) : ℕ) + κ * annularTilt 0 := by
  constructor
  · rintro ⟨u, hu, k, hk'⟩
    obtain ⟨hlo, hhi⟩ := (G.exists_horizontal_iff hk a _).1
      ⟨u, hu, hk'.trans (show (t : ℝ) + x + k * n =
        a + (((t : ℤ) - a + k * n : ℤ) + x) by push_cast; ring)⟩
    have b₁ := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc (1 / 2))
    have b₀ := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc 0)
    have hd : (((G.componentPerm a - a : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
      exact_mod_cast (G.componentPerm a - a).isLt
    have hx' := abs_le.1 hx
    have h₀ : -1 < (t : ℤ) - a + k * n := by
      exact_mod_cast (show (-1 : ℝ) < (((t : ℤ) - a + k * n : ℤ) : ℝ) by linarith)
    have h₁ : (t : ℤ) - a + k * n < n := by
      exact_mod_cast (show (((t : ℤ) - a + k * n : ℤ) : ℝ) < n by linarith)
    rw [(sub_val_eq_iff a t).2 ⟨⟨by omega, h₁⟩, k, by ring⟩] at hlo hhi
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨-, k, hk'⟩ := (sub_val_eq_iff a t).1 rfl
    have hk'' : (a : ℝ) + ((t - a : Fin n) : ℕ) = t + k * n := by exact_mod_cast hk'
    obtain ⟨u, hu, hu'⟩ := (G.exists_horizontal_iff hk a _).2 ⟨hlo, hhi⟩
    exact ⟨u, hu, k, by linarith⟩

/-- At a point of a vertical piece the horizontal pieces of the rows with the column strictly
inside their arcs pass, and no others. -/
theorem exists_horizontal_at_vertical_iff (hk : IsSmallTilt κ) (a t : Fin n) {v : ℝ}
    (hv : v ∈ Ico (0 : ℝ) (1 / 2)) :
    (∃ u ∈ Ico (1 / 2 : ℝ) 1, ∃ k : ℤ, G.annularX κ a u = t + κ * annularTilt v + k * n) ↔
      InOpenArc a (G.componentPerm a) t := by
  have hm := G.annularX_strictMonoOn hk a
  have hv₀ := hm.monotoneOn ⟨le_rfl, by norm_num⟩ (show v ∈ Icc (0 : ℝ) 1 from
    ⟨hv.1, by linarith [hv.2]⟩) hv.1
  have hv₁ := hm (show v ∈ Icc (0 : ℝ) 1 from ⟨hv.1, by linarith [hv.2]⟩)
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hv.2
  rw [G.annularX_of_le_half a (by linarith [hv.2] : v ≤ 1 / 2)] at hv₀ hv₁
  rw [G.annularX_of_le_half a (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hv₀
  rw [G.annularX_of_le_half a le_rfl] at hv₁
  have b := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc v)
  have b₁ := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc (1 / 2))
  have b₀ := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc 0)
  rw [G.exists_horizontal_congr_iff hk a t (abs_le.2 ⟨by linarith, by linarith⟩), InOpenArc]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by exact_mod_cast (show (0 : ℝ) < ((t - a : Fin n) : ℕ) by linarith),
      by exact_mod_cast (show (((t - a : Fin n) : ℕ) : ℝ) <
        ((G.componentPerm a - a : Fin n) : ℕ) by linarith)⟩
  · rintro ⟨h₀, h₁⟩
    have g₀ : (1 : ℝ) ≤ ((t - a : Fin n) : ℕ) := by exact_mod_cast h₀
    have g₁ : (((t - a : Fin n) : ℕ) : ℝ) + 1 ≤ ((G.componentPerm a - a : Fin n) : ℕ) := by
      exact_mod_cast h₁
    exact ⟨by linarith, by linarith⟩

/-- The line left of a column is crossed by the horizontal pieces of its active rows. -/
theorem exists_horizontal_at_line_iff (hk : IsSmallTilt κ) (a t : Fin n) :
    (∃ u ∈ Ico (1 / 2 : ℝ) 1, ∃ k : ℤ, G.annularX κ a u = t - 1 / 2 + k * n) ↔
      G.IsActive t (G.O a) := by
  have b₁ := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc (1 / 2))
  have b₀ := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc 0)
  simp only [sub_eq_add_neg (t : ℝ)]
  rw [G.exists_horizontal_congr_iff hk a t (x := -(1 / 2)) (by norm_num), isActive_iff,
    G.O.symm_apply_apply, show G.X.symm (G.O a) = G.componentPerm a from rfl]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, Nat.lt_succ_iff.1 ?_⟩
    · rintro rfl
      simp only [val_sub_eq, le_refl, if_true, Nat.sub_self, Nat.cast_zero] at hlo
      linarith
    · exact_mod_cast (show (((t - a : Fin n) : ℕ) : ℝ) <
        ((G.componentPerm a - a : Fin n) : ℕ) + 1 by linarith)
  · rintro ⟨h₀, h₁⟩
    have g₀ : (1 : ℝ) ≤ ((t - a : Fin n) : ℕ) := by
      refine Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h => h₀ ?_)
      rw [val_sub_eq] at h
      split_ifs at h <;> exact Fin.ext (by omega)
    have g₁ : (((t - a : Fin n) : ℕ) : ℝ) ≤ ((G.componentPerm a - a : Fin n) : ℕ) := by
      exact_mod_cast h₁
    exact ⟨by linarith, by linarith⟩

/-- A horizontal piece meets each ray once. -/
theorem horizontal_eq_of_congr {a : Fin n} (hκ : κ ∈ Icc (0 : ℝ) 1)
    (hm : StrictMonoOn (G.annularX κ a) (Icc (1 / 2) 1)) {u v : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 1)
    (hv : v ∈ Icc (1 / 2 : ℝ) 1) {k : ℤ} (h : G.annularX κ a u = G.annularX κ a v + k * n) :
    u = v := by
  have hlo : ∀ w ∈ Icc (1 / 2 : ℝ) 1, G.annularX κ a (1 / 2) ≤ G.annularX κ a w ∧
      G.annularX κ a w ≤ G.annularX κ a 1 := fun w hw =>
    ⟨hm.monotoneOn ⟨le_rfl, by norm_num⟩ hw hw.1, hm.monotoneOn hw ⟨by norm_num, le_rfl⟩ hw.2⟩
  have h₀ := G.annularX_of_le_half (κ := κ) a (le_refl (1 / 2 : ℝ))
  have h₁ := G.annularX_one (κ := κ) a
  have b₁ := abs_lt.1 (abs_mul_annularTilt_lt hκ (1 / 2))
  have b₀ := abs_lt.1 (abs_mul_annularTilt_lt hκ 0)
  have hd : (((G.componentPerm a - a : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (G.componentPerm a - a).isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast G.pos
  obtain ⟨hu₀, hu₁⟩ := hlo u hu
  obtain ⟨hv₀, hv₁⟩ := hlo v hv
  obtain rfl : k = 0 := by
    have h₂ : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
    have h₃ : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith)
    omega
  exact hm.injOn hu hv (by simpa using h)

/-- A ray meets the vertical pieces at most once. -/
theorem vertical_eq_of_congr (hk : IsSmallTilt κ) {i j : Fin n} {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) (hv : v ∈ Icc (0 : ℝ) (1 / 2)) {k : ℤ}
    (h : G.annularX κ i u = G.annularX κ j v + k * n) : i = j ∧ u = v := by
  have h' := h
  rw [G.annularX_of_le_half i hu.2, G.annularX_of_le_half j hv.2] at h'
  have bu := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc u)
  have bv := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc v)
  obtain ⟨rfl, rfl⟩ := column_eq_of_congr (abs_lt.2 ⟨by linarith, by linarith⟩) h'
  exact ⟨rfl, (G.annularX_strictMonoOn hk i).injOn ⟨hu.1, by linarith [hu.2]⟩
    ⟨hv.1, by linarith [hv.2]⟩ (by simpa using h)⟩

/-! ### Coincidences -/

/-- At the time `u` the vertical piece of the column `i` is at the row of the horizontal piece
from the column `a`, whose arc contains `i`. -/
def IsAnnularCrossing (i a : Fin n) (u : ℝ) : Prop :=
  u ∈ Ioo 0 (1 / 2) ∧ G.annularY i u = G.O a ∧ InOpenArc a (G.componentPerm a) i

theorem annular_meet (hk : IsSmallTilt κ) {i i' : Fin n} {u u' : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) (hY : G.annularY i u = G.annularY i' u')
    (hX : ∃ k : ℤ, G.annularX κ i u = G.annularX κ i' u' + k * n) :
    (i = i' ∧ u = u') ∨ (G.IsAnnularCrossing i i' u ∧ 1 / 2 ≤ u') ∨
      (G.IsAnnularCrossing i' i u' ∧ 1 / 2 ≤ u) := by
  obtain ⟨k, hk'⟩ := hX
  have mixed : ∀ {i a : Fin n} {v w : ℝ}, v ∈ Ico (0 : ℝ) (1 / 2) → w ∈ Ico (1 / 2 : ℝ) 1 →
      G.annularY i v = G.annularY a w →
      (∃ k : ℤ, G.annularX κ a w = G.annularX κ i v + k * n) → G.IsAnnularCrossing i a v := by
    intro i a v w hv hw hY ⟨k, hX⟩
    rw [G.annularY_of_half_le a hw.1] at hY
    rw [G.annularX_of_le_half i hv.2.le] at hX
    have harc := (G.exists_horizontal_at_vertical_iff hk a i hv).1 ⟨w, hw, k, hX⟩
    refine ⟨⟨hv.1.lt_of_ne fun h => ?_, hv.2⟩, hY, harc⟩
    subst h
    rw [G.annularY_of_nonpos _ le_rfl, natCast_fin_inj, ← G.X_componentPerm,
      G.X.injective.eq_iff] at hY
    subst hY
    exact lt_irrefl _ harc.2
  rcases lt_or_ge u (1 / 2) with h | h <;> rcases lt_or_ge u' (1 / 2) with h' | h'
  · exact Or.inl (G.vertical_eq_of_congr hk ⟨hu.1, h.le⟩ ⟨hu'.1, h'.le⟩ hk')
  · exact Or.inr (Or.inl ⟨mixed ⟨hu.1, h⟩ ⟨h', hu'.2⟩ hY ⟨-k, by push_cast; linarith⟩, h'⟩)
  · exact Or.inr (Or.inr ⟨mixed ⟨hu'.1, h'⟩ ⟨h, hu.2⟩ hY.symm ⟨k, hk'⟩, h⟩)
  · rw [G.annularY_of_half_le i h, G.annularY_of_half_le i' h', natCast_fin_inj,
      G.O.injective.eq_iff] at hY
    subst hY
    exact Or.inl ⟨rfl, G.horizontal_eq_of_congr hk.mem_Icc ((G.annularX_strictMonoOn hk i).mono
      (Icc_subset_Icc_left (by norm_num))) ⟨h, hu.2.le⟩ ⟨h', hu'.2.le⟩ hk'⟩

/-! ### Points of the annular curves -/

theorem annularStrand_eq (b : Fin n) (s : ℝ) :
    G.annularStrand κ b s = annularPoint n (G.annularX κ (G.columnAt b s) (Int.fract s))
      (G.annularY (G.columnAt b s) (Int.fract s)) (sin (2 * π * Int.fract s)) := by
  simp only [annularStrand, annularX, annularY, horizontalTime, annularTilt_fract,
    sin_two_pi_mul_fract]

/-- Two points over the annulus with one shadow have one row and congruent columns. -/
theorem annularPoint_shadow_eq {n : ℕ} (hn : 0 < n) {x x' y y' z z' : ℝ} (hy : y < n + 1)
    (hy' : y' < n + 1) (h₀ : annularPoint n x y z 0 = annularPoint n x' y' z' 0)
    (h₁ : annularPoint n x y z 1 = annularPoint n x' y' z' 1) :
    y = y' ∧ ∃ k : ℤ, x = x' + k * n := by
  simp only [annularPoint, Matrix.cons_val, mul_div_assoc] at h₀ h₁
  obtain ⟨hr, k, hk⟩ := (PolarGraphs.polarPoint_eq_iff (by linarith) (by linarith)).1
    (Prod.ext h₀ h₁)
  refine ⟨by linarith, -k, ?_⟩
  field_simp at hk
  push_cast
  linarith

/-- The shadows of two points of annular curves agree only at equal points or at a crossing. -/
theorem annularStrand_meet (hk : IsSmallTilt κ) {b b' : Fin n} {s s' : ℝ}
    (h₀ : G.annularStrand κ b s 0 = G.annularStrand κ b' s' 0)
    (h₁ : G.annularStrand κ b s 1 = G.annularStrand κ b' s' 1) :
    (G.columnAt b s = G.columnAt b' s' ∧ Int.fract s = Int.fract s') ∨
      (G.IsAnnularCrossing (G.columnAt b s) (G.columnAt b' s') (Int.fract s) ∧
        1 / 2 ≤ Int.fract s') ∨
      (G.IsAnnularCrossing (G.columnAt b' s') (G.columnAt b s) (Int.fract s') ∧
        1 / 2 ≤ Int.fract s) := by
  simp only [annularStrand_eq] at h₀ h₁
  have hy := fun i u => (G.annularY_lt i u).trans (lt_add_one (n : ℝ))
  obtain ⟨hY, hX⟩ := annularPoint_shadow_eq G.pos (hy _ _) (hy _ _) h₀ h₁
  exact G.annular_meet hk ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hY hX

theorem sin_nonpos_of_half_le {u : ℝ} (h : 1 / 2 ≤ u) (h' : u < 1) : sin (2 * π * u) ≤ 0 :=
  not_lt.1 fun hs => by linarith [((sin_pos_iff_fract (by linarith) h').1 hs).2]

theorem sin_nonneg_iff_of_mem {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 ≤ sin (2 * π * u) ↔ u ≤ 1 / 2 := by
  rw [← not_lt, sin_neg_iff_fract hu.1 hu.2, not_lt]

theorem IsAnnularCrossing.sin_pos {i a : Fin n} {u : ℝ} (h : G.IsAnnularCrossing i a u) :
    0 < sin (2 * π * u) :=
  (sin_pos_iff_fract h.1.1.le (by linarith [h.1.2])).2 h.1

/-- A point of the annular curves determines the column and the time within the unit. -/
theorem annularStrand_eq_imp (hk : IsSmallTilt κ) {b b' : Fin n} {s s' : ℝ}
    (h : G.annularStrand κ b s = G.annularStrand κ b' s') :
    G.columnAt b s = G.columnAt b' s' ∧ Int.fract s = Int.fract s' := by
  have hz : sin (2 * π * Int.fract s) = sin (2 * π * Int.fract s') := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simpa [annularStrand_eq, annularPoint] using this
  rcases G.annularStrand_meet hk (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h) with e | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact e
  · linarith [e.sin_pos, sin_nonpos_of_half_le e' (Int.fract_lt_one s')]
  · linarith [e.sin_pos, sin_nonpos_of_half_le e' (Int.fract_lt_one s)]

end Canon.GridDiagram
