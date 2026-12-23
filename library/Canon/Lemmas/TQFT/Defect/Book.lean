/-
The book of half planes around the last axis of space.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Incidence
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pages and sectors of a book

The `p` pages of the book around the last axis of `ℝ³` stand at the angles `2πm/p`, `m : ℤ`, and
the `p` open sectors between them have the middle angles `2πm/p + π/p`. A wedge is the open set
of the points off the axis whose angle differs from a given one by less than `π/p`.

* `Book.InWedge`, `Book.isOpen_inWedge`, `Book.dvd_of_inWedge`: wedges and their disjointness.
* `Book.exists_sector`: a point off the axis and the pages lies in a sector.
* `Book.toWall`: the rotation that carries the page at the angle `c` into the plane `y₀ = 0`.
-/

open Set Filter Topology Complex
open scoped Real

noncomputable section

namespace OrientedStratified.Stratification.Book

/-- The point with polar coordinates `(r, φ)` at height `z`. -/
def polar (r φ z : ℝ) : Fin 3 → ℝ := ![r * Real.cos φ, r * Real.sin φ, z]

/-- The first two coordinates in the frame turned by the angle `c`, as a complex number. -/
def rot (c : ℝ) (v : Fin 3 → ℝ) : ℂ :=
  ⟨v 0 * Real.cos c + v 1 * Real.sin c, -(v 0 * Real.sin c) + v 1 * Real.cos c⟩

/-- The point is off the axis and within the angle `π/p` of the direction `c`. -/
def InWedge (p : ℕ) (c : ℝ) (v : Fin 3 → ℝ) : Prop :=
  rot c v ≠ 0 ∧ |arg (rot c v)| < π / p

/-- The angle of page `m`. -/
def pageAt (p : ℕ) (m : ℤ) : ℝ := 2 * π * m / p

/-- The middle angle of the sector after page `m`. -/
def sectorAt (p : ℕ) (m : ℤ) : ℝ := pageAt p m + π / p

theorem rot_polar (c r s z : ℝ) : rot c (polar r (c + s) z) = ⟨r * Real.cos s, r * Real.sin s⟩ := by
  refine Complex.ext ?_ ?_
  · simp only [rot, polar, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add, Real.sin_add]
    linear_combination r * Real.cos s * Real.sin_sq_add_cos_sq c
  · simp only [rot, polar, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add, Real.sin_add]
    linear_combination r * Real.sin s * Real.sin_sq_add_cos_sq c

theorem eq_polar (c : ℝ) (v : Fin 3 → ℝ) : v = polar ‖rot c v‖ (c + arg (rot c v)) (v 2) := by
  have h1 : ‖rot c v‖ * Real.cos (arg (rot c v)) = v 0 * Real.cos c + v 1 * Real.sin c :=
    Complex.norm_mul_cos_arg _
  have h2 : ‖rot c v‖ * Real.sin (arg (rot c v)) = -(v 0 * Real.sin c) + v 1 * Real.cos c :=
    Complex.norm_mul_sin_arg _
  ext i
  fin_cases i
  · simp [polar, Real.cos_add]
    linear_combination (-Real.cos c) * h1 + Real.sin c * h2 - v 0 * Real.sin_sq_add_cos_sq c
  · simp [polar, Real.sin_add]
    linear_combination (-Real.sin c) * h1 - Real.cos c * h2 - v 1 * Real.sin_sq_add_cos_sq c
  · simp [polar]

theorem inWedge_polar {p : ℕ} {c r s z : ℝ} (hr : 0 < r) (hs : |s| < π / p) :
    InWedge p c (polar r (c + s) z) := by
  have hp : 0 < π / p := (abs_nonneg s).trans_lt hs
  have hp1 : π / p ≤ π := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp
    · exact div_le_self Real.pi_pos.le (by exact_mod_cast h)
  have hr' : rot c (polar r (c + s) z) = (r : ℂ) * (Complex.cos s + Complex.sin s * I) := by
    rw [rot_polar]
    refine Complex.ext ?_ ?_ <;> simp <;> exact Or.inl rfl
  have harg : arg (rot c (polar r (c + s) z)) = s := by
    rw [hr']
    exact arg_mul_cos_add_sin_mul_I hr ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  refine ⟨fun h => ?_, by rwa [harg]⟩
  rw [rot_polar] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  rcases h1 with h1 | h1
  · linarith
  · rcases h2 with h2 | h2
    · linarith
    · simpa [h1, h2] using Real.sin_sq_add_cos_sq s

theorem isOpen_inWedge (p : ℕ) (c : ℝ) : IsOpen {v | InWedge p c v} := by
  have hc : Continuous (rot c) := by
    have : rot c = fun v : Fin 3 → ℝ => ((v 0 * Real.cos c + v 1 * Real.sin c : ℝ) : ℂ) +
        ((-(v 0 * Real.sin c) + v 1 * Real.cos c : ℝ) : ℂ) * I := by
      funext v
      refine Complex.ext ?_ ?_ <;> simp [rot] <;> rfl
    rw [this]
    fun_prop
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  have hslit : rot c v ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, hv.1⟩
    have h2 := hv.2
    rw [h, abs_of_pos Real.pi_pos] at h2
    rcases Nat.eq_zero_or_pos p with h' | h'
    · simp [h'] at h2
      linarith [Real.pi_pos]
    · linarith [div_le_self Real.pi_pos.le (show (1 : ℝ) ≤ p by exact_mod_cast h')]
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hv.1),
    ((Complex.continuousAt_arg hslit).comp hc.continuousAt).abs.eventually (gt_mem_nhds hv.2)]
    with w h1 h2
  exact ⟨h1, h2⟩

/-- Two wedges whose directions differ by the multiple `m` of `2π/p` meet only if `p` divides
`m`. -/
theorem dvd_of_inWedge {p : ℕ} {c c' : ℝ} {m : ℤ} {v : Fin 3 → ℝ} (h : InWedge p c v)
    (h' : InWedge p c' v) (hc : c' = c + pageAt p m) : (p : ℤ) ∣ m := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · have := h.2
    simp [hp] at this
    linarith [abs_nonneg (arg (rot c v))]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e := eq_polar c v
  have e' := eq_polar c' v
  have hr : ‖rot c v‖ = ‖rot c' v‖ := by
    have key : ∀ d, ‖rot d v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun d => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [rot]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq d
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((key c).trans (key c').symm)
  have hpos : ‖rot c v‖ ≠ 0 := norm_ne_zero_iff.2 h.1
  have hcs := (congrFun e 0).symm.trans (congrFun e' 0)
  have hsn := (congrFun e 1).symm.trans (congrFun e' 1)
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one, ← hr] at hcs hsn
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hpos hcs) (mul_left_cancel₀ hpos hsn))
  have h1 : |arg (rot c v) - arg (rot c' v)| < 2 * (π / p) := by
    calc |arg (rot c v) - arg (rot c' v)| ≤ |arg (rot c v)| + |arg (rot c' v)| := abs_sub _ _
      _ < 2 * (π / p) := by linarith [h.2, h'.2]
  have h2 : arg (rot c v) - arg (rot c' v) = 2 * π / p * ((m + k * p : ℤ) : ℝ) := by
    set a := arg (rot c v)
    set b := arg (rot c' v)
    rw [hc, pageAt] at hk
    push_cast
    field_simp at hk ⊢
    linarith
  rw [h2, abs_mul, abs_of_pos (by positivity), show 2 * (π / p) = 2 * π / p * 1 by ring,
    mul_lt_mul_iff_of_pos_left (by positivity)] at h1
  have h3 : m + k * p = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  exact ⟨-k, by linarith⟩

theorem pageAt_add (p : ℕ) (a b : ℤ) : pageAt p (a + b) = pageAt p a + pageAt p b := by
  simp [pageAt, mul_add, add_div]

theorem sectorAt_eq (p : ℕ) (a b : ℤ) : sectorAt p b = sectorAt p a + pageAt p (b - a) := by
  rw [sectorAt, sectorAt, add_right_comm, ← pageAt_add, add_sub_cancel]

/-- A point lies on page `m` of the book with `p` pages. -/
def OnPageAt (p : ℕ) (m : ℤ) (v : Fin 3 → ℝ) : Prop :=
  InWedge p (pageAt p m) v ∧ (rot (pageAt p m) v).im = 0

theorem OnPageAt.re_pos {p : ℕ} {m : ℤ} {v : Fin 3 → ℝ} (h : OnPageAt p m v) :
    0 < (rot (pageAt p m) v).re := by
  rcases lt_trichotomy (rot (pageAt p m) v).re 0 with h1 | h1 | h1
  · have := h.1.2
    rw [arg_eq_pi_iff.2 ⟨h1, h.2⟩, abs_of_pos Real.pi_pos] at this
    rcases Nat.eq_zero_or_pos p with h' | h'
    · simp [h'] at this
      linarith [Real.pi_pos]
    · linarith [div_le_self Real.pi_pos.le (show (1 : ℝ) ≤ p by exact_mod_cast h')]
  · exact absurd (Complex.ext h1 h.2) h.1.1
  · exact h1

theorem onPageAt_polar {p : ℕ} (hp : 0 < p) (m : ℤ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    OnPageAt p m (polar r (pageAt p m) z) := by
  have h := inWedge_polar (p := p) (c := pageAt p m) (s := 0) (z := z) hr
    (by rw [abs_zero]; positivity)
  rw [add_zero] at h
  refine ⟨h, ?_⟩
  have := rot_polar (pageAt p m) r 0 z
  rw [add_zero] at this
  simp [this]

theorem OnPageAt.eq_polar {p : ℕ} {m : ℤ} {v : Fin 3 → ℝ} (h : OnPageAt p m v) :
    v = polar (rot (pageAt p m) v).re (pageAt p m) (v 2) := by
  have harg : arg (rot (pageAt p m) v) = 0 :=
    arg_eq_zero_iff.2 ⟨h.re_pos.le, h.2⟩
  have hn : ‖rot (pageAt p m) v‖ = (rot (pageAt p m) v).re := by
    have := Complex.norm_mul_cos_arg (rot (pageAt p m) v)
    rwa [harg, Real.cos_zero, mul_one] at this
  have := Book.eq_polar (pageAt p m) v
  rwa [harg, add_zero, hn] at this

theorem onPage_iff {p : ℕ} (α : Fin p) (v : Fin 3 → ℝ) :
    OnPage α v ↔ OnPageAt p (α : ℤ) v := by
  have ha : pageAt p (α : ℤ) = pageAngle α := by simp [pageAt, pageAngle]
  constructor
  · rintro ⟨r, hr, h0, h1⟩
    have : v = polar r (pageAt p (α : ℤ)) (v 2) := by
      ext i
      fin_cases i <;> simp [polar, h0, h1, ha]
    rw [this]
    exact onPageAt_polar (Nat.zero_lt_of_lt α.2) _ hr _
  · intro h
    refine ⟨_, h.re_pos, ?_, ?_⟩
    · simpa [polar, ha] using congrFun h.eq_polar 0
    · simpa [polar, ha] using congrFun h.eq_polar 1

theorem OnPageAt.dvd {p : ℕ} {m m' : ℤ} {v : Fin 3 → ℝ} (h : OnPageAt p m v)
    (h' : OnPageAt p m' v) : (p : ℤ) ∣ m' - m :=
  dvd_of_inWedge h.1 h'.1 (by rw [← pageAt_add, add_sub_cancel])

theorem inWedge_of_dvd {p : ℕ} {c : ℝ} {m : ℤ} {v : Fin 3 → ℝ} (hm : (p : ℤ) ∣ m) :
    rot (c + pageAt p m) v = rot c v := by
  obtain ⟨k, rfl⟩ := hm
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simp [pageAt, hp]
  have : pageAt p ((p : ℤ) * k) = (k : ℝ) * (2 * π) := by
    rw [pageAt]
    push_cast
    field_simp
  rw [this, rot, rot, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem rot_pageAt_congr {p : ℕ} {m m' : ℤ} (h : (p : ℤ) ∣ m' - m) (v : Fin 3 → ℝ) :
    rot (pageAt p m') v = rot (pageAt p m) v := by
  have := inWedge_of_dvd (c := pageAt p m) (v := v) h
  rwa [← pageAt_add, add_sub_cancel] at this

theorem OnPageAt.congr {p : ℕ} {m m' : ℤ} {v : Fin 3 → ℝ} (h : OnPageAt p m v)
    (hm : (p : ℤ) ∣ m' - m) : OnPageAt p m' v := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [rot_pageAt_congr hm]
  exacts [h.1.1, h.1.2, h.2]

/-- The index in `Fin p` of page `m`. -/
def index {p : ℕ} (hp : 0 < p) (m : ℤ) : Fin p :=
  ⟨(m % p).toNat, by
    have h1 := Int.emod_nonneg m (show (p : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos m (show (0 : ℤ) < p by omega)
    omega⟩

theorem dvd_index_sub {p : ℕ} (hp : 0 < p) (m : ℤ) : (p : ℤ) ∣ (index hp m : ℤ) - m := by
  have h1 := Int.emod_nonneg m (show (p : ℤ) ≠ 0 by omega)
  refine ⟨-(m / p), ?_⟩
  simp only [index, Int.toNat_of_nonneg h1, mul_neg]
  linarith [Int.emod_add_mul_ediv m p]

theorem index_congr {p : ℕ} (hp : 0 < p) {m m' : ℤ} (h : (p : ℤ) ∣ m' - m) :
    index hp m' = index hp m := by
  ext
  simp only [index, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)]

theorem index_natCast {p : ℕ} (hp : 0 < p) (α : Fin p) : index hp (α : ℤ) = α := by
  ext
  simp [index, Int.emod_eq_of_lt (show (0 : ℤ) ≤ α by omega) (show (α : ℤ) < p by omega)]

theorem OnPageAt.onPage {p : ℕ} (hp : 0 < p) {m : ℤ} {v : Fin 3 → ℝ} (h : OnPageAt p m v) :
    OnPage (index hp m) v :=
  (onPage_iff _ _).2 (h.congr (dvd_index_sub hp m))

/-- A point of a sector is on no page. -/
theorem not_onPageAt_of_inWedge {p : ℕ} {k m : ℤ} {v : Fin 3 → ℝ}
    (h : InWedge p (sectorAt p k) v) : ¬ OnPageAt p m v := by
  intro h'
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    have := h.2
    simp at this
    linarith [abs_nonneg (arg (rot (sectorAt 0 k) v))]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e := eq_polar (sectorAt p k) v
  have e' := h'.eq_polar
  have hr : ‖rot (sectorAt p k) v‖ = (rot (pageAt p m) v).re := by
    have hcs := (congrFun e 0).symm.trans (congrFun e' 0)
    have hsn := (congrFun e 1).symm.trans (congrFun e' 1)
    simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one] at hcs hsn
    refine (pow_left_inj₀ (norm_nonneg _) h'.re_pos.le two_ne_zero).1 ?_
    have h3 := Real.sin_sq_add_cos_sq (sectorAt p k + arg (rot (sectorAt p k) v))
    have h4 := Real.sin_sq_add_cos_sq (pageAt p m)
    linear_combination (‖rot (sectorAt p k) v‖ * Real.cos (sectorAt p k + arg (rot (sectorAt p k) v))
      + (rot (pageAt p m) v).re * Real.cos (pageAt p m)) * hcs +
      (‖rot (sectorAt p k) v‖ * Real.sin (sectorAt p k + arg (rot (sectorAt p k) v))
      + (rot (pageAt p m) v).re * Real.sin (pageAt p m)) * hsn -
      ‖rot (sectorAt p k) v‖ ^ 2 * h3 + (rot (pageAt p m) v).re ^ 2 * h4
  have hcs := (congrFun e 0).symm.trans (congrFun e' 0)
  have hsn := (congrFun e 1).symm.trans (congrFun e' 1)
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one, ← hr] at hcs hsn
  have hpos : ‖rot (sectorAt p k) v‖ ≠ 0 := norm_ne_zero_iff.2 h.1
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hpos hcs) (mul_left_cancel₀ hpos hsn))
  have h2 : arg (rot (sectorAt p k) v) = π / p * ((2 * (m + j * p - k) - 1 : ℤ) : ℝ) := by
    set a := arg (rot (sectorAt p k) v)
    rw [sectorAt, pageAt, pageAt] at hj
    push_cast
    field_simp at hj ⊢
    linarith
  have h1 := h.2
  rw [h2, abs_mul, abs_of_pos (by positivity), mul_lt_iff_lt_one_right (by positivity)] at h1
  have : (2 * (m + j * p - k) - 1 : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  omega

/-- A point off the axis lies on a page or in a sector. -/
theorem exists_sector {p : ℕ} (hp : 0 < p) {v : Fin 3 → ℝ} (hv : ¬(v 0 = 0 ∧ v 1 = 0))
    (hpage : ∀ m, ¬ OnPageAt p m v) : ∃ k, InWedge p (sectorAt p k) v := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : 0 < ‖rot 0 v‖ := norm_pos_iff.2 fun h => hv
    ⟨by simpa [rot] using congrArg Complex.re h, by simpa [rot] using congrArg Complex.im h⟩
  set φ := arg (rot 0 v) with hφ
  have e : v = polar ‖rot 0 v‖ φ (v 2) := by
    conv_lhs => rw [Book.eq_polar 0 v, zero_add]
  set u := φ * p / (2 * π) with hu
  have h1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have h2 : u < ⌊u⌋ + 1 := Int.lt_floor_add_one u
  rcases eq_or_lt_of_le h1 with h3 | h3
  · refine absurd ?_ (hpage ⌊u⌋)
    have : pageAt p ⌊u⌋ = φ := by
      rw [pageAt, h3, hu]
      field_simp
    rw [e, ← this]
    exact onPageAt_polar hp _ hr _
  · refine ⟨⌊u⌋, ?_⟩
    have : φ = sectorAt p ⌊u⌋ + 2 * π / p * (u - ⌊u⌋ - 1 / 2) := by
      rw [sectorAt, pageAt, hu]
      field_simp
      ring
    rw [e, this]
    refine inWedge_polar hr ?_
    rw [abs_mul, abs_of_pos (by positivity),
      show π / p = 2 * π / p * (1 / 2) by ring, mul_lt_mul_iff_of_pos_left (by positivity),
      abs_lt]
    constructor <;> linarith

/-- The rotation that carries the page at the angle `c` into `y₀ = 0` with (radius, height) as the
other two coordinates: the first coordinate decreases with the angle. -/
def toWall (c : ℝ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v 0 * Real.sin c - v 1 * Real.cos c,
        v 0 * Real.cos c + v 1 * Real.sin c, v 2]
      invFun := fun w => ![w 0 * Real.sin c + w 1 * Real.cos c,
        -(w 0 * Real.cos c) + w 1 * Real.sin c, w 2]
      left_inv := fun v => by
        ext i
        fin_cases i
        · simp; linear_combination v 0 * Real.sin_sq_add_cos_sq c
        · simp; linear_combination v 1 * Real.sin_sq_add_cos_sq c
        · simp
      right_inv := fun w => by
        ext i
        fin_cases i
        · simp; linear_combination w 0 * Real.sin_sq_add_cos_sq c
        · simp; linear_combination w 1 * Real.sin_sq_add_cos_sq c
        · simp
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp <;> ring }

theorem toWall_apply_zero (c : ℝ) (v : Fin 3 → ℝ) : toWall c v 0 = -(rot c v).im := by
  simp [toWall, rot]
  ring

theorem toWall_tail (c : ℝ) (v : Fin 3 → ℝ) :
    (![toWall c v 1, toWall c v 2] : Fin 2 → ℝ) = ![(rot c v).re, v 2] := by
  simp [toWall, rot]

theorem toWall_last (c : ℝ) (v : Fin 3 → ℝ) : toWall c v (Fin.last 2) = v (Fin.last 2) := by
  simp [toWall]

theorem det_toWall (c : ℝ) :
    (toWall c : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, toWall]
  linear_combination Real.sin_sq_add_cos_sq c

theorem pageCoords_eq {p : ℕ} (α : Fin p) (v : Fin 3 → ℝ) :
    pageCoords α v = ![(rot (pageAt p (α : ℤ)) v).re, v 2] := by
  simp [pageCoords, rot, pageAt, pageAngle]

end OrientedStratified.Stratification.Book
