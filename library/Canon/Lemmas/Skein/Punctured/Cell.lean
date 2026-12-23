/-
Curves of the once-punctured torus which meet no wall.
-/
import Canon.Lemmas.Skein.Punctured.StraightMove
import Canon.Lemmas.Skein.ChartCircle
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curves of the once-punctured torus which meet no wall

A lifted simple closed curve of the once-punctured torus which meets neither a wall `x ∈ ℤ` nor
a wall `y ∈ ℤ` stays in one open unit square of the plane, a cell.  It does not advance, and a
straight move carries it to a round circle of a coordinate square which fills the cell: the
segments between corresponding points stay in the cell, which is convex, and the rightmost points
of the two curves correspond to each other, so that the first coordinate keeps this point apart
from the others during the move.  The class of the circle of a coordinate square is a scalar.

## Main results

* `Skein.Punctured.Cell.exists_forall_mem_cell`: a curve without wall parameter stays in a cell.
* `Skein.Punctured.Cell.cellSquare`: the coordinate square `proj ∘ cellChart` filling a cell, with
  `contMDiff_cellSquare`, `cellSquare_injective`, `bijective_mfderiv_cellSquare`.
* `Skein.Punctured.Cell.lMove_cellCircle`: the straight move to the circle in the cell.
* `Skein.Punctured.pClass_of_no_wall`: the class of a curve which meets no wall is a scalar.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

namespace Cell

/-- A point of the plane lies in the lattice exactly when its two coordinates are integers. -/
theorem mem_lattice_iff {p : ℝ × ℝ} :
    p ∈ lattice ↔ ∃ m n : ℤ, (m : ℝ) = p.1 ∧ (n : ℝ) = p.2 := by
  unfold lattice
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨m, n, rfl, rfl⟩
  · rintro ⟨m, n, h1, h2⟩
    exact ⟨(m, n), Prod.ext h1 h2⟩

/-- The open unit square with lower left corner `(a, b)`. -/
def cell (a b : ℤ) : Set (ℝ × ℝ) :=
  {p | (a : ℝ) < p.1 ∧ p.1 < a + 1 ∧ (b : ℝ) < p.2 ∧ p.2 < b + 1}

/-- An open unit square with integer corners contains no lattice point. -/
theorem not_mem_lattice_of_mem_cell {a b : ℤ} {p : ℝ × ℝ} (hp : p ∈ cell a b) :
    p ∉ lattice := by
  rw [mem_lattice_iff]
  rintro ⟨m, n, h1, -⟩
  obtain ⟨h2, h3, -, -⟩ := hp
  rw [← h1] at h2 h3
  have h4 : a < m := by exact_mod_cast h2
  have h5 : m < a + 1 := by exact_mod_cast h3
  omega

/-- Two points of one open unit square with integer corners which differ by a lattice vector
are equal. -/
theorem eq_of_sub_mem_lattice {a b : ℤ} {p q : ℝ × ℝ} (hp : p ∈ cell a b) (hq : q ∈ cell a b)
    (h : p - q ∈ lattice) : p = q := by
  rw [mem_lattice_iff] at h
  obtain ⟨m, n, h1, h2⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  rw [Prod.fst_sub] at h1
  rw [Prod.snd_sub] at h2
  have hm : m = 0 := by
    have h3 : (-1 : ℝ) < m := by rw [h1]; linarith
    have h4 : (m : ℝ) < 1 := by rw [h1]; linarith
    have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    omega
  have hn : n = 0 := by
    have h3 : (-1 : ℝ) < n := by rw [h2]; linarith
    have h4 : (n : ℝ) < 1 := by rw [h2]; linarith
    have h5 : (-1 : ℤ) < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  rw [hm, Int.cast_zero] at h1
  rw [hn, Int.cast_zero] at h2
  exact Prod.ext (by linarith) (by linarith)

/-- A convex combination of two numbers above a bound is above the bound. -/
theorem lt_convexCombination {l x y t : ℝ} (hx : l < x) (hy : l < y) (t0 : 0 ≤ t)
    (t1 : t ≤ 1) : l < (1 - t) * x + t * y := by
  have h2 : 0 ≤ t * (y - l) := mul_nonneg t0 (sub_pos.2 hy).le
  rcases lt_or_eq_of_le t1 with h | rfl
  · have h3 : 0 < (1 - t) * (x - l) := mul_pos (sub_pos.2 h) (sub_pos.2 hx)
    nlinarith
  · simpa using hy

/-- A convex combination of two numbers below a bound is below the bound. -/
theorem convexCombination_lt {u x y t : ℝ} (hx : x < u) (hy : y < u) (t0 : 0 ≤ t)
    (t1 : t ≤ 1) : (1 - t) * x + t * y < u := by
  have h2 : 0 ≤ t * (u - y) := mul_nonneg t0 (sub_pos.2 hy).le
  rcases lt_or_eq_of_le t1 with h | rfl
  · have h3 : 0 < (1 - t) * (u - x) := mul_pos (sub_pos.2 h) (sub_pos.2 hx)
    nlinarith
  · simpa using hy

/-- An open unit square is convex: it contains the segment between two of its points. -/
theorem lineMap_mem_cell {a b : ℤ} {p q : ℝ × ℝ} (hp : p ∈ cell a b) (hq : q ∈ cell a b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap (k := ℝ) p q t ∈ cell a b := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  obtain ⟨t0, t1⟩ := ht
  rw [AffineMap.lineMap_apply_module]
  exact ⟨lt_convexCombination p1 q1 t0 t1, convexCombination_lt p2 q2 t0 t1,
    lt_convexCombination p3 q3 t0 t1, convexCombination_lt p4 q4 t0 t1⟩

/-- A continuous real function which takes no integer value stays between two consecutive
integers. -/
theorem exists_int_lt_and_lt {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ s, ¬ ∃ m : ℤ, f s = m) :
    ∃ a : ℤ, ∀ s, (a : ℝ) < f s ∧ f s < a + 1 := by
  refine ⟨⌊f 0⌋, fun s => ?_⟩
  have h0 : (⌊f 0⌋ : ℝ) < f 0 :=
    lt_of_le_of_ne (Int.floor_le _) fun e => h 0 ⟨_, e.symm⟩
  have h1 : f 0 < ⌊f 0⌋ + 1 := Int.lt_floor_add_one _
  have hivt := intermediate_value_uIcc (a := 0) (b := s) hf.continuousOn
  constructor
  · by_contra hs
    rw [not_lt] at hs
    obtain ⟨s', -, hs'⟩ := hivt (mem_uIcc.2 (Or.inr ⟨hs, h0.le⟩))
    exact h s' ⟨_, hs'⟩
  · by_contra hs
    rw [not_lt] at hs
    obtain ⟨s', -, hs'⟩ := hivt (mem_uIcc.2 (Or.inl ⟨h1.le, hs⟩))
    exact h s' ⟨⌊f 0⌋ + 1, by rw [hs']; push_cast; ring⟩

/-- A curve which meets no wall stays in one open unit square. -/
theorem exists_forall_mem_cell {c : ℝ → ℝ × ℝ} (hc : Continuous c) (h : ∀ s, ¬ IsWall c s) :
    ∃ a b : ℤ, ∀ s, c s ∈ cell a b := by
  obtain ⟨a, ha⟩ := exists_int_lt_and_lt (continuous_fst.comp hc)
    fun s hs => h s (Or.inl hs)
  obtain ⟨b, hb⟩ := exists_int_lt_and_lt (continuous_snd.comp hc)
    fun s hs => h s (Or.inr hs)
  exact ⟨a, b, fun s => ⟨(ha s).1, (ha s).2, (hb s).1, (hb s).2⟩⟩

/-- A lifted curve which stays in one open unit square does not advance. -/
theorem eq_zero_of_forall_mem_cell {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {a b : ℤ}
    (h : ∀ s, c s ∈ cell a b) : w = 0 := by
  have h1 := hc.2.1 0
  have hl : (c (0 + 1) - c 0) ∈ lattice := by
    rw [h1, add_sub_cancel_left, mem_lattice_iff]
    exact ⟨w.1, w.2, rfl, rfl⟩
  have h2 := eq_of_sub_mem_lattice (h (0 + 1)) (h 0) hl
  rw [h1] at h2
  have h3 : (((w.1 : ℤ) : ℝ), ((w.2 : ℤ) : ℝ)) = 0 := add_eq_left.1 h2
  have h4 : ((w.1 : ℤ) : ℝ) = 0 := congrArg Prod.fst h3
  have h5 : ((w.2 : ℤ) : ℝ) = 0 := congrArg Prod.snd h3
  exact Prod.ext (by exact_mod_cast h4) (by exact_mod_cast h5)

/-- A continuous periodic real function attains its maximum. -/
theorem exists_forall_le_of_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f 1) : ∃ s₀, ∀ s, f s ≤ f s₀ := by
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    hf.continuousOn
  refine ⟨s₀, fun s => ?_⟩
  obtain ⟨y, hy, hfy⟩ := hper.exists_mem_Ico₀ zero_lt_one s
  rw [hfy]
  exact hs₀ (Ico_subset_Icc_self hy)

/-! ### A coordinate square filling the cell -/

/-- A diffeomorphism of the plane onto the open unit square with lower left corner `(a, b)`:
each coordinate is squeezed by the arc tangent. -/
def cellChart (a b : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (a + 1 / 2 + Real.arctan (x 0) / Real.pi, b + 1 / 2 + Real.arctan (x 1) / Real.pi)

/-- The arc tangent divided by `π` lies above `-1/2`. -/
theorem neg_half_lt_arctan_div_pi (y : ℝ) : -(1 / 2) < Real.arctan y / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]
  linarith [Real.neg_pi_div_two_lt_arctan y]

/-- The arc tangent divided by `π` lies below `1/2`. -/
theorem arctan_div_pi_lt_half (y : ℝ) : Real.arctan y / Real.pi < 1 / 2 := by
  rw [div_lt_iff₀ Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two y]

/-- The chart of a cell takes its values in the cell. -/
theorem cellChart_mem_cell (a b : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    cellChart a b x ∈ cell a b := by
  have h1 := neg_half_lt_arctan_div_pi (x 0)
  have h2 := arctan_div_pi_lt_half (x 0)
  have h3 := neg_half_lt_arctan_div_pi (x 1)
  have h4 := arctan_div_pi_lt_half (x 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (a : ℝ) < a + 1 / 2 + Real.arctan (x 0) / Real.pi
    linarith
  · show (a : ℝ) + 1 / 2 + Real.arctan (x 0) / Real.pi < a + 1
    linarith
  · show (b : ℝ) < b + 1 / 2 + Real.arctan (x 1) / Real.pi
    linarith
  · show (b : ℝ) + 1 / 2 + Real.arctan (x 1) / Real.pi < b + 1
    linarith

/-- The chart of a cell is smooth. -/
theorem contDiff_cellChart (a b : ℤ) : ContDiff ℝ ∞ (cellChart a b) := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (contDiff_const.add ((h 0).arctan.div_const _)).prodMk
    (contDiff_const.add ((h 1).arctan.div_const _))

/-- The chart of a cell is injective. -/
theorem cellChart_injective (a b : ℤ) : Function.Injective (cellChart a b) := by
  intro x y hxy
  have h0 : (a : ℝ) + 1 / 2 + Real.arctan (x 0) / Real.pi =
      a + 1 / 2 + Real.arctan (y 0) / Real.pi := congrArg Prod.fst hxy
  have h1 : (b : ℝ) + 1 / 2 + Real.arctan (x 1) / Real.pi =
      b + 1 / 2 + Real.arctan (y 1) / Real.pi := congrArg Prod.snd hxy
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  ext k
  fin_cases k
  · exact Real.arctan_injective ((div_left_inj' hπ).1 (add_left_cancel h0))
  · exact Real.arctan_injective ((div_left_inj' hπ).1 (add_left_cancel h1))

/-- The velocity at time `0` of the image under the chart of a cell of the line through `x`
with direction `v`. -/
theorem hasDerivAt_cellChart_line (a b : ℤ) (x v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ => cellChart a b (x + s • v))
      (1 / (1 + x 0 ^ 2) * v 0 / Real.pi, 1 / (1 + x 1 ^ 2) * v 1 / Real.pi) 0 := by
  have h : ∀ i : Fin 2, HasDerivAt (fun s : ℝ => (x + s • v) i) (v i) 0 := by
    intro i
    have h1 : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
    exact h1
  have h0 := ((h 0).arctan.div_const Real.pi).const_add ((a : ℝ) + 1 / 2)
  have h1 := ((h 1).arctan.div_const Real.pi).const_add ((b : ℝ) + 1 / 2)
  have key := h0.prodMk h1
  have e : x + (0 : ℝ) • v = x := by simp
  rw [e] at key
  exact key

/-- The coordinate square of the punctured torus which fills the image of a cell. -/
def cellSquare (a b : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : Surface.puncturedTorus :=
  proj (cellChart a b x)

/-- The coordinate square of a cell is smooth. -/
theorem contMDiff_cellSquare (a b : ℤ) :
    ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ (cellSquare a b) :=
  contMDiff_proj_comp (contDiff_cellChart a b).contMDiff
    fun x => not_mem_lattice_of_mem_cell (cellChart_mem_cell a b x)

/-- The coordinate square of a cell is injective. -/
theorem cellSquare_injective (a b : ℤ) : Function.Injective (cellSquare a b) := by
  intro x y hxy
  have hx := cellChart_mem_cell a b x
  have hy := cellChart_mem_cell a b y
  exact cellChart_injective a b (eq_of_sub_mem_lattice hx hy
    ((proj_eq_proj_iff (not_mem_lattice_of_mem_cell hx) (not_mem_lattice_of_mem_cell hy)).1 hxy))

/-- The differential of the coordinate square of a cell is bijective at every point. -/
theorem bijective_mfderiv_cellSquare (a b : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) (cellSquare a b) x) := by
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) (cellSquare a b) x with hD
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hc : ContDiff ℝ ∞ fun s : ℝ => cellChart a b (x + s • v) :=
      (contDiff_cellChart a b).comp (by fun_prop)
    have hoff : ∀ s : ℝ, cellChart a b (x + s • v) ∉ lattice := fun s =>
      not_mem_lattice_of_mem_cell (cellChart_mem_cell a b _)
    have hne : deriv (fun s : ℝ => cellChart a b (x + s • v)) 0 ≠ 0 := by
      rw [(hasDerivAt_cellChart_line a b x v).deriv]
      intro h0
      have e0 : 1 / (1 + x 0 ^ 2) * v 0 / Real.pi = 0 := congrArg Prod.fst h0
      have e1 : 1 / (1 + x 1 ^ 2) * v 1 / Real.pi = 0 := congrArg Prod.snd h0
      have hπ := Real.pi_ne_zero
      have p0 : (1 + x 0 ^ 2) ≠ 0 := by positivity
      have p1 : (1 + x 1 ^ 2) ≠ 0 := by positivity
      have v0 : v 0 = 0 := by
        rcases div_eq_zero_iff.1 e0 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h (one_div_ne_zero p0)
          · exact h
        · exact absurd h hπ
      have v1 : v 1 = 0 := by
        rcases div_eq_zero_iff.1 e1 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h (one_div_ne_zero p1)
          · exact h
        · exact absurd h hπ
      refine hv0 ?_
      ext k
      fin_cases k
      · exact v0
      · exact v1
    have hinj1 := (injective_mfderiv_proj_comp_iff hc hoff 0).2 hne
    have hx0 : x + (0 : ℝ) • v = x := by simp
    have hψ : MDifferentiableAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) (cellSquare a b)
        ((fun s : ℝ => x + s • v) 0) :=
      (contMDiff_cellSquare a b).mdifferentiableAt (by simp)
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => x + s • v) 0 :=
      hline.differentiableAt.mdifferentiableAt
    have hcomp := mfderiv_comp (0 : ℝ) hψ hl
    rw [hx0] at hcomp
    have e1 : fderiv ℝ (fun s : ℝ => x + s • v) 0 (1 : ℝ) = v := by
      rw [fderiv_apply_one_eq_deriv, hline.deriv]
    have h1 : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1))
          (fun s : ℝ => proj (cellChart a b (x + s • v))) 0) (1 : ℝ) = 0 := by
      have e : (fun s : ℝ => proj (cellChart a b (x + s • v))) =
          cellSquare a b ∘ fun s : ℝ => x + s • v := rfl
      rw [e, hcomp, mfderiv_eq_fderiv]
      show D (fderiv ℝ (fun s : ℝ => x + s • v) 0 (1 : ℝ)) = 0
      rw [e1]
      exact hv
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hinj1 (h1.trans (map_zero _).symm))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 hinj⟩

/-! ### The circle in the cell -/

/-- The image in a cell of the circle of radius `3/2` of the plane, run in the direction `σ`
(`1` or `-1`) and passing through its rightmost point at the parameter `s₀`. -/
def cellCircle (a b : ℤ) (σ s₀ s : ℝ) : ℝ × ℝ :=
  cellChart a b (planeCircleAngle (σ * (2 * Real.pi) * (s - s₀)))

/-- The velocity of the circle in a cell. -/
theorem hasDerivAt_cellCircle (a b : ℤ) (σ s₀ s : ℝ) :
    HasDerivAt (cellCircle a b σ s₀)
      (1 / (1 + (3 / 2 * Real.cos (σ * (2 * Real.pi) * (s - s₀))) ^ 2) *
          (3 / 2 * (-Real.sin (σ * (2 * Real.pi) * (s - s₀)) * (σ * (2 * Real.pi)))) / Real.pi,
        1 / (1 + (3 / 2 * Real.sin (σ * (2 * Real.pi) * (s - s₀))) ^ 2) *
          (3 / 2 * (Real.cos (σ * (2 * Real.pi) * (s - s₀)) * (σ * (2 * Real.pi)))) / Real.pi)
      s := by
  have hθ : HasDerivAt (fun s : ℝ => σ * (2 * Real.pi) * (s - s₀)) (σ * (2 * Real.pi)) s := by
    simpa using ((hasDerivAt_id s).sub_const s₀).const_mul (σ * (2 * Real.pi))
  have hcos := ((Real.hasDerivAt_cos _).comp s hθ).const_mul (3 / 2 : ℝ)
  have hsin := ((Real.hasDerivAt_sin _).comp s hθ).const_mul (3 / 2 : ℝ)
  have hx := (hcos.arctan.div_const Real.pi).const_add ((a : ℝ) + 1 / 2)
  have hy := (hsin.arctan.div_const Real.pi).const_add ((b : ℝ) + 1 / 2)
  exact hx.prodMk hy

/-- If the derivative of the arc tangent of a function, divided by `π`, vanishes, then the
derivative of the function vanishes. -/
theorem eq_zero_of_arctan_deriv_eq_zero {u d : ℝ} (h : 1 / (1 + u ^ 2) * d / Real.pi = 0) :
    d = 0 := by
  have p0 : (1 + u ^ 2) ≠ 0 := by positivity
  rcases div_eq_zero_iff.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h (one_div_ne_zero p0)
    · exact h
  · exact absurd h Real.pi_ne_zero

/-- The circle in a cell is the lift of a simple closed curve which does not advance. -/
theorem isPLoop_cellCircle (a b : ℤ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s₀ : ℝ) :
    IsPLoop (cellCircle a b σ s₀) 0 := by
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_cellChart a b).comp (contDiff_planeCircleAngle.comp (by fun_prop))
  · intro s
    have hper : planeCircleAngle (σ * (2 * Real.pi) * (s + 1 - s₀)) =
        planeCircleAngle (σ * (2 * Real.pi) * (s - s₀)) := by
      rcases hσ with rfl | rfl
      · have e : (1 : ℝ) * (2 * Real.pi) * (s + 1 - s₀) =
            1 * (2 * Real.pi) * (s - s₀) + 2 * Real.pi := by ring
        rw [e]
        unfold planeCircleAngle
        rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      · have e : (-1 : ℝ) * (2 * Real.pi) * (s + 1 - s₀) =
            -1 * (2 * Real.pi) * (s - s₀) - 2 * Real.pi := by ring
        rw [e]
        unfold planeCircleAngle
        rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    show cellChart a b (planeCircleAngle _) = cellChart a b (planeCircleAngle _) +
      (((0 : ℤ × ℤ).1 : ℝ), ((0 : ℤ × ℤ).2 : ℝ))
    rw [hper]
    simp
  · intro s
    rw [(hasDerivAt_cellCircle a b σ s₀ s).deriv]
    intro h0
    have e0 := eq_zero_of_arctan_deriv_eq_zero (congrArg Prod.fst h0)
    have e1 := eq_zero_of_arctan_deriv_eq_zero (congrArg Prod.snd h0)
    have hsq := Real.sin_sq_add_cos_sq (σ * (2 * Real.pi) * (s - s₀))
    have hσ0 : σ * (2 * Real.pi) ≠ 0 := by
      rcases hσ with rfl | rfl
      · simp
      · simp
    have hs : Real.sin (σ * (2 * Real.pi) * (s - s₀)) = 0 := by
      rcases mul_eq_zero.1 e0 with h | h
      · norm_num at h
      · rcases mul_eq_zero.1 h with h | h
        · exact neg_eq_zero.1 h
        · exact absurd h hσ0
    have hc : Real.cos (σ * (2 * Real.pi) * (s - s₀)) = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · norm_num at h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hσ0
    rw [hs, hc] at hsq
    norm_num at hsq
  · intro s
    exact not_mem_lattice_of_mem_cell (cellChart_mem_cell a b _)
  · intro s s' h
    have h1 := cellChart_injective a b (eq_of_sub_mem_lattice (cellChart_mem_cell a b _)
      (cellChart_mem_cell a b _) h)
    have hc : 3 / 2 * Real.cos (σ * (2 * Real.pi) * (s - s₀)) =
        3 / 2 * Real.cos (σ * (2 * Real.pi) * (s' - s₀)) :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
    have hs : 3 / 2 * Real.sin (σ * (2 * Real.pi) * (s - s₀)) =
        3 / 2 * Real.sin (σ * (2 * Real.pi) * (s' - s₀)) :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1
    have hc' : Real.cos (σ * (2 * Real.pi) * (s - s₀)) =
        Real.cos (σ * (2 * Real.pi) * (s' - s₀)) := by linarith
    have hs' : Real.sin (σ * (2 * Real.pi) * (s - s₀)) =
        Real.sin (σ * (2 * Real.pi) * (s' - s₀)) := by linarith
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc' hs')
    rcases hσ with rfl | rfl
    · refine ⟨-k, ?_⟩
      have h2 : (2 * Real.pi) * (s - s' - k) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · push_cast
        linarith
    · refine ⟨k, ?_⟩
      have h2 : (2 * Real.pi) * (s' - s - k) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · linarith

/-- The first coordinate of the circle in a cell is largest at the parameter `s₀`. -/
theorem cellCircle_fst_le (a b : ℤ) (σ s₀ s : ℝ) :
    (cellCircle a b σ s₀ s).1 ≤ (cellCircle a b σ s₀ s₀).1 := by
  show (a : ℝ) + 1 / 2 + Real.arctan (3 / 2 * Real.cos (σ * (2 * Real.pi) * (s - s₀))) / Real.pi
    ≤ a + 1 / 2 + Real.arctan (3 / 2 * Real.cos (σ * (2 * Real.pi) * (s₀ - s₀))) / Real.pi
  rw [sub_self, mul_zero, Real.cos_zero]
  have h := Real.arctan_strictMono.monotone
    (by linarith [Real.cos_le_one (σ * (2 * Real.pi) * (s - s₀))] :
      3 / 2 * Real.cos (σ * (2 * Real.pi) * (s - s₀)) ≤ 3 / 2 * 1)
  have h' := div_le_div_of_nonneg_right h Real.pi_pos.le
  linarith

/-- The first coordinate of the circle in a cell is largest only at the parameters which
differ from `s₀` by an integer. -/
theorem exists_int_of_cellCircle_fst_eq (a b : ℤ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s₀ s : ℝ}
    (h : (cellCircle a b σ s₀ s).1 = (cellCircle a b σ s₀ s₀).1) : ∃ k : ℤ, s = s₀ + k := by
  have h' : (a : ℝ) + 1 / 2 +
      Real.arctan (3 / 2 * Real.cos (σ * (2 * Real.pi) * (s - s₀))) / Real.pi =
      a + 1 / 2 + Real.arctan (3 / 2 * Real.cos (σ * (2 * Real.pi) * (s₀ - s₀))) / Real.pi := h
  rw [sub_self, mul_zero, Real.cos_zero] at h'
  have h1 := Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 (add_left_cancel h'))
  have h2 : Real.cos (σ * (2 * Real.pi) * (s - s₀)) = 1 := by linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h2
  have hπ := Real.pi_pos
  rcases hσ with rfl | rfl
  · refine ⟨n, ?_⟩
    have h3 : (2 * Real.pi) * (s - s₀ - n) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  · refine ⟨-n, ?_⟩
    have h3 : (2 * Real.pi) * (s - s₀ + n) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · push_cast
      linarith

/-- **The straight move to the circle.**  A lifted curve which stays in a cell is joined by a
straight move to the circle in the cell which runs in the same direction, the rightmost points
of the two curves corresponding to each other. -/
theorem lMove_cellCircle {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0) {a b : ℤ}
    (hcell : ∀ s, c s ∈ cell a b) {s₀ : ℝ} (hmax : ∀ s, (c s).1 ≤ (c s₀).1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * (deriv c s₀).2) :
    LMove c (cellCircle a b σ s₀) := by
  refine ⟨0, s₀, σ • ContinuousLinearMap.snd ℝ ℝ ℝ, hc, isPLoop_cellCircle a b hσ s₀, ?_, ?_,
    ?_, ?_⟩
  · intro t ht s
    exact not_mem_lattice_of_mem_cell (lineMap_mem_cell (hcell s) (cellChart_mem_cell a b _) ht)
  · simpa using hpos
  · rw [(hasDerivAt_cellCircle a b σ s₀ s₀).deriv]
    show 0 < σ * (1 / (1 + (3 / 2 * Real.sin (σ * (2 * Real.pi) * (s₀ - s₀))) ^ 2) *
      (3 / 2 * (Real.cos (σ * (2 * Real.pi) * (s₀ - s₀)) * (σ * (2 * Real.pi)))) / Real.pi)
    rw [sub_self, mul_zero, Real.sin_zero, Real.cos_zero]
    have hπ := Real.pi_pos
    have e : σ * (1 / (1 + (3 / 2 * 0) ^ 2) * (3 / 2 * (1 * (σ * (2 * Real.pi)))) / Real.pi) =
        3 * (σ * σ) := by
      field_simp
      ring
    rw [e]
    rcases hσ with rfl | rfl <;> norm_num
  · intro t ht s hlat
    have heq := eq_of_sub_mem_lattice
      (lineMap_mem_cell (hcell s) (cellChart_mem_cell a b _) ht)
      (lineMap_mem_cell (hcell s₀) (cellChart_mem_cell a b _) ht) hlat
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_zero] at heq
      obtain ⟨k, hk⟩ := hc.2.2.2.2 s s₀ (by rw [heq, sub_self]; exact zero_mem _)
      exact ⟨-k, by push_cast; linarith⟩
    · have h1 : (1 - t) * (c s).1 + t * (cellCircle a b σ s₀ s).1 =
          (1 - t) * (c s₀).1 + t * (cellCircle a b σ s₀ s₀).1 := by
        have h2 := congrArg Prod.fst heq
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h2
        exact h2
      have hle := cellCircle_fst_le a b σ s₀ s
      have h3 : 0 ≤ (1 - t) * ((c s₀).1 - (c s).1) :=
        mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hmax s))
      have h4 : t * ((cellCircle a b σ s₀ s₀).1 - (cellCircle a b σ s₀ s).1) ≤ 0 := by
        nlinarith
      have h5 : (cellCircle a b σ s₀ s₀).1 - (cellCircle a b σ s₀ s).1 ≤ 0 := by
        by_contra h6
        rw [not_le] at h6
        have := mul_pos htpos h6
        linarith
      exact exists_int_of_cellCircle_fst_eq a b hσ (le_antisymm hle (sub_nonpos.1 h5))

/-- The image of the circle in a cell under the covering is the circle of the coordinate square
of the cell. -/
theorem range_proj_cellCircle (a b : ℤ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s₀ : ℝ) :
    (range fun s => proj (cellCircle a b σ s₀ s)) =
      range (chartCircle (cellSquare a b) (contMDiff_cellSquare a b).continuous) := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨Circle.exp (σ * (2 * Real.pi) * (s - s₀)), ?_⟩
    show cellSquare a b (planeCircle (Circle.exp _)) = proj (cellChart a b (planeCircleAngle _))
    rw [planeCircle_exp]
    rfl
  · rintro ⟨z, rfl⟩
    have hσ0 : σ ≠ 0 := by
      rcases hσ with rfl | rfl <;> norm_num
    have hπ := Real.pi_ne_zero
    refine ⟨s₀ + Complex.arg z / (σ * (2 * Real.pi)), ?_⟩
    have e : σ * (2 * Real.pi) * (s₀ + Complex.arg z / (σ * (2 * Real.pi)) - s₀) =
        Complex.arg z := by
      field_simp
      ring
    show proj (cellChart a b (planeCircleAngle _)) = cellSquare a b (planeCircle z)
    rw [e, ← planeCircle_exp, Circle.exp_arg]
    rfl

end Cell

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **A curve in a cell.**  The class of a curve which meets no wall is a scalar: the curve
bounds a disc in its cell. -/
theorem pClass_of_no_wall {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (h : ∀ s, ¬ IsWall c s) : ∃ r : R, pClass o' R A ![c] = r • (1 : SkeinAlgebra o' R A) := by
  obtain ⟨a, b, hcell⟩ := Cell.exists_forall_mem_cell hc.1.continuous h
  obtain rfl := Cell.eq_zero_of_forall_mem_cell hc hcell
  have hper : Function.Periodic (fun s => (c s).1) 1 := fun s => by
    show (c (s + 1)).1 = (c s).1
    rw [hc.2.1 s]
    simp
  obtain ⟨s₀, hs₀⟩ :=
    Cell.exists_forall_le_of_periodic (continuous_fst.comp hc.1.continuous) hper
  have hd : HasDerivAt c (deriv c s₀) s₀ := (hc.1.differentiable (by simp) s₀).hasDerivAt
  have hd1 : HasDerivAt (fun s => (c s).1) (deriv c s₀).1 s₀ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := c s₀)).comp_hasDerivAt s₀ hd
  have h0 : (deriv c s₀).1 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hs₀) hd1
  have h2 : (deriv c s₀).2 ≠ 0 := fun e => hc.2.2.1 s₀ (Prod.ext h0 e)
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (deriv c s₀).2 := by
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hmove := Cell.lMove_cellCircle hc hcell hs₀ hσ hpos
  have hγ : IsPMulti ![c] :=
    ⟨fun i => ⟨0, by rw [Matrix.cons_val_fin_one]; exact hc⟩,
      fun i j _ _ _ => Subsingleton.elim i j⟩
  have hγ' : IsPMulti ![Cell.cellCircle a b σ s₀] :=
    ⟨fun i => ⟨0, by rw [Matrix.cons_val_fin_one]; exact Cell.isPLoop_cellCircle a b hσ s₀⟩,
      fun i j _ _ _ => Subsingleton.elim i j⟩
  obtain ⟨r, hr⟩ := exists_smul_pClass_of_lMove o' R A hγ hγ' fun i => by
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
    exact hmove
  have hset : pSet ![Cell.cellCircle a b σ s₀] =
      range (chartCircle (Cell.cellSquare a b) (Cell.contMDiff_cellSquare a b).continuous) := by
    rw [← Cell.range_proj_cellCircle a b hσ s₀]
    unfold pSet
    ext y
    simp
  refine ⟨r * -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)), ?_⟩
  rw [hr]
  unfold pClass
  rw [hset, curveClass_range_chartCircle o' R A (Cell.contMDiff_cellSquare a b)
    (Cell.bijective_mfderiv_cellSquare a b) (Cell.cellSquare_injective a b).injOn, smul_neg,
    ← neg_smul, smul_smul, mul_neg, neg_mul]

end Skein.Punctured
