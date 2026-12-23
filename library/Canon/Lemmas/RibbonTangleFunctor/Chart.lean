/-
Charts that carry the slab of ribbon tangles into the cube of ribbon diagrams.
-/
import Canon.Lemmas.RibbonTangleFunctor.Edge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Charts of the slab

Ribbon tangles live in the slab `ℝ² × [0, 1]`, with their ends in a row along the first coordinate
and their front at large second coordinate.  Ribbon diagrams over the square live in the cube, with
their ends in a row along the second coordinate, and the viewer is at large first coordinate.  A
chart is a map `(x, y, z) ↦ (ρ y, u (x, z), z)` from the slab to the cube that keeps the heights and
the orientation, is increasing along the rows and carries the ends of the edges of a tangle to the
points of two boundaries.

## Main definitions

* `RibbonTangle.slabMap u`: the map of space.
* `RibbonTangle.IsReading`: the points of a boundary read a list of signed colours.
* `RibbonTangle.IsChart`: charts of the slab.
-/

open Set Topology RibbonGraphB Real
open scoped ContDiff

noncomputable section

universe u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

/-- The depth in the cube of a point of the slab with second coordinate `y`: a decreasing map of the
line onto `(0, 1)` with derivative `-1` at the plane of the slots. -/
def slabDepth (y : ℝ) : ℝ := 1 / 2 - arctan (π * y) / π

/-- The depths lie between `0` and `1`. -/
theorem slabDepth_mem (y : ℝ) : slabDepth y ∈ Ioo (0 : ℝ) 1 := by
  have h1 := neg_pi_div_two_lt_arctan (π * y)
  have h2 := arctan_lt_pi_div_two (π * y)
  have h3 : arctan (π * y) / π < 1 / 2 := by rw [div_lt_iff₀ pi_pos]; linarith
  have h4 : -(1 / 2) < arctan (π * y) / π := by rw [lt_div_iff₀ pi_pos]; linarith
  constructor <;> unfold slabDepth <;> linarith

/-- The plane of the slots has depth `1 / 2`. -/
theorem slabDepth_zero : slabDepth 0 = 1 / 2 := by simp [slabDepth]

/-- Points of the slab with the same depth have the same second coordinate. -/
theorem slabDepth_injective : Function.Injective slabDepth := by
  intro y y' h
  have h1 : arctan (π * y) / π = arctan (π * y') / π := by unfold slabDepth at h; linarith
  have h2 := arctan_injective ((div_left_inj' pi_ne_zero).1 h1)
  exact mul_left_cancel₀ pi_ne_zero h2

/-- The derivative of the depth. -/
theorem hasDerivAt_slabDepth (y : ℝ) : HasDerivAt slabDepth (-(1 / (1 + (π * y) ^ 2))) y := by
  have h1 : HasDerivAt (fun y : ℝ => π * y) π y := by simpa using (hasDerivAt_id y).const_mul π
  have h2 := ((hasDerivAt_arctan (π * y)).comp y h1).div_const π
  refine (h2.const_sub (1 / 2)).congr_deriv ?_
  field_simp

/-- The depth is a smooth function. -/
theorem contDiff_slabDepth : ContDiff ℝ ∞ slabDepth :=
  contDiff_const.sub ((contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _)

/-- The map of space given by the chart `u` of the vertical plane of the slots. -/
def slabMap (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (slabDepth p.2.1, u (p.1, p.2.2), p.2.2)

/-- A smooth chart gives a smooth map of space. -/
theorem contDiff_slabMap {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (slabMap u) :=
  (contDiff_slabDepth.comp contDiff_snd.fst).prodMk
    ((hu.comp (contDiff_fst.prodMk contDiff_snd.snd)).prodMk contDiff_snd.snd)

/-- The derivative of the map of space in terms of that of the chart. -/
theorem fderiv_slabMap {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (slabMap u) p v = (-(1 / (1 + (π * p.2.1) ^ 2)) * v.2.1,
      fderiv ℝ u (p.1, p.2.2) (v.1, v.2.2), v.2.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd
  have h3 := (hasDerivAt_slabDepth p.2.1).hasFDerivAt.comp p h1
  have h4 := ((hu.differentiable (by simp)) (p.1, p.2.2)).hasFDerivAt.comp p
    (HasFDerivAt.prodMk hasFDerivAt_fst h2)
  have h5 : HasFDerivAt (slabMap u) _ p := HasFDerivAt.prodMk h3 (HasFDerivAt.prodMk h4 h2)
  rw [h5.fderiv]
  simp [mul_comm]

/-- The map `u` of the plane is smooth with values in `(0, 1)` and increases in the first
coordinate. -/
structure IsIncreasing (u : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  mem : ∀ p, u p ∈ Ioo (0 : ℝ) 1
  increasing : ∀ p, 0 < fderiv ℝ u p (1, 0)

/-- A shift of the rows does not change the derivative along the rows. -/
theorem fderiv_shift {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (p : ℝ × ℝ) : fderiv ℝ (fun p : ℝ × ℝ => u (p.1 - c p.2, p.2)) p (1, 0) =
      fderiv ℝ u (p.1 - c p.2, p.2) (1, 0) := by
  have h1 := (hc.differentiable (by simp) p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => u (p.1 - c p.2, p.2)) _ p :=
    (hu.differentiable (by simp) (p.1 - c p.2, p.2)).hasFDerivAt.comp p
      (HasFDerivAt.prodMk (hasFDerivAt_fst.sub h1) hasFDerivAt_snd)
  rw [h2.fderiv]
  simp

/-- Convex combinations of positive numbers are positive. -/
theorem combo_pos {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - s) * a + s * b :=
  convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

/-- Increasing maps are blended to increasing maps, if the weight of the larger one increases. -/
theorem IsIncreasing.blend {u u' ψ : ℝ × ℝ → ℝ} (hu : IsIncreasing u) (hu' : IsIncreasing u')
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ p, ψ p ∈ Icc (0 : ℝ) 1)
    (h : ∀ p, 0 ≤ fderiv ℝ ψ p (1, 0) * (u' p - u p)) :
    IsIncreasing fun p => (1 - ψ p) * u p + ψ p * u' p := by
  refine ⟨((contDiff_const.sub hψ).mul hu.contDiff).add (hψ.mul hu'.contDiff), fun p => ?_,
    fun p => ?_⟩
  · refine ⟨combo_pos (hψ' p) (hu.mem p).1 (hu'.mem p).1, ?_⟩
    have h1 := combo_pos (hψ' p) (sub_pos.2 (hu.mem p).2) (sub_pos.2 (hu'.mem p).2)
    linarith
  · have h1 := (hψ.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun p => (1 - ψ p) * u p + ψ p * u' p) _ p :=
      ((h1.const_sub 1).mul (hu.contDiff.differentiable (by simp) p).hasFDerivAt).add
        (h1.mul (hu'.contDiff.differentiable (by simp) p).hasFDerivAt)
    have h3 := combo_pos (hψ' p) (hu.increasing p) (hu'.increasing p)
    have h4 := h p
    rw [h2.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    linarith

/-- An increasing map after a change of the heights. -/
theorem IsIncreasing.comp_height {u : ℝ × ℝ → ℝ} (hu : IsIncreasing u) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) : IsIncreasing fun p => u (p.1, h p.2) := by
  refine ⟨hu.contDiff.comp (contDiff_fst.prodMk (hh.comp contDiff_snd)), fun p => hu.mem _,
    fun p => ?_⟩
  have h1 := (hh.differentiable (by simp) p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => u (p.1, h p.2)) _ p :=
    (hu.contDiff.differentiable (by simp) (p.1, h p.2)).hasFDerivAt.comp p
      (HasFDerivAt.prodMk hasFDerivAt_fst h1)
  rw [h2.fderiv]
  simpa using hu.increasing (p.1, h p.2)

/-- Increasing maps are blended to increasing maps by weights that depend on the height only. -/
theorem IsIncreasing.blend_level {u u' : ℝ × ℝ → ℝ} (hu : IsIncreasing u) (hu' : IsIncreasing u')
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc' : ∀ z, c z ∈ Icc (0 : ℝ) 1) :
    IsIncreasing fun p => (1 - c p.2) * u p + c p.2 * u' p :=
  hu.blend hu' (hc.comp contDiff_snd) (fun p => hc' p.2) fun p => by
    have h : HasFDerivAt (fun p : ℝ × ℝ => c p.2) _ p :=
      (hc.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
    rw [h.fderiv]
    simp

/-- Two increasing maps side by side: `u` in the lower half of `(0, 1)` where `ψ = 0`, and `u'` in
the upper half where `ψ = 1`. -/
theorem IsIncreasing.beside {u u' ψ : ℝ × ℝ → ℝ} (hu : IsIncreasing u) (hu' : IsIncreasing u')
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ p, ψ p ∈ Icc (0 : ℝ) 1) (h : ∀ p, 0 ≤ fderiv ℝ ψ p (1, 0)) :
    IsIncreasing fun p => (1 - ψ p) * (u p / 2) + ψ p * ((1 + u' p) / 2) := by
  have h1 : ∀ (u : ℝ × ℝ → ℝ) (c : ℝ), IsIncreasing u → c ∈ Icc (0 : ℝ) 1 →
      IsIncreasing fun p => (c + u p) / 2 := fun u c hu hc => by
    refine ⟨(contDiff_const.add hu.contDiff).div_const 2, fun p => ?_, fun p => ?_⟩
    · have := hu.mem p
      constructor <;> linarith [this.1, this.2, hc.1, hc.2]
    · have h2 : HasFDerivAt (fun p => (c + u p) / 2) ((2 : ℝ)⁻¹ • fderiv ℝ u p) p := by
        simpa only [div_eq_inv_mul] using
          ((hu.contDiff.differentiable (by simp) p).hasFDerivAt.const_add c).const_mul (2 : ℝ)⁻¹
      rw [h2.fderiv]
      simpa using hu.increasing p
  refine IsIncreasing.blend (by simpa using h1 u 0 hu ⟨le_rfl, zero_le_one⟩)
    (h1 u' 1 hu' ⟨zero_le_one, le_rfl⟩) hψ hψ' fun p => mul_nonneg (h p) ?_
  linarith [(hu.mem p).2, (hu'.mem p).1]

/-- An increasing map after a shift of the rows. -/
theorem IsIncreasing.shift {u : ℝ × ℝ → ℝ} (hu : IsIncreasing u) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsIncreasing fun p => u (p.1 - c p.2, p.2) := by
  refine ⟨hu.contDiff.comp ((contDiff_fst.sub (hc.comp contDiff_snd)).prodMk contDiff_snd),
    fun p => hu.mem _, fun p => ?_⟩
  rw [fderiv_shift hu.contDiff hc]
  exact hu.increasing _

namespace IsIncreasing

variable {u : ℝ × ℝ → ℝ} (hu : IsIncreasing u)
include hu

/-- The map increases strictly along every row. -/
theorem strictMono (z : ℝ) : StrictMono fun x => u (x, z) := by
  have h : ∀ x, HasDerivAt (fun x => u (x, z)) (fderiv ℝ u (x, z) (1, 0)) x := fun x =>
    ((hu.contDiff.differentiable (by simp)) (x, z)).hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x z))
  exact strictMono_of_deriv_pos fun x => by
    rw [(h x).deriv]
    exact hu.increasing _

/-- The map of space given by a map that increases along the rows is injective. -/
theorem slabMap_injective : Function.Injective (slabMap u) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [slabMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  rw [slabDepth_injective h1, (hu.strictMono z).injective h2]

/-- The map of space given by a map that increases along the rows is an immersion. -/
theorem injective_fderiv_slabMap (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (slabMap u) p) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b, c⟩ h
  rw [fderiv_slabMap hu.contDiff] at h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have h3 : 0 < 1 / (1 + (π * p.2.1) ^ 2) := by positivity
  obtain rfl : b = 0 := by nlinarith [mul_eq_zero.1 h1]
  have h4 : fderiv ℝ u (p.1, p.2.2) (a, 0) = a * fderiv ℝ u (p.1, p.2.2) (1, 0) := by
    rw [← smul_eq_mul, ← map_smul]
    simp
  rw [h4] at h2
  rw [(mul_eq_zero.1 h2).resolve_right (hu.increasing _).ne']
  rfl

/-- The points between the levels are carried into the open cube. -/
theorem slabMap_mem {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) : slabMap u p ∈ openCube :=
  ⟨⟨slabDepth_mem _, hu.mem _⟩, hp⟩

end IsIncreasing

variable {V : Type u}

/-- The points of the boundary `A` read the list `l` of signed colours at the places `y`, in a row
that faces the viewer.  Directions are reversed: the ribbon diagram of a tangle is run against the
directions of the tangle. -/
def IsReading (l : List (V × Bool)) (A : Boundary V) (y : Fin l.length → ℝ) : Prop :=
  A.pts = range fun k => ((1 / 2, y k), (1, 0), l[k].1, !l[k].2)

/-- The chart `u` carries the ends of the edges of a tangle at the level `top`, with the directions
of the list `l`, to the points of the boundary `A`. -/
def IsLevelChart (l : List (V × Bool)) (A : Boundary V) (top : Bool) (u : ℝ × ℝ → ℝ) : Prop :=
  ∃ y, IsReading l A y ∧
    ∀ k : Fin l.length, ∀ᶠ z in 𝓝 (level top), u (edgeEnd k l[k].2, z) = y k

/-- The map `u` is a chart of the slab for tangles from `l` to `m` and ribbon diagrams from `A` to
`B`: it increases along the rows, with values in `(0, 1)`, and it carries the ends of the edges at
the two levels to the points of the boundaries. -/
structure IsChart (l m : List (V × Bool)) (A B : Boundary V) (u : ℝ × ℝ → ℝ) : Prop
    extends IsIncreasing u where
  bottom : IsLevelChart l A false u
  top : IsLevelChart m B true u

/-- The ends of the edges stand in the order of their slots. -/
theorem edgeEnd_lt {k k' : ℕ} (h : k < k') (up up' : Bool) : edgeEnd k up < edgeEnd k' up' := by
  have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
  unfold edgeEnd outward
  cases up <;> cases up' <;> simp <;> linarith

/-- The places at which a chart reads a boundary do not depend on the chart. -/
theorem reading_unique {l : List (V × Bool)} {A : Boundary V} {top : Bool} {u u' : ℝ × ℝ → ℝ}
    {y y' : Fin l.length → ℝ} (hy : IsReading l A y) (hy' : IsReading l A y')
    (hu : StrictMono fun x => u (x, level top)) (hu' : StrictMono fun x => u' (x, level top))
    (h : ∀ k : Fin l.length, ∀ᶠ z in 𝓝 (level top), u (edgeEnd k l[k].2, z) = y k)
    (h' : ∀ k : Fin l.length, ∀ᶠ z in 𝓝 (level top), u' (edgeEnd k l[k].2, z) = y' k) : y = y' := by
  have h1 : ∀ {u : ℝ × ℝ → ℝ} {y : Fin l.length → ℝ}, (StrictMono fun x => u (x, level top)) →
      (∀ k : Fin l.length, ∀ᶠ z in 𝓝 (level top), u (edgeEnd k l[k].2, z) = y k) →
      StrictMono y := fun hu h k k' hk => by
    rw [← (h k).self_of_nhds, ← (h k').self_of_nhds]
    exact hu (edgeEnd_lt hk _ _)
  have h2 : ∀ {y : Fin l.length → ℝ}, IsReading l A y → range y = (fun a => a.1.2) '' A.pts :=
    fun hy => by rw [hy, ← range_comp]; rfl
  exact ((h1 hu h).range_inj (h1 hu' h')).1 ((h2 hy).trans (h2 hy').symm)

/-- Charts for the same rows form a convex set. -/
theorem IsChart.convex {l m : List (V × Bool)} {A B : Boundary V} {u u' : ℝ × ℝ → ℝ}
    (hu : IsChart l m A B u) (hu' : IsChart l m A B u') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsChart l m A B fun p => (1 - s) * u p + s * u' p := by
  have hlev : ∀ {l : List (V × Bool)} {A : Boundary V} {top : Bool}, IsLevelChart l A top u →
      IsLevelChart l A top u' → IsLevelChart l A top fun p => (1 - s) * u p + s * u' p := by
    rintro l A top ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    obtain rfl := reading_unique hy hy' (hu.strictMono _) (hu'.strictMono _) h h'
    refine ⟨y, hy, fun k => ?_⟩
    filter_upwards [h k, h' k] with z h1 h2
    rw [h1, h2]
    ring
  exact ⟨hu.blend hu'.toIsIncreasing contDiff_const (fun _ => hs) (by simp),
    hlev hu.bottom hu'.bottom, hlev hu.top hu'.top⟩

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
