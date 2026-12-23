import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.NumberedSpread
import Canon.Lemmas.Tangle.Higher.LittleDisks.Walls
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Margins
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The centres of little disks between walls

The centres of the disks of a placement are numbered points in the cells of a multi-index.  Numbered
points are contracted into the unit ball by an increasing function of each coordinate; there the
canonical intervals and radii make them a placement.  A placement is moved to that of its centres
along straight lines: the radii are at most a quarter of the squares of the distances, so the disks
stay apart.

## Main definitions

* `HigherTangle.squeeze m`: an increasing contraction of the line.
* `HigherTangle.NumberedSpread.contract`, `HigherTangle.NumberedSpread.toPlacement`: numbered points
  moved into the ball, and their placement.
* `HigherTangle.DiskPlacement.centres`, `HigherTangle.DiskPlacement.shrink`: the centres of a
  placement, and its movement to their placement.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat
open AdditionalLemmas.PBordSegal (mix mix_zero mix_one mk_eq_mk_of_smooth)
open TangleGeneral.DimensionZero
open TangleGeneral.DimensionOne (safeRadius safeRadius_pos safeRadius_le_half safeRadius_lt_wall
  safeRadius_add_lt isSmooth_safeRadius safeRadius_spatial)
open scoped ContDiff

noncomputable section

namespace HigherTangle

variable {m l l' p : ℕ} {K : Fin m → SimplexCategory}

/-! ### An increasing contraction of the line -/

/-- An increasing contraction of the line onto a small interval. -/
def squeeze (m : ℕ) (t : ℝ) : ℝ :=
  (4 * ((m : ℝ) + 1))⁻¹ * Real.arctan t

/-- The factor of the contraction is positive. -/
theorem squeeze_factor_pos (m : ℕ) : 0 < (4 * ((m : ℝ) + 1))⁻¹ := by positivity

/-- The contraction is increasing. -/
theorem squeeze_strictMono (m : ℕ) : StrictMono (squeeze m) := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (squeeze_factor_pos m)

/-- The contraction is smooth. -/
theorem contDiff_squeeze (m : ℕ) : ContDiff ℝ ∞ (squeeze m) :=
  contDiff_const.mul Real.contDiff_arctan

/-- Distances decrease. -/
theorem monotone_sub_squeeze (m : ℕ) : Monotone fun t => t - squeeze m t := by
  refine monotone_of_deriv_nonneg
    (differentiable_id.sub ((contDiff_squeeze m).differentiable (by simp))) fun t => ?_
  have h : HasDerivAt (squeeze m) ((4 * ((m : ℝ) + 1))⁻¹ * (1 / (1 + t ^ 2))) t :=
    (Real.hasDerivAt_arctan t).const_mul _
  have h1 : (4 * ((m : ℝ) + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have h2 : 1 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg t])
  rw [show deriv (fun t => t - squeeze m t) t = _ from ((hasDerivAt_id t).sub h).deriv]
  have h3 : 0 ≤ 1 / (1 + t ^ 2) := by positivity
  nlinarith [squeeze_factor_pos m]

/-- The squares of differences after the contraction are at most the products with those before. -/
theorem squeeze_sub_sq_le (m : ℕ) (a b : ℝ) :
    (squeeze m a - squeeze m b) ^ 2 ≤ (squeeze m a - squeeze m b) * (a - b) := by
  rcases le_total b a with h | h <;>
  · have h1 := (squeeze_strictMono m).monotone h
    have h2 := monotone_sub_squeeze m h
    simp only at h2
    nlinarith

/-- The contraction has small values. -/
theorem abs_squeeze_le (m : ℕ) (t : ℝ) : |squeeze m t| ≤ (2 * ((m : ℝ) + 1))⁻¹ := by
  have h : |Real.arctan t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t,
      Real.pi_le_four]
  rw [squeeze, abs_mul, abs_of_pos (squeeze_factor_pos m)]
  refine (mul_le_mul_of_nonneg_left h (squeeze_factor_pos m).le).trans_eq ?_
  field_simp
  norm_num

/-- The contracted points of the space lie in the ball of radius one half. -/
theorem norm_squeeze_le (x : Fin m → ℝ) :
    ‖(WithLp.toLp 2 fun j => squeeze m (x j) : EuclideanSpace ℝ (Fin m))‖ ≤ 1 / 2 := by
  refine (norm_le_sum_abs _).trans ((Finset.sum_le_sum fun j _ => abs_squeeze_le m (x j)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  linarith

/-- A convex combination of the identity and the contraction is increasing. -/
theorem strictMono_mix_squeeze (m : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    StrictMono fun t => (1 - u) * t + u * squeeze m t := fun a b h => by
  have h2 := squeeze_strictMono m h
  rcases h0.eq_or_lt with rfl | h0
  · simpa using h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h1))
      (mul_lt_mul_of_pos_left h2 h0)

/-- Distances along a convex combination of two vectors, the second of which is shorter in each
coordinate. -/
theorem le_norm_mix {u v : EuclideanSpace ℝ (Fin m)} (h : ∀ j, v j ^ 2 ≤ v j * u j) (hu : ‖u‖ ≤ 2)
    {t : ℝ} (h0 : 0 ≤ t) :
    (1 - t) * ‖u‖ + t * (‖v‖ ^ 2 / 2) ≤ ‖(1 - t) • u + t • v‖ := by
  have hvu : ‖v‖ ^ 2 ≤ inner ℝ v u := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact (h j).trans_eq (mul_comm _ _)
  rcases eq_or_ne u 0 with rfl | hne
  · have hv : ‖v‖ ^ 2 = 0 := le_antisymm (by simpa using hvu) (sq_nonneg _)
    simp [hv]
  have hpos := norm_pos_iff.2 hne
  have key : (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 ≤ ‖(1 - t) • u + t • v‖ * ‖u‖ := by
    refine le_trans ?_ (real_inner_le_norm _ _)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hvu h0) _
  refine le_of_mul_le_mul_right (le_trans ?_ key) hpos
  nlinarith [mul_nonneg h0 (mul_nonneg (sq_nonneg ‖v‖) (sub_nonneg.2 hu))]

/-! ### Numbered points moved into the ball -/

section Contract

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)

/-- A curve moved towards its contraction, with the weight `smoothTransition (τ s)`. -/
def contractCurve (c : ExtCurve m l) : ExtCurve m l where
  toFun s j := (1 - Real.smoothTransition (τ s)) * c.toFun s j +
    Real.smoothTransition (τ s) * squeeze m (c.toFun s j)
  smooth := by
    have h := hτ.comp_contDiff Real.smoothTransition.contDiff
    choose G hG hGs using fun j => ((((ExtSimplex.isSmooth_const 1).sub h).mul
      (c.isSmooth_apply j)).add (h.mul ((c.isSmooth_apply j).comp_contDiff (contDiff_squeeze m))))
    exact ⟨fun y j => G j y, contDiff_pi.2 hG, fun s => funext fun j => hGs j s⟩

/-- A moved coordinate is an increasing function of the coordinate. -/
theorem strictMono_contractCurve (s : ExtSimplex l) : StrictMono fun t =>
    (1 - Real.smoothTransition (τ s)) * t + Real.smoothTransition (τ s) * squeeze m t :=
  strictMono_mix_squeeze m (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- Numbered points moved towards their contraction. -/
def NumberedSpread.contract (σ : NumberedSpread p K l) : NumberedSpread p K l where
  part i := (σ.part i).map fun x => (contractCurve hτ x.1, x.2)
  ne i i' y y' h h' hne s e := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    exact σ.ne i i' x x' hx hx' hne s
      (funext fun j => (strictMono_contractCurve s).injective (congrFun e j))
  lt i i' y y' h h' j hj s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    exact strictMono_contractCurve s (σ.lt i i' x x' hx hx' j hj s)

/-- The movement commutes with pullbacks. -/
theorem NumberedSpread.spatial_contract (f : Fin (l' + 1) → Fin (l + 1))
    (σ : NumberedSpread p K l) :
    (σ.contract hτ).spatial f = (σ.spatial f).contract (hτ.comp_map f) := by
  refine NumberedSpread.ext (funext fun i => ?_)
  change ((σ.part i).map _).map _ = ((σ.part i).map _).map _
  rcases σ.part i with _ | x <;> rfl

end Contract

namespace NumberedSpread

/-- The movement begins with the points. -/
theorem contract_zero (σ : NumberedSpread p K l) :
    σ.contract (ExtSimplex.isSmooth_const 0) = σ := by
  refine NumberedSpread.ext (funext fun i => ?_)
  change (σ.part i).map _ = σ.part i
  rcases σ.part i with _ | ⟨c, x⟩
  · rfl
  · refine congrArg (fun z => some (z, x)) (ExtCurve.ext (funext fun s => funext fun j => ?_))
    simp [contractCurve]

/-- The contracted points. -/
abbrev small (σ : NumberedSpread p K l) : NumberedSpread p K l :=
  σ.contract (ExtSimplex.isSmooth_const 1)

/-- The curves of the points. -/
abbrev spread (σ : NumberedSpread p K l) : Spread K l :=
  σ.toColoured.uncolour

/-- The curves of the points are these. -/
theorem mem_spread {σ : NumberedSpread p K l} {b : ExtCurve m l × DeltaN.Cell K} :
    b ∈ σ.spread.points ↔ ∃ i, σ.part i = some b := by
  rw [ColouredSpread.mem_uncolour]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨i, hi, -⟩ := mem_toColoured.1 hu
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, mk_mem_toColoured.2 hi⟩

/-- The curves of the points commute with pullbacks. -/
theorem spread_spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : NumberedSpread p K l) :
    (σ.spatial f).spread = σ.spread.spatial f := by
  rw [spread, toColoured_spatial, ColouredSpread.uncolour_spatial]

/-- The place of a contracted point. -/
def place (σ : NumberedSpread p K l) (i : Fin p) (s : ExtSimplex l) : Fin m → ℝ :=
  (σ.part i).elim 0 fun x j => squeeze m (x.1.toFun s j)

/-- The radius of a contracted point. -/
def radius (σ : NumberedSpread p K l) (i : Fin p) (s : ExtSimplex l) : ℝ :=
  (σ.part i).elim 1 fun _ =>
    4 / (1 + 7 * (m : ℝ)) * safeRadius σ.small.spread.intervals σ.small.spread (σ.place i s) s ^ 2

/-- The contracted curve of a point. -/
theorem part_small {σ : NumberedSpread p K l} {i : Fin p} {x : ExtCurve m l × DeltaN.Cell K}
    (h : σ.part i = some x) :
    ∃ c : ExtCurve m l, σ.small.part i = some (c, x.2) ∧ c.toFun = σ.place i := by
  refine ⟨contractCurve (ExtSimplex.isSmooth_const 1) x.1, ?_, ?_⟩
  · change (σ.part i).map _ = _
    rw [h]
    rfl
  · funext s j
    simp [place, h, contractCurve]

/-- The radius of a point which is present. -/
theorem radius_eq {σ : NumberedSpread p K l} {i : Fin p} {x : ExtCurve m l × DeltaN.Cell K}
    (h : σ.part i = some x) (s : ExtSimplex l) : σ.radius i s = 4 / (1 + 7 * (m : ℝ)) *
      safeRadius σ.small.spread.intervals σ.small.spread (σ.place i s) s ^ 2 := by
  simp only [radius, h, Option.elim_some]

/-- The radii are positive. -/
theorem radius_pos (σ : NumberedSpread p K l) (i : Fin p) (s : ExtSimplex l) :
    0 < σ.radius i s := by
  rcases h : σ.part i with _ | x
  · simp [radius, h]
  · rw [radius_eq h]
    exact mul_pos (by positivity) (pow_pos (safeRadius_pos _ _) 2)

/-- The places are smooth. -/
theorem isSmooth_place (σ : NumberedSpread p K l) (i : Fin p) :
    ExtSimplex.IsSmooth (σ.place i) := by
  rcases h : σ.part i with _ | x
  · have e : σ.place i = fun _ => 0 := funext fun s => by simp [place, h]
    exact e ▸ ExtSimplex.isSmooth_const 0
  · obtain ⟨c, -, hc⟩ := part_small h
    exact hc ▸ c.smooth

/-- The radii are smooth. -/
theorem isSmooth_radius (σ : NumberedSpread p K l) (i : Fin p) :
    ExtSimplex.IsSmooth (σ.radius i) := by
  rcases h : σ.part i with _ | x
  · have e : σ.radius i = fun _ => 1 := funext fun s => by simp [radius, h]
    exact e ▸ ExtSimplex.isSmooth_const 1
  · obtain ⟨c, hc, hcs⟩ := part_small h
    have h1 := isSmooth_safeRadius σ.small.spread.fits_intervals
      (mem_spread.2 ⟨i, hc⟩)
    rw [hcs] at h1
    have e : σ.radius i = fun s => 4 / (1 + 7 * (m : ℝ)) *
        (safeRadius σ.small.spread.intervals σ.small.spread (σ.place i s) s *
          safeRadius σ.small.spread.intervals σ.small.spread (σ.place i s) s) :=
      funext fun s => by rw [radius_eq h, sq]
    rw [e]
    exact (ExtSimplex.isSmooth_const _).mul (h1.mul h1)

/-- In positive dimensions the radii are small. -/
theorem radius_le (hm : 0 < m) {σ : NumberedSpread p K l} {i : Fin p}
    {x : ExtCurve m l × DeltaN.Cell K} (h : σ.part i = some x) (s : ExtSimplex l) :
    σ.radius i s ≤
      safeRadius σ.small.spread.intervals σ.small.spread (σ.place i s) s ^ 2 / 2 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 4 / (1 + 7 * (m : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  rw [radius_eq h]
  exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring)

/-- The disk of a contracted point. -/
def dot (σ : NumberedSpread p K l) (i : Fin p) : DiskFamily m l :=
  ⟨fun s =>
    { radius := σ.radius i s
      centre := WithLp.toLp 2 (σ.place i s)
      radius_pos := σ.radius_pos i s
      radius_add_norm_le := by
        rcases h : σ.part i with _ | x
        · simp [radius, place, h]
        · have hr := safeRadius_pos (I := σ.small.spread.intervals) (σ := σ.small.spread)
            (σ.place i s) s
          have hr' := safeRadius_le_half (I := σ.small.spread.intervals) (σ := σ.small.spread)
            (σ.place i s) s
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · rw [radius_eq h, Subsingleton.elim (WithLp.toLp 2 (σ.place i s)) 0, norm_zero]
            simp only [Nat.cast_zero]
            nlinarith
          · have h1 := radius_le hm h s
            have h2 : ‖(WithLp.toLp 2 (σ.place i s) : EuclideanSpace ℝ (Fin m))‖ ≤ 1 / 2 := by
              have e : σ.place i s = fun j => squeeze m (x.1.toFun s j) := by simp [place, h]
              rw [e]
              exact norm_squeeze_le _
            nlinarith
      radius_eq_one := fun hs => by
        rcases h : σ.part i with _ | x
        · simp [radius, h]
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · rw [radius_eq h]
            simp [TangleGeneral.DimensionOne.safeRadius, TangleGeneral.DimensionOne.crowding]
            norm_num
          · exact absurd (congrArg (fun x : EuclideanSpace ℝ (Fin m) => x ⟨0, hm⟩)
              (hs.elim (WithLp.toLp 2 fun _ => 1) 0)) one_ne_zero },
    σ.isSmooth_radius i, σ.isSmooth_place i⟩

/-- Two points which are present have different places, and positive dimension. -/
theorem place_ne {σ : NumberedSpread p K l} {i i' : Fin p} {x x' : ExtCurve m l × DeltaN.Cell K}
    (h : σ.part i = some x) (h' : σ.part i' = some x') (hne : i ≠ i') (s : ExtSimplex l) :
    σ.place i s ≠ σ.place i' s := by
  obtain ⟨c, hc, e⟩ := part_small h
  obtain ⟨c', hc', e'⟩ := part_small h'
  rw [← e, ← e']
  exact σ.small.ne i i' _ _ hc hc' hne s

/-- The radii of two points add up to at most half the square of their distance. -/
theorem radius_add_le {σ : NumberedSpread p K l} {i i' : Fin p}
    {x x' : ExtCurve m l × DeltaN.Cell K} (h : σ.part i = some x) (h' : σ.part i' = some x')
    (hne : i ≠ i') (s : ExtSimplex l) : σ.radius i s + σ.radius i' s ≤
      ‖((σ.dot i).disk s).centre - ((σ.dot i').disk s).centre‖ ^ 2 / 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => by
    subst hm
    exact place_ne h h' hne s (Subsingleton.elim _ _)
  obtain ⟨c, hc, e⟩ := part_small h
  obtain ⟨c', hc', e'⟩ := part_small h'
  have hcc : (c, x.2) ≠ (c', x'.2) := fun hcc => σ.small.ne i i' _ _ hc hc' hne s
    (congrArg (fun b : ExtCurve m l × DeltaN.Cell K => b.1.toFun s) hcc)
  have h1 := safeRadius_add_lt (I := σ.small.spread.intervals) (mem_spread.2 ⟨i, hc⟩)
    (mem_spread.2 ⟨i', hc'⟩) hcc s
  have h2 : ‖((σ.dot i).disk s).centre - ((σ.dot i').disk s).centre‖ ^ 2 =
      ∑ j, (c.toFun s j - c'.toFun s j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, e, e']
    rfl
  have h3 := radius_le hm h s
  have h4 := radius_le hm h' s
  simp only [e, e'] at h1 h2
  have hr := safeRadius_pos (I := σ.small.spread.intervals) (σ := σ.small.spread) (σ.place i s) s
  have hr' := safeRadius_pos (I := σ.small.spread.intervals) (σ := σ.small.spread)
    (σ.place i' s) s
  have h5 := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    sq_nonneg (σ.place i s j - σ.place i' s j))
  rw [h2]
  nlinarith [mul_self_le_mul_self (add_pos hr hr').le h1.le, mul_pos hr hr']

/-- The disk of a point lies between the canonical intervals at the ends of its cell. -/
theorem between_dot {σ : NumberedSpread p K l} {i : Fin p} {x : ExtCurve m l × DeltaN.Cell K}
    (h : σ.part i = some x) (s : ExtSimplex l) (j : Fin m) :
    (σ.small.spread.intervals j).b (x.2 j).castSucc s ≤
        ((σ.dot i).disk s).centre j - ((σ.dot i).disk s).radius ∧
      ((σ.dot i).disk s).centre j + ((σ.dot i).disk s).radius ≤
        (σ.small.spread.intervals j).a (x.2 j).succ s := by
  obtain ⟨c, hc, e⟩ := part_small h
  have hf := σ.small.spread.fits_intervals _ (mem_spread.2 ⟨i, hc⟩) j s
  have hw := safeRadius_lt_wall σ.small.spread.fits_intervals (mem_spread.2 ⟨i, hc⟩) j s
  have h1 := (hw (x.2 j).castSucc).2
  have h2 := (hw (x.2 j).succ).1
  rw [abs_of_pos (sub_pos.2 hf.1)] at h1
  rw [abs_of_neg (sub_neg.2 hf.2)] at h2
  have hr := safeRadius_pos (I := σ.small.spread.intervals) (σ := σ.small.spread) (σ.place i s) s
  have hr' := safeRadius_le_half (I := σ.small.spread.intervals) (σ := σ.small.spread)
    (σ.place i s) s
  have h3 := radius_le j.pos h s
  simp only [e] at h1 h2
  change _ ≤ σ.place i s j - σ.radius i s ∧ σ.place i s j + σ.radius i s ≤ _
  constructor <;> nlinarith

/-- The contracted points with their disks and the canonical intervals. -/
def toPlacement (σ : NumberedSpread p K l) : DiskPlacement m l p K where
  I := σ.small.spread.intervals
  part i := (σ.part i).map fun x => (x.2, σ.dot i)
  apart i i' y y' h h' hne s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    rw [Operad.LittleDisk.apart_iff]
    refine (radius_add_le hx hx' hne s).trans ?_
    have h1 := norm_sub_le ((σ.dot i).disk s).centre ((σ.dot i').disk s).centre
    have h2 := ((σ.dot i).disk s).radius_add_norm_le
    have h3 := ((σ.dot i').disk s).radius_add_norm_le
    have h4 := ((σ.dot i).disk s).radius_pos
    have h5 := ((σ.dot i').disk s).radius_pos
    nlinarith [norm_nonneg (((σ.dot i).disk s).centre - ((σ.dot i').disk s).centre)]
  between i y h s j := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact between_dot hx s j

/-- The contracted curves commute with pullbacks. -/
theorem spread_small_spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : NumberedSpread p K l) :
    (σ.spatial f).small.spread = σ.small.spread.spatial f := by
  rw [← spread_spatial, small, small, spatial_contract]

/-- The canonical intervals commute with pullbacks. -/
theorem intervals_spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : NumberedSpread p K l) (j : Fin m) :
    (σ.spatial f).small.spread.intervals j = (σ.small.spread.intervals j).spatial f := by
  rw [spread_small_spatial, Spread.intervals_spatial]

/-- The disks of contracted points commute with pullbacks. -/
theorem dot_spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : NumberedSpread p K l) (i : Fin p) :
    (σ.spatial f).dot i = (σ.dot i).restrict f := by
  have hp : ∀ s, (σ.spatial f).place i s = σ.place i (ExtSimplex.map f s) := fun s => by
    change ((σ.part i).map _).elim _ _ = (σ.part i).elim _ _
    rcases σ.part i with _ | x <;> rfl
  refine DiskFamily.ext (funext fun s => Operad.LittleDisk.ext ?_ (congrArg (WithLp.toLp 2) (hp s)))
  change (σ.spatial f).radius i s = σ.radius i (ExtSimplex.map f s)
  rcases h : σ.part i with _ | x
  · have h' : (σ.spatial f).part i = none := (congrArg (Option.map _) h :)
    simp [radius, h, h']
  · have h' : (σ.spatial f).part i = some (x.1.spatial f, x.2) := (congrArg (Option.map _) h :)
    rw [radius_eq h, radius_eq h', hp, funext (intervals_spatial f σ), spread_small_spatial,
      safeRadius_spatial]

/-- The disks of contracted points, as placements, commute with pullbacks. -/
theorem spatial_toPlacement (f : Fin (l' + 1) → Fin (l + 1)) (σ : NumberedSpread p K l) :
    σ.toPlacement.spatial f = (σ.spatial f).toPlacement := by
  refine DiskPlacement.ext (funext fun j => (σ.intervals_spatial f j).symm) (funext fun i => ?_)
  change ((σ.part i).map fun x => (x.2, σ.dot i)).map _ = ((σ.part i).map _).map
    fun x : ExtCurve m l' × DeltaN.Cell K => (x.2, (σ.spatial f).dot i)
  rw [dot_spatial]
  rcases σ.part i with _ | x <;> rfl

end NumberedSpread

/-! ### The centres of a placement -/

namespace DiskPlacement

/-- The centres of the disks of a placement, with their cells. -/
def centres (w : DiskPlacement m l p K) : NumberedSpread p K l where
  part i := (w.part i).map fun x => (⟨fun s => ((x.2.disk s).centre).ofLp, x.2.2.2⟩, x.1)
  ne i i' y y' h h' hne s e := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    have h1 := (Operad.LittleDisk.apart_iff _ _).1 (w.apart i i' x x' hx hx' hne s)
    rw [show (x.2.disk s).centre = (x'.2.disk s).centre from congrArg (WithLp.toLp 2) e, sub_self,
      norm_zero] at h1
    linarith [(x.2.disk s).radius_pos, (x'.2.disk s).radius_pos]
  lt i i' y y' h h' j hj s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    have h1 := (w.between i x hx s j).2
    have h2 := (w.between i' x' hx' s j).1
    have h3 := (w.I j).a_mono (x.1 j).succ (x'.1 j).castSucc (Fin.succ_le_castSucc_iff.2 hj) s
    have h4 := (w.I j).lt (x'.1 j).castSucc s
    change (x.2.disk s).centre j < (x'.2.disk s).centre j
    linarith [(x.2.disk s).radius_pos, (x'.2.disk s).radius_pos]

/-- The centres commute with pullbacks. -/
theorem centres_spatial (f : Fin (l' + 1) → Fin (l + 1)) (w : DiskPlacement m l p K) :
    (w.spatial f).centres = w.centres.spatial f := by
  refine NumberedSpread.ext (funext fun i => ?_)
  change ((w.part i).map _).map _ = ((w.part i).map _).map _
  rcases w.part i with _ | x <;> rfl

/-- The number of a disk and its centre. -/
theorem part_centres {w : DiskPlacement m l p K} {i : Fin p} {x : DeltaN.Cell K × DiskFamily m l}
    (h : w.part i = some x) : w.centres.part i =
      some (⟨fun s => ((x.2.disk s).centre).ofLp, x.2.2.2⟩, x.1) :=
  (congrArg (Option.map _) h :)

/-- A placement moved along straight lines to the contracted centres with their disks. -/
def shrink {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (w : DiskPlacement m l p K) :
    DiskPlacement m l p K where
  I j := mix τ hτ (w.I j) (w.centres.small.spread.intervals j)
  part i := (w.part i).map fun x => (x.1, DiskFamily.mix hτ x.2 (w.centres.dot i))
  apart i i' y y' h h' hne s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    have h0 := Real.smoothTransition.nonneg (τ s)
    have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (τ s))
    have hr := NumberedSpread.radius_add_le (part_centres hx) (part_centres hx') hne s
    have ha := (Operad.LittleDisk.apart_iff _ _).1 (w.apart i i' x x' hx hx' hne s)
    have hu : ‖(x.2.disk s).centre - (x'.2.disk s).centre‖ ≤ 2 := by
      have h1 := norm_sub_le (x.2.disk s).centre (x'.2.disk s).centre
      linarith [(x.2.disk s).radius_add_norm_le, (x'.2.disk s).radius_add_norm_le,
        (x.2.disk s).radius_pos, (x'.2.disk s).radius_pos]
    have hn := le_norm_mix (u := (x.2.disk s).centre - (x'.2.disk s).centre)
      (v := ((w.centres.dot i).disk s).centre - ((w.centres.dot i').disk s).centre)
      (fun j => by
        have e : ∀ {i x}, w.part i = some x → ((w.centres.dot i).disk s).centre j =
            squeeze m ((x.2.disk s).centre j) := fun h => by
          change w.centres.place _ s j = _
          simp [NumberedSpread.place, part_centres h]
        change (((w.centres.dot i).disk s).centre j - ((w.centres.dot i').disk s).centre j) ^ 2 ≤
          (((w.centres.dot i).disk s).centre j - ((w.centres.dot i').disk s).centre j) *
            ((x.2.disk s).centre j - (x'.2.disk s).centre j)
        rw [e hx, e hx']
        exact squeeze_sub_sq_le m _ _) hu h0
    rw [Operad.LittleDisk.apart_iff]
    have e : (1 - Real.smoothTransition (τ s)) • ((x.2.disk s).centre - (x'.2.disk s).centre) +
        Real.smoothTransition (τ s) •
          (((w.centres.dot i).disk s).centre - ((w.centres.dot i').disk s).centre) =
        ((DiskFamily.mix hτ x.2 (w.centres.dot i)).disk s).centre -
          ((DiskFamily.mix hτ x'.2 (w.centres.dot i')).disk s).centre := by
      change _ = ((1 - Real.smoothTransition (τ s)) • (x.2.disk s).centre +
        Real.smoothTransition (τ s) • ((w.centres.dot i).disk s).centre) -
        ((1 - Real.smoothTransition (τ s)) • (x'.2.disk s).centre +
        Real.smoothTransition (τ s) • ((w.centres.dot i').disk s).centre)
      rw [smul_sub, smul_sub]
      abel
    rw [e] at hn
    refine le_trans ?_ hn
    change ((1 - Real.smoothTransition (τ s)) * (x.2.disk s).radius +
      Real.smoothTransition (τ s) * w.centres.radius i s) +
      ((1 - Real.smoothTransition (τ s)) * (x'.2.disk s).radius +
      Real.smoothTransition (τ s) * w.centres.radius i' s) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hr h0, mul_le_mul_of_nonneg_left ha h1]
  between i y h s j := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    have h0 := Real.smoothTransition.nonneg (τ s)
    have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (τ s))
    have hw := w.between i x hx s j
    have hd := NumberedSpread.between_dot (part_centres hx) s j
    have e1 := mul_le_mul_of_nonneg_left hw.1 h1
    have e2 := mul_le_mul_of_nonneg_left hw.2 h1
    have e3 := mul_le_mul_of_nonneg_left hd.1 h0
    have e4 := mul_le_mul_of_nonneg_left hd.2 h0
    change (1 - Real.smoothTransition (τ s)) * _ + Real.smoothTransition (τ s) * _ ≤
        ((1 - Real.smoothTransition (τ s)) * (x.2.disk s).centre j +
          Real.smoothTransition (τ s) * ((w.centres.dot i).disk s).centre j) -
        ((1 - Real.smoothTransition (τ s)) * (x.2.disk s).radius +
          Real.smoothTransition (τ s) * ((w.centres.dot i).disk s).radius) ∧
      ((1 - Real.smoothTransition (τ s)) * (x.2.disk s).centre j +
          Real.smoothTransition (τ s) * ((w.centres.dot i).disk s).centre j) +
        ((1 - Real.smoothTransition (τ s)) * (x.2.disk s).radius +
          Real.smoothTransition (τ s) * ((w.centres.dot i).disk s).radius) ≤
      (1 - Real.smoothTransition (τ s)) * _ + Real.smoothTransition (τ s) * _
    constructor <;> linarith

/-- The movement commutes with pullbacks. -/
theorem spatial_shrink {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)
    (f : Fin (l' + 1) → Fin (l + 1)) (w : DiskPlacement m l p K) :
    (w.shrink hτ).spatial f = (w.spatial f).shrink (hτ.comp_map f) := by
  refine DiskPlacement.ext (funext fun j => ?_) (funext fun i => ?_)
  · change _ = mix _ (hτ.comp_map f) ((w.I j).spatial f)
      ((w.spatial f).centres.small.spread.intervals j)
    rw [centres_spatial, NumberedSpread.intervals_spatial]
    rfl
  · change ((w.part i).map fun x => (x.1, DiskFamily.mix hτ x.2 (w.centres.dot i))).map _ =
      ((w.part i).map _).map fun x : DeltaN.Cell K × DiskFamily m l' =>
        (x.1, DiskFamily.mix (hτ.comp_map f) x.2 ((w.spatial f).centres.dot i))
    rw [centres_spatial, NumberedSpread.dot_spatial]
    rcases w.part i with _ | x <;> rfl

/-- The movement begins with the placement. -/
theorem shrink_zero (w : DiskPlacement m l p K) : w.shrink (ExtSimplex.isSmooth_const 0) = w := by
  refine DiskPlacement.ext (funext fun j => mix_zero _ _) (funext fun i => ?_)
  change (w.part i).map _ = w.part i
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · exact congrArg (fun z => some (c, z)) (DiskFamily.mix_zero d _)

/-- The movement ends with the contracted centres and their disks. -/
theorem shrink_one (w : DiskPlacement m l p K) :
    w.shrink (ExtSimplex.isSmooth_const 1) = w.centres.toPlacement := by
  refine DiskPlacement.ext (funext fun j => mix_one _ _) (funext fun i => ?_)
  change (w.part i).map (fun x => (x.1, DiskFamily.mix _ x.2 (w.centres.dot i))) =
    ((w.part i).map _).map fun x : ExtCurve m l × DeltaN.Cell K => (x.2, w.centres.dot i)
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · exact congrArg (fun z => some (c, z)) (DiskFamily.mix_one d _)

/-- The centres of the disks of contracted points are these. -/
theorem centres_toPlacement (σ : NumberedSpread p K l) : σ.toPlacement.centres = σ.small := by
  refine NumberedSpread.ext (funext fun i => ?_)
  change ((σ.part i).map fun x => (x.2, σ.dot i)).map _ = (σ.part i).map _
  rcases h : σ.part i with _ | x
  · rfl
  · refine congrArg (fun z => some (z, x.2)) (ExtCurve.ext (funext fun s => ?_))
    obtain ⟨c, hc, e⟩ := NumberedSpread.part_small h
    have e' : some (contractCurve (ExtSimplex.isSmooth_const 1) x.1, x.2) = some (c, x.2) :=
      (congrArg (Option.map _) h.symm :).trans hc
    exact (congrFun e s).symm.trans
      (congrArg (fun z : ExtCurve m l × DeltaN.Cell K => z.1.toFun s) (Option.some.inj e')).symm

end DiskPlacement

end HigherTangle
