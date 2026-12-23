/-
Maps out of the polygon surface from maps of the disc that respect the gluing, and the winding of
such circle-valued maps along loops.
-/
import Canon.Skein.Surfaces
import Canon.Lemmas.Surface.PolygonHausdorff
import Canon.Lemmas.Surface.PolygonAngle
import Canon.Lemmas.Surface.PolygonIntersection.Tents
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.LocalAtTarget

/-!
# Functions on the glued polygon

A function of the closed disc that takes equal values at glued points is continuous on the polygon
surface wherever it is continuous on the preimage, also with a parameter.  The tents of the side
pairs, extended linearly along the radii, give `2 g` circle-valued maps of the surface.
-/

open Set Topology Complex Real
open Canon.Skein (Disc polygonCode polygonEdgeCode)

noncomputable section

namespace Surface.PolygonIntersection

/-- The glued polygon. -/
abbrev Space (g : ℕ) : Type := Quotient (Setoid.ker (polygonCode g))

instance (g : ℕ) : T2Space (Space g) := inferInstanceAs (T2Space (Canon.Skein.ClosedSurface g))

variable {g : ℕ}

/-- A point of the disc over a point of the surface, as a complex number. -/
def lift (x : Space g) : ℂ := (Quotient.out x : Disc).1

theorem norm_lift_le (x : Space g) : ‖lift x‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (Quotient.out x : Disc).2

theorem isProperMap_mk (g : ℕ) :
    IsProperMap (Quotient.mk _ : Disc → Space g) :=
  Continuous.isProperMap continuous_quotient_mk'

/-- A function of a parameter and a point of the disc that respects the gluing over the points
under consideration is continuous in the point of the surface. -/
theorem continuous_comp_lift {P T Y : Type*} [TopologicalSpace P] [TopologicalSpace T]
    [TopologicalSpace Y] {γ : T → Space g} (hγ : Continuous γ) (S : Set (Space g))
    (hS : ∀ t, γ t ∈ S) {G : P × ℂ → Y}
    (hG : Continuous fun p : {p : P × Disc // Quotient.mk _ p.2 ∈ S} =>
      G (p.1.1, (p.1.2 : ℂ)))
    (hcompat : ∀ (a : P) (z z' : Disc), Quotient.mk (Setoid.ker (polygonCode g)) z ∈ S →
      Quotient.mk (Setoid.ker (polygonCode g)) z = Quotient.mk _ z' → G (a, z) = G (a, z')) :
    Continuous fun p : P × T => G (p.1, lift (γ p.2)) := by
  let q : P × Disc → P × Space g := Prod.map id (Quotient.mk _)
  have hq : Continuous q := continuous_id.prodMap continuous_quotient_mk'
  let A : Set (P × Space g) := Prod.snd ⁻¹' S
  have hclosed : IsClosedMap (A.restrictPreimage q) :=
    (isProperMap_id.prodMap (isProperMap_mk g)).isClosedMap.restrictPreimage _
  have hsurj : Function.Surjective (A.restrictPreimage q) := fun ⟨⟨a, x⟩, hx⟩ => by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    exact ⟨⟨(a, z), hx⟩, rfl⟩
  have hquot : IsQuotientMap (A.restrictPreimage q) :=
    hclosed.isQuotientMap (hq.restrictPreimage) hsurj
  have hF : Continuous fun p : A => G (p.1.1, lift p.1.2) := by
    rw [hquot.continuous_iff]
    refine hG.congr fun p => ?_
    exact hcompat _ _ _ p.2 (Quotient.out_eq _).symm
  exact hF.comp (Continuous.subtype_mk (continuous_id.prodMap hγ) fun p => hS p.2)

/-- The parameter in `[0, 4 g)` of the direction of a point. -/
def param (g : ℕ) (z : ℂ) : ℝ := 4 * g * Int.fract (arg z / (2 * π))

theorem param_nonneg (g : ℕ) (z : ℂ) : 0 ≤ param g z :=
  mul_nonneg (by positivity) (Int.fract_nonneg _)

theorem param_lt (hg : 0 < g) (z : ℂ) : param g z < 4 * g :=
  mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)

theorem param_injOn (hg : 0 < g) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : param g z = param g w) : z = w := by
  have hg' : (0 : ℝ) < 4 * g := by positivity
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 (mul_left_cancel₀ hg'.ne' h)
  refine ext_norm_arg (hz.trans hw.symm) ?_
  have hpi := Real.pi_pos
  have e : arg z - arg w = m * (2 * π) := by rw [← hm]; field_simp
  have hlo : (-1 : ℝ) < m := by nlinarith [neg_pi_lt_arg z, arg_le_pi w]
  have hhi : (m : ℝ) < 1 := by nlinarith [neg_pi_lt_arg w, arg_le_pi z]
  have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
  have hhi' : m < 1 := by exact_mod_cast hhi
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, zero_mul] at e
  linarith

/-- The boundary code through the parameter. -/
theorem polygonEdgeCode_eq (g : ℕ) (z : ℂ) : polygonEdgeCode g z =
    if Int.fract (param g z) = 0 then none else
      some (⌊param g z⌋₊ / 4, ⌊param g z⌋₊ % 2 == 1,
        if ⌊param g z⌋₊ % 4 < 2 then Int.fract (param g z) else 1 - Int.fract (param g z)) := by
  simp only [Canon.Skein.polygonEdgeCode, param]
  split_ifs <;> simp_all

/-- Glued points are equal, or lie on the circle at glued parameters. -/
theorem glued_of_mk_eq {z z' : Disc}
    (h : (Quotient.mk _ z : Space g) = Quotient.mk _ z') :
    z = z' ∨ (‖(z : ℂ)‖ = 1 ∧ ‖(z' : ℂ)‖ = 1 ∧ Glued g (param g z) (param g z')) := by
  have h' := Quotient.exact h
  change polygonCode g z = polygonCode g z' at h'
  have hn : ∀ w : Disc, ¬‖(w : ℂ)‖ < 1 → ‖(w : ℂ)‖ = 1 := fun w hw =>
    le_antisymm (mem_closedBall_zero_iff.1 w.2) (not_lt.1 hw)
  unfold Canon.Skein.polygonCode at h'
  by_cases hz : ‖(z : ℂ)‖ < 1 <;> by_cases hz' : ‖(z' : ℂ)‖ < 1 <;>
    simp only [hz, hz', if_true, if_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h'
  · exact Or.inl (Subtype.ext h')
  refine Or.inr ⟨hn z hz, hn z' hz', ?_⟩
  rw [polygonEdgeCode_eq, polygonEdgeCode_eq] at h'
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact Or.inl (by simp [param])
  have e : ∀ w : ℂ, (⌊param g w⌋₊ : ℝ) + Int.fract (param g w) = param g w := fun w => by
    rw [natCast_floor_eq_intCast_floor (param_nonneg g w), Int.floor_add_fract]
  have hk : ∀ w : ℂ, ⌊param g w⌋₊ < 4 * g := fun w =>
    (Nat.floor_lt (param_nonneg g w)).2 (by exact_mod_cast param_lt hg w)
  by_cases hs : Int.fract (param g (z : ℂ)) = 0
  · rw [if_pos hs] at h'
    by_cases hs' : Int.fract (param g (z' : ℂ)) = 0
    · exact Or.inr (Or.inl ⟨_, _, by rw [← e (z : ℂ), hs, add_zero],
        by rw [← e (z' : ℂ), hs', add_zero]⟩)
    · simp [hs'] at h'
  · by_cases hs' : Int.fract (param g (z' : ℂ)) = 0
    · simp [hs, hs'] at h'
    simp only [hs, hs', if_false, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    set k := ⌊param g (z : ℂ)⌋₊ with hkd
    set k' := ⌊param g (z' : ℂ)⌋₊ with hkd'
    have hp : k % 2 = k' % 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one k' with hb | hb <;> simp_all
    have f0 := Int.fract_lt_one (param g (z : ℂ))
    have f1 := Int.fract_lt_one (param g (z' : ℂ))
    have p0 := (Int.fract_nonneg (param g (z : ℂ))).lt_of_ne' hs
    have p1 := (Int.fract_nonneg (param g (z' : ℂ))).lt_of_ne' hs'
    have ez := e (z : ℂ)
    have ez' := e (z' : ℂ)
    rw [← hkd] at ez
    rw [← hkd'] at ez'
    by_cases c : k % 4 < 2 <;> by_cases c' : k' % 4 < 2 <;>
      simp only [c, c', if_true, if_false] at h3
    · have ek : k = k' := by omega
      exact Or.inl (by rw [← ez, ← ez', ek, h3])
    · have ek : (k' : ℝ) = k + 2 := by exact_mod_cast (by omega : k' = k + 2)
      exact Or.inr (Or.inr ⟨k, hk _, c, _, p0, f0,
        Or.inl ⟨ez.symm, by rw [← ez']; linarith⟩⟩)
    · have ek : (k : ℝ) = k' + 2 := by exact_mod_cast (by omega : k = k' + 2)
      exact Or.inr (Or.inr ⟨k', hk _, c', _, p1, f1,
        Or.inr ⟨ez'.symm, by rw [← ez]; linarith⟩⟩)
    · have ek : k = k' := by omega
      refine Or.inl ?_
      rw [← ez, ← ez', ek]
      linarith

/-- The tent of `k`, extended linearly along the radii. -/
def coord (g k : ℕ) (z : ℂ) : ℝ := ‖z‖ * tent k (param g z)

theorem coord_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    coord g k z = tent k (param g z) := by rw [coord, hz, one_mul]

theorem continuous_coord {k : ℕ} (hk : k + 3 ≤ 4 * g) : Continuous (coord g k) := by
  have hk' : (k : ℝ) + 3 ≤ 4 * g := by exact_mod_cast hk
  let P : ℝ → ℝ := fun x => tent k (4 * g * Int.fract x)
  have hP : Continuous P := by
    refine ContinuousOn.comp_fract'' (f := fun u : ℝ => tent k (4 * g * u))
      ((continuous_tent k).comp (continuous_const.mul continuous_id)).continuousOn ?_
    rw [mul_zero, mul_one, tent_eq_zero_of_le (Nat.cast_nonneg k), tent_eq_zero_of_ge hk']
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : coord g k 0 = 0 := by simp [coord]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun w => ?_) (tendsto_norm_zero (E := ℂ))
    rw [coord, norm_mul, norm_norm]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · by_cases hs : z ∈ slitPlane
    · exact continuous_norm.continuousAt.mul
        (hP.continuousAt.comp ((continuousAt_arg hs).div_const (2 * π)))
    · have hs' : -z ∈ slitPlane := by
        rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
        rw [mem_slitPlane_iff, neg_re, neg_im]
        left
        rcases hs.1.lt_or_eq with h | h
        · linarith
        · exact absurd (Complex.ext h hs.2) hz
      have hev : coord g k =ᶠ[𝓝 z] fun w => ‖w‖ * P ((arg (-w) + π) / (2 * π)) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        have h1 := arg_neg_coe_angle hw
        rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h1
        obtain ⟨m, hm⟩ := h1
        have e : (arg (-w) + π) / (2 * π) = arg w / (2 * π) + ((m + 1 : ℤ) : ℝ) := by
          push_cast
          field_simp
          linarith
        simp only [coord, param, P]
        rw [e, Int.fract_add_intCast]
      have hc : ContinuousAt (fun w : ℂ => (arg (-w) + π) / (2 * π)) z :=
        (((continuousAt_arg hs').comp continuous_neg.continuousAt).add
          continuousAt_const).div_const _
      exact (continuous_norm.continuousAt.mul (hP.continuousAt.comp hc)).congr hev.symm

/-- At glued points the coordinates differ by whole numbers. -/
theorem exists_int_coord_sub {k : ℕ} (hk : k % 4 < 2) {z z' : Disc}
    (h : (Quotient.mk _ z : Space g) = Quotient.mk _ z') :
    ∃ d : ℤ, coord g k (z : ℂ) - coord g k (z' : ℂ) = d := by
  obtain rfl | ⟨hz, hz', hglue⟩ := glued_of_mk_eq h
  · exact ⟨0, by simp⟩
  · rw [coord_of_norm_eq_one hz, coord_of_norm_eq_one hz']
    exact hglue.exists_int_tent_sub hk

open Classical in
/-- The circle-valued map of the side pair of `k`; constant if `k` is none. -/
def collapse (g k : ℕ) : C(Space g, Circle) :=
  if h : k % 4 < 2 ∧ k + 3 ≤ 4 * g then
    { toFun := fun x => Circle.exp (2 * π * coord g k (lift x))
      continuous_toFun := by
        have := continuous_comp_lift (g := g) (P := Unit) continuous_id Set.univ
          (fun _ => mem_univ _) (G := fun p => Circle.exp (2 * π * coord g k p.2))
          (Circle.exp.continuous.comp (continuous_const.mul ((continuous_coord h.2).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))
          (fun _ z z' _ hzz => by
            obtain ⟨d, hd⟩ := exists_int_coord_sub h.1 hzz
            exact Circle.exp_eq_exp.2 ⟨d, by linear_combination 2 * π * hd⟩)
        exact this.comp (Continuous.prodMk_right ()) }
  else ContinuousMap.const _ 1

theorem collapse_apply {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) (x : Space g) :
    collapse g k x = Circle.exp (2 * π * coord g k (lift x)) := by
  rw [collapse, dif_pos ⟨hk, hk'⟩]
  rfl

/-- The number of turns of the loop `γ` through the side pair of `k`. -/
def winding (γ : C(Circle, Space g)) (k : ℕ) : ℤ := Circle.degree ((collapse g k).comp γ)

end Surface.PolygonIntersection
