/-
The rational fan: the cone over the rational points of a line.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.UnitInterval

/-!
# The rational fan

The rational fan is the union of the straight segments of the plane that join the apex `(0, 1)`
to the rational points `(q, 0)` of the horizontal axis.  It is star-shaped about its apex, hence
path-connected.  Below the height `1 / 2` its ribs are separated from one another: the slope
`p.1 / (1 - p.2)` of the rib through a point `p` is a continuous function with rational values,
so it is constant along every path, and a path that stays below that height cannot leave its rib.
-/

namespace Topology

open Set

/-- A continuous real function on a preconnected space all of whose values are rational is
constant: between two distinct real numbers there is an irrational one. -/
theorem eq_of_continuous_of_forall_mem_range_ratCast {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (hq : ∀ x, f x ∈ range ((↑) : ℚ → ℝ)) (x y : X) : f x = f y := by
  have hpre : IsPreconnected (range f) := isPreconnected_range hf
  by_contra hne
  wlog hlt : f x < f y generalizing x y
  · exact this y x (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨r, hr, hxr, hry⟩ := exists_irrational_btwn hlt
  have hmem : r ∈ range f :=
    hpre.Icc_subset (mem_range_self x) (mem_range_self y) ⟨hxr.le, hry.le⟩
  obtain ⟨z, rfl⟩ := hmem
  exact hr (hq z)

/-- The rational fan is star-shaped about its apex `(0, 1)`. -/
theorem starConvex_rationalFan :
    StarConvex ℝ ((0 : ℝ), (1 : ℝ))
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)} := by
  rintro p ⟨h0, h1, q, hq⟩ a b ha hb hab
  have ha' : a = 1 - b := by linarith
  subst ha'
  refine ⟨?_, ?_, q, ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    positivity
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    nlinarith
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      mul_zero, zero_add, mul_one]
    rw [hq]
    ring

/-- The rational fan is path-connected. -/
theorem isPathConnected_rationalFan :
    IsPathConnected {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)} :=
  starConvex_rationalFan.isPathConnected ⟨zero_le_one, le_rfl, 0, by simp⟩

/-- In the rational fan, a path that stays strictly below the height `1` joins only points of
one rib: along it the slope `p.1 / (1 - p.2)` of the rib is constant. -/
theorem slope_eq_of_joinedIn_rationalFan
    {V : Set {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)}}
    (hV : ∀ p ∈ V, (p : ℝ × ℝ).2 < 1)
    {x y : {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * (1 - p.2)}}
    (h : JoinedIn V x y) :
    (x : ℝ × ℝ).1 / (1 - (x : ℝ × ℝ).2) = (y : ℝ × ℝ).1 / (1 - (y : ℝ × ℝ).2) := by
  obtain ⟨γ, hγ⟩ := h
  have hcont : Continuous fun t : unitInterval =>
      ((γ t : ℝ × ℝ)).1 / (1 - ((γ t : ℝ × ℝ)).2) := by
    have h1 : Continuous fun t : unitInterval => (γ t : ℝ × ℝ) :=
      continuous_subtype_val.comp γ.continuous
    refine (continuous_fst.comp h1).div (continuous_const.sub (continuous_snd.comp h1)) ?_
    intro t
    have := hV _ (hγ t)
    exact (sub_pos.mpr this).ne'
  have hrat : ∀ t : unitInterval,
      ((γ t : ℝ × ℝ)).1 / (1 - ((γ t : ℝ × ℝ)).2) ∈ range ((↑) : ℚ → ℝ) := by
    intro t
    obtain ⟨-, -, q, hq⟩ := (γ t).2
    have hne : (1 : ℝ) - ((γ t : ℝ × ℝ)).2 ≠ 0 := (sub_pos.mpr (hV _ (hγ t))).ne'
    exact ⟨q, by rw [hq, mul_div_assoc, div_self hne, mul_one]⟩
  have := eq_of_continuous_of_forall_mem_range_ratCast hcont hrat 0 1
  simpa using this

end Topology
