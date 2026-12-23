/-
A loop that is homotopic to a constant loop extends over the closed disc.
-/
import Canon.Lemmas.Surface.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Null-homotopic loops bound singular discs

The closed unit disc of `ℂ` is the quotient of the square `[0, 1] × [0, 1]` by the polar map
`(s, t) ↦ (1 - s) exp (2 π i t)`.  Hence a homotopy, relative to the end points, from a loop `p`
to the constant loop descends to a continuous map of the disc whose restriction to the boundary
circle is the loop:

* `Manifold3.DiscHomotopy.polar`: the polar map, a quotient map
  (`Manifold3.DiscHomotopy.isQuotientMap_polar`);
* `Path.Homotopic.exists_closedBall_extension`: the extension over the disc.

The same holds for two paths with common end points: they are homotopic relative to the end
points exactly when they bound a singular disc, that is, when some continuous map of the closed
disc restricts to the first path on the upper half `Manifold3.DiscHomotopy.upperArc` of the unit
circle and to the second on the lower half `Manifold3.DiscHomotopy.lowerArc`:

* `Path.homotopic_of_closedBall_bigon` and `Path.Homotopic.exists_closedBall_bigon`.
-/

open Topology unitInterval

namespace Manifold3

namespace DiscHomotopy

/-- The polar map `(s, t) ↦ (1 - s) exp (2 π i t)` from the square onto the closed unit disc. -/
noncomputable def polar : C(I × I, Metric.closedBall (0 : ℂ) 1) where
  toFun p := ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * p.2) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [p.1.2.2])]
    linarith [p.1.2.1]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem polar_coe (p : I × I) :
    (polar p : ℂ) = ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * p.2) : ℂ) := rfl

theorem norm_polar (p : I × I) : ‖(polar p : ℂ)‖ = 1 - (p.1 : ℝ) := by
  rw [polar_coe, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [p.1.2.2])]

/-- Every point of the unit circle is `exp (2 π t)` for some `t` in the unit interval. -/
theorem exists_unitInterval_exp_eq (u : Circle) : ∃ t : I, Circle.exp (2 * Real.pi * t) = u := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [Circle.exp_eq_exp]
  refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
  change 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) = _
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The polar map is surjective. -/
theorem surjective_polar : Function.Surjective polar := by
  intro z
  by_cases hz : (z : ℂ) = 0
  · refine ⟨(1, 0), Subtype.ext ?_⟩
    rw [polar_coe, hz]
    simp
  · have hn : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz
    have hn1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    let u : Circle := ⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne'])⟩
    obtain ⟨t, ht⟩ := exists_unitInterval_exp_eq u
    refine ⟨(⟨1 - ‖(z : ℂ)‖, by linarith, by linarith⟩, t), Subtype.ext ?_⟩
    rw [polar_coe, ht]
    change ((1 - (1 - ‖(z : ℂ)‖) : ℝ) : ℂ) * ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)) = z
    have hne : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [sub_sub_cancel]
    field_simp

/-- The polar map is a quotient map. -/
theorem isQuotientMap_polar : IsQuotientMap polar :=
  (polar.continuous.isClosedMap).isQuotientMap polar.continuous surjective_polar

/-- Two points of the square have the same image under the polar map only if they are equal,
or both lie on the side `s = 1`, or they are `(s, 0)` and `(s, 1)` in some order. -/
theorem polar_eq_polar {p q : I × I} (h : polar p = polar q) :
    p.1 = q.1 ∧ (p.1 = 1 ∨ p.2 = q.2 ∨ (p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0)) := by
  have hs : (p.1 : ℝ) = q.1 := by
    have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
    simp only [norm_polar] at this
    linarith
  refine ⟨Subtype.ext hs, ?_⟩
  by_cases h1 : p.1 = 1
  · exact Or.inl h1
  · right
    have hne : ((1 - (p.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (p.1 : ℝ) ≠ 1 := fun h' => h1 (Subtype.ext h')
      have h2 : (1 - (p.1 : ℝ)) ≠ 0 := sub_ne_zero.2 (Ne.symm this)
      exact_mod_cast h2
    have hc : (polar p : ℂ) = polar q := congrArg Subtype.val h
    rw [polar_coe, polar_coe, ← hs] at hc
    have he : Circle.exp (2 * Real.pi * p.2) = Circle.exp (2 * Real.pi * q.2) := by
      apply Circle.ext
      exact mul_left_cancel₀ hne hc
    rw [Circle.exp_eq_exp] at he
    obtain ⟨m, hm⟩ := he
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hm' : (p.2 : ℝ) = q.2 + m := by
      have : 2 * Real.pi * (p.2 : ℝ) = 2 * Real.pi * ((q.2 : ℝ) + m) := by rw [hm]; ring
      exact mul_left_cancel₀ hpi.ne' this
    have hp0 := p.2.2.1
    have hp1 := p.2.2.2
    have hq0 := q.2.2.1
    have hq1 := q.2.2.2
    have hmle : (m : ℝ) ≤ 1 := by linarith
    have hmge : (-1 : ℝ) ≤ m := by linarith
    have hmle' : m ≤ 1 := by exact_mod_cast hmle
    have hmge' : -1 ≤ m := by exact_mod_cast hmge
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      have h3 : (p.2 : ℝ) = q.2 - 1 := by rw [hm']; push_cast; ring
      exact ⟨Subtype.ext (by change (p.2 : ℝ) = 0; linarith),
        Subtype.ext (by change (q.2 : ℝ) = 1; linarith)⟩
    · left
      exact Subtype.ext (by rw [hm']; simp)
    · right; right
      have h3 : (p.2 : ℝ) = q.2 + 1 := by rw [hm']; push_cast; ring
      exact ⟨Subtype.ext (by change (p.2 : ℝ) = 1; linarith),
        Subtype.ext (by change (q.2 : ℝ) = 0; linarith)⟩

end DiscHomotopy

end Manifold3

/-- A loop `p` that is homotopic, relative to its end points, to the constant loop extends over
the closed unit disc: there is a continuous map `g` of the disc with
`g (exp (2 π i t)) = p t` for all `t`. -/
theorem Path.Homotopic.exists_closedBall_extension {X : Type*} [TopologicalSpace X] {x : X}
    {p : Path x x} (h : p.Homotopic (Path.refl x)) :
    ∃ g : C(Metric.closedBall (0 : ℂ) 1, X), ∀ t : I,
      g ⟨(Circle.exp (2 * Real.pi * t) : ℂ),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ = p t := by
  obtain ⟨H⟩ := h
  have hH0 : ∀ t, H (0, t) = p t := fun t => by simp
  have hH1 : ∀ t, H (1, t) = x := fun t => by simp
  have hHs0 : ∀ s, H (s, 0) = x := fun s => H.source s
  have hHs1 : ∀ s, H (s, 1) = x := fun s => H.target s
  have hfac : Function.FactorsThrough (⟨H, H.continuous⟩ : C(I × I, X))
      Manifold3.DiscHomotopy.polar := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hpq
    obtain ⟨h1, h2⟩ := Manifold3.DiscHomotopy.polar_eq_polar hpq
    simp only at h1 h2
    subst h1
    change H (s, t) = H (s, t')
    rcases h2 with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hH1, hH1]
    · rfl
    · rw [hHs0, hHs1]
    · rw [hHs1, hHs0]
  refine ⟨Manifold3.DiscHomotopy.isQuotientMap_polar.lift ⟨H, H.continuous⟩ hfac, fun t => ?_⟩
  have hpt : Manifold3.DiscHomotopy.polar (0, t) =
      ⟨(Circle.exp (2 * Real.pi * t) : ℂ),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ := by
    apply Subtype.ext
    rw [Manifold3.DiscHomotopy.polar_coe]
    simp
  rw [← hpt]
  have := congrArg (fun f : C(I × I, X) => f (0, t))
    (Manifold3.DiscHomotopy.isQuotientMap_polar.lift_comp ⟨H, H.continuous⟩ hfac)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
  rw [this, hH0]

namespace Manifold3

namespace DiscHomotopy

/-- Half a turn around the circle ends at `-1`. -/
theorem exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  simp

/-- The upper half `t ↦ exp (π i t)` of the unit circle, from `1` to `-1`, as a path of the closed
unit disc. -/
noncomputable def upperArc : Path (Circle.toClosedBall 1) (Circle.toClosedBall (-1)) where
  toFun t := Circle.toClosedBall (Circle.exp (Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [exp_pi]

/-- The lower half `t ↦ exp (-π i t)` of the unit circle, from `1` to `-1`, as a path of the
closed unit disc. -/
noncomputable def lowerArc : Path (Circle.toClosedBall 1) (Circle.toClosedBall (-1)) where
  toFun t := Circle.toClosedBall (Circle.exp (-(Real.pi * t)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [exp_pi]

theorem upperArc_apply (t : I) :
    upperArc t = Circle.toClosedBall (Circle.exp (Real.pi * t)) := rfl

theorem lowerArc_apply (t : I) :
    lowerArc t = Circle.toClosedBall (Circle.exp (-(Real.pi * t))) := rfl

/-- The two halves of the unit circle are homotopic, with fixed end points, in the disc. -/
theorem homotopic_upperArc_lowerArc : upperArc.Homotopic lowerArc :=
  have := Circle.contractibleSpace_closedBall
  SimplyConnectedSpace.paths_homotopic _ _

end DiscHomotopy

end Manifold3

/-- Two paths that restrict a continuous map of the closed disc to the upper and to the lower
half of the unit circle are homotopic relative to their end points. -/
theorem Path.homotopic_of_closedBall_bigon {X : Type*} [TopologicalSpace X] {x y : X}
    (p q : Path x y) (g : C(Metric.closedBall (0 : ℂ) 1, X))
    (hp : ∀ t, g (Manifold3.DiscHomotopy.upperArc t) = p t)
    (hq : ∀ t, g (Manifold3.DiscHomotopy.lowerArc t) = q t) : p.Homotopic q := by
  have hx : x = g (Circle.toClosedBall 1) := by
    rw [← p.source, ← hp 0, Path.source]
  have hy : y = g (Circle.toClosedBall (-1)) := by
    rw [← p.target, ← hp 1, Path.target]
  have e1 : p = (Manifold3.DiscHomotopy.upperArc.map g.continuous).cast hx hy :=
    Path.ext (funext fun t => (hp t).symm)
  have e2 : q = (Manifold3.DiscHomotopy.lowerArc.map g.continuous).cast hx hy :=
    Path.ext (funext fun t => (hq t).symm)
  rw [e1, e2]
  obtain ⟨F⟩ := Manifold3.DiscHomotopy.homotopic_upperArc_lowerArc.map g
  exact ⟨F.cast rfl rfl⟩

/-- Two paths that are homotopic relative to their end points bound a singular disc: there is a
continuous map of the closed disc that restricts to the first path on the upper half of the unit
circle and to the second on the lower half. -/
theorem Path.Homotopic.exists_closedBall_bigon {X : Type*} [TopologicalSpace X] {x y : X}
    {p q : Path x y} (h : p.Homotopic q) :
    ∃ g : C(Metric.closedBall (0 : ℂ) 1, X),
      (∀ t, g (Manifold3.DiscHomotopy.upperArc t) = p t) ∧
        ∀ t, g (Manifold3.DiscHomotopy.lowerArc t) = q t := by
  have h1 : (p.trans q.symm).Homotopic (q.trans q.symm) := h.hcomp (Path.Homotopic.refl _)
  have h2 : (q.trans q.symm).Homotopic (Path.refl x) := ⟨(Path.Homotopy.reflTransSymm q).symm⟩
  obtain ⟨g, hg⟩ := (h1.trans h2).exists_closedBall_extension
  refine ⟨g, fun t => ?_, fun t => ?_⟩
  · have ht : ((t : ℝ) / 2) ∈ I := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have e := hg ⟨(t : ℝ) / 2, ht⟩
    have e' : Manifold3.DiscHomotopy.upperArc t =
        ⟨(Circle.exp (2 * Real.pi * ((⟨(t : ℝ) / 2, ht⟩ : I) : ℝ)) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ := by
      apply Subtype.ext
      change ((Circle.exp (Real.pi * t) : Circle) : ℂ) = _
      congr 2
      change Real.pi * (t : ℝ) = 2 * Real.pi * ((t : ℝ) / 2)
      ring
    rw [e', e, Path.trans_apply]
    have hle : ((⟨(t : ℝ) / 2, ht⟩ : I) : ℝ) ≤ 1 / 2 := by
      change (t : ℝ) / 2 ≤ 1 / 2
      linarith [t.2.2]
    rw [dif_pos hle]
    congr 1
    apply Subtype.ext
    change 2 * ((t : ℝ) / 2) = t
    ring
  · have ht : (1 - (t : ℝ) / 2) ∈ I := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    have e := hg ⟨1 - (t : ℝ) / 2, ht⟩
    have e' : Manifold3.DiscHomotopy.lowerArc t =
        ⟨(Circle.exp (2 * Real.pi * ((⟨1 - (t : ℝ) / 2, ht⟩ : I) : ℝ)) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ := by
      have hexp : Circle.exp (-(Real.pi * t)) =
          Circle.exp (2 * Real.pi * ((⟨1 - (t : ℝ) / 2, ht⟩ : I) : ℝ)) := by
        rw [Circle.exp_eq_exp]
        refine ⟨-1, ?_⟩
        change -(Real.pi * (t : ℝ)) =
          2 * Real.pi * (1 - (t : ℝ) / 2) + ((-1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring
      apply Subtype.ext
      change ((Circle.exp (-(Real.pi * t)) : Circle) : ℂ) = _
      rw [hexp]
    rw [e', e, Path.trans_apply]
    by_cases hle : ((⟨1 - (t : ℝ) / 2, ht⟩ : I) : ℝ) ≤ 1 / 2
    · have ht1 : t = 1 := by
        apply Subtype.ext
        have h3 : 1 - (t : ℝ) / 2 ≤ 1 / 2 := hle
        have h4 := t.2.2
        change (t : ℝ) = 1
        linarith
      rw [dif_pos hle]
      subst ht1
      have e3 : (⟨2 * ((⟨1 - ((1 : I) : ℝ) / 2, ht⟩ : I) : ℝ),
          (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨ht.1, hle⟩⟩ : I) = 1 := by
        apply Subtype.ext
        change 2 * (1 - ((1 : I) : ℝ) / 2) = 1
        norm_num
      rw [e3, Path.target, Path.target]
    · rw [dif_neg hle, Path.symm_apply]
      change q (σ _) = q t
      congr 1
      apply Subtype.ext
      change 1 - (2 * (1 - (t : ℝ) / 2) - 1) = t
      ring
