/-
Embedded discs in the plane whose boundary is a round circle.
-/
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# Discs bounded by a round circle

A continuous injective map of the closed unit disc into the plane whose boundary circle goes
onto a round circle has the round closed disc as its image
(`Surface.Disc.range_eq_closedBall`).  The proof uses the direction map
`z ↦ (z - p) / ‖z - p‖` towards the circle: along the boundary of the disc it is not
null-homotopic when `p` lies inside the round circle, while it is null-homotopic as soon as the
disc misses `p`.
-/

open Topology Metric

namespace Surface.Disc

/-- The direction `v / ‖v‖` of a nonzero complex number, as a point of the circle. -/
noncomputable def direction (v : {v : ℂ // v ≠ 0}) : Circle :=
  ⟨(v : ℂ) / ‖(v : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 v.2)])⟩

/-- The direction of a nonzero complex number depends continuously on it. -/
theorem continuous_direction : Continuous direction := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.div continuous_subtype_val
    (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
    (fun v => by simpa using v.2)

/-- The coordinate of the direction of `v` is `v / ‖v‖`. -/
theorem coe_direction (v : {v : ℂ // v ≠ 0}) : (direction v : ℂ) = (v : ℂ) / ‖(v : ℂ)‖ := rfl

variable {Y : Type*} [TopologicalSpace Y]

/-- For a continuous map `g` to the plane that misses the point `p`, the map
`y ↦ (g y - p) / ‖g y - p‖` to the circle: the direction in which `g y` is seen from `p`. -/
noncomputable def directionFrom (p : ℂ) (g : C(Y, ℂ)) (hp : ∀ y, g y ≠ p) : C(Y, Circle) where
  toFun y := direction ⟨g y - p, sub_ne_zero.2 (hp y)⟩
  continuous_toFun := continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _)

/-- The coordinate of the direction in which `g y` is seen from `p`. -/
theorem coe_directionFrom (p : ℂ) (g : C(Y, ℂ)) (hp : ∀ y, g y ≠ p) (y : Y) :
    (directionFrom p g hp y : ℂ) = (g y - p) / ‖g y - p‖ := rfl

/-- If a loop in the plane extends to a continuous map of the closed unit disc that misses the
point `p`, then the direction of the loop seen from `p` is a null-homotopic map of the circle. -/
theorem nullhomotopic_directionFrom_of_extends (p : ℂ) (f : C(closedBall (0 : ℂ) 1, ℂ))
    (hp : ∀ z, f z ≠ p) :
    (directionFrom p (f.comp Circle.toClosedBall) fun _ => hp _).Nullhomotopic :=
  Circle.nullhomotopic_of_extends_closedBall (directionFrom p f hp)

/-- Moving the point of view along a segment that the map `g` misses does not change the
homotopy class of the direction map. -/
theorem homotopic_directionFrom (g : C(Y, ℂ)) (p q : ℂ)
    (h : ∀ (s : unitInterval) (y : Y), g y ≠ p + (s : ℝ) * (q - p)) :
    (directionFrom p g fun y => by simpa using h 0 y).Homotopic
      (directionFrom q g fun y => by simpa using h 1 y) := by
  refine ⟨⟨⟨fun sy => direction ⟨g sy.2 - (p + (sy.1 : ℝ) * (q - p)),
    sub_ne_zero.2 (h sy.1 sy.2)⟩, ?_⟩, ?_, ?_⟩⟩
  · exact continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _)
  · intro y
    apply Circle.ext
    simp [coe_directionFrom, coe_direction]
  · intro y
    apply Circle.ext
    simp [coe_directionFrom, coe_direction]

/-- Seen from a point outside a closed round disc, a continuous map into that disc has a
null-homotopic direction map: the disc is convex, so the map contracts to the centre without
passing through the point of view. -/
theorem nullhomotopic_directionFrom_of_mem_closedBall (g : C(Y, ℂ)) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ y, g y ∈ closedBall c r) {p : ℂ} (hp : p ∉ closedBall c r) :
    (directionFrom p g fun y h => hp (h ▸ hg y)).Nullhomotopic := by
  have hmem : ∀ (s : unitInterval) (y : Y),
      c + (1 - (s : ℝ)) • (g y - c) ∈ closedBall c r := fun s y =>
    (convex_closedBall c r).add_smul_sub_mem (mem_closedBall_self hr) (hg y)
      ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  refine ⟨direction ⟨c - p, sub_ne_zero.2 fun h => hp (h ▸ mem_closedBall_self hr)⟩,
    ⟨⟨⟨fun sy => direction ⟨c + (1 - (sy.1 : ℝ)) • (g sy.2 - c) - p,
      sub_ne_zero.2 fun h => hp (h ▸ hmem sy.1 sy.2)⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _)
  · intro y
    apply Circle.ext
    simp [coe_directionFrom, coe_direction]
  · intro y
    apply Circle.ext
    simp [coe_direction]

/-- A continuous bijection of the circle onto itself is not null-homotopic. -/
theorem not_nullhomotopic_of_bijective (ψ : C(Circle, Circle)) (h : Function.Bijective ψ) :
    ¬ ψ.Nullhomotopic := by
  intro hψ
  let e : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ h)
    ψ.continuous
  have h1 := hψ.comp_right (e.symm : C(Circle, Circle))
  have h2 : (e.symm : C(Circle, Circle)).comp ψ = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => e.symm_apply_apply z
  rw [h2] at h1
  exact Circle.not_nullhomotopic_id h1

/-- Seen from the centre, an injective loop that runs over a round circle has a direction map
which is not null-homotopic. -/
theorem not_nullhomotopic_directionFrom_center (g : C(Circle, ℂ)) (hg : Function.Injective g)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hrange : Set.range g = sphere c r) (hc : ∀ w, g w ≠ c) :
    ¬ (directionFrom c g hc).Nullhomotopic := by
  have hnorm : ∀ w, ‖g w - c‖ = r := fun w => by
    have : g w ∈ sphere c r := hrange ▸ Set.mem_range_self w
    simpa [mem_sphere_iff_norm] using this
  apply not_nullhomotopic_of_bijective
  constructor
  · intro w w' hww
    have h1 := congrArg (fun z : Circle => (z : ℂ)) hww
    simp only [coe_directionFrom, hnorm] at h1
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h2 : g w - c = g w' - c := by
      field_simp at h1
      exact h1
    exact hg (sub_left_injective h2)
  · intro u
    have hu : c + r * (u : ℂ) ∈ sphere c r := by
      simp [mem_sphere_iff_norm, Circle.norm_coe, abs_of_pos hr]
    rw [← hrange] at hu
    obtain ⟨w, hw⟩ := hu
    refine ⟨w, Circle.ext ?_⟩
    rw [coe_directionFrom, hnorm, hw, add_sub_cancel_left]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp

/-- Seen from any point inside the round circle, an injective loop that runs over the circle has
a direction map which is not null-homotopic. -/
theorem not_nullhomotopic_directionFrom_of_mem_ball (g : C(Circle, ℂ))
    (hg : Function.Injective g) {c : ℂ} {r : ℝ} (hrange : Set.range g = sphere c r) {p : ℂ}
    (hp : p ∈ ball c r) (hgp : ∀ w, g w ≠ p) : ¬ (directionFrom p g hgp).Nullhomotopic := by
  have hr : 0 < r := pos_of_mem_ball hp
  have hseg : ∀ (s : unitInterval) (w : Circle), g w ≠ p + (s : ℝ) * (c - p) := by
    intro s w hw
    have h1 : g w ∈ sphere c r := hrange ▸ Set.mem_range_self w
    have h2 : p + (s : ℝ) * (c - p) ∈ ball c r := by
      have hconv := convex_ball c r
      have := hconv.add_smul_sub_mem hp (mem_ball_self hr) ⟨s.2.1, s.2.2⟩
      simpa [Complex.real_smul] using this
    rw [hw] at h1
    exact (ne_of_lt (mem_ball.1 h2)) (mem_sphere.1 h1)
  have hhom := homotopic_directionFrom g p c hseg
  intro hnull
  obtain ⟨y, hy⟩ := hnull
  exact not_nullhomotopic_directionFrom_center g hg hr hrange (fun w => by simpa using hseg 1 w)
    ⟨y, hhom.symm.trans hy⟩

/-- **Round discs are the only discs bounded by round circles.**  If a continuous injective map
of the closed unit disc into the plane maps the unit circle onto the circle of centre `c` and
radius `r > 0`, then its image is the closed disc of centre `c` and radius `r`. -/
theorem range_eq_closedBall {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f)
    (hinj : Function.Injective f) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hbd : f '' {z | ‖(z : ℂ)‖ = 1} = sphere c r) : Set.range f = closedBall c r := by
  let F : C(closedBall (0 : ℂ) 1, ℂ) := ⟨f, hf⟩
  let g : C(Circle, ℂ) := F.comp Circle.toClosedBall
  have hg : Function.Injective g := hinj.comp Circle.isEmbedding_toClosedBall.injective
  have hrange : Set.range g = sphere c r := by
    rw [← hbd, ← Circle.range_toClosedBall, ← Set.range_comp]
    rfl
  -- every point of the round disc is in the image
  have hA : closedBall c r ⊆ Set.range f := by
    intro p hp
    by_contra hpf
    have hpf' : ∀ z, F z ≠ p := fun z hz => hpf ⟨z, hz⟩
    have hps : p ∉ sphere c r := by
      rw [← hbd]
      rintro ⟨z, -, hz⟩
      exact hpf ⟨z, hz⟩
    have hpb : p ∈ ball c r := by
      rw [mem_ball]
      exact lt_of_le_of_ne (mem_closedBall.1 hp) (fun h => hps (mem_sphere.2 h))
    exact not_nullhomotopic_directionFrom_of_mem_ball g hg hrange hpb (fun w => hpf' _)
      (nullhomotopic_directionFrom_of_extends p F hpf')
  refine Set.Subset.antisymm ?_ hA
  -- the open unit disc is connected and its image misses the round circle
  let U : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ < 1}
  have hU : IsPreconnected U := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have : (Subtype.val '' U : Set ℂ) = ball 0 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_ball_zero_iff.2 hw
      · intro hz
        exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
    rw [this]
    exact (convex_ball (0 : ℂ) 1).isPreconnected
  have hfU : IsPreconnected (f '' U) := hU.image f hf.continuousOn
  have hmiss : ∀ z ∈ U, f z ∉ sphere c r := by
    intro z hz hzs
    rw [← hbd] at hzs
    obtain ⟨w, hw, hwz⟩ := hzs
    have : w = z := hinj hwz
    subst this
    exact (ne_of_lt hz) hw
  have hcover : f '' U ⊆ ball c r ∪ {z | r < dist z c} := by
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy (dist (f z) c) r with h | h | h
    · exact Or.inl (mem_ball.2 h)
    · exact absurd (mem_sphere.2 h) (hmiss z hz)
    · exact Or.inr h
  have hopen : IsOpen {z : ℂ | r < dist z c} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hdisj : Disjoint (ball c r) {z : ℂ | r < dist z c} := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact lt_asymm (mem_ball.1 hz) hz'
  rcases hfU.subset_or_subset isOpen_ball hopen hdisj hcover with h | h
  · rintro _ ⟨z, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 z.2) with hz | hz
    · exact ball_subset_closedBall (h ⟨z, hz, rfl⟩)
    · exact sphere_subset_closedBall (hbd ▸ ⟨z, hz, rfl⟩)
  · exfalso
    obtain ⟨z, hz⟩ := hA (mem_closedBall_self hr.le)
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 z.2) with hz1 | hz1
    · have : r < dist (f z) c := h ⟨z, hz1, rfl⟩
      rw [hz, dist_self] at this
      exact lt_asymm hr this
    · have : f z ∈ sphere c r := hbd ▸ ⟨z, hz1, rfl⟩
      rw [hz, mem_sphere, dist_self] at this
      exact hr.ne this

end Surface.Disc
