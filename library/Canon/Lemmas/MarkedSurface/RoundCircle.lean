/-
Charts on the closed unit disc and at the unit circle of the plane, and the discs bounded by the
unit circle, for examples of curve diagrams on surfaces with and without boundary.
-/
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.Disc
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The closed unit disc and the unit circle

Two test beds for curve diagrams, in a form that does not mention diagrams.

## The closed unit disc, a surface with boundary

The closed unit disc of `ℂ`, with marked points on its boundary circle, is the simplest marked
surface with boundary.

* `MarkedSurface.exists_chart_subtype`: an open set of a space that lies in a subset gives
  charts of the subspace; for the disc these are the charts at interior points.
* `MarkedSurface.diskHalfChart p`: for `p` on the unit circle, the map
  `x ↦ i (p - x) / (p + x)` from the closed disc without `-p` onto the closed upper half-plane;
  it sends `p` to `0`, the circle to the real line and the diameter through `p` to the positive
  imaginary half-axis.
* `MarkedSurface.exists_halfPlane_chart_disk`: charts at `p` built from it.
* `MarkedSurface.not_exists_chart_subtype_of_mem_closure_compl`: a subset of the plane has no
  planar chart at a point of its topological boundary.
* `MarkedSurface.image_inter_source_ne_of_subset_singleton`: a chart cannot carry a set that
  accumulates at a point onto a single point.
* `MarkedSurface.I_mul_sub_div_add_mem_ray_iff`, `MarkedSurface.exists_mem_diameter_inter_ne`: the
  diameter through `p` in the half-plane chart, and its points as limit points.

## The unit circle, a loop

Examples of irreducible loops need a loop whose discs are all known: the unit circle
`{z | ‖z‖ = 1}` of the plane `ℂ`, and more generally its preimage in a space `S` that maps
continuously and injectively to the plane (the plane itself, a larger closed disc).

* `MarkedSurface.moebiusChart p`: the map `z ↦ i (p - z) / (p + z)`, a chart of the plane at
  `p ≠ 0` defined off `-p`; for `p` on the unit circle it sends the unit circle to the real
  line.
* `MarkedSurface.exists_chart_moebius`, `MarkedSurface.exists_chart_unit_circle`,
  `MarkedSurface.exists_chart_subtype_trans`: charts built from it.
* `MarkedSurface.image_unit_circle_eq_of_subset`: a topological circle inside the unit circle is
  the whole unit circle.
* `MarkedSurface.range_eq_of_image_unit_circle_subset`: an embedded disc whose boundary lies on
  the unit circle is the closed unit disc.
* `MarkedSurface.eq_of_loopRemoval_unit_circle`: the only way to remove the unit circle from
  itself as the boundary of a disc is by the closed unit disc.
-/

open Topology Metric Complex

namespace MarkedSurface

section subspace

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

/-- An open set `V` of a space `T` that lies in a subset `X` is the target of a chart of the
subspace `X`: the inclusion of `X`, restricted to the points of `V`.  The point `p` is only used
as a value of the inverse off `X`. -/
noncomputable def subtypeChart (X : Set T) {V : Set T} (hV : IsOpen V) (hVX : V ⊆ X) (p : X) :
    OpenPartialHomeomorph X T where
  toFun := Subtype.val
  invFun := by
    classical
    exact fun z => if h : z ∈ X then ⟨z, h⟩ else p
  source := Subtype.val ⁻¹' V
  target := V
  map_source' := fun x hx => hx
  map_target' := fun z hz => by
    simp only [Set.mem_preimage, dif_pos (hVX hz)]
    exact hz
  left_inv' := fun x _ => by simp
  right_inv' := fun z hz => by simp [hVX hz]
  open_source := hV.preimage continuous_subtype_val
  open_target := hV
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine continuousOn_id.congr fun z hz => ?_
    simp [hVX hz]

/-- A chart of a subspace `X` of `T` at a point `p` that has an open neighbourhood `V` in `T`
inside `X`: the inclusion on `V` followed by a homeomorphism `φ`.  If on `V` membership in `K`
is membership of the image point in `A`, the chart carries `K` onto `A`. -/
theorem exists_chart_subtype {X : Set T} {V : Set T} (hV : IsOpen V) (hVX : V ⊆ X) {p : X}
    (hp : (p : T) ∈ V) (φ : T ≃ₜ T') {K : Set X} {A : Set T'}
    (h : ∀ x : X, (x : T) ∈ V → (x ∈ K ↔ φ x ∈ A)) :
    ∃ e : OpenPartialHomeomorph X T', p ∈ e.source ∧ e p = φ p ∧
      e '' (K ∩ e.source) = A ∩ e.target :=
  exists_chart_of_forall (subtypeChart X hV hVX p) (p := p) hp hV hp φ fun x hx _ => h x hx

/-- A chart cannot carry a set that accumulates at the point `p` onto a set with at most the
one point `e p`. -/
theorem image_inter_source_ne_of_subset_singleton {S : Type*} [TopologicalSpace S]
    (e : OpenPartialHomeomorph S T) {K : Set S} {p : S} (hp : p ∈ e.source)
    (hacc : ∀ U ∈ 𝓝 p, ∃ x ∈ K ∩ U, x ≠ p) {B : Set T} (hB : B ⊆ {e p}) :
    e '' (K ∩ e.source) ≠ B ∩ e.target := by
  intro h
  obtain ⟨x, ⟨hxK, hxs⟩, hxp⟩ := hacc e.source (e.open_source.mem_nhds hp)
  have h1 : e x ∈ B ∩ e.target := h ▸ Set.mem_image_of_mem e ⟨hxK, hxs⟩
  exact hxp (e.injOn hxs hp (hB h1.1))

end subspace

/-! ### No planar chart at a boundary point -/

/-- A subset `X` of the plane has no planar chart at a point that lies in the closure of the
complement of `X`: a surface with boundary in the plane is not locally a plane at a boundary
point. -/
theorem not_exists_chart_subtype_of_mem_closure_compl {X : Set ℂ} {p : X}
    (hp : (p : ℂ) ∈ closure Xᶜ) : ¬ ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source := by
  rintro ⟨e, he⟩
  let φ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have h1 : Surface.IsPlanarAt (p : ℂ) := ⟨φ.toOpenPartialHomeomorph, Set.mem_univ _⟩
  have h2 : Surface.IsPlanarAt (⟨(p : ℂ), p.2⟩ : X) := ⟨e.transHomeomorph φ, he⟩
  exact Surface.not_isPlanarAt_of_mem_closure_compl p.2 h1 hp h2

/-- The closed unit disc has no planar chart at a point of the unit circle. -/
theorem not_exists_chart_closedBall_of_norm_eq_one {p : closedBall (0 : ℂ) 1}
    (hp : ‖(p : ℂ)‖ = 1) :
    ¬ ∃ e : OpenPartialHomeomorph (closedBall (0 : ℂ) 1) ℂ, p ∈ e.source := by
  refine not_exists_chart_subtype_of_mem_closure_compl ?_
  rw [closure_compl, interior_closedBall (0 : ℂ) one_ne_zero, Set.mem_compl_iff, mem_ball,
    dist_zero_right, hp]
  exact lt_irrefl 1

/-! ### The half-plane chart of the disc at a boundary point -/

/-- The imaginary part of `i (p - x) / (p + x)` is `(|p|² - |x|²) / |p + x|²`. -/
theorem im_I_mul_sub_div_add (p x : ℂ) :
    (I * (p - x) / (p + x)).im = (normSq p - normSq x) / normSq (p + x) := by
  rw [mul_div_assoc, I_mul_im, div_re, ← add_div]
  congr 1
  simp only [sub_re, add_re, sub_im, add_im, normSq_apply]
  ring

/-- For `p` on the unit circle and `x` in the closed unit disc, `i (p - x) / (p + x)` lies in
the closed upper half-plane. -/
theorem im_I_mul_sub_div_add_nonneg {p x : ℂ} (hp : ‖p‖ = 1) (hx : ‖x‖ ≤ 1) :
    0 ≤ (I * (p - x) / (p + x)).im := by
  rw [im_I_mul_sub_div_add]
  refine div_nonneg ?_ (normSq_nonneg _)
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, hp]
  nlinarith [norm_nonneg x]

/-- For `z` in the closed upper half-plane and `p` on the unit circle, `p (i - z) / (i + z)`
lies in the closed unit disc. -/
theorem norm_mul_I_sub_div_I_add_le {p z : ℂ} (hp : ‖p‖ = 1) (hz : 0 ≤ z.im) :
    ‖p * (I - z) / (I + z)‖ ≤ 1 := by
  rw [norm_div, norm_mul, hp, one_mul]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, I_re, sub_im, I_im, add_re, add_im]
  nlinarith

/-- A point of the closed upper half-plane is not `-i`. -/
theorem I_add_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : I + z ≠ 0 := by
  intro h
  have h1 : (I + z).im = 0 := by rw [h, zero_im]
  rw [add_im, I_im] at h1
  linarith

/-- The half-plane chart of the closed unit disc at the point `p` of the unit circle: the map
`x ↦ i (p - x) / (p + x)`, a homeomorphism from the disc without the point `-p` onto the closed
upper half-plane, with inverse `z ↦ p (i - z) / (i + z)`. -/
noncomputable def diskHalfChart (p : ℂ) (hp : ‖p‖ = 1) :
    OpenPartialHomeomorph (closedBall (0 : ℂ) 1) {z : ℂ | 0 ≤ z.im} where
  toFun x := ⟨I * (p - x) / (p + x),
    im_I_mul_sub_div_add_nonneg hp (mem_closedBall_zero_iff.1 x.2)⟩
  invFun z := ⟨p * (I - z) / (I + z),
    mem_closedBall_zero_iff.2 (norm_mul_I_sub_div_I_add_le hp z.2)⟩
  source := {x | (x : ℂ) ≠ -p}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun z _ => by
    have hz : I + (z : ℂ) ≠ 0 := I_add_ne_zero_of_im_nonneg z.2
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    change p * (I - z) / (I + z) ≠ -p
    intro h
    rw [div_eq_iff hz] at h
    have h2 : p * (2 * I) = 0 := by linear_combination h
    simp [hp0] at h2
  left_inv' := fun x hx => by
    have hx' : p + (x : ℂ) ≠ 0 := fun h => hx (by linear_combination h)
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    apply Subtype.ext
    change p * (I - I * (p - x) / (p + x)) / (I + I * (p - x) / (p + x)) = x
    have h1 : I - I * (p - x) / (p + x) = I * (2 * x) / (p + x) := by
      field_simp
      ring
    have h2 : I + I * (p - x) / (p + x) = I * (2 * p) / (p + x) := by
      field_simp
      ring
    rw [h1, h2]
    field_simp
  right_inv' := fun z _ => by
    have hz : I + (z : ℂ) ≠ 0 := I_add_ne_zero_of_im_nonneg z.2
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    apply Subtype.ext
    change I * (p - p * (I - z) / (I + z)) / (p + p * (I - z) / (I + z)) = z
    have h1 : p - p * (I - z) / (I + z) = p * (2 * z) / (I + z) := by
      field_simp
      ring
    have h2 : p + p * (I - z) / (I + z) = p * (2 * I) / (I + z) := by
      field_simp
      ring
    rw [h1, h2]
    field_simp
  open_source := isOpen_ne_fun continuous_subtype_val continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx h => hx ?_
    linear_combination h
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z _ =>
      I_add_ne_zero_of_im_nonneg z.2

/-- The value of the half-plane chart of the disc. -/
theorem coe_diskHalfChart (p : ℂ) (hp : ‖p‖ = 1) (x : closedBall (0 : ℂ) 1) :
    (diskHalfChart p hp x : ℂ) = I * (p - x) / (p + x) := rfl

/-- A half-plane chart of the closed unit disc at a point `p` of the unit circle: the chart
`x ↦ i (p - x) / (p + x)`, restricted to the points that it sends into an open set `V` of the
plane around `0`.  If for these points membership in `K` is membership of the image in `A`, the
chart carries `K` onto the part of `A` in the closed upper half-plane. -/
theorem exists_halfPlane_chart_disk {p : closedBall (0 : ℂ) 1} (hp : ‖(p : ℂ)‖ = 1) {V : Set ℂ}
    (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V) {K : Set (closedBall (0 : ℂ) 1)} {A : Set ℂ}
    (h : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) ≠ -p → I * (p - x) / (p + x) ∈ V →
      (x ∈ K ↔ I * (p - x) / (p + x) ∈ A)) :
    ∃ e : OpenPartialHomeomorph (closedBall (0 : ℂ) 1) {z : ℂ | 0 ≤ z.im},
      p ∈ e.source ∧ (e p : ℂ) = 0 ∧
      e '' (K ∩ e.source) = (fun z : {z : ℂ | 0 ≤ z.im} => (z : ℂ)) ⁻¹' A ∩ e.target := by
  have hp0 : (p : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    exact zero_ne_one hp
  have hps : p ∈ (diskHalfChart p hp).source := by
    change (p : ℂ) ≠ -p
    intro h
    have : (2 : ℂ) * p = 0 := by linear_combination h
    simp [hp0] at this
  have hval : (diskHalfChart p hp p : ℂ) = 0 := by
    rw [coe_diskHalfChart, sub_self, mul_zero, zero_div]
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_forall (diskHalfChart p hp) hps
    (V := Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val)
    (by change (diskHalfChart p hp p : ℂ) ∈ V; rw [hval]; exact h0)
    (Homeomorph.refl _) (K := K) (A := (fun z : {z : ℂ | 0 ≤ z.im} => (z : ℂ)) ⁻¹' A)
    (fun x hx hxV => h x hx hxV)
  refine ⟨e, h1, ?_, h3⟩
  rw [h2]
  exact hval

/-- For `p` on the unit circle and `x ≠ -p` in the closed unit disc, the point
`i (p - x) / (p + x)` lies on the positive imaginary half-axis exactly if `x` is a real multiple
of `p`, that is, lies on the diameter through `p`. -/
theorem I_mul_sub_div_add_mem_ray_iff {p x : ℂ} (hp : ‖p‖ = 1) (hx : ‖x‖ ≤ 1) (hxp : x ≠ -p) :
    (∃ t : ℝ, 0 ≤ t ∧ I * (p - x) / (p + x) = t * I) ↔ ∃ s : ℝ, x = s * p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hpx : p + x ≠ 0 := fun h => hxp (by linear_combination h)
  constructor
  · rintro ⟨t, ht, h⟩
    have h1 : (p - x) / (p + x) = t := by
      have : I * ((p - x) / (p + x)) = I * t := by rw [← mul_div_assoc, h, mul_comm]
      exact mul_left_cancel₀ I_ne_zero this
    rw [div_eq_iff hpx] at h1
    have ht1 : (1 + t : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + t := by linarith
      exact_mod_cast this.ne'
    refine ⟨(1 - t) / (1 + t), ?_⟩
    push_cast
    field_simp
    linear_combination -h1
  · rintro ⟨s, rfl⟩
    have hs : |s| ≤ 1 := by
      rw [norm_mul, hp, mul_one, norm_real, Real.norm_eq_abs] at hx
      exact hx
    have hs1 : s ≠ -1 := by
      rintro rfl
      exact hxp (by push_cast; ring)
    have hs2 : 0 < 1 + s := by
      rcases abs_le.1 hs with ⟨h1, -⟩
      exact lt_of_le_of_ne (by linarith) (fun h => hs1 (by linarith))
    have hs3 : (1 + s : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
    refine ⟨(1 - s) / (1 + s), div_nonneg (by linarith [(abs_le.1 hs).2]) hs2.le, ?_⟩
    push_cast
    field_simp

/-- Every point `p ≠ 0` of the real diameter of the closed unit disc is a limit of other points
of that diameter. -/
theorem exists_mem_diameter_inter_ne {p : closedBall (0 : ℂ) 1} (hp : (p : ℂ).im = 0)
    (hp0 : (p : ℂ) ≠ 0) {U : Set (closedBall (0 : ℂ) 1)} (hU : U ∈ 𝓝 p) :
    ∃ x ∈ {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ∩ U, x ≠ p := by
  have hmem : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * p ∈ closedBall (0 : ℂ) 1 := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one h1]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h4 : ‖(p : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2
    nlinarith [norm_nonneg (p : ℂ)]
  have hlim : Filter.Tendsto (fun n : ℕ => (⟨_, hmem n⟩ : closedBall (0 : ℂ) 1)) Filter.atTop
      (𝓝 p) := by
    rw [tendsto_subtype_rng]
    have h1 : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop
        (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((continuous_ofReal.tendsto _).comp h1).mul_const (p : ℂ)
    simpa using h2
  obtain ⟨n, hn⟩ := (hlim.eventually hU).exists
  refine ⟨_, ⟨?_, hn⟩, ?_⟩
  · change (((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * p).im = 0
    rw [im_ofReal_mul, hp, mul_zero]
  · intro h
    have h1 : (((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * p = p := congrArg Subtype.val h
    have h2 : (((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = 1 := by
      have := mul_right_cancel₀ hp0 (h1.trans (one_mul _).symm)
      exact this
    have h3 : (1 - 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h2
    have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-! ### Rays that leave the half-plane -/

/-- A point of the closed upper half-plane that lies on a ray from the origin pointing strictly
downwards is the origin. -/
theorem eq_zero_of_mem_rays_of_im_neg {dirs : Finset ℂ} (hd : ∀ u ∈ dirs, u.im < 0) {z : ℂ}
    (hz : 0 ≤ z.im) (h : ∃ u ∈ dirs, ∃ t : ℝ, 0 ≤ t ∧ z = t * u) : z = 0 := by
  obtain ⟨u, hu, t, ht, rfl⟩ := h
  have h1 : ((t : ℂ) * u).im = t * u.im := by simp
  rw [h1] at hz
  have ht0 : t = 0 := by
    by_contra hne
    have : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    nlinarith [hd u hu]
  simp [ht0]

/-- A point of the closed lower half-plane that lies on a ray from the origin pointing strictly
upwards is the origin. -/
theorem eq_zero_of_mem_rays_of_im_pos {dirs : Finset ℂ} (hd : ∀ u ∈ dirs, 0 < u.im) {z : ℂ}
    (hz : z.im ≤ 0) (h : ∃ u ∈ dirs, ∃ t : ℝ, 0 ≤ t ∧ z = t * u) : z = 0 := by
  obtain ⟨u, hu, t, ht, rfl⟩ := h
  have h1 : ((t : ℂ) * u).im = t * u.im := by simp
  rw [h1] at hz
  have ht0 : t = 0 := by
    by_contra hne
    have : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    nlinarith [hd u hu]
  simp [ht0]

/-! ### Moebius charts of the plane -/

/-- The chart `z ↦ i (p - z) / (p + z)` of the plane, for `p ≠ 0`: a homeomorphism from the
plane without `-p` onto the plane without `-i`, with inverse `w ↦ p (i - w) / (i + w)`.  It
sends `p` to `0`. -/
noncomputable def moebiusChart (p : ℂ) (hp : p ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun z := I * (p - z) / (p + z)
  invFun w := p * (I - w) / (I + w)
  source := {z | z ≠ -p}
  target := {w | w ≠ -I}
  map_source' := fun z hz => by
    have hz' : p + z ≠ 0 := fun h => hz (by linear_combination h)
    change I * (p - z) / (p + z) ≠ -I
    intro h
    rw [div_eq_iff hz'] at h
    have h2 : I * (2 * p) = 0 := by linear_combination h
    simp [hp] at h2
  map_target' := fun w hw => by
    have hw' : I + w ≠ 0 := fun h => hw (by linear_combination h)
    change p * (I - w) / (I + w) ≠ -p
    intro h
    rw [div_eq_iff hw'] at h
    have h2 : p * (2 * I) = 0 := by linear_combination h
    simp [hp] at h2
  left_inv' := fun z hz => by
    have hz' : p + z ≠ 0 := fun h => hz (by linear_combination h)
    change p * (I - I * (p - z) / (p + z)) / (I + I * (p - z) / (p + z)) = z
    have h1 : I - I * (p - z) / (p + z) = I * (2 * z) / (p + z) := by
      field_simp
      ring
    have h2 : I + I * (p - z) / (p + z) = I * (2 * p) / (p + z) := by
      field_simp
      ring
    rw [h1, h2]
    field_simp
  right_inv' := fun w hw => by
    have hw' : I + w ≠ 0 := fun h => hw (by linear_combination h)
    change I * (p - p * (I - w) / (I + w)) / (p + p * (I - w) / (I + w)) = w
    have h1 : p - p * (I - w) / (I + w) = p * (2 * w) / (I + w) := by
      field_simp
      ring
    have h2 : p + p * (I - w) / (I + w) = p * (2 * I) / (I + w) := by
      field_simp
      ring
    rw [h1, h2]
    field_simp
  open_source := isOpen_ne
  open_target := isOpen_ne
  continuousOn_toFun :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz h => hz (by linear_combination h)
  continuousOn_invFun :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw h => hw (by linear_combination h)

/-- The value of the Moebius chart. -/
theorem moebiusChart_apply (p : ℂ) (hp : p ≠ 0) (z : ℂ) :
    moebiusChart p hp z = I * (p - z) / (p + z) := rfl

/-- The source of the Moebius chart at `p` is the plane without `-p`. -/
theorem mem_moebiusChart_source (p : ℂ) (hp : p ≠ 0) {z : ℂ} :
    z ∈ (moebiusChart p hp).source ↔ z ≠ -p := Iff.rfl

/-- The Moebius chart at `p` is defined at `p` and vanishes there. -/
theorem self_mem_moebiusChart_source (p : ℂ) (hp : p ≠ 0) : p ∈ (moebiusChart p hp).source := by
  rw [mem_moebiusChart_source]
  intro h
  have : (2 : ℂ) * p = 0 := by linear_combination h
  simp [hp] at this

/-- The Moebius chart at `p` vanishes at `p`. -/
theorem moebiusChart_self (p : ℂ) (hp : p ≠ 0) : moebiusChart p hp p = 0 := by
  rw [moebiusChart_apply, sub_self, mul_zero, zero_div]

/-- A planar chart of the plane at a point `p ≠ 0`: the chart `z ↦ i (p - z) / (p + z)`,
restricted to the points that it sends into an open set `V` around `0`.  If for these points
membership in `K` is membership of the image in `A`, the chart carries `K` onto `A`. -/
theorem exists_chart_moebius {p : ℂ} (hp : p ≠ 0) {V : Set ℂ} (hV : IsOpen V)
    (h0 : (0 : ℂ) ∈ V) {K A : Set ℂ}
    (h : ∀ z : ℂ, z ≠ -p → I * (p - z) / (p + z) ∈ V → (z ∈ K ↔ I * (p - z) / (p + z) ∈ A)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target := by
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_forall (moebiusChart p hp)
    (self_mem_moebiusChart_source p hp) hV (by rw [moebiusChart_self]; exact h0)
    (Homeomorph.refl ℂ) (K := K) (A := A) (fun z hz hzV => h z hz hzV)
  exact ⟨e, h1, h2.trans (moebiusChart_self p hp), h3⟩

/-- For `p` on the unit circle and `z ≠ -p`, the point `i (p - z) / (p + z)` is real exactly if
`z` lies on the unit circle. -/
theorem im_I_mul_sub_div_add_eq_zero_iff {p z : ℂ} (hp : ‖p‖ = 1) (hz : z ≠ -p) :
    (I * (p - z) / (p + z)).im = 0 ↔ ‖z‖ = 1 := by
  have hz' : p + z ≠ 0 := fun h => hz (by linear_combination h)
  rw [im_I_mul_sub_div_add, div_eq_zero_iff, normSq_eq_norm_sq, normSq_eq_norm_sq, hp]
  constructor
  · rintro (h | h)
    · have h1 : ‖z‖ ^ 2 = 1 := by linarith
      have h2 : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith [norm_nonneg z]
    · exact absurd (normSq_eq_zero.1 h) hz'
  · intro h
    left
    rw [h]
    ring

/-- A planar chart of the plane at a point `p` of the unit circle that carries the unit circle
onto the real line. -/
theorem exists_chart_unit_circle {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' ({z : ℂ | ‖z‖ = 1} ∩ e.source) = {z : ℂ | z.im = 0} ∩ e.target := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  exact exists_chart_moebius hp0 isOpen_univ (Set.mem_univ _) fun z hz _ =>
    (im_I_mul_sub_div_add_eq_zero_iff hp hz).symm

/-- A chart of a subspace `X` of a space `T` at a point with an open neighbourhood `V` in `T`
inside `X`, obtained from a chart `e₁` of `T`: the inclusion on `V` followed by `e₁`. -/
theorem exists_chart_subtype_trans {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
    {X : Set T} {V : Set T} (hV : IsOpen V) (hVX : V ⊆ X) {p : X} (hp : (p : T) ∈ V)
    (e₁ : OpenPartialHomeomorph T T') (hp₁ : (p : T) ∈ e₁.source) {K : Set X} {A : Set T'}
    (h : ∀ x : X, (x : T) ∈ V → (x : T) ∈ e₁.source → (x ∈ K ↔ e₁ x ∈ A)) :
    ∃ e : OpenPartialHomeomorph X T', p ∈ e.source ∧ e p = e₁ p ∧
      e '' (K ∩ e.source) = A ∩ e.target := by
  refine ⟨(subtypeChart X hV hVX p).trans e₁, ⟨hp, hp₁⟩, rfl, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hx₁⟩
  exact h x hx hx₁

/-! ### Discs bounded by the unit circle -/

/-- The unit circle of the plane, written with the norm, is the sphere of radius `1`. -/
theorem setOf_norm_eq_one : {z : ℂ | ‖z‖ = 1} = sphere (0 : ℂ) 1 := by
  ext z
  simp

/-- The unit circle of the plane is compact. -/
theorem isCompact_unit_circle : IsCompact {z : ℂ | ‖z‖ = 1} := by
  rw [setOf_norm_eq_one]
  exact isCompact_sphere 0 1

/-- The unit circle of the plane is connected. -/
theorem isConnected_unit_circle : IsConnected {z : ℂ | ‖z‖ = 1} := by
  rw [setOf_norm_eq_one]
  refine isConnected_sphere ?_ 0 zero_le_one
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

/-- A topological circle inside the unit circle is the whole unit circle: if a continuous
injective map of the closed unit disc into the plane sends the unit circle into the unit circle,
it sends it onto the unit circle. -/
theorem image_unit_circle_eq_of_subset {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f)
    (hfi : Function.Injective f) (hsub : f '' {w | ‖(w : ℂ)‖ = 1} ⊆ {z : ℂ | ‖z‖ = 1}) :
    f '' {w | ‖(w : ℂ)‖ = 1} = {z : ℂ | ‖z‖ = 1} := by
  refine Set.Subset.antisymm hsub fun z hz => ?_
  let ι : Circle → closedBall (0 : ℂ) 1 := fun w =>
    ⟨(w : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩
  have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have hmem : ∀ w : Circle, f (ι w) ∈ Submonoid.unitSphere ℂ := fun w =>
    mem_sphere_zero_iff_norm.2 (hsub ⟨ι w, Circle.norm_coe w, rfl⟩)
  let g : Circle → Circle := fun w => ⟨f (ι w), hmem w⟩
  have hg : Continuous g := Continuous.subtype_mk (hf.comp hι) _
  have hgi : Function.Injective g := by
    intro w w' h
    have h1 : f (ι w) = f (ι w') := congrArg Subtype.val h
    exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) (hfi h1))
  obtain ⟨w, hw⟩ := Circle.surjective_of_continuous_of_injective hg hgi
    ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  exact ⟨ι w, Circle.norm_coe w, congrArg Subtype.val hw⟩

/-- An embedded disc whose boundary circle lies on the unit circle is the closed unit disc: if a
continuous injective map of the closed unit disc into the plane sends the unit circle into the
unit circle, its image is the closed unit disc. -/
theorem range_eq_of_image_unit_circle_subset {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f)
    (hfi : Function.Injective f) (hsub : f '' {w | ‖(w : ℂ)‖ = 1} ⊆ {z : ℂ | ‖z‖ = 1}) :
    Set.range f = {z : ℂ | ‖z‖ ≤ 1} := by
  have h1 : f '' {w | ‖(w : ℂ)‖ = 1} = sphere (0 : ℂ) 1 := by
    rw [image_unit_circle_eq_of_subset hf hfi hsub, setOf_norm_eq_one]
  rw [Surface.Disc.range_eq_closedBall hf hfi one_pos h1]
  ext z
  simp

/-- Removing the unit circle from itself.  Let `S` be a space with a continuous injective map
`j` to the plane, and let the preimage of the unit circle be the union of a set `K'` and the
boundary circle `C` of an embedded closed disc `B` that does not meet `K'`.  Then `K'` is empty
and `B` is the preimage of the closed unit disc, so the marked points in `B` are those of the
preimage of the closed unit disc. -/
theorem eq_of_loopRemoval_unit_circle {S : Type*} [TopologicalSpace S] {j : S → ℂ}
    (hj : Continuous j) (hji : Function.Injective j) {M K' P : Set S}
    (h : ∃ B C : Set S, (∃ f : closedBall (0 : ℂ) 1 → S, IsEmbedding f ∧ Set.range f = B ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = C) ∧ {x : S | ‖j x‖ = 1} = K' ∪ C ∧ B ∩ K' = ∅ ∧
        B ∩ M = P ∧ P ∩ C = ∅) :
    K' = ∅ ∧ P = {x : S | ‖j x‖ ≤ 1} ∩ M := by
  obtain ⟨B, C, ⟨f, hf, rfl, rfl⟩, hK, hBK, rfl, -⟩ := h
  have hsub : (j ∘ f) '' {w | ‖(w : ℂ)‖ = 1} ⊆ {z : ℂ | ‖z‖ = 1} := by
    rintro _ ⟨w, hw, rfl⟩
    have : f w ∈ {x : S | ‖j x‖ = 1} := hK ▸ Or.inr ⟨w, hw, rfl⟩
    exact this
  have hrange := range_eq_of_image_unit_circle_subset (hj.comp hf.continuous)
    (hji.comp hf.injective) hsub
  have hB : Set.range f = {x : S | ‖j x‖ ≤ 1} := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      have : j (f w) ∈ Set.range (j ∘ f) := ⟨w, rfl⟩
      rw [hrange] at this
      exact this
    · intro hx
      have : j x ∈ Set.range (j ∘ f) := by
        rw [hrange]
        exact hx
      obtain ⟨w, hw⟩ := this
      exact ⟨w, hji hw⟩
  refine ⟨?_, by rw [hB]⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 : x ∈ {x : S | ‖j x‖ = 1} := hK ▸ Or.inl hx
  have h2 : x ∈ Set.range f := by
    rw [hB]
    exact le_of_eq h1
  have h3 : x ∈ Set.range f ∩ K' := ⟨h2, hx⟩
  rw [hBK] at h3
  exact h3

/-- The unit circle of the plane bounds the closed unit disc: if no marked point lies on it, it
is removed from itself as the boundary of the closed unit disc, which contains the marked points
of norm at most `1`. -/
theorem exists_loopRemoval_unit_circle {M : Set ℂ} (hM : M ∩ {z : ℂ | ‖z‖ = 1} = ∅) :
    ∃ B C : Set ℂ, (∃ f : closedBall (0 : ℂ) 1 → ℂ, IsEmbedding f ∧ Set.range f = B ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = C) ∧ {z : ℂ | ‖z‖ = 1} = ∅ ∪ C ∧ B ∩ ∅ = ∅ ∧
        B ∩ M = {z : ℂ | ‖z‖ ≤ 1} ∩ M ∧ ({z : ℂ | ‖z‖ ≤ 1} ∩ M) ∩ C = ∅ := by
  have hC : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) '' {z | ‖(z : ℂ)‖ = 1} =
      {z : ℂ | ‖z‖ = 1} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, mem_closedBall_zero_iff.2 (le_of_eq hz)⟩, hz, rfl⟩
  have hB : Set.range (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) = {z : ℂ | ‖z‖ ≤ 1} := by
    rw [Subtype.range_coe]
    ext z
    simp
  refine ⟨_, _, ⟨Subtype.val, IsEmbedding.subtypeVal, rfl, rfl⟩, ?_, Set.inter_empty _, ?_, ?_⟩
  · rw [Set.empty_union, hC]
  · rw [hB]
  · rw [hC, Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨-, hzM⟩, hz⟩
    have : z ∈ M ∩ {z : ℂ | ‖z‖ = 1} := ⟨hzM, hz⟩
    rw [hM] at this
    exact this

end MarkedSurface
