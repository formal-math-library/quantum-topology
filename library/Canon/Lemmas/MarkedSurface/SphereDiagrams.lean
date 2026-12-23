/-
Basic lemmas on curve diagrams, and curve diagrams on the sphere `OnePoint ℂ` made of lines and
rays through `0` and `∞`.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# Curve diagrams: basic lemmas and examples on the sphere

General lemmas:

* `MarkedSurface.isCurveDiagram_empty`: the empty set is a curve diagram.
* `MarkedSurface.IsCurveDiagram.congr_marked`: being a curve diagram depends only on which
  points of the subset are marked.
* `MarkedSurface.nonempty_of_isResolution`: a diagram with a crossing and its two resolutions
  are nonempty.

Worked examples of curve diagrams on the sphere `OnePoint ℂ`, where a subset of the form
`A ∪ {∞}` is written `(↑) '' A ∪ {∞}`:

* the real great circle `{z | z.im = 0} ∪ {∞}` and the imaginary great circle
  `{z | z.re = 0} ∪ {∞}`, simple loops;
* their union `cross ∪ {∞}`, with crossings at `0` and at `∞`;
* the arc `{z | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞}` from `0` to `∞`.

The local pictures are stated with `MarkedSurface.PlanarAt`, so that they can be used for any
set of marked points.
-/

namespace MarkedSurface

open Topology OnePoint

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### General lemmas -/

/-- The empty set is a curve diagram. -/
theorem isCurveDiagram_empty (M : Set S) : IsCurveDiagram M (∅ : Set S) :=
  ⟨isCompact_empty, fun _ hp => absurd hp (Set.notMem_empty _),
    fun _ hp => absurd hp (Set.notMem_empty _), by simp⟩

/-- Whether a subset is a curve diagram depends only on which of its points are marked. -/
theorem IsCurveDiagram.congr_marked {M M' K : Set S} (h : IsCurveDiagram M K)
    (hM : K ∩ M = K ∩ M') : IsCurveDiagram M' K := by
  have key : ∀ p ∈ K, (p ∈ M ↔ p ∈ M') := by
    intro p hp
    have h1 : p ∈ K ∩ M ↔ p ∈ K ∩ M' := by rw [hM]
    exact ⟨fun hpM => (h1.1 ⟨hp, hpM⟩).2, fun hpM => (h1.2 ⟨hp, hpM⟩).2⟩
  exact ⟨h.isCompact, fun p hp hpM => h.unmarked p hp fun hpM' => hpM ((key p hp).1 hpM'),
    fun p hp hpM => h.marked p hp ((key p hp).2 hpM), hM ▸ h.finite_marked⟩

/-- A diagram with a crossing, and each of its two resolutions there, is nonempty. -/
theorem nonempty_of_isResolution {K K₁ K₂ : Set S} {p : S} (h : IsResolution M K p K₁ K₂) :
    K.Nonempty ∧ K₁.Nonempty ∧ K₂.Nonempty := by
  obtain ⟨e, hp, hp0, hsq, -, hK, hK₁, hK₂, -, -⟩ := h
  have key : ∀ (z : ℂ) (A L : Set ℂ), |z.re| + |z.im| ≤ 1 → z ∈ A →
      ∀ L' : Set S, e '' (L' ∩ e.source) = A ∩ e.target → L'.Nonempty := by
    intro z A _ hz hzA L' hL'
    have : z ∈ e '' (L' ∩ e.source) := by
      rw [hL']
      exact ⟨hzA, hsq hz⟩
    obtain ⟨x, hx, -⟩ := this
    exact ⟨x, hx.1⟩
  refine ⟨key 0 cross ∅ (by simp) (by simp [cross]) K hK,
    key ⟨1 / 2, 1 / 2⟩ (smoothing 1) ∅ ?_ ?_ K₁ hK₁,
    key ⟨1 / 2, -1 / 2⟩ (smoothing (-1)) ∅ ?_ ?_ K₂ hK₂⟩
  · norm_num [abs_of_pos]
  · right
    norm_num [abs_of_pos]
  · norm_num [abs_of_pos, abs_of_neg]
  · right
    norm_num [abs_of_pos, abs_of_neg]

/-! ### Stars -/

/-- The star with the single direction `1` is the closed positive real half-line. -/
theorem mem_star_singleton_one {z : ℂ} : z ∈ star {1} ↔ z.im = 0 ∧ 0 ≤ z.re := by
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    simpa using ht
  · rintro ⟨him, hre⟩
    exact ⟨1, Finset.mem_singleton_self 1, z.re, hre, Complex.ext (by simp) (by simp [him])⟩

/-- The star with the single direction `i` is the closed upper imaginary half-line. -/
theorem mem_star_singleton_I {z : ℂ} : z ∈ star {Complex.I} ↔ z.re = 0 ∧ 0 ≤ z.im := by
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    simpa using ht
  · rintro ⟨hre, him⟩
    exact ⟨Complex.I, Finset.mem_singleton_self _, z.im, him,
      Complex.ext (by simp [hre]) (by simp)⟩

/-- The star with the single direction `-i` is the closed lower imaginary half-line. -/
theorem mem_star_singleton_neg_I {z : ℂ} : z ∈ star {-Complex.I} ↔ z.re = 0 ∧ z.im ≤ 0 := by
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    simpa using ht
  · rintro ⟨hre, him⟩
    exact ⟨-Complex.I, Finset.mem_singleton_self _, -z.im, neg_nonneg.2 him,
      Complex.ext (by simp [hre]) (by simp)⟩

/-- The star with the two directions `1` and `-1` is the real line. -/
theorem star_pair_eq_line : star {1, -1} = {z : ℂ | z.im = 0} := by
  ext z
  constructor
  · rintro ⟨u, hu, t, -, rfl⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp
    · rw [Finset.mem_singleton] at hu
      subst hu
      simp
  · intro him
    have him' : z.im = 0 := him
    rcases le_total 0 z.re with hre | hre
    · exact ⟨1, by simp, z.re, hre, Complex.ext (by simp) (by simp [him'])⟩
    · exact ⟨-1, by simp, -z.re, neg_nonneg.2 hre, Complex.ext (by simp) (by simp [him'])⟩

/-! ### The real and the imaginary great circle -/

/-- The real great circle of the sphere is a line in a planar chart at each of its points. -/
theorem planarAt_realCircle {p : OnePoint ℂ}
    (hp : p ∈ ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ))) :
    PlanarAt ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) p {z | z.im = 0} := by
  induction p using OnePoint.rec with
  | infty =>
    refine exists_chart_sphere_infty isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl ?_
    intro z _
    rw [sphereInv_coe_mem_image_coe_union_infty]
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, Complex.inv_im]
  | coe x =>
    have hx : x.im = 0 := coe_mem_image_coe_union_infty.1 hp
    refine exists_chart_sphere_coe isOpen_univ (Set.mem_univ _) (Homeomorph.addRight (-x))
      (by simp) ?_
    intro z _
    rw [coe_mem_image_coe_union_infty]
    simp [hx]

/-- The imaginary great circle of the sphere is a line in a planar chart at each of its
points. -/
theorem planarAt_imagCircle {p : OnePoint ℂ}
    (hp : p ∈ ((↑) '' {z : ℂ | z.re = 0} ∪ {∞} : Set (OnePoint ℂ))) :
    PlanarAt ((↑) '' {z : ℂ | z.re = 0} ∪ {∞} : Set (OnePoint ℂ)) p {z | z.im = 0} := by
  induction p using OnePoint.rec with
  | infty =>
    refine exists_chart_sphere_infty isOpen_univ (Set.mem_univ _)
      (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) (by simp) ?_
    intro z _
    rw [sphereInv_coe_mem_image_coe_union_infty]
    change _ ↔ (Complex.I * z).im = 0
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, Complex.inv_re]
  | coe x =>
    have hx : x.re = 0 := coe_mem_image_coe_union_infty.1 hp
    refine exists_chart_sphere_coe isOpen_univ (Set.mem_univ _)
      ((Homeomorph.addRight (-x)).trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero))
      (by simp) ?_
    intro z _
    rw [coe_mem_image_coe_union_infty]
    change z.re = 0 ↔ (Complex.I * (z + -x)).im = 0
    simp [hx]

/-- The real great circle of the sphere is compact. -/
theorem isCompact_realCircle :
    IsCompact ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) :=
  isCompact_image_coe_union_infty (isClosed_eq Complex.continuous_im continuous_const)

/-- The real great circle of the sphere is a curve diagram for any set of marked points that
does not meet it. -/
theorem isCurveDiagram_realCircle {M : Set (OnePoint ℂ)}
    (hM : ∀ p ∈ ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)), p ∉ M) :
    IsCurveDiagram M ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) :=
  ⟨isCompact_realCircle, fun _ hp _ => Or.inl (planarAt_realCircle hp),
    fun p hp hpM => absurd hpM (hM p hp), Set.finite_empty.subset fun p hp => (hM p hp.1 hp.2).elim⟩

/-- The imaginary great circle of the sphere is a curve diagram for any set of marked points
that does not meet it. -/
theorem isCurveDiagram_imagCircle {M : Set (OnePoint ℂ)}
    (hM : ∀ p ∈ ((↑) '' {z : ℂ | z.re = 0} ∪ {∞} : Set (OnePoint ℂ)), p ∉ M) :
    IsCurveDiagram M ((↑) '' {z : ℂ | z.re = 0} ∪ {∞}) :=
  ⟨isCompact_image_coe_union_infty (isClosed_eq Complex.continuous_re continuous_const),
    fun _ hp _ => Or.inl (planarAt_imagCircle hp), fun p hp hpM => absurd hpM (hM p hp),
    Set.finite_empty.subset fun p hp => (hM p hp.1 hp.2).elim⟩

/-- The real great circle of the sphere is a curve diagram when `0` is the only marked point:
a loop based at the marked point. -/
theorem isCurveDiagram_realCircle_marked_zero :
    IsCurveDiagram ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞}) := by
  refine ⟨isCompact_realCircle, fun _ hp _ => Or.inl (planarAt_realCircle hp), ?_,
    (Set.finite_singleton _).inter_of_right _⟩
  intro p hp hpM
  refine ⟨{1, -1}, by simp, by simp, Or.inl ?_⟩
  rw [star_pair_eq_line]
  exact planarAt_realCircle hp

/-! ### Two great circles -/

/-- The union of the real and the imaginary great circle is compact. -/
theorem isCompact_crossCircles : IsCompact ((↑) '' cross ∪ {∞} : Set (OnePoint ℂ)) :=
  isCompact_image_coe_union_infty
    ((isClosed_eq Complex.continuous_re continuous_const).union
      (isClosed_eq Complex.continuous_im continuous_const))

/-- The real and the imaginary great circle cross at `0`. -/
theorem planarAt_crossCircles_zero :
    PlanarAt ((↑) '' cross ∪ {∞} : Set (OnePoint ℂ)) ((0 : ℂ) : OnePoint ℂ) cross :=
  exists_chart_sphere_coe isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl fun _ _ =>
    coe_mem_image_coe_union_infty

/-- The real and the imaginary great circle cross at `∞`. -/
theorem planarAt_crossCircles_infty :
    PlanarAt ((↑) '' cross ∪ {∞} : Set (OnePoint ℂ)) ∞ cross := by
  refine exists_chart_sphere_infty isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl ?_
  intro z _
  rw [sphereInv_coe_mem_image_coe_union_infty]
  change _ ↔ z.re = 0 ∨ z.im = 0
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
    change z = 0 ∨ ((z⁻¹).re = 0 ∨ (z⁻¹).im = 0) ↔ _
    simp only [hz, false_or, Complex.inv_im, Complex.inv_re, div_eq_zero_iff, neg_eq_zero,
      hpos.ne', or_false]

/-- Away from `0` and `∞`, the union of the real and the imaginary great circle is a line in a
planar chart. -/
theorem planarAt_crossCircles_of_ne {x : ℂ} (hx : x ∈ cross) (hx0 : x ≠ 0) :
    PlanarAt ((↑) '' cross ∪ {∞} : Set (OnePoint ℂ)) (x : OnePoint ℂ) {z | z.im = 0} := by
  have hx' : x.re = 0 ∨ x.im = 0 := hx
  by_cases him : x.im = 0
  · have hre : x.re ≠ 0 := fun h => hx0 (Complex.ext h him)
    refine exists_chart_sphere_coe (V := {z | z.re ≠ 0})
      (isOpen_ne_fun Complex.continuous_re continuous_const) hre (Homeomorph.addRight (-x))
      (by simp) ?_
    intro z hz
    have hz' : z.re ≠ 0 := hz
    rw [coe_mem_image_coe_union_infty]
    change z.re = 0 ∨ z.im = 0 ↔ (z + -x).im = 0
    simp [him, hz']
  · have hre : x.re = 0 := hx'.resolve_right him
    refine exists_chart_sphere_coe (V := {z | z.im ≠ 0})
      (isOpen_ne_fun Complex.continuous_im continuous_const) him
      ((Homeomorph.addRight (-x)).trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero))
      (by simp) ?_
    intro z hz
    have hz' : z.im ≠ 0 := hz
    rw [coe_mem_image_coe_union_infty]
    change z.re = 0 ∨ z.im = 0 ↔ (Complex.I * (z + -x)).im = 0
    simp [hre, hz']

/-- The union of the real and the imaginary great circle is a curve diagram for any set of
marked points that does not meet it. -/
theorem isCurveDiagram_crossCircles {M : Set (OnePoint ℂ)}
    (hM : ∀ p ∈ ((↑) '' cross ∪ {∞} : Set (OnePoint ℂ)), p ∉ M) :
    IsCurveDiagram M ((↑) '' cross ∪ {∞}) := by
  refine ⟨isCompact_crossCircles, fun p hp _ => ?_, fun p hp hpM => absurd hpM (hM p hp),
    Set.finite_empty.subset fun p hp => (hM p hp.1 hp.2).elim⟩
  induction p using OnePoint.rec with
  | infty => exact Or.inr planarAt_crossCircles_infty
  | coe x =>
    by_cases hx0 : x = 0
    · subst hx0
      exact Or.inr planarAt_crossCircles_zero
    · exact Or.inl (planarAt_crossCircles_of_ne (coe_mem_image_coe_union_infty.1 hp) hx0)

/-- At `0` the real great circle is the real axis and the imaginary great circle is the
imaginary axis, in one planar chart. -/
theorem exists_chart_realCircle_imagCircle_zero :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, ((0 : ℂ) : OnePoint ℂ) ∈ e.source ∧
      e ((0 : ℂ) : OnePoint ℂ) = 0 ∧
      e '' (((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) ∩ e.source) =
        {z | z.im = 0} ∩ e.target ∧
      e '' (((↑) '' {z : ℂ | z.re = 0} ∪ {∞} : Set (OnePoint ℂ)) ∩ e.source) =
        {z | z.re = 0} ∩ e.target :=
  exists_chart_sphere_coe_pair isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl
    (fun _ _ => coe_mem_image_coe_union_infty) (fun _ _ => coe_mem_image_coe_union_infty)

/-- At `∞` the real great circle is the real axis and the imaginary great circle is the
imaginary axis, in one planar chart. -/
theorem exists_chart_realCircle_imagCircle_infty :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, ∞ ∈ e.source ∧ e ∞ = 0 ∧
      e '' (((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) ∩ e.source) =
        {z | z.im = 0} ∩ e.target ∧
      e '' (((↑) '' {z : ℂ | z.re = 0} ∪ {∞} : Set (OnePoint ℂ)) ∩ e.source) =
        {z | z.re = 0} ∩ e.target := by
  refine exists_chart_sphere_infty_pair isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl
    ?_ ?_
  · intro z _
    rw [sphereInv_coe_mem_image_coe_union_infty]
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, Complex.inv_im]
  · intro z _
    rw [sphereInv_coe_mem_image_coe_union_infty]
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, Complex.inv_re]

/-! ### An arc from `0` to `∞` -/

/-- The closed positive real half-line with `∞` is a ray in a planar chart at `0`. -/
theorem planarAt_ray_zero :
    PlanarAt ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ))
      ((0 : ℂ) : OnePoint ℂ) (star {1}) := by
  refine exists_chart_sphere_coe isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl ?_
  intro z _
  rw [coe_mem_image_coe_union_infty]
  change _ ↔ z ∈ star {1}
  rw [mem_star_singleton_one]
  rfl

/-- The closed positive real half-line with `∞` is a ray in a planar chart at `∞`. -/
theorem planarAt_ray_infty :
    PlanarAt ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) ∞ (star {1}) := by
  refine exists_chart_sphere_infty isOpen_univ (Set.mem_univ _) (Homeomorph.refl ℂ) rfl ?_
  intro z _
  rw [sphereInv_coe_mem_image_coe_union_infty]
  change _ ↔ z ∈ star {1}
  rw [mem_star_singleton_one]
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
    change z = 0 ∨ ((z⁻¹).im = 0 ∧ 0 ≤ (z⁻¹).re) ↔ _
    simp only [hz, false_or, Complex.inv_im, Complex.inv_re, div_eq_zero_iff, neg_eq_zero,
      hpos.ne', or_false, le_div_iff₀ hpos, zero_mul]

/-- The closed positive real half-line with `∞` is a line in a planar chart at each positive
real number. -/
theorem planarAt_ray_of_pos {x : ℂ} (him : x.im = 0) (hre : 0 < x.re) :
    PlanarAt ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) (x : OnePoint ℂ)
      {z | z.im = 0} := by
  refine exists_chart_sphere_coe (V := {z | 0 < z.re})
    (isOpen_lt continuous_const Complex.continuous_re) hre (Homeomorph.addRight (-x))
    (by simp) ?_
  intro z hz
  have hz' : 0 < z.re := hz
  rw [coe_mem_image_coe_union_infty]
  change z.im = 0 ∧ 0 ≤ z.re ↔ (z + -x).im = 0
  simp [him, hz'.le]

/-- On the sphere with the two marked points `0` and `∞`, the closed positive real half-line
with `∞` is a curve diagram: an arc from one marked point to the other. -/
theorem isCurveDiagram_ray :
    IsCurveDiagram ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞}) := by
  refine ⟨isCompact_image_coe_union_infty ?_, ?_, ?_, (Set.toFinite _).inter_of_right _⟩
  · exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  · intro p hp hpM
    induction p using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hpM
    | coe x =>
      have hx : x.im = 0 ∧ 0 ≤ x.re := coe_mem_image_coe_union_infty.1 hp
      have hx0 : x ≠ 0 := fun h => hpM (Or.inl (by rw [h]))
      have hxpos : 0 < x.re := lt_of_le_of_ne hx.2 fun h => hx0 (Complex.ext h.symm hx.1)
      exact Or.inl (planarAt_ray_of_pos hx.1 hxpos)
  · intro p hp hpM
    refine ⟨{1}, Finset.singleton_nonempty _, by simp, Or.inl ?_⟩
    induction p using OnePoint.rec with
    | infty => exact planarAt_ray_infty
    | coe x =>
      have hx0 : x = 0 := by
        rcases hpM with h | h
        · exact OnePoint.coe_injective h
        · exact absurd h (OnePoint.coe_ne_infty x)
      subst hx0
      exact planarAt_ray_zero

end MarkedSurface
