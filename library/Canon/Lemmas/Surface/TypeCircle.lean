/-
Every compact surface of type `(g, n, 0)` contains an embedded circle.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Topology.CircleFibre

/-!
# A circle in every surface without punctures

A surface of type `(g, n, 0)` is the standard closed surface of genus `g` minus `n` open discs.
If `n = 0` it contains the unit circle of the plane `z = 0`; otherwise it contains the boundary
circle of the first removed disc.  So there is always an injective continuous map from the
circle into the surface.  In particular such a surface is not empty, and a space into which the
circle does not embed contains no such surface.  An injective continuous map from the circle to
itself is onto, so a subset of the circle with a piece that is such a surface is the whole
circle.

* `Surface.circlePlane`: the circle as the unit circle of the Euclidean plane.
* `Surface.circleStandard`: the unit circle of the plane `z = 0` inside `Surface.standard g`.
* `Surface.IsOfType.exists_continuous_injective_circle`: the embedded circle.
* `Surface.IsOfType.nonempty`: a surface without punctures is not empty.
* `Surface.IsOfType.eq_univ_of_subset_circle`: no proper subset of the circle contains one.
-/

noncomputable section

namespace Surface

/-- The point `(Re z, Im z)` of the Euclidean plane, for `z` on the unit circle of `ℂ`. -/
def circlePlane (z : Circle) : EuclideanSpace ℝ (Fin 2) := !₂[(z : ℂ).re, (z : ℂ).im]

/-- The point `(Re z, Im z)` has norm one. -/
theorem norm_circlePlane (z : Circle) : ‖circlePlane z‖ = 1 := by
  have h : ‖circlePlane z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hz : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.normSq_apply] at hz
    show (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1
    nlinarith
  have h0 : 0 ≤ ‖circlePlane z‖ := norm_nonneg _
  nlinarith

/-- The map `z ↦ (Re z, Im z)` is continuous. -/
theorem continuous_circlePlane : Continuous circlePlane := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val

/-- The map `z ↦ (Re z, Im z)` is injective. -/
theorem injective_circlePlane : Function.Injective circlePlane := by
  intro z w h
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp) h
  have h0 : (z : ℂ).re = (w : ℂ).re := congrFun h' 0
  have h1 : (z : ℂ).im = (w : ℂ).im := congrFun h' 1
  exact Circle.ext (Complex.ext h0 h1)

/-- The point `(Re z, Im z, 0)` of the standard surface of genus `g`: the unit circle of the
plane `z = 0` lies on every standard surface. -/
def circleStandard (g : ℕ) (z : Circle) : standard g :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, 0], by
    have hz : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.normSq_apply] at hz
    have h1 : (1 : ℝ) - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = 0 := by nlinarith
    show (0 : ℝ) ^ 2 = (1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) * _
    rw [h1, zero_mul]
    norm_num⟩

/-- The map `z ↦ (Re z, Im z, 0)` into the standard surface is continuous. -/
theorem continuous_circleStandard (g : ℕ) : Continuous (circleStandard g) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val
  · exact continuous_const

/-- The map `z ↦ (Re z, Im z, 0)` into the standard surface is injective. -/
theorem injective_circleStandard (g : ℕ) : Function.Injective (circleStandard g) := by
  intro z w h
  have h' := congrArg (fun q : standard g => (q : EuclideanSpace ℝ (Fin 3)).ofLp) h
  have h0 : (z : ℂ).re = (w : ℂ).re := congrFun h' 0
  have h1 : (z : ℂ).im = (w : ℂ).im := congrFun h' 1
  exact Circle.ext (Complex.ext h0 h1)

/-- A surface of type `(g, n, 0)` contains an embedded circle: there is an injective continuous
map from the circle into it. -/
theorem IsOfType.exists_continuous_injective_circle {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : ∃ ι : Circle → S, Continuous ι ∧ Function.Injective ι := by
  obtain ⟨D, P, hD, hdisj, -, hcard, ⟨e⟩⟩ := h
  have hP : P = ∅ := Finset.card_eq_zero.1 hcard
  subst hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmem : ∀ z : Circle, circleStandard g z ∈
        ((⋃ j, D j '' Metric.ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := by
      intro z hz
      rcases hz with hz | hz
      · obtain ⟨j, -⟩ := Set.mem_iUnion.1 hz
        exact j.elim0
      · simp at hz
    refine ⟨fun z => e.symm ⟨circleStandard g z, hmem z⟩, ?_, ?_⟩
    · exact e.symm.continuous.comp ((continuous_circleStandard g).subtype_mk _)
    · intro z w hzw
      exact injective_circleStandard g (congrArg Subtype.val (e.symm.injective hzw))
  · have hmem : ∀ z : Circle, D ⟨0, hn⟩ (circlePlane z) ∈
        ((⋃ j, D j '' Metric.ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := by
      intro z hz
      rcases hz with hz | hz
      · obtain ⟨j, x, hx, hxz⟩ := Set.mem_iUnion.1 hz
        by_cases hj : j = ⟨0, hn⟩
        · subst hj
          have hx' : x = circlePlane z := (hD _).injective hxz
          rw [hx', Metric.mem_ball, dist_zero_right, norm_circlePlane] at hx
          exact lt_irrefl _ hx
        · have hd := hdisj hj
          refine Set.disjoint_left.1 hd (Set.mem_image_of_mem _ (Metric.ball_subset_closedBall hx))
            ?_
          rw [hxz]
          refine Set.mem_image_of_mem _ ?_
          rw [Metric.mem_closedBall, dist_zero_right, norm_circlePlane]
      · simp at hz
    refine ⟨fun z => e.symm ⟨D ⟨0, hn⟩ (circlePlane z), hmem z⟩, ?_, ?_⟩
    · exact e.symm.continuous.comp
        (((hD _).continuous.comp continuous_circlePlane).subtype_mk _)
    · intro z w hzw
      exact injective_circlePlane
        ((hD _).injective (congrArg Subtype.val (e.symm.injective hzw)))

/-- A surface of type `(g, n, 0)` is not empty. -/
theorem IsOfType.nonempty {S : Type*} [TopologicalSpace S] {g n : ℕ} (h : IsOfType S g n 0) :
    Nonempty S := by
  obtain ⟨ι, -, -⟩ := h.exists_continuous_injective_circle
  exact ⟨ι 1⟩

/-- If a subset `C` of a subset `S` of the circle is, as a space, a surface of type `(g, n, 0)`,
then `S` is the whole circle. -/
theorem IsOfType.eq_univ_of_subset_circle {S : Set Circle} {C : Set S} {g n : ℕ}
    (h : IsOfType C g n 0) : S = Set.univ := by
  obtain ⟨ι, hι, hinj⟩ := h.exists_continuous_injective_circle
  exact Circle.eq_univ_of_continuous_injective (fun z => (ι z : S))
    (continuous_subtype_val.comp hι) (fun z w hzw => hinj (Subtype.ext hzw))

end Surface
