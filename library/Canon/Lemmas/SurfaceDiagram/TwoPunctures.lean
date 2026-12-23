/-
The twice-punctured half-plane: its two round circles, the reflection that exchanges them, and
no isotopy that does.
-/
import Canon.Lemmas.SurfaceDiagram.RoundCircle

/-!
# The twice-punctured half-plane

The surface `Skein.SurfaceDiagram.TwoPunctures.surface` is the half-plane without the points
`(2, 0)` and `(2, 3)`, the centres of the round circles `Circle.circle 0` and `Circle.circle 3`.
The statements are spelled out with diffeomorphisms: the file does not import the notions of
`Canon.Surface.SmoothMulticurve`.

## Main definitions and results

* `Skein.SurfaceDiagram.TwoPunctures.surface`: the twice-punctured half-plane.
* `Skein.SurfaceDiagram.TwoPunctures.reflectDiffeomorph`,
  `Skein.SurfaceDiagram.TwoPunctures.image_reflectDiffeomorph_core`: the reflection
  `(x, y) ↦ (x, 3 - y)` is a diffeomorphism of the surface that carries the circle about the
  first puncture onto the circle about the second.
* `Skein.SurfaceDiagram.TwoPunctures.not_exists_isotopy_cores`: no isotopy of the surface does.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram.TwoPunctures

/-- The point `(2, 3)` of the half-plane, the centre of the circle `Circle.circle 3`. -/
def centre : EuclideanHalfSpace 2 :=
  ⟨!₂[2, 3], by simp⟩

/-- The half-plane without the points `(2, 0)` and `(2, 3)`, an open subset of the half-plane
and so a surface with boundary. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{z | z ≠ PuncturedPlane.centre ∧ z ≠ centre},
    haveI := PuncturedPlane.t2Space_halfSpace; isOpen_ne.inter isOpen_ne⟩

/-- The twice-punctured half-plane is a Hausdorff space. -/
instance : T2Space surface :=
  haveI := PuncturedPlane.t2Space_halfSpace
  inferInstance

/-- A point of the half-plane with coordinates `(2, 0)` is the first puncture. -/
theorem eq_puncturedPlane_centre {z : EuclideanHalfSpace 2} (h0 : z.1 0 = 2) (h1 : z.1 1 = 0) :
    z = PuncturedPlane.centre := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A point of the half-plane with coordinates `(2, 3)` is the second puncture. -/
theorem eq_centre {z : EuclideanHalfSpace 2} (h0 : z.1 0 = 2) (h1 : z.1 1 = 3) : z = centre := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A point of the twice-punctured half-plane above `2` on the first axis is not at height
`0`. -/
theorem apply_one_ne_zero (x : surface) (h0 : x.1.1 0 = 2) : x.1.1 1 ≠ 0 := fun h1 =>
  x.2.1 (eq_puncturedPlane_centre h0 h1)

/-- A point of the twice-punctured half-plane above `2` on the first axis is not at height
`3`. -/
theorem apply_one_ne_three (x : surface) (h0 : x.1.1 0 = 2) : x.1.1 1 ≠ 3 := fun h1 =>
  x.2.2 (eq_centre h0 h1)

/-- The circle about the first puncture lies in the twice-punctured half-plane. -/
theorem circle_zero_subset_surface :
    Circle.circle 0 ⊆ (surface : Set (EuclideanHalfSpace 2)) := by
  intro z hz
  have h := Circle.mem_circle_iff.1 hz
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp [PuncturedPlane.centre] at h
  · rintro rfl
    norm_num [centre] at h

/-- The circle about the second puncture lies in the twice-punctured half-plane. -/
theorem circle_three_subset_surface :
    Circle.circle 3 ⊆ (surface : Set (EuclideanHalfSpace 2)) := by
  intro z hz
  have h := Circle.mem_circle_iff.1 hz
  refine ⟨?_, ?_⟩
  · rintro rfl
    norm_num [PuncturedPlane.centre] at h
  · rintro rfl
    simp [centre] at h

/-- The two circles about the punctures are disjoint in the twice-punctured half-plane. -/
theorem disjoint_cores :
    Disjoint (Subtype.val ⁻¹' Circle.circle 0 : Set surface) (Subtype.val ⁻¹' Circle.circle 3) :=
  Circle.disjoint_circle_zero_three.preimage _

/-- The reflection `(x, y) ↦ (x, 3 - y)` of the half-plane, which exchanges the points `(2, 0)`
and `(2, 3)`. -/
def reflect (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[x.1 0, 3 - x.1 1], by simpa using x.2⟩

/-- The first coordinate of the reflected point. -/
theorem reflect_apply_zero (x : EuclideanHalfSpace 2) : (reflect x).1 0 = x.1 0 :=
  rfl

/-- The second coordinate of the reflected point. -/
theorem reflect_apply_one (x : EuclideanHalfSpace 2) : (reflect x).1 1 = 3 - x.1 1 :=
  rfl

/-- The reflection of the half-plane is an involution. -/
theorem reflect_reflect (x : EuclideanHalfSpace 2) : reflect (reflect x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact reflect_apply_zero _
  · show 3 - (3 - x.1 1) = x.1 1
    ring

/-- The reflection of the half-plane is smooth. -/
theorem contMDiff_reflect : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ reflect := by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[v 0, 3 - v 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0
      fun_prop
    · change ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => 3 - v 1
      fun_prop
  refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff
    (h1.contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2))) fun x => ?_).congr fun x => ?_
  · exact ⟨reflect x, rfl⟩
  · exact ((𝓡∂ 2).left_inv (reflect x)).symm

/-- The reflection of the half-plane preserves the twice-punctured half-plane. -/
theorem reflect_mem_surface (x : surface) : reflect x.1 ∈ surface := by
  refine ⟨fun h => x.2.2 (eq_centre ?_ ?_), fun h => x.2.1 (eq_puncturedPlane_centre ?_ ?_)⟩
  · have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
    exact h0
  · have h1 : 3 - x.1.1 1 = 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    linarith
  · have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
    exact h0
  · have h1 : 3 - x.1.1 1 = 3 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    linarith

/-- The reflection `(x, y) ↦ (x, 3 - y)` as a diffeomorphism of the twice-punctured
half-plane. -/
def reflectDiffeomorph : surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ surface where
  toFun x := ⟨reflect x.1, reflect_mem_surface x⟩
  invFun x := ⟨reflect x.1, reflect_mem_surface x⟩
  left_inv x := Subtype.ext (reflect_reflect x.1)
  right_inv x := Subtype.ext (reflect_reflect x.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff surface _).1
    (contMDiff_reflect.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff surface _).1
    (contMDiff_reflect.comp contMDiff_subtype_val)

/-- The reflection of the twice-punctured half-plane carries the circle about the first puncture
onto the circle about the second. -/
theorem image_reflectDiffeomorph_core :
    reflectDiffeomorph '' (Subtype.val ⁻¹' Circle.circle 0) =
      Subtype.val ⁻¹' Circle.circle 3 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (y.1.1 0 - 2) ^ 2 + (y.1.1 1 - 0) ^ 2 = 1 := hy
    show ((reflect y.1).1 0 - 2) ^ 2 + ((reflect y.1).1 1 - 3) ^ 2 = 1
    rw [reflect_apply_zero, reflect_apply_one]
    linarith
  · intro hx
    have hx' : (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 3) ^ 2 = 1 := hx
    refine ⟨reflectDiffeomorph x, ?_, Subtype.ext (reflect_reflect x.1)⟩
    show ((reflect x.1).1 0 - 2) ^ 2 + ((reflect x.1).1 1 - 0) ^ 2 = 1
    rw [reflect_apply_zero, reflect_apply_one]
    linarith

/-- No isotopy of the twice-punctured half-plane carries the circle about the first puncture
onto the circle about the second: the first circle goes once round the first puncture, the
second does not. -/
theorem not_exists_isotopy_cores :
    ¬ ∃ Φ : (ℝ × surface) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × surface),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
        (fun p => (Φ (1, p)).2) '' (Subtype.val ⁻¹' Circle.circle 0) =
          Subtype.val ⁻¹' Circle.circle 3 := by
  rintro ⟨Φ, -, h0, him⟩
  set γ₀ : C(Circle, surface) := circleLoop surface 0 circle_zero_subset_surface with hγ₀
  set γ₁ : C(Circle, surface) :=
    ⟨fun z => (Φ (1, γ₀ z)).2, continuous_snd.comp (Φ.continuous.comp
      (continuous_const.prodMk γ₀.continuous))⟩ with hγ₁
  set r : C(surface, Circle) :=
    Circle.ofNonzero.comp (circleDirection surface 0 apply_one_ne_zero) with hr
  -- the isotopy is a homotopy from the loop about the first puncture to its image
  have hH : γ₀.Homotopic γ₁ :=
    ⟨{  toFun := fun p => (Φ ((p.1 : ℝ), γ₀ p.2)).2
        continuous_toFun := continuous_snd.comp (Φ.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (γ₀.continuous.comp continuous_snd)))
        map_zero_left := fun z => by
          show (Φ (((0 : unitInterval) : ℝ), γ₀ z)).2 = γ₀ z
          rw [Set.Icc.coe_zero, h0]
        map_one_left := fun z => rfl }⟩
  have hcomp : (r.comp γ₀).Homotopic (r.comp γ₁) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl r) hH
  have hid : r.comp γ₀ = ContinuousMap.id Circle := by
    ext z
    exact congrArg _
      (ofNonzero_circleDirection_circleLoop circle_zero_subset_surface apply_one_ne_zero z)
  -- the image lies on the circle about the second puncture, above the first
  have him' : ∀ z, (γ₁ z).1 ∈ Circle.circle 3 := fun z => by
    have hz : γ₁ z ∈ (fun p => (Φ (1, p)).2) '' (Subtype.val ⁻¹' Circle.circle 0) :=
      ⟨γ₀ z, by rw [← range_circleLoop circle_zero_subset_surface]; exact ⟨z, rfl⟩, rfl⟩
    rw [him] at hz
    exact hz
  have hnull : (r.comp γ₁).Nullhomotopic := by
    have hn : ((circleDirection surface 0 apply_one_ne_zero).comp γ₁).Nullhomotopic := by
      refine nullhomotopic_of_forall_im_pos _ fun z => ?_
      have h3 := Circle.mem_circle_iff.1 (him' z)
      show 0 < (γ₁ z).1.1 1 - 0
      nlinarith [sq_nonneg ((γ₁ z).1.1 0 - 2), sq_nonneg ((γ₁ z).1.1 1 - 2)]
    exact hn.comp_right Circle.ofNonzero
  obtain ⟨y, hy⟩ := hnull
  refine Circle.not_nullhomotopic_id ⟨y, ?_⟩
  rw [← hid]
  exact hcomp.trans hy

end Skein.SurfaceDiagram.TwoPunctures
