/-
Smooth annuli and smooth primitive diagrams of the half-plane and of the punctured half-planes.
-/
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Lemmas.Surface.SmoothMulticurveTwoPunctures
import Canon.Lemmas.SurfaceDiagram.RoundAnnulus
import Canon.Lemmas.SurfaceDiagram.Astroid

/-!
# Smooth primitive diagrams: examples

Two curves that cobound a smooth annulus are freely homotopic simple loops.  In the punctured
half-plane the round circles of radii `1` and `1 / 2` about the puncture cobound a smooth
annulus, so together they are a smooth multicurve that is not primitive.  In the twice-punctured
half-plane the circles about the two punctures do not cobound a smooth annulus, so together they
are a smooth primitive diagram with two curves.

## Main results

* `Surface.CoboundSmoothAnnulus.exists_homotopic`: two curves that cobound a smooth annulus are
  the images of two injective homotopic loops.
* `Surface.not_coboundSmoothAnnulus_preimage_circle`: in an open subset of the half-plane, the
  round circle about a missing point does not cobound a smooth annulus with a subset lying above
  that point.
* `Surface.not_coboundSmoothAnnulus_tangent_circle`, `Surface.not_coboundSmoothAnnulus_astroid`,
  `Surface.not_isSmoothPrimitiveDiagram_circle`: in the half-plane, a circle that touches the
  boundary and a curve with cusps cobound no smooth annulus, and a round circle is not a smooth
  primitive diagram.
* `Surface.PuncturedPlane.coboundSmoothAnnulus_core_halfCircle`,
  `Surface.PuncturedPlane.not_isSmoothPrimitiveDiagram_core_union_halfCircle`,
  `Surface.PuncturedPlane.isSmoothPrimitiveDiagram_core`.
* `Surface.TwoPunctures.not_coboundSmoothAnnulus_cores`,
  `Surface.TwoPunctures.isSmoothPrimitiveDiagram_cores`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

/-! ### Homotopic loops from an annulus -/

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Two curves that cobound a smooth annulus are the images of two injective loops which are
homotopic: the levels of the annulus form the homotopy. -/
theorem CoboundSmoothAnnulus.exists_homotopic {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    ∃ γ₀ γ₁ : C(Circle, F), Function.Injective γ₀ ∧ Set.range γ₀ = S ∧
      Function.Injective γ₁ ∧ Set.range γ₁ = S' ∧ γ₀.Homotopic γ₁ := by
  obtain ⟨f, hf, hper, -, hinj, rfl, rfl⟩ := h
  obtain ⟨γ₀, γ₁, h0, h1, hH⟩ := exists_homotopic_of_periodic hf.continuous hper
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have key : ∀ (γ : C(Circle, F)) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ s, γ (Circle.exp (2 * Real.pi * s)) = f (s, t)) →
      Function.Injective γ ∧ Set.range γ = Set.range fun s => f (s, t) := by
    intro γ t ht hγ
    refine ⟨fun z z' hzz => ?_, ?_⟩
    · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
      obtain ⟨s', rfl⟩ := Circle.exists_exp_two_pi_mul z'
      rw [hγ, hγ] at hzz
      obtain ⟨-, k, hk⟩ := hinj s s' t ht t ht hzz
      rw [hk, Circle.exp_eq_exp]
      exact ⟨-k, by push_cast; ring⟩
    · ext x
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
        exact ⟨s, (hγ s).symm⟩
      · rintro ⟨s, rfl⟩
        exact ⟨_, hγ s⟩
  obtain ⟨hi0, hr0⟩ := key γ₀ 0 ⟨le_rfl, zero_le_one⟩ h0
  obtain ⟨hi1, hr1⟩ := key γ₁ 1 ⟨zero_le_one, le_rfl⟩ h1
  exact ⟨γ₀, γ₁, hi0, hr0, hi1, hr1, hH⟩

/-! ### A circle about a missing point of an open subset of the half-plane -/

/-- In an open subset of the half-plane, the round circle about a missing point does not cobound
a smooth annulus with a subset lying above that point: seen from the missing point, the circle
goes once round and a loop above it does not, and the levels of an annulus would be a homotopy
between them. -/
theorem not_coboundSmoothAnnulus_preimage_circle
    {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)} [T2Space U] {a : ℝ}
    (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2)))
    (hU' : ∀ x : U, x.1.1 0 = 2 → x.1.1 1 ≠ a) {S' : Set U} (hS' : ∀ x ∈ S', a < x.1.1 1) :
    ¬ CoboundSmoothAnnulus (Subtype.val ⁻¹' Circle.circle a : Set U) S' := by
  intro h
  obtain ⟨γ₀, γ₁, hi0, hr0, -, hr1, hH⟩ := h.exists_homotopic
  set r : C(U, Circle) := Circle.ofNonzero.comp (circleDirection U a hU') with hr
  have hcomp : (r.comp γ₀).Homotopic (r.comp γ₁) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl r) hH
  -- the second loop lies above the missing point
  have hnull : (r.comp γ₁).Nullhomotopic := by
    have hn : ((circleDirection U a hU').comp γ₁).Nullhomotopic := by
      refine nullhomotopic_of_forall_im_pos _ fun z => ?_
      have hz : γ₁ z ∈ S' := hr1 ▸ Set.mem_range_self z
      show 0 < (γ₁ z).1.1 1 - a
      linarith [hS' _ hz]
    exact hn.comp_right Circle.ofNonzero
  -- the first loop, seen from the missing point, is a homeomorphism of the circle
  have hloop : ∀ z, ∃ b : Circle, γ₀ z = circleLoop U a hU b := fun z => by
    have hz : γ₀ z ∈ Set.range γ₀ := Set.mem_range_self z
    rw [hr0, ← range_circleLoop hU] at hz
    obtain ⟨b, hb⟩ := hz
    exact ⟨b, hb.symm⟩
  have hra : ∀ b, r (circleLoop U a hU b) = b := fun b =>
    ofNonzero_circleDirection_circleLoop hU hU' b
  have hbij : Function.Bijective (r.comp γ₀) := by
    constructor
    · intro z z' hzz
      obtain ⟨b, hb⟩ := hloop z
      obtain ⟨b', hb'⟩ := hloop z'
      have hbb : b = b' := by
        have h1 : r (γ₀ z) = r (γ₀ z') := hzz
        rwa [hb, hb', hra, hra] at h1
      exact hi0 (by rw [hb, hb', hbb])
    · intro b
      have hz : circleLoop U a hU b ∈ Set.range γ₀ := by
        rw [hr0, ← range_circleLoop hU]
        exact Set.mem_range_self b
      obtain ⟨z, hz⟩ := hz
      refine ⟨z, ?_⟩
      show r (γ₀ z) = b
      rw [hz, hra]
  let e : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) (r.comp γ₀).continuous
  obtain ⟨y, hy⟩ := hnull
  have hn0 : (r.comp γ₀).Nullhomotopic := ⟨y, hcomp.trans hy⟩
  have hid : (r.comp γ₀).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id Circle := by
    ext z
    exact congrArg _ (e.apply_symm_apply z)
  exact Circle.not_nullhomotopic_id (hid ▸ hn0.comp_left ⟨e.symm, e.symm.continuous⟩)

/-! ### The twice-punctured half-plane -/

namespace TwoPunctures

open Skein.SurfaceDiagram.TwoPunctures

/-- The circles about the two punctures of the twice-punctured half-plane do not cobound a
smooth annulus: the first circle goes once round the first puncture, the second does not. -/
theorem not_coboundSmoothAnnulus_cores :
    ¬ CoboundSmoothAnnulus (Subtype.val ⁻¹' Circle.circle 0 : Set surface)
      (Subtype.val ⁻¹' Circle.circle 3) :=
  not_coboundSmoothAnnulus_preimage_circle circle_zero_subset_surface apply_one_ne_zero
    fun x hx => by
      have h3 := Circle.mem_circle_iff.1 hx
      nlinarith [sq_nonneg (x.1.1 0 - 2), sq_nonneg (x.1.1 1 - 2)]

/-- The circles about the two punctures together are a smooth primitive diagram of the
twice-punctured half-plane, with two curves. -/
theorem isSmoothPrimitiveDiagram_cores :
    IsSmoothPrimitiveDiagram
      (Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3) : Set surface) := by
  refine (isSmoothPrimitiveDiagram_iff_exists_family _).2
    ⟨2, ![Subtype.val ⁻¹' Circle.circle 0, Subtype.val ⁻¹' Circle.circle 3], fun i => ?_,
      fun i j hij => ?_, fun i j => ?_, ?_⟩
  · fin_cases i
    · exact ⟨isSmoothSimpleClosedCurve_core_zero, not_boundsSmoothDisk_core_zero⟩
    · exact ⟨isSmoothSimpleClosedCurve_core_three, not_boundsSmoothDisk_core_three⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_cores
    · exact disjoint_cores.symm
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact not_coboundSmoothAnnulus_self _
    · exact not_coboundSmoothAnnulus_cores
    · exact fun h => not_coboundSmoothAnnulus_cores h.symm
    · exact not_coboundSmoothAnnulus_self _
  · ext x
    simp only [Set.preimage_union, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]

end TwoPunctures

/-! ### The half-plane -/

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- In the half-plane, the round circle of radius `1` about `(1, 0)`, which touches the boundary
at the origin, cobounds no smooth annulus with the circle of radius `1 / 2` with the same
centre: the curves that cobound a smooth annulus lie in the interior. -/
theorem not_coboundSmoothAnnulus_tangent_circle :
    ¬ CoboundSmoothAnnulus {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1}
      {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1 / 4} := fun h =>
  not_isSmoothSimpleClosedCurve_tangent_circle h.isSmoothSimpleClosedCurve_left

/-- In the half-plane, the astroid `(2 + cos³ t, sin³ t)`, a closed curve with four cusps in the
interior, cobounds a smooth annulus with no set: the curves that cobound a smooth annulus are
smooth simple closed curves. -/
theorem not_coboundSmoothAnnulus_astroid (S : Set (EuclideanHalfSpace 2)) :
    ¬ CoboundSmoothAnnulus
      {x : EuclideanHalfSpace 2 | ∃ t : ℝ, x.1 0 = 2 + Real.cos t ^ 3 ∧ x.1 1 = Real.sin t ^ 3}
      S := fun h =>
  not_isArcAt_astroid
    ((astroid_eq ▸ h.isSmoothSimpleClosedCurve_left : IsSmoothSimpleClosedCurve astroid).isArcAt
      (Set.mem_range_self 0))

/-- The round circles of radius `1` about `(2, 0)` and `(2, 2)`, which touch at `(2, 1)`, do not
cobound a smooth annulus of the half-plane. -/
theorem not_coboundSmoothAnnulus_circle_zero_two :
    ¬ CoboundSmoothAnnulus (Circle.circle 0) (Circle.circle 2) := fun h => by
  let x : EuclideanHalfSpace 2 := ⟨!₂[2, 1], by simp⟩
  have h0 : x ∈ Circle.circle 0 := by
    rw [Circle.mem_circle_iff]
    simp [x]
  have h2 : x ∈ Circle.circle 2 := by
    rw [Circle.mem_circle_iff]
    simp [x]
    norm_num
  exact Set.disjoint_left.1 h.disjoint h0 h2

/-- A round circle of the half-plane is not a smooth primitive diagram: it bounds a smooth
disc. -/
theorem not_isSmoothPrimitiveDiagram_circle (a : ℝ) :
    ¬ IsSmoothPrimitiveDiagram (Circle.circle a) :=
  (boundsSmoothDisk_circle a).not_isSmoothPrimitiveDiagram

end HalfPlane

/-! ### Concentric circles of the punctured half-plane -/

namespace PuncturedPlane

open Skein.SurfaceDiagram.PuncturedPlane

/-- The round circles of radii `1` and `1 / 2` about the puncture cobound a smooth annulus of the
punctured half-plane. -/
theorem coboundSmoothAnnulus_core_halfCircle :
    CoboundSmoothAnnulus (Subtype.val ⁻¹' Circle.circle 0 : Set surface)
      {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} := by
  refine ⟨annulusMap, contMDiff_annulusMap, annulusMap_add_one,
    fun s t ht => injective_mfderiv_annulusMap s ht.1,
    fun s s' t ht t' ht' h => eq_of_annulusMap_eq ht ht' h, ?_, ?_⟩
  · rw [range_annulusMap, levelRadius_zero]
    ext x
    show (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 ^ 2 ↔ (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1
    rw [sub_zero, one_pow]
  · rw [range_annulusMap, levelRadius_one]
    ext x
    show (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = (1 / 2) ^ 2 ↔ (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4
    norm_num

/-- The round circles of radii `1` and `1 / 2` about the puncture together are not a smooth
primitive diagram of the punctured half-plane: they are parallel. -/
theorem not_isSmoothPrimitiveDiagram_core_union_halfCircle :
    ¬ IsSmoothPrimitiveDiagram ((Subtype.val ⁻¹' Circle.circle 0) ∪
      {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4}) := fun h =>
  h.2 _ _ Set.subset_union_left Set.subset_union_right isSmoothSimpleClosedCurve_core
    isSmoothSimpleClosedCurve_halfCircle coboundSmoothAnnulus_core_halfCircle

/-- The round circle about the puncture is a smooth primitive diagram of the punctured
half-plane. -/
theorem isSmoothPrimitiveDiagram_core :
    IsSmoothPrimitiveDiagram (Subtype.val ⁻¹' Circle.circle 0 : Set surface) :=
  isSmoothSimpleClosedCurve_core.isSmoothPrimitiveDiagram not_boundsSmoothDisk_core

/-- The round circle about the puncture does not cobound a smooth annulus with a round circle
that does not go round the puncture. -/
theorem not_coboundSmoothAnnulus_core_circle_three :
    ¬ CoboundSmoothAnnulus (Subtype.val ⁻¹' Circle.circle 0 : Set surface)
      (Subtype.val ⁻¹' Circle.circle 3) :=
  not_coboundSmoothAnnulus_preimage_circle circle_subset_surface apply_one_ne_zero
    fun x hx => by
      have h3 := Circle.mem_circle_iff.1 hx
      nlinarith [sq_nonneg (x.1.1 0 - 2), sq_nonneg (x.1.1 1 - 2)]

end PuncturedPlane

end Surface
