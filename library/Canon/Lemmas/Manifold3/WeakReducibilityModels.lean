/-
Subsets of three-space used to test weak reducibility and incompressibility.
-/
import Canon.Lemmas.Surface.Curve
import Canon.Surface.Curve
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Cylinders, flat discs, spikes, folds and wrapped discs

Elementary subsets of three-space, with their boundaries, and two facts on curves bounding discs.
-/

namespace Manifold3.WeakReducibilityTest

open Set Metric Topology Filter
open scoped Manifold ContDiff

/-- Three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map of the plane given by three coordinates. -/
noncomputable def param (a b c : ℂ → ℝ) (z : ℂ) : E3 := !₂[a z, b z, c z]

/-- A map with smooth coordinates is smooth. -/
theorem contDiff_param {a b c : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (param a b c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [param] <;> assumption

/-- A left inverse with a derivative makes the derivative injective. -/
theorem injective_fderiv_of_leftInverse {f : ℂ → E3} {g : E3 → ℂ} {z : ℂ} {V : Set ℂ}
    (hV : V ∈ 𝓝 z) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (h : ∀ w ∈ V, g (f w) = w) : Function.Injective (fderiv ℝ f z) := by
  have he : g ∘ f =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem hV h
  have hc := (hg.hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hi := hc.unique (hasFDerivAt_id z)
  intro v w hvw
  have := congrArg (fderiv ℝ g (f z)) hvw
  simpa [← ContinuousLinearMap.comp_apply, hi] using this

/-- An embedded circle with a retraction onto it bounds no disc. -/
theorem not_boundsDisk_of_retraction {X : Type*} [TopologicalSpace X] {C : Set X}
    (γ : C(Circle, X)) (r : C(X, Circle)) (h : ∀ u, r (γ u) = u) (hC : range γ = C) :
    ¬ Surface.BoundsDisk C := fun hb =>
  Surface.not_isContractibleCurve_of_retraction γ
    (Function.LeftInverse.isEmbedding h r.continuous γ.continuous) r h
    (hC ▸ Surface.BoundsDisk.isContractibleCurve hb)

/-- Transport of bounding a disc into a subspace along a homeomorphism of subspaces. -/
theorem boundsDisk_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S D : Set X}
    {T E : Set Y} (e : ↥S ≃ₜ ↥T) (he : ∀ x : S, (x : X) ∈ D ↔ (e x : Y) ∈ E) :
    Surface.BoundsDisk (X := ↥T) (Subtype.val ⁻¹' E) ↔
      Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' D) := by
  have hi : (Subtype.val ⁻¹' E : Set ↥T) = e '' (Subtype.val ⁻¹' D) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨fun h => ⟨x, (he x).2 h, rfl⟩,
      fun ⟨x', hx', hxx⟩ => e.injective hxx ▸ (he x').1 hx'⟩
  rw [hi, Surface.boundsDisk_image_homeomorph]

/-- The first two coordinates, measured from the axis through `(c, 0, 0)`. -/
noncomputable def shadow (c : ℝ) (q : E3) : ℂ :=
  ((q 0 - c : ℝ) : ℂ) + ((q 1 : ℝ) : ℂ) * Complex.I

/-- The solid cylinder of radius one about the vertical line through `(c, 0, 0)`. -/
def cylinder (c : ℝ) : Set E3 := {q | (q 0 - c) ^ 2 + q 1 ^ 2 ≤ 1}

/-- The outside of the unit cylinder about the vertical axis. -/
def outside : Set E3 := {q | 1 ≤ q 0 ^ 2 + q 1 ^ 2}

/-- The flat unit disc at height `h` about `(c, 0, h)`. -/
noncomputable def flat (c h : ℝ) : ℂ → E3 := param (fun z => c + z.re) Complex.im fun _ => h

/-- The squared length of the shadow. -/
theorem norm_shadow_sq (c : ℝ) (q : E3) : ‖shadow c q‖ ^ 2 = (q 0 - c) ^ 2 + q 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [shadow]
  ring

/-- The shadow is continuous. -/
theorem continuous_shadow (c : ℝ) : Continuous (shadow c) := by
  unfold shadow
  fun_prop

/-- The shadow is open. -/
theorem isOpenMap_shadow (c : ℝ) : IsOpenMap (shadow c) := by
  refine IsOpenMap.of_sections fun q => ⟨fun w => !₂[c + w.re, w.im, q 2], ?_, ?_, fun w => ?_⟩
  · fun_prop
  · ext i
    fin_cases i <;> simp [shadow]
  · simp [shadow, Complex.re_add_im]

/-- The cylinder is the preimage of the disc, its boundary that of the circle. -/
theorem frontier_cylinder (c : ℝ) :
    cylinder c = shadow c ⁻¹' closedBall 0 1 ∧ frontier (cylinder c) = shadow c ⁻¹' sphere 0 1 := by
  have h : cylinder c = shadow c ⁻¹' closedBall 0 1 := by
    ext q
    rw [mem_preimage, mem_closedBall_zero_iff, cylinder, mem_ofPred_eq, ← norm_shadow_sq]
    constructor <;> intro hq <;> nlinarith [norm_nonneg (shadow c q)]
  exact ⟨h, by rw [h, ← (isOpenMap_shadow c).preimage_frontier_eq_frontier_preimage
    (continuous_shadow c), frontier_closedBall (0 : ℂ) one_ne_zero]⟩

/-- The cylinder and its outside have one boundary. -/
theorem frontier_outside : frontier outside = shadow 0 ⁻¹' sphere 0 1 := by
  have h : outside = shadow 0 ⁻¹' (ball 0 1)ᶜ := by
    ext q
    rw [mem_preimage, mem_compl_iff, mem_ball_zero_iff, not_lt, outside, mem_ofPred_eq]
    have := norm_shadow_sq 0 q
    simp only [sub_zero] at this
    rw [← this]
    constructor <;> intro hq <;> nlinarith [norm_nonneg (shadow 0 q)]
  rw [h, ← (isOpenMap_shadow 0).preimage_frontier_eq_frontier_preimage (continuous_shadow 0),
    frontier_compl, frontier_ball (0 : ℂ) one_ne_zero]

/-- The retraction of the boundary of a cylinder onto the circle. -/
noncomputable def retractCylinder (c : ℝ) : C(↥(frontier (cylinder c)), Circle) :=
  ⟨fun x => ⟨shadow c x, (frontier_cylinder c).2.subset x.2⟩,
    ((continuous_shadow c).comp continuous_subtype_val).subtype_mk _⟩

/-- A curved spike: a smooth injective image of the disc with vanishing differential at the
tip. -/
def spike : Set E3 := {q | q 2 ^ 3 = q 0 ^ 2 + q 1 ^ 2 ∧ q 2 ≤ 1}

/-- The sheet bent along a line. -/
def folded : Set E3 := {q | q 2 = |q 0|}

/-- The linear map squeezing the radius and quadrupling the angle. -/
noncomputable def wrapLinear : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 / 2 : ℂ) + Complex.imCLM.smulRight (4 * Complex.I)

/-- A disc wrapped around the axis, overlapping itself. -/
noncomputable def wrap : ℂ → E3 :=
  param (fun z => (Complex.exp (wrapLinear z)).re) (fun z => (Complex.exp (wrapLinear z)).im)
    fun _ => 0

/-- The flat unit disc is an immersed disc of space with a smooth parametrisation. -/
theorem flat_spec (c h : ℝ) :
    ContDiff ℝ ∞ (flat c h) ∧ Function.Injective (flat c h) ∧
      ∀ z, Function.Injective (fderiv ℝ (flat c h) z) := by
  have hf : ContDiff ℝ ∞ (flat c h) :=
    contDiff_param (contDiff_const.add Complex.reCLM.contDiff) Complex.imCLM.contDiff contDiff_const
  have hl : ∀ w, shadow c (flat c h w) = w := fun w => by
    simp [shadow, flat, param, Complex.re_add_im]
  exact ⟨hf, Function.LeftInverse.injective hl, fun z => injective_fderiv_of_leftInverse
    (Filter.univ_mem (f := 𝓝 z)) (hf.differentiable (by simp) z) (by
      unfold shadow
      exact DifferentiableAt.add
        (Complex.ofRealCLM.differentiableAt.comp _ (f := fun q : E3 => q 0 - c) (by fun_prop))
        ((Complex.ofRealCLM.differentiableAt.comp _ (f := fun q : E3 => q 1)
          (by fun_prop)).mul_const _))
    fun w _ => hl w⟩

/-- The flat disc in the cylinder about its axis: it lies in the cylinder, meets the boundary in
its round circle, and that circle bounds no disc in the boundary. -/
theorem flat_cylinder (c h : ℝ) :
    flat c h '' closedBall 0 1 ⊆ cylinder c ∧
      flat c h '' closedBall 0 1 ∩ frontier (cylinder c) = flat c h '' sphere 0 1 ∧
      ¬ Surface.BoundsDisk (X := ↥(frontier (cylinder c)))
        (Subtype.val ⁻¹' (flat c h '' closedBall 0 1)) := by
  have hl : ∀ w, shadow c (flat c h w) = w := fun w => by
    simp [shadow, flat, param, Complex.re_add_im]
  have hinter : flat c h '' closedBall 0 1 ∩ frontier (cylinder c) = flat c h '' sphere 0 1 := by
    rw [(frontier_cylinder c).2]
    ext x
    constructor
    · rintro ⟨⟨z, -, rfl⟩, hx⟩
      exact ⟨z, hl z ▸ hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem _ (sphere_subset_closedBall hz), by rwa [mem_preimage, hl]⟩
  refine ⟨?_, hinter, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [(frontier_cylinder c).1, mem_preimage, hl]
    exact hz
  · let γ : C(Circle, ↥(frontier (cylinder c))) :=
      ⟨fun u => ⟨flat c h u, (hinter.ge (mem_image_of_mem _
        (mem_sphere_zero_iff_norm.2 u.norm_coe))).2⟩,
        ((flat_spec c h).1.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine not_boundsDisk_of_retraction γ (retractCylinder c) (fun u => Circle.ext (hl u)) ?_
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 u.norm_coe.le)
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hinter.le ⟨hx, x.2⟩
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩

/-- The equatorial disc of the unit ball meets the unit sphere in the equator. -/
theorem flat_sphere :
    flat 0 0 '' closedBall 0 1 ∩ sphere (0 : E3) 1 = flat 0 0 '' sphere 0 1 ∧
      flat 0 0 '' closedBall 0 1 ⊆ closedBall (0 : E3) 1 := by
  have hn : ∀ z : ℂ, ‖flat 0 0 z‖ = ‖z‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg z), EuclideanSpace.norm_sq_eq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fin.sum_univ_three]
    simp [flat, param, sq_abs]
    ring
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨z, -, rfl⟩, hx⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 (hn z ▸ mem_sphere_zero_iff_norm.1 hx), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem _ (sphere_subset_closedBall hz),
        mem_sphere_zero_iff_norm.2 ((hn z).trans (mem_sphere_zero_iff_norm.1 hz))⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 ((hn z).le.trans (mem_closedBall_zero_iff.1 hz))

end Manifold3.WeakReducibilityTest
