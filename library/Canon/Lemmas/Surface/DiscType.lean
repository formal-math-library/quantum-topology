/-
The closed disc is a surface of genus zero with one boundary circle.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.SphereStereo

/-!
# The closed disc has type `(0, 1, 0)`

The standard surface of genus zero is the unit sphere of `ℝ³`.  Removing from it the open lower
hemisphere, which is the image of the open unit disc under the inverse stereographic projection
of the plane, leaves the closed upper hemisphere, and vertical projection identifies that with
the closed unit disc.  The stereographic projection and the hemispheres are treated in
`Canon.Lemmas.Surface.SphereStereo`; this file applies them to `Surface.standard 0`.  It contains
lemmas only:

* `Surface.IsOfType.of_homeomorph`: the type of a surface is invariant under homeomorphism;
* `Surface.mem_standard_zero`: the standard surface of genus zero is the unit sphere;
* `Surface.isOfType_closedBall_complex`, `Surface.isOfType_closedBall_euclidean`: the closed unit
  disc of `ℂ`, and of the Euclidean plane, has type `(0, 1, 0)`.
-/

noncomputable section

namespace Surface

/-- A space homeomorphic to a surface of type `(g, n, p)` has type `(g, n, p)`. -/
theorem IsOfType.of_homeomorph {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {g n p : ℕ} (h : IsOfType S g n p) (e : S ≃ₜ T) : IsOfType T g n p := by
  obtain ⟨D, P, h1, h2, h3, h4, ⟨e'⟩⟩ := h
  exact ⟨D, P, h1, h2, h3, h4, ⟨e.symm.trans e'⟩⟩

/-- The standard surface of genus zero is the unit sphere `x² + y² + z² = 1`. -/
theorem mem_standard_zero {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard 0 ↔ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
  simp only [standard, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  constructor <;> intro h <;> linarith

/-- The standard surface of genus zero is the unit sphere of `ℝ³` about the origin. -/
theorem standard_zero_eq_sphere :
    standard 0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext q
  rw [mem_standard_zero, mem_sphere_iff_coord]

/-- The point `(a, b, c)` lies on the standard surface of genus zero when `a² + b² + c² = 1`. -/
theorem point₃_mem_standard_zero {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    point₃ a b c ∈ standard 0 :=
  point₃_mem (fun _ => mem_standard_zero) h

/-- The inverse stereographic projection of the plane onto the standard surface of genus zero
minus the pole `(0, 0, 1)`: the point `x` goes to `(2x₀, 2x₁, ‖x‖² - 1) / (‖x‖² + 1)`. -/
def stereoPlane : EuclideanSpace ℝ (Fin 2) → standard 0 :=
  stereo fun _ => mem_standard_zero

/-- The plane is homeomorphic to the standard surface of genus zero minus the pole `(0, 0, 1)`,
by the inverse stereographic projection; the inverse is `q ↦ (q₀, q₁) / (1 - q₂)`. -/
def planeHomeomorphPunctured : EuclideanSpace ℝ (Fin 2) ≃ₜ
    ↥{q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} :=
  planeHomeomorphPole fun _ => mem_standard_zero

/-- The inverse stereographic projection is an open embedding of the plane into the standard
surface of genus zero. -/
theorem isOpenEmbedding_stereoPlane : Topology.IsOpenEmbedding stereoPlane :=
  isOpenEmbedding_stereo _

/-- The image of the open unit disc under the inverse stereographic projection is the open lower
hemisphere. -/
theorem image_stereoPlane_ball :
    stereoPlane '' Metric.ball 0 1 = {q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} :=
  image_stereo_ball _

/-- What is left of the standard surface of genus zero after removing the image of the open unit
disc under the inverse stereographic projection, and no further points, is the closed upper
hemisphere. -/
theorem compl_stereoPlane_ball :
    ((⋃ _j : Fin 1, stereoPlane '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard 0)) : Set (standard 0)))ᶜ =
      {q : standard 0 | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2} := by
  rw [Set.iUnion_const, image_stereoPlane_ball, Finset.coe_empty, Set.union_empty]
  ext q
  simp

/-- The closed unit disc of `ℂ` is homeomorphic to the closed upper hemisphere of the standard
surface of genus zero: `w` goes to `(re w, im w, √(1 - |w|²))`, and the inverse is the vertical
projection. -/
def closedBallHomeomorphUpperCap : Metric.closedBall (0 : ℂ) 1 ≃ₜ
    ↥{q : standard 0 | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2} :=
  closedBallHomeomorphUpper fun _ => mem_standard_zero

/-- The closed unit disc of `ℂ` is a surface of genus zero with one boundary circle and no
punctures. -/
theorem isOfType_closedBall_complex : IsOfType (Metric.closedBall (0 : ℂ) 1) 0 1 0 :=
  ⟨fun _ => stereoPlane, ∅, fun _ => isOpenEmbedding_stereoPlane,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl,
    ⟨closedBallHomeomorphUpperCap.trans (Homeomorph.setCongr compl_stereoPlane_ball.symm)⟩⟩

/-- The closed unit disc of the Euclidean plane is a surface of genus zero with one boundary
circle and no punctures. -/
theorem isOfType_closedBall_euclidean :
    IsOfType (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 1 0 :=
  isOfType_closedBall_complex.of_homeomorph closedBallComplexHomeomorphEuclidean

end Surface
