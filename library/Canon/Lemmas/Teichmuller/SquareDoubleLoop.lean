/-
The loop of the ideal square run twice, and the lift of the holonomy along it.
-/
import Canon.Lemmas.Teichmuller.Development
import Canon.Lemmas.Teichmuller.FaceLifts
import Canon.Lemmas.Teichmuller.SimplyConnectedExamples
import Canon.Lemmas.Teichmuller.SquareCircle
import Canon.Lemmas.Teichmuller.SquareShear
import Canon.Teichmuller.Shear
import Canon.Teichmuller.ShearEvaluation

/-!
# The loop of the square run twice

The loop `Teichmuller.squareLoop` of the ideal square is developed onto a hyperbolic circle, and
the canonical lift of the holonomy along it is the matrix `-1`.  The same loop run twice in unit
time is again a closed immersed curve of the square; its tangent makes two full turns, and the
canonical lift of the holonomy along it is the identity matrix, of trace `2`.  So the square
carries closed curves with different traces.

The development `Teichmuller.squareDev t` of the square, which is simply connected and so is its
own universal covering space, has the shear parameters `t` on the diagonal and `1` on the four
boundary edges, and the evaluation at shear parameters sends the unit to `1`.
-/

open UpperHalfPlane Topology
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

/-- The loop of the square run twice in unit time. -/
noncomputable def squareLoopTwice (u : ℝ) : Surface.IdealRealization squareSide :=
  squareLoop (2 * u)

/-- The loop run twice is a closed curve: it has period `1`. -/
theorem periodic_squareLoopTwice : Function.Periodic squareLoopTwice 1 := fun u => by
  have h2 : 2 * (u + 1) = 2 * u + 1 + 1 := by ring
  rw [squareLoopTwice, squareLoopTwice, h2, periodic_squareLoop, periodic_squareLoop]

/-- The loop run twice is continuous. -/
theorem continuous_squareLoopTwice : Continuous squareLoopTwice :=
  contMDiff_squareLoop.continuous.comp (continuous_const.mul continuous_id)

/-- The circle run twice is a smooth curve of the upper half-plane. -/
theorem contDiff_squareCircle_twice {n : WithTop ℕ∞} :
    ContDiff ℝ n fun u : ℝ => (squareCircle (2 * u) : ℂ) :=
  (contDiff_squareCircle (n := n)).comp (contDiff_const.mul contDiff_id)

/-- The velocity of the circle run twice is twice the velocity of the circle. -/
theorem deriv_squareCircle_twice (u : ℝ) :
    deriv (fun s : ℝ => (squareCircle (2 * s) : ℂ)) u =
      2 * deriv (fun s : ℝ => (squareCircle s : ℂ)) (2 * u) := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => (squareCircle s : ℂ)) (2 * u) :=
    (contDiff_squareCircle (n := 1)).differentiable one_ne_zero _
  have hm : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have h := HasDerivAt.scomp u hd.hasDerivAt hm
  have e : ((fun s : ℝ => (squareCircle s : ℂ)) ∘ HMul.hMul (2 : ℝ)) =
      fun s : ℝ => (squareCircle (2 * s) : ℂ) := rfl
  rw [e] at h
  rw [h.deriv]
  simp

/-- The velocity of the circle run twice vanishes nowhere. -/
theorem deriv_squareCircle_twice_ne_zero (u : ℝ) :
    deriv (fun s : ℝ => (squareCircle (2 * s) : ℂ)) u ≠ 0 := by
  rw [deriv_squareCircle_twice]
  exact mul_ne_zero two_ne_zero (deriv_squareCircle_ne_zero _)

/-- Following the direction of the circle twice around gives the identity matrix: the rotations
about the centre end at the conjugate of the rotation matrix of angle `2 π`. -/
theorem isTangentLift_squareCircle_twice :
    IsTangentLift (fun u : ℝ => squareCircle (2 * u)) 1 := by
  have hg : ∀ t s : ℝ, (trans (-1 / 2) * rot (Real.pi * t) * (trans (-1 / 2))⁻¹) •
      squareCircle s = squareCircle (t + s) := by
    intro t s
    rw [squareCircle, squareCircle, mul_smul, mul_smul, inv_smul_smul, mul_add, rot_add,
      mul_smul]
  refine ⟨fun t => trans (-1 / 2) * rot (Real.pi * (2 * t)) * (trans (-1 / 2))⁻¹,
    (continuous_const.mul (continuous_rot.comp
      (continuous_const.mul (continuous_const.mul continuous_id)))).mul continuous_const,
    by simp [rot_zero], ?_, fun t _ => ⟨?_, 1, one_pos, ?_⟩⟩
  · have e : Real.pi * (2 * 1) = 2 * Real.pi := by ring
    show trans (-1 / 2) * rot (Real.pi * (2 * 1)) * (trans (-1 / 2))⁻¹ = 1
    rw [e, rot_two_pi, mul_one, mul_inv_cancel]
  · simp only [hg, mul_zero, add_zero]
  · have e : ∀ s : ℝ, 2 * t + 2 * s = 2 * (t + s) := fun s => by ring
    simp only [hg, e, Complex.ofReal_one, one_mul]
    exact deriv_comp_const_add (fun s : ℝ => (squareCircle (2 * s) : ℂ)) t 0 |>.trans
      (by rw [add_zero])

/-- For the development of the square, for every `t > 0`, the canonical lift of the holonomy
along the loop run twice is the identity matrix. -/
theorem isHolonomyLift_squareLoopTwice (t : ℝ) (ht : 0 < t) :
    IsHolonomyLift (id : Surface.IdealRealization squareSide → Surface.IdealRealization squareSide)
      (squareDev t ht) squareLoopTwice 1 := by
  refine ⟨isDevelopment_squareDev t ht, periodic_squareLoopTwice, squareLoopTwice,
    continuous_squareLoopTwice, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [squareLoopTwice, squareDev_squareLoop]
    exact contDiff_squareCircle_twice
  · simp only [squareLoopTwice, squareDev_squareLoop]
    exact deriv_squareCircle_twice_ne_zero
  · simp only [squareLoopTwice, squareDev_squareLoop]
    exact isTangentLift_squareCircle_twice

/-- The development of the square, for `t > 0`, has the shear parameters `t` on the diagonal and
`1` on the four boundary edges: the square is simply connected, and is its own universal
covering space. -/
theorem isShearCoordinates_squareDev_id (t : ℝ) (ht : 0 < t) :
    IsShearCoordinates squareTriangulation id (squareDev t ht) ![t, 1, 1, 1, 1] := by
  have hT : squareTriangulation.side = ![![1, 2, 0], ![0, 3, 4]] := rfl
  have h0 : ∀ y : Surface.idealTriangle,
      (squareDev t ht (squareTriangulation.faceMap 0 y) : ℂ) = idealPoint (-1) 0 y := fun _ => rfl
  have h1 : ∀ y : Surface.idealTriangle,
      (squareDev t ht (squareTriangulation.faceMap 1 y) : ℂ) = idealPoint 0 t y := fun _ => rfl
  have hb := square_isBoundaryEdge_iff hT
  have lift : ∀ f, IsFaceLift squareTriangulation id f (squareTriangulation.faceMap f) :=
    fun f => ⟨squareTriangulation.continuous_faceMap f, fun _ => rfl⟩
  have hdev := isDevelopment_id_of_injective (continuous_squareDev t ht) (injective_squareDev t ht)
  refine ⟨⟨inferInstance, hdev.1, Function.surjective_id⟩, ⟨hdev.2.1, hdev.2.2.1⟩, ?_, ?_,
    developedFaces_of_lifts hdev
    (fun f => squareTriangulation.faceMap f) lift
    (square_exists_isStandardFace (squareDev t ht) ht h0 h1) fun f f' k k' hne hs => ?_⟩
  · intro e
    fin_cases e <;> simp [ht]
  · intro e he
    have hne := (hb e).1 he
    fin_cases e
    · exact absurd rfl hne
    all_goals rfl
  · obtain ⟨y, y', hy, hy', hyy⟩ := exists_glued_points squareTriangulation hne hs
    obtain ⟨hside, g, hg, hr⟩ := square_exists_sheared (squareDev t ht) hT ht h0 h1 hne hs
    exact ⟨squareTriangulation.faceMap f', y, y', lift f', hy, hy', hyy, hyy, g, hg,
      by rw [hside]; exact hr⟩

/-- The evaluation at shear parameters sends the unit to `1`. -/
theorem shearEval_unit {F E : Type*} [Fintype F] [Fintype E] (w : ℂˣ) (side : F → Fin 3 → E)
    (x : E → ℝ) : shearEval w side x 1 = 1 := by
  have h : shearEval w side x (Skein.QuantumTorus.e w (Surface.edgeForm side) 0) =
      ∏ i, ((Real.sqrt (x i) : ℝ) : ℂ) ^ (0 : E → ℤ) i := by
    unfold shearEval
    rw [← Skein.QuantumTorus.basis_apply, Module.Basis.constr_basis]
  rw [Skein.QuantumTorus.e_zero] at h
  simpa using h

end Teichmuller
