/-
Tests for the connections of a spin-c structure in dimension four.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusForms
import Canon.Lemmas.Manifold.SpincFour.FlatTorusTwoFrames
import Canon.Lemmas.Manifold.SpincFour.SpinConnection
import Canon.Manifold.SpincFour.Connection

/-!
# Tests for the connections of a spin-c structure

* every frame has exactly one spin connection, and a change of the form by `β` changes it by
  `i β / 2` on both bundles;
* on the product structure of the flat torus the connections are the smooth one-forms `θ`, and
  the spin connection of `θ` is `i θ / 2` on both bundles, so it is zero only where `θ` is;
* in two frames whose transition determinant winds once round the first coordinate the forms
  differ by `2π dx₀`, and in the twisted frame the spin connection has a part outside the scalars;
* the transition function of the determinant line with its connection is that winding function,
  a constant form
  gives a flat line and `sin (2π x₀) dx₁` one that is not.
-/

namespace Manifold.SpincStructureFour.ConnectionTests

open Bundle Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix Real

noncomputable section

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- At every point of a frame exactly one pair of families of matrices is the spin connection. -/
theorem existsUnique_spinConnection (A : DeterminantConnection S) {i : S.Index} {x : M}
    (hx : x ∈ S.baseSet i) :
    ∃! p : (TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        (TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      A.IsSpinConnectionAt i x p.1 p.2 :=
  A.existsUnique_isSpinConnectionAt hx

/-- Adding `β` to the connection form adds `i β / 2` to both halves of the spin connection. -/
theorem spinConnection_add_form (A B : DeterminantConnection S) (i : S.Index) (x : M)
    (ωp ωm τp τm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ v, τp v = ωp v + (I / 2 * ((B.form i x ![v] - A.form i x ![v] : ℝ) : ℂ)) • 1)
    (hm : ∀ v, τm v = ωm v + (I / 2 * ((B.form i x ![v] - A.form i x ![v] : ℝ) : ℂ)) • 1)
    (h : A.IsSpinConnectionAt i x ωp ωm) : B.IsSpinConnectionAt i x τp τm := by
  refine ⟨fun v => ?_, fun Y hY v a b => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.1 v
    refine ⟨?_, ?_, ?_⟩
    · simp [hp, h1, neg_add_rev, neg_div, add_comm]
    · simp [hm, h2, neg_add_rev, neg_div, add_comm]
    · simp [hp, h3]
      ring
  · have h4 := h.2 Y hY v a b
    simpa [hp, hm, add_mul, mul_add] using h4

/-- The transition functions of the determinant line are the determinants of those of `S⁺`. -/
theorem lineConnection_transition (A : DeterminantConnection S) (i j : S.Index) (x : M)
    (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j) :
    inner ℂ (A.lineConnection.frame i x) (A.lineConnection.frame j x) =
      (S.coordPlus i j x).det :=
  inner_det_coordPlus S hi hj

end General

/-- Every smooth real one-form is a connection of the product structure. -/
theorem exists_connection_flatTorus (θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ)
    (hθ : IsSmoothForm (𝓡 4) θ) : ∃ A : DeterminantConnection flatTorus, A.form () = θ :=
  ⟨flatTorusConnection θ hθ, rfl⟩

/-- Every connection of the product structure is a smooth one-form. -/
theorem isSmoothForm_flatTorus (A : DeterminantConnection flatTorus) :
    IsSmoothForm (𝓡 4) (A.form ()) := fun x₀ =>
  (A.contDiffOn_form () x₀).mono fun _ hz => ⟨hz, mem_univ _⟩

/-- On the product structure the spin connection of the form `θ` is `i θ / 2` on both bundles. -/
theorem spinConnection_flatTorus (A : DeterminantConnection flatTorus) (x : FlatTorus 4)
    (ωp ωm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    A.IsSpinConnectionAt () x ωp ωm ↔
      ωp = flatSpinForm (A.form () x) ∧ ωm = flatSpinForm (A.form () x) := by
  refine ⟨fun h => eq_flatSpinForm_of_isSpinConnectionAt (isSmoothForm_flatTorus A) h, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact isSpinConnectionAt_flatTorus (isSmoothForm_flatTorus A) () x

/-- The zero matrices are no spin connection where the connection form is not zero. -/
theorem not_spinConnection_zero (A : DeterminantConnection flatTorus) (x : FlatTorus 4)
    (v : EuclideanSpace ℝ (Fin 4)) (hv : A.form () x ![v] ≠ 0) :
    ¬ A.IsSpinConnectionAt () x 0 0 := fun h => by
  have h3 : (0 : Matrix (Fin 2) (Fin 2) ℂ).trace = I * (A.form () x ![v] : ℂ) := (h.1 v).2.2
  simp at h3
  exact hv (by exact_mod_cast h3)

/-- In the two frames the forms of every connection differ by `2π dx₀`. -/
theorem form_sub_twoFrameTorus (A : DeterminantConnection twoFrameTorus) (x : FlatTorus 4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    A.form true x ![v] - A.form false x ![v] = 2 * π * v 0 := by
  have h := A.mfderiv_det_coordPlus false true x ⟨mem_univ _, mem_univ _⟩ v
  rw [show (fun y => (twoFrameTorus.coordPlus false true y).det) = FlatTorus.winding 0 from
      funext det_coordPlus_false_true, det_coordPlus_false_true] at h
  have h2 : 2 * (π : ℂ) * I * (v 0 : ℂ) * FlatTorus.winding 0 x =
      I * ((A.form true x ![v] - A.form false x ![v] : ℝ) : ℂ) * FlatTorus.winding 0 x :=
    (FlatTorus.mfderiv_winding (d := 4) 0 x v).symm.trans h
  have h3 : (I * FlatTorus.winding 0 x) * ((2 * π * v 0 : ℝ) : ℂ) =
      (I * FlatTorus.winding 0 x) * ((A.form true x ![v] - A.form false x ![v] : ℝ) : ℂ) := by
    push_cast at h2 ⊢
    linear_combination h2
  have hne : I * FlatTorus.winding 0 x ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero fun h0 => by simpa [h0] using FlatTorus.norm_winding 0 x
  exact_mod_cast (mul_left_cancel₀ hne h3).symm

/-- Every constant form in the twisted frame extends to a connection. -/
theorem exists_connection_twoFrameTorus (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    ∃ A : DeterminantConnection twoFrameTorus, ∀ x, A.form true x = α :=
  ⟨twoFrameConnection α, fun _ => rfl⟩

/-- In the twisted frame the spin connection has the part `2π i dx₀` in one diagonal entry on
`S⁺` only. -/
theorem spinConnection_twoFrameTorus (A : DeterminantConnection twoFrameTorus) (x : FlatTorus 4)
    (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) (hα : A.form true x = α) :
    A.IsSpinConnectionAt true x (twistedSpinPlus α)
      (flatSpinForm (α - (2 * π) • coordForm 0)) := by
  subst hα
  exact isSpinConnectionAt_twoFrameTorus (A.form true x) x

/-- The determinant line of the two frames has the winding function as transition. -/
theorem lineConnection_twoFrameTorus (A : DeterminantConnection twoFrameTorus) (x : FlatTorus 4) :
    inner ℂ (A.lineConnection.frame false x) (A.lineConnection.frame true x) =
      FlatTorus.winding 0 x :=
  (inner_det_coordPlus twoFrameTorus (mem_univ x) (mem_univ x)).trans (det_coordPlus_false_true x)

/-- The forms of the determinant line in the two frames differ by `2π dx₀`. -/
theorem lineConnection_form_sub (A : DeterminantConnection twoFrameTorus) (x : FlatTorus 4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    A.lineConnection.form true x ![v] - A.lineConnection.form false x ![v] = 2 * π * v 0 :=
  form_sub_twoFrameTorus A x v

/-- A constant connection form gives a flat line. -/
theorem lineConnection_flat (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : DeterminantConnection flatTorus) (hA : A.form () = fun _ => α) :
    A.lineConnection.HasCurvature (fun _ => 0) := fun i x _ => by
  change extDeriv (𝓡 4) (A.form ()) x = _
  rw [hA, extDeriv_constForm]
  simp

/-- No connection has the zero form in both of the two frames. -/
theorem not_connection_zero_twoFrameTorus :
    ¬ ∃ A : DeterminantConnection twoFrameTorus, ∀ (b : Bool) (v : EuclideanSpace ℝ (Fin 4)),
      A.form b (FlatTorus.proj 0) ![v] = 0 := by
  rintro ⟨A, hA⟩
  have h := form_sub_twoFrameTorus A (FlatTorus.proj 0) (EuclideanSpace.single 0 1)
  rw [hA, hA] at h
  simp [Real.pi_ne_zero] at h

/-- The form `sin (2π x₀) dx₁` gives a line which is not flat: at the origin `i / 2π` times the
curvature takes the value `-1` on the first two coordinate vectors. -/
theorem lineConnection_curvature_sineForm
    (w : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : (flatTorusConnection sineForm isSmoothForm_sineForm).lineConnection.HasCurvature w) :
    w (FlatTorus.proj 0) ![stdBasis 0, stdBasis 1] = -1 := by
  have h := congrArg (fun β => β ![stdBasis 0, stdBasis 1]) (hw () (FlatTorus.proj 0) (mem_univ _))
  have h2 : 2 * Real.pi * coordPair 0 1 ![stdBasis 0, stdBasis 1] =
      -(2 * Real.pi * w (FlatTorus.proj 0) ![stdBasis 0, stdBasis 1]) :=
    (extDeriv_sineForm 0 1).symm.trans h
  have h01 : coordPair 0 1 ![stdBasis 0, stdBasis 1] = 1 := by
    simp [coordPair_apply, stdBasis_apply]
  rw [h01] at h2
  nlinarith [Real.pi_pos]

end

end Manifold.SpincStructureFour.ConnectionTests
