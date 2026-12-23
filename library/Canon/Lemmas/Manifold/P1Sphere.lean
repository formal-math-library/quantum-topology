import Canon.Lemmas.Manifold.P1Structure
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# A `p₁`-structure of the 2-sphere

The embedding of `S²` in `ℝ³`, normal first, trivialises `ℝ ⊕ TS²`.
-/

namespace Manifold.P1Sphere

noncomputable section

open scoped Manifold Topology ContDiff
open Module P1Lift

/-- The 2-sphere in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The real vectors of `ℝ³` inside `ℂ³`. -/
def toC : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun v i := (v i : ℂ)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

/-- The position vector and the images of a tangent basis of a sphere have non-zero
determinant. -/
theorem cons_det_ne_zero {n : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x (b (finCongr finrank_euclideanSpace_fin.symm j))) ≠
      0 := by
  intro h
  refine sphereForm_ne_zero n x ((AlternatingMap.map_basis_eq_zero_iff b _).1 ?_)
  rw [sphereForm_apply]
  exact h

/-- The p₁-structure of `S²`: `(a, v) ↦ a x + dι v`. -/
def sphere : P1Lift (sphereOrientation 2) 1 where
  toFun x := toC ∘ₗ LinearMap.coprod
    ((LinearMap.proj (0 : Fin 1)).smulRight (x : EuclideanSpace ℝ (Fin 3)))
    (mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) x).toLinearMap
  continuous_toFun := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    refine (LinearMap.continuous_of_finiteDimensional toC).comp ?_
    refine Continuous.add ?_ ((continuous_mvfderiv_bundle
      (contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin 3)))).comp continuous_snd)
    exact ((continuous_apply (0 : Fin 1)).comp continuous_fst).smul
      (continuous_subtype_val.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd))
  add_finrank := by simp
  det_sign x b := by
    refine ⟨_, cons_det_ne_zero x b, (basis_orientation_eq_sphereOrientation_iff 2 x b).symm, ?_⟩
    rw [Basis.det_apply, ← Complex.ofRealHom_eq_coe, RingHom.map_det]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [toC, stabilizedFrame, Basis.toMatrix_apply, Fin.append, Fin.addCases, Fin.castLT]
    · simp [toC, stabilizedFrame, Basis.toMatrix_apply, Fin.append, Fin.addCases]
      rfl

/-- The values of `sphere`. -/
theorem sphere_apply (x : S2) (a : Fin 1 → ℝ) (v : TangentSpace (𝓡 2) x) :
    sphere.toFun x (a, v) =
      toC (a 0 • (x : EuclideanSpace ℝ (Fin 3)) +
        mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) x v) := rfl

/-- The first basis vector, a point of `S²`. -/
def pole : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The diagonal matrix `(i, -i, 1)`, of determinant one. -/
def turn : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![Complex.I, -Complex.I, 1]

theorem hasPosDet_turn : HasPosDet turn :=
  ⟨1, one_pos, by simp [turn, Matrix.det_diagonal, Fin.prod_univ_three]⟩

end

end Manifold.P1Sphere
