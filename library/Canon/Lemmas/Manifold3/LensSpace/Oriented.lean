/-
Orientations of lens spaces.
-/
import Canon.Manifold3.LensSpaceProjection
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientations of lens spaces

The coordinates `(Re z, Im z, Re w, Im w)` identify the sphere of `ℂ²` with that of `ℝ⁴`, and in
them every rotation `(z, w) ↦ (a z, b w)` is the square of one, so it preserves the orientation of
the sphere.  So every projection onto a lens space carries this orientation to an orientation of
the lens space.

## Main results

* `Manifold3.coordSphere`: the coordinates, as a diffeomorphism of the two spheres.
* `Manifold3.IsLensSpaceProjection.exists_orientation`: the target of a projection has an
  orientation to which the projection carries the orientation of the sphere.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

universe w

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- `ℝ⁴` has dimension `3 + 1`. -/
private theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

/-- The real coordinates of `ℂ²`, as a linear map. -/
def coordLinear : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[(x 0).re, (x 0).im, (x 1).re, (x 1).im]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- The complex coordinates of `ℝ⁴`, as a linear map. -/
def coordLinearInv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun y := !₂[⟨y 0, y 1⟩, ⟨y 2, y 3⟩]
  map_add' x y := by ext i; fin_cases i <;> apply Complex.ext <;> simp
  map_smul' c x := by ext i; fin_cases i <;> apply Complex.ext <;> simp

/-- The real coordinates of `ℂ²`, as a linear isometry onto `ℝ⁴`. -/
def coordIsometry : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  { coordLinear with
    invFun := coordLinearInv
    left_inv := fun x => by
      ext i
      fin_cases i <;> simp [coordLinear, coordLinearInv]
    right_inv := fun y => by
      ext i
      fin_cases i <;> simp [coordLinear, coordLinearInv]
    norm_map' := fun x => by
      change ‖coordLinear x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [coordLinear, sq, add_assoc] }

/-- The real coordinates, as a diffeomorphism of the two spheres. -/
def coordSphere : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨coordIsometry x, by simp⟩
  invFun y := ⟨coordIsometry.symm y, by simp⟩
  left_inv x := Subtype.ext (coordIsometry.symm_apply_apply x)
  right_inv y := Subtype.ext (coordIsometry.apply_symm_apply y)
  contMDiff_toFun := by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
          coordIsometry (x : EuclideanSpace ℂ (Fin 2))) :=
      coordIsometry.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        contMDiff_coe_sphere
    exact h.codRestrict_sphere fun x => by simp
  contMDiff_invFun := by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          coordIsometry.symm (y : EuclideanSpace ℝ (Fin 4))) :=
      coordIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        contMDiff_coe_sphere
    exact h.codRestrict_sphere fun y => by simp

/-- The coordinates of a point of the sphere. -/
theorem coe_coordSphere (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (coordSphere x : EuclideanSpace ℝ (Fin 4)) =
      !₂[((x : EuclideanSpace ℂ (Fin 2)) 0).re, ((x : EuclideanSpace ℂ (Fin 2)) 0).im,
        ((x : EuclideanSpace ℂ (Fin 2)) 1).re, ((x : EuclideanSpace ℂ (Fin 2)) 1).im] :=
  rfl

/-- The rotation `(z, w) ↦ (a z, b w)`, read in real coordinates. -/
def realRot (a b : Circle) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  coordIsometry.symm.trans ((ComplexSphere.rotLinear a b).trans coordIsometry)

/-- In real coordinates the rotations preserve the orientation of the sphere: each is the square
of another. -/
theorem preserves_realRot (a b : Circle) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv (realRot a b)) := by
  have hconn : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 hconn
  obtain ⟨s, hs⟩ := Circle.exp_surjective a
  obtain ⟨t, ht⟩ := Circle.exp_surjective b
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    realRot (Circle.exp (s / 2)) (Circle.exp (t / 2))
  let r := Manifold.sphereEquiv A
  have hcomp : (Manifold.sphereEquiv (realRot a b) : _ → _) = r ∘ r := by
    funext x
    apply Subtype.ext
    have ha : a = Circle.exp (s / 2) * Circle.exp (s / 2) := by
      rw [← Circle.exp_add, add_halves, hs]
    have hb : b = Circle.exp (t / 2) * Circle.exp (t / 2) := by
      rw [← Circle.exp_add, add_halves, ht]
    change realRot a b x = A (A x)
    simp only [A, realRot, LinearIsometryEquiv.trans_apply, coordIsometry.symm_apply_apply]
    congr 1
    ext i
    rw [ha, hb]
    fin_cases i <;> simp [ComplexSphere.rotLinear, mul_assoc]
  have hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r := (Manifold.contMDiff_sphereEquiv A).of_le le_top
  have hr' : ContMDiff (𝓡 3) (𝓡 3) ∞ r.symm := by
    rw [Manifold.sphereEquiv_symm]
    exact (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) r x) := fun x =>
    ((Diffeomorph.isLocalDiffeomorph
      { toEquiv := r, contMDiff_toFun := hr, contMDiff_invFun := hr' }) x).bijective_mfderiv
      (by simp)
  have hd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) r y := fun y => (hr y).mdifferentiableAt (by simp)
  rw [hcomp]
  intro x
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.sphereOrientation 3)
      (Manifold.sphereOrientation 3) (hbij x₀) with h | h
  · have hall : ∀ y, (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) r y :=
      fun y => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ (hr.of_le (by simp)).contMDiffOn (fun z _ => hbij z) (Set.mem_univ x₀)
        h (Set.mem_univ y)
    exact (hall _).comp (hall x) (hd _) (hd x)
  · have hall : ∀ y,
        (Manifold.sphereOrientation 3).PreservesAt (-Manifold.sphereOrientation 3) r y :=
      fun y => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ (hr.of_le (by simp)).contMDiffOn (fun z _ => hbij z) (Set.mem_univ x₀)
        h (Set.mem_univ y)
    exact (Manifold.Orientation.PreservesAt.of_neg_right (hall _)).comp (hall x) (hd _) (hd x)

/-- The target of a projection of the sphere onto `L(p, q)` has an orientation to which that
projection, read in real coordinates, carries the orientation of the sphere. -/
theorem IsLensSpaceProjection.exists_orientation {E H : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p : ℕ} {q : ℤ}
    {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (h : IsLensSpaceProjection I p q π) :
    ∃ o : Manifold.Orientation I M,
      (Manifold.sphereOrientation 3).Preserves o (π ∘ coordSphere.symm) := by
  let π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M := π ∘ coordSphere.symm
  have hπ' : IsLocalDiffeomorph (𝓡 3) I ∞ π' := fun y =>
    (coordSphere.symm.isLocalDiffeomorph y).comp I M (h.1 (coordSphere.symm y))
  have hsurj : Function.Surjective π' := h.2.1.comp coordSphere.symm.toEquiv.surjective
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞)
    (by simp) (Manifold.sphereOrientation 3) hπ' hsurj fun x y hxy => by
      obtain ⟨k, h₀, h₁⟩ := (h.eq_iff_exists_zpow _ _).1 hxy
      set a : Circle := Circle.exp (2 * Real.pi / p) ^ k
      set b : Circle := Circle.exp (2 * Real.pi / p) ^ (q * k)
      have key : ∀ z, π' (Manifold.sphereEquiv (realRot a b) z) =
          π (ComplexSphere.rot a b (coordSphere.symm z)) := fun z => by
        refine congrArg π (Subtype.ext ?_)
        exact coordIsometry.symm_apply_apply _
      refine ⟨Manifold.sphereEquiv (realRot a b), ?_, Filter.Eventually.of_forall fun z => ?_,
        ((Manifold.contMDiff_sphereEquiv (realRot a b)) x).mdifferentiableAt (by simp),
        preserves_realRot a b x⟩
      · have h2 : ComplexSphere.rot a b (coordSphere.symm x) = coordSphere.symm y :=
          ComplexSphere.ext (by rw [ComplexSphere.rot_zero]; exact h₀.symm)
            (by rw [ComplexSphere.rot_one]; exact h₁.symm)
        refine Subtype.ext ?_
        refine Eq.trans ?_ (coordIsometry.apply_symm_apply y)
        exact congrArg coordIsometry (congrArg Subtype.val h2)
      · rw [key z]
        exact (h.apply_rot_eq_iff a b).2 ⟨k, rfl, rfl⟩ (coordSphere.symm z)
  exact ⟨o, ho⟩

end Manifold3
