/-
Diffeomorphisms of the flat torus: translations, reflections, and their differentials.
-/
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Translations and reflections of the flat torus

The torus `ℝᵈ / ℤᵈ` is a group, and its translations are diffeomorphisms which preserve the
standard orientation; the translations by the classes of the vectors `t • v` form a smooth
family, an isotopy from the identity.  An integer matrix whose square is the identity matrix
gives a diffeomorphism of the torus as well, which reverses the orientation when its
determinant is `-1`.  In the coordinates of the torus the differential of a map covered by a map
of `ℝᵈ` is the derivative of the covering map.

## Main definitions and results

* `Manifold.FlatTorus.mfderiv_eq_of_forall_proj`: the differential of a map of the torus covered
  by a map of `ℝᵈ`; `Manifold.FlatTorus.mfderiv_matrixDiffeo`: the differential of the
  diffeomorphism with an integer matrix of determinant one.
* `Manifold.FlatTorus.addDiffeo a`: the translation by `a`;
  `Manifold.FlatTorus.mfderiv_addDiffeo`, `Manifold.FlatTorus.preserves_addDiffeo`,
  `Manifold.FlatTorus.contMDiff_addDiffeo_smul`, `Manifold.FlatTorus.exists_family_addDiffeo`.
* `Manifold.FlatTorus.involutionDiffeo M h`: the diffeomorphism with an integer matrix whose
  square is the identity matrix; `Manifold.FlatTorus.reflection`, the reflection
  `(x, y) ↦ (x, -y)` of the torus `ℝ² / ℤ²`, and
  `Manifold.FlatTorus.not_preserves_reflection`: it does not preserve the orientation.
* `Manifold.FlatTorus.pointReflection`: the point reflection `(x, y) ↦ (-x, -y)`.
* `Manifold.map_mfderiv_rayOfNeZero_eq_iff`: the ray of a tangent vector under the differential
  of a diffeomorphism.
* `Manifold.FlatTorus.halfPoints`: the two points `(1/2, 0)` and `(0, 0)`, exchanged by the
  translation by `(1/2, 0)`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The differential of a diffeomorphism `f` at `p` carries the ray of the non-zero tangent
vector `v` to the ray of `w` exactly when the image of `v` under the differential is a positive
multiple of `w`. -/
theorem map_mfderiv_rayOfNeZero_eq_iff (f : M ≃ₘ^∞⟮I, I⟯ N) (hn : (∞ : WithTop ℕ∞) ≠ 0) (p : M)
    {v : TangentSpace I p} (hv : v ≠ 0) {w : TangentSpace I (f p)} (hw : w ≠ 0) :
    Module.Ray.map (f.mfderivToContinuousLinearEquiv hn p).toLinearEquiv (rayOfNeZero ℝ v hv) =
        rayOfNeZero ℝ w hw ↔ SameRay ℝ (mfderiv I I f p v) w := by
  rw [Module.Ray.map_apply]
  exact ray_eq_iff _ hw

end Ray

namespace FlatTorus

variable {d : ℕ}

/-- The differential of a map of the torus which is covered by a map `G` of `ℝᵈ`: in the
coordinates of the torus, it is the derivative of `G`. -/
theorem mfderiv_eq_of_forall_proj {f : FlatTorus d → FlatTorus d}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : ∀ x, f (proj x) = proj (G x))
    {x : EuclideanSpace ℝ (Fin d)} {D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hG : HasFDerivAt G D x) (hf : MDifferentiableAt (𝓡 d) (𝓡 d) f (proj x)) :
    mfderiv (𝓡 d) (𝓡 d) f (proj x) = D := by
  have hp : MDifferentiableAt (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) x :=
    (contMDiff_proj 1 x).mdifferentiableAt one_ne_zero
  have hp' : MDifferentiableAt (𝓡 d) (𝓡 d) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)
      (G x) := (contMDiff_proj 1 (G x)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv (𝓡 d) (𝓡 d) (f ∘ proj) x =
      (mfderiv (𝓡 d) (𝓡 d) f (proj x)).comp (mfderiv (𝓡 d) (𝓡 d) proj x) :=
    mfderiv_comp x hf hp
  have h2 : mfderiv (𝓡 d) (𝓡 d) (proj ∘ G) x =
      (mfderiv (𝓡 d) (𝓡 d) proj (G x)).comp (mfderiv (𝓡 d) (𝓡 d) G x) :=
    mfderiv_comp x hp' hG.differentiableAt.mdifferentiableAt
  have h3 : f ∘ proj = proj ∘ G := funext h
  rw [h3, h2, mfderiv_proj, mfderiv_proj, mfderiv_eq_fderiv, hG.fderiv] at h1
  exact h1.symm

/-- The translation `x ↦ y + x` of `ℝᵈ`, as a diffeomorphism. -/
def euclideanAddLeft (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ EuclideanSpace ℝ (Fin d) where
  toEquiv := Equiv.addLeft y
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

/-- The translation `q ↦ a + q` of the torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_add_left (a : FlatTorus d) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (fun q : FlatTorus d => a + q) := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨y, rfl⟩ := proj_surjective a
  refine IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_proj ∞ x) ?_
  have h : (fun q : FlatTorus d => proj y + q) ∘ proj = proj ∘ euclideanAddLeft y :=
    funext fun z => (proj_add y z).symm
  rw [h]
  exact IsLocalDiffeomorphAt.comp (𝓡 d) (FlatTorus d)
    ((euclideanAddLeft y).isLocalDiffeomorph x) (isLocalDiffeomorph_proj ∞ _)

/-- The **translation** `q ↦ a + q` of the torus `ℝᵈ / ℤᵈ`, as a diffeomorphism. -/
def addDiffeo (a : FlatTorus d) : FlatTorus d ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ FlatTorus d :=
  (isLocalDiffeomorph_add_left a).diffeomorphOfBijective (Equiv.addLeft a).bijective

/-- The value of the translation by `a`. -/
theorem addDiffeo_apply (a q : FlatTorus d) : addDiffeo a q = a + q :=
  rfl

/-- The translation by zero is the identity. -/
theorem addDiffeo_zero : addDiffeo (0 : FlatTorus d) = Diffeomorph.refl (𝓡 d) (FlatTorus d) ∞ :=
  Diffeomorph.ext fun q => zero_add q

/-- In the coordinates of the torus, the differential of a translation is the identity. -/
theorem mfderiv_addDiffeo (a q : FlatTorus d) :
    mfderiv (𝓡 d) (𝓡 d) (addDiffeo a) q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨y, rfl⟩ := proj_surjective a
  refine mfderiv_eq_of_forall_proj (G := fun z => y + z) (fun z => (proj_add y z).symm) ?_
    ((addDiffeo (proj y)).mdifferentiable (by simp) _)
  exact (hasFDerivAt_id x).const_add y

/-- The translations of the torus preserve the standard orientation. -/
theorem preserves_addDiffeo (a : FlatTorus d) :
    (orientation d).Preserves (orientation d) (addDiffeo a) := fun q =>
  Orientation.preservesAt_of_det_mfderiv_pos (orientation_toFun q 0)
    (orientation_toFun (addDiffeo a q) 0) (mfderiv_addDiffeo a q) (by
      rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact one_pos)

/-- The translations of the torus by the classes of the vectors `t • v` form a smooth family:
the map `(t, q) ↦ proj (t • v) + q` is smooth. -/
theorem contMDiff_addDiffeo_smul (v : EuclideanSpace ℝ (Fin d)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓡 d) ∞
      (fun p : ℝ × FlatTorus d => addDiffeo (proj (p.1 • v)) p.2) := by
  rintro ⟨t, q⟩
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
      (Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)) (t, x) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
      (isLocalDiffeomorph_proj ∞ x)
  refine contMDiffAt_of_comp_isLocalDiffeomorphAt
    (j := Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)) (w := (t, x))
    hj ?_
  have h : (fun p : ℝ × FlatTorus d => addDiffeo (proj (p.1 • v)) p.2) ∘
      Prod.map (id : ℝ → ℝ) (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) =
        proj ∘ fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.1 • v + p.2 :=
    funext fun p => (proj_add _ _).symm
  rw [h]
  exact (contMDiff_proj ∞).contMDiffAt.comp _
    ((contMDiff_fst.smul contMDiff_const).add contMDiff_snd).contMDiffAt

/-- In the coordinates of the torus, the differential of the diffeomorphism with an integer
matrix `S` of determinant one is the linear map `x ↦ S x`. -/
theorem mfderiv_matrixDiffeo (S : Matrix.SpecialLinearGroup (Fin d) ℤ) (q : FlatTorus d) :
    mfderiv (𝓡 d) (𝓡 d) (matrixDiffeo S) q = latticeMap S.1 := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  exact mfderiv_eq_of_forall_proj (matrixDiffeo_proj S) (latticeMap S.1).hasFDerivAt
    ((matrixDiffeo S).mdifferentiable (by simp) _)

/-- The linear automorphism `x ↦ M x` of `ℝᵈ` with an integer matrix `M` whose square is the
identity matrix; it is its own inverse. -/
def latticeInvolution (M : Matrix (Fin d) (Fin d) ℤ) (h : M * M = 1) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse (latticeMap M) (latticeMap M)
    (fun x => by
      have h1 : latticeMap M * latticeMap M = 1 := by rw [← latticeMap_mul, h, latticeMap_one]
      exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => T x) h1)
    (fun x => by
      have h1 : latticeMap M * latticeMap M = 1 := by rw [← latticeMap_mul, h, latticeMap_one]
      exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => T x) h1)

/-- The map of the torus with an integer matrix whose square is the identity matrix is a
bijection: it is its own inverse. -/
theorem bijective_matrixMap_of_mul_self (M : Matrix (Fin d) (Fin d) ℤ) (h : M * M = 1) :
    Function.Bijective (matrixMap M : FlatTorus d → FlatTorus d) := by
  refine Function.bijective_iff_has_inverse.2 ⟨matrixMap M, fun q => ?_, fun q => ?_⟩
  · rw [← matrixMap_mul, h, matrixMap_one]
  · rw [← matrixMap_mul, h, matrixMap_one]

/-- The map of the torus with an integer matrix whose square is the identity matrix is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_matrixMap_of_mul_self (M : Matrix (Fin d) (Fin d) ℤ) (h : M * M = 1) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (matrixMap M : FlatTorus d → FlatTorus d) := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  refine IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_proj ∞ x) ?_
  have h1 : matrixMap M ∘ proj = proj ∘ latticeInvolution M h :=
    funext fun x => matrixMap_proj M x
  rw [h1]
  exact IsLocalDiffeomorphAt.comp (𝓡 d) (FlatTorus d)
    ((latticeInvolution M h).toDiffeomorph.isLocalDiffeomorph x) (isLocalDiffeomorph_proj ∞ _)

/-- The diffeomorphism of the torus `ℝᵈ / ℤᵈ` with an integer matrix `M` whose square is the
identity matrix: the class of `x` goes to the class of `M x`. -/
def involutionDiffeo (M : Matrix (Fin d) (Fin d) ℤ) (h : M * M = 1) :
    FlatTorus d ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ FlatTorus d :=
  (isLocalDiffeomorph_matrixMap_of_mul_self M h).diffeomorphOfBijective
    (bijective_matrixMap_of_mul_self M h)

/-- The diffeomorphism of the torus with the matrix `M` sends the class of `x` to the class of
`M x`. -/
theorem involutionDiffeo_proj (M : Matrix (Fin d) (Fin d) ℤ) (h : M * M = 1)
    (x : EuclideanSpace ℝ (Fin d)) : involutionDiffeo M h (proj x) = proj (latticeMap M x) :=
  matrixMap_proj M x

/-- In the coordinates of the torus, the differential of the diffeomorphism with an integer
matrix `M` whose square is the identity matrix is the linear map `x ↦ M x`. -/
theorem mfderiv_involutionDiffeo (M : Matrix (Fin d) (Fin d) ℤ) (h : M * M = 1)
    (q : FlatTorus d) : mfderiv (𝓡 d) (𝓡 d) (involutionDiffeo M h) q = latticeMap M := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  exact mfderiv_eq_of_forall_proj (involutionDiffeo_proj M h) (latticeMap M).hasFDerivAt
    ((involutionDiffeo M h).mdifferentiable (by simp) _)

/-- A diffeomorphism of the torus whose differential at a point has negative determinant, in
the coordinates of the torus, does not preserve the standard orientation. -/
theorem not_preserves_of_det_mfderiv_neg {f : FlatTorus d → FlatTorus d} {q : FlatTorus d}
    {D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hD : mfderiv (𝓡 d) (𝓡 d) f q = D)
    (hdet : LinearMap.det (D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) < 0) :
    ¬ (orientation d).Preserves (orientation d) f := fun h =>
  (h q).not_neg (Orientation.preservesAt_neg_of_det_mfderiv_neg (orientation_toFun q 0)
    (orientation_toFun (f q) 0) hD hdet)

/-- The matrix with the rows `(1, 0)` and `(0, -1)`. -/
def reflectionMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- The square of the matrix with the rows `(1, 0)` and `(0, -1)` is the identity matrix. -/
theorem reflectionMatrix_mul_self : reflectionMatrix * reflectionMatrix = 1 := by
  decide

/-- The **reflection** `(x, y) ↦ (x, -y)` of the torus `ℝ² / ℤ²`. -/
def reflection : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2 :=
  involutionDiffeo reflectionMatrix reflectionMatrix_mul_self

/-- The reflection sends the class of `(a, b)` to the class of `(a, -b)`. -/
theorem reflection_proj (a b : ℝ) : reflection (proj (pt a b)) = proj (pt a (-b)) := by
  refine (involutionDiffeo_proj reflectionMatrix reflectionMatrix_mul_self (pt a b)).trans
    (congrArg proj ?_)
  ext i
  fin_cases i <;> simp [latticeMap_apply, pt, Fin.sum_univ_two, reflectionMatrix]

/-- The reflection of the torus does not preserve the standard orientation. -/
theorem not_preserves_reflection : ¬ (orientation 2).Preserves (orientation 2) reflection :=
  not_preserves_of_det_mfderiv_neg (q := proj 0)
    (mfderiv_involutionDiffeo reflectionMatrix reflectionMatrix_mul_self (proj 0)) (by
      rw [det_latticeMap]
      simp [reflectionMatrix, Matrix.det_fin_two])

/-- The first coordinate vector of the plane is the point with the coordinates `1` and `0`. -/
theorem single_zero_one_eq_pt : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = pt 1 0 := by
  ext i
  fin_cases i <;> simp [pt]

/-- The origin of the plane is the point with the coordinates `0` and `0`. -/
theorem pt_zero_zero : pt 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [pt]

/-- The matrix with the rows `(-1, 0)` and `(0, -1)`, of determinant one. -/
def pointReflectionMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

/-- The **point reflection** `(x, y) ↦ (-x, -y)` of the torus `ℝ² / ℤ²`, given by the matrix
with the rows `(-1, 0)` and `(0, -1)`. -/
def pointReflection : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2 :=
  matrixDiffeo pointReflectionMatrix

/-- The linear map of the plane with the matrix of the point reflection is `v ↦ -v`. -/
theorem latticeMap_pointReflectionMatrix (v : EuclideanSpace ℝ (Fin 2)) :
    latticeMap pointReflectionMatrix.1 v = -v := by
  ext i
  fin_cases i <;> simp [latticeMap_apply, Fin.sum_univ_two, pointReflectionMatrix]

/-- The point reflection sends the class of `x` to the class of `-x`. -/
theorem pointReflection_proj (x : EuclideanSpace ℝ (Fin 2)) :
    pointReflection (proj x) = proj (-x) :=
  (matrixDiffeo_proj pointReflectionMatrix x).trans
    (congrArg proj (latticeMap_pointReflectionMatrix x))

/-- In the coordinates of the torus, the differential of the point reflection is `v ↦ -v`. -/
theorem mfderiv_pointReflection_apply (q : FlatTorus 2) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 2) pointReflection q v = -v := by
  rw [pointReflection, mfderiv_matrixDiffeo]
  exact latticeMap_pointReflectionMatrix v

/-- In the coordinates of the torus, the differential of the Dehn twist `(x, y) ↦ (x + y, y)`
fixes the first coordinate vector. -/
theorem mfderiv_dehnTwist_single (q : FlatTorus 2) :
    mfderiv (𝓡 2) (𝓡 2) dehnTwist q (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have h := DFunLike.congr_fun (mfderiv_matrixDiffeo dehnTwistMatrix q) (pt 1 0)
  have h2 : latticeMap dehnTwistMatrix.1 (pt 1 0) = pt 1 0 := by
    rw [latticeMap_pt_one_zero]
    simp [dehnTwistMatrix]
  rw [single_zero_one_eq_pt]
  exact h.trans h2

/-- In the coordinates of the torus, the differential of the reflection `(x, y) ↦ (x, -y)`
fixes the first coordinate vector. -/
theorem mfderiv_reflection_single (q : FlatTorus 2) :
    mfderiv (𝓡 2) (𝓡 2) reflection q (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have h := DFunLike.congr_fun
    (mfderiv_involutionDiffeo reflectionMatrix reflectionMatrix_mul_self q) (pt 1 0)
  have h2 : latticeMap reflectionMatrix (pt 1 0) = pt 1 0 := by
    rw [latticeMap_pt_one_zero]
    simp [reflectionMatrix]
  rw [single_zero_one_eq_pt]
  exact h.trans h2

/-- The Dehn twist fixes the class of the origin. -/
theorem dehnTwist_proj_zero : dehnTwist (proj 0) = proj 0 := by
  have h := dehnTwist_proj 0 0
  rwa [add_zero, pt_zero_zero] at h

/-- The reflection fixes the class of the origin. -/
theorem reflection_proj_zero : reflection (proj 0) = proj 0 := by
  have h := reflection_proj 0 0
  rwa [neg_zero, pt_zero_zero] at h

/-- The point reflection fixes the class of the origin. -/
theorem pointReflection_proj_zero : pointReflection (proj 0) = proj 0 := by
  have h := pointReflection_proj 0
  rwa [neg_zero] at h

/-- The class of `(1/2, 0)` is not the class of the origin. -/
theorem proj_pt_half_ne : proj (pt (1 / 2) 0) ≠ (proj 0 : FlatTorus 2) := fun h => by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h 0
  have h1 : (-(1 / 2) : ℝ) = n := by simpa [pt] using hn
  have h2 : (2 : ℤ) * n = -1 := by
    have h3 : ((2 * n : ℤ) : ℝ) = -1 := by
      push_cast
      linarith
    exact_mod_cast h3
  omega

/-- Twice the class of `(1/2, 0)` is the class of the origin. -/
theorem proj_pt_half_add_self :
    proj (pt (1 / 2) 0) + proj (pt (1 / 2) 0) = (proj 0 : FlatTorus 2) := by
  rw [← proj_add]
  refine proj_eq_proj_iff.2 fun i => ?_
  fin_cases i
  · exact ⟨-1, by simp [pt]; norm_num⟩
  · exact ⟨0, by simp [pt]⟩

/-- The two points of the torus `ℝ² / ℤ²` with the coordinates `(1/2, 0)` and `(0, 0)`. -/
def halfPoints : Finset (FlatTorus 2) :=
  Finset.cons (proj (pt (1 / 2) 0)) {proj 0} fun h => proj_pt_half_ne (Finset.mem_singleton.1 h)

/-- The set of the two points with the coordinates `(1/2, 0)` and `(0, 0)`. -/
theorem coe_halfPoints :
    (halfPoints : Set (FlatTorus 2)) = {proj (pt (1 / 2) 0), proj 0} := by
  rw [halfPoints, Finset.coe_cons, Finset.coe_singleton]

/-- The point with the coordinates `(0, 0)` is one of the two points. -/
theorem proj_zero_mem_halfPoints : (proj 0 : FlatTorus 2) ∈ halfPoints :=
  Finset.mem_cons.2 (Or.inr (Finset.mem_singleton_self _))

/-- The translation by the point `(1/2, 0)` exchanges the points `(1/2, 0)` and `(0, 0)`. -/
theorem addDiffeo_image_halfPoints :
    addDiffeo (proj (pt (1 / 2) 0)) '' (halfPoints : Set (FlatTorus 2)) = halfPoints := by
  rw [coe_halfPoints, Set.image_pair, addDiffeo_apply, addDiffeo_apply, proj_pt_half_add_self,
    proj_zero, add_zero, Set.pair_comm]

/-- The translations of the torus by the classes of the vectors `(1 - t) • y` form a smooth
family of orientation-preserving diffeomorphisms from the translation by the class of `y`, at
time `0`, to the identity, at time `1`. -/
theorem exists_family_addDiffeo (y : EuclideanSpace ℝ (Fin 2)) :
    ∃ F : ℝ → (FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2),
      (∀ t, ∃ a, F t = addDiffeo a) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × FlatTorus 2 => F p.1 p.2) ∧
          F 0 = addDiffeo (proj y) ∧ F 1 = Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞ := by
  refine ⟨fun t => addDiffeo (proj ((1 - t) • y)), fun t => ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × FlatTorus 2 => 1 - p.1) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℝ × FlatTorus 2 => (1 - p.1, p.2)) :=
      h3.prodMk contMDiff_snd
    exact (contMDiff_addDiffeo_smul y).comp h2
  · change addDiffeo (proj ((1 - 0 : ℝ) • y)) = _
    rw [sub_zero, one_smul]
  · change addDiffeo (proj ((1 - 1 : ℝ) • y)) = _
    rw [sub_self, zero_smul, proj_zero, addDiffeo_zero]

end FlatTorus

end Manifold
