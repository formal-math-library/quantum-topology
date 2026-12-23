/-
The closed oriented four-manifolds `S¹ × S³` and `S¹ × S¹ × S²`: signature and Euler characteristic.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Manifold.Orientation.CircleProdSphere
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two four-manifolds of signature and Euler characteristic zero

An oriented manifold with an orientation-reversing diffeomorphism has signature zero.  The
product of the circle with a space of finite homology type has Euler characteristic zero.  So
`S¹ × S³` and `S¹ × (S¹ × S²)` have signature and Euler characteristic zero.

## Main results

* `Manifold.Orientation.diffeomorphic_neg_circle_prod`: reversing a product with the circle.
* `Manifold.IsSignature.eq_zero_of_diffeomorphic_neg`: the signature then vanishes.
* `Manifold.isSignature_zero_circle_prod_sphereThree`,
  `Manifold.isSignature_zero_circle_prod_circle_prod_sphereTwo`: both signatures.
* `Manifold.eulerCharacteristic_circle_prod_sphereThree`,
  `Manifold.eulerCharacteristic_circle_prod_circle_prod_sphereTwo`: both Euler characteristics.
-/

open scoped Manifold ContDiff
open Metric Module AlgebraicTopology

namespace Manifold

/-- A product of the circle with a connected manifold that has an orientation-reversing
diffeomorphism has one too. -/
theorem Orientation.diffeomorphic_neg_circle_prod {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [PreconnectedSpace M] (o' : Orientation I M) (h : o'.Diffeomorphic (-o'))
    (o : Orientation ((𝓡 1).prod I) (Circle × M)) : o.Diffeomorphic (-o) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨(Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr D, fun q => ?_⟩
  have h₀ : (Surface.circleOrientation.prod o').PreservesAt
      (-(Surface.circleOrientation.prod o')) (Prod.map id D) q := by
    have h := Orientation.PreservesAt.prodMap (p := q)
      (Orientation.preservesAt_id Surface.circleOrientation q.1) (hD q.2)
      mdifferentiableAt_id (D.mdifferentiable (by simp) q.2)
    rw [Orientation.prod_neg] at h
    exact h
  rcases Orientation.eq_or_eq_neg o (Surface.circleOrientation.prod o') with h | h
  · rw [h]
    exact h₀
  · rw [h]
    exact Orientation.preservesAt_neg_neg_iff.2 h₀

/-- A closed oriented manifold with an orientation-reversing diffeomorphism has signature
zero. -/
theorem IsSignature.eq_zero_of_diffeomorphic_neg {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    {o : Orientation I M} {k : ℕ} {s : ℤ} (hE : finrank ℝ E = 2 * k + 2 * k)
    (h : o.Diffeomorphic (-o)) (hs : IsSignature k o s) : s = 0 := by
  obtain ⟨D, hD⟩ := h
  have h1 : IsSignature k (-o) s := hs.map_diffeomorph D hD rfl
  have h2 := (existsUnique_isSignature hE (-o)).unique h1 hs.neg_orientation
  omega

/-- A sphere of positive dimension is path connected. -/
theorem pathConnectedSpace_sphere_succ {d : ℕ} (hd : 0 < d) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hd) 0 zero_le_one)

/-- The signature of `S¹ × S³` is zero, for every orientation. -/
theorem isSignature_zero_circle_prod_sphereThree
    (o : Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) :
    IsSignature 1 o 0 := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 2 * 1 := by
    simp
  obtain ⟨s, hs, -⟩ := existsUnique_isSignature hE o
  rwa [hs.eq_zero_of_diffeomorphic_neg hE
    (Orientation.diffeomorphic_neg_circle_prod_sphere (by norm_num) o)] at hs

/-- The signature of `S¹ × (S¹ × S²)` is zero, for every orientation. -/
theorem isSignature_zero_circle_prod_circle_prod_sphereTwo
    (o : Orientation ((𝓡 1).prod ((𝓡 1).prod (𝓡 2)))
      (Circle × Circle × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) :
    IsSignature 1 o 0 := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have := pathConnectedSpace_sphere_succ (d := 2) (by norm_num)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 2 * 1 + 2 * 1 := by simp
  obtain ⟨s, hs, -⟩ := existsUnique_isSignature hE o
  rwa [hs.eq_zero_of_diffeomorphic_neg hE (Orientation.diffeomorphic_neg_circle_prod
    (Surface.circleOrientation.prod (sphereOrientation 2))
    (Orientation.diffeomorphic_neg_circle_prod_sphere (by norm_num) _) o)] at hs

/-- A sphere has homology of finite type. -/
theorem isHomologyFinite_sphere (d : ℕ) :
    IsHomologyFinite (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (1 + d + 1) :=
  ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere d).1.of_homotopyEquiv
    (Homeomorph.punitProd _).symm.toHomotopyEquiv

/-- The Euler characteristic of `S¹ × S³` is zero. -/
theorem eulerCharacteristic_circle_prod_sphereThree :
    eulerCharacteristic (Circle × sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) = 0 :=
  (eulerCharacteristic_circle_prod_eq_zero (isHomologyFinite_sphere 3)).2

/-- The Euler characteristic of `S¹ × (S¹ × S²)` is zero. -/
theorem eulerCharacteristic_circle_prod_circle_prod_sphereTwo :
    eulerCharacteristic (Circle × Circle × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) = 0 :=
  (eulerCharacteristic_circle_prod_eq_zero
    (eulerCharacteristic_circle_prod_eq_zero (isHomologyFinite_sphere 2)).1).2

end Manifold
