/-
Charts of a thickened surface coming from charts of the surface, and their orientation.
-/
import Canon.Skein.Module
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.TorusCover
import Canon.Lemmas.Manifold.HalfSpaceEmbedding

/-!
# Oriented coordinate balls of a thickened surface

The standard orientation of `ℝ³` is the orientation of the thickened plane: the splitting of
`ℝ³` into the plane of the first two coordinates and the line of the third carries the standard
orientation to the product of the orientation of the plane and the upward orientation of the
line.  Hence an orientation-preserving chart `ψ` of an oriented surface `F` by the plane gives
the orientation-preserving chart `p ↦ (ψ (p 0, p 1), p 2)` of the thickened surface `F × ℝ`, and
an oriented coordinate ball as soon as `ψ` is injective on a square.

## Main statements

* `Orientation.prod_orientation_reindex_finSumFinEquiv`: the product orientation of two bases
  indexed by `Fin m` and `Fin n` is the orientation of their concatenation.
* `Skein.preserves_splitPlane`, `Skein.preserves_splitEuclidean`: the splittings
  `p ↦ ((p 0, p 1), p 2)` and `p ↦ (!₂[p 0, p 1], p 2)` of `ℝ³` preserve orientation.
* `Skein.preserves_prodMap_realLine`: thickening an orientation-preserving map.
* `Skein.preserves_surfaceChart`, `Skein.preserves_planeChart`,
  `Skein.preserves_planeChart_linear`, `Skein.preserves_planeChart_frame`: thickened charts of a
  surface preserve orientation.
* `Skein.isOrientedBall_surfaceChart`, `Skein.isOrientedBall_planeChart`: they parametrise
  oriented coordinate balls.
* `Skein.isOrientedBall_splitEuclidean`, `Skein.isOrientedBall_splitPlane`,
  `Skein.isOrientedBall_halfPlane`: explicit oriented coordinate balls of the thickened plane and
  of the thickened closed half-plane.
* `Skein.IsOrientedBall.comp_affine`: rescaling and translating an oriented coordinate ball.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- The product orientation in terms of bases indexed by initial segments of the integers: if
`e` is a basis of `E` with `m` vectors and `f` a basis of `F` with `n` vectors, the product of
their orientations is the orientation of the basis of `E × F` formed by the vectors `(e i, 0)`
followed by the vectors `(0, f j)`. -/
theorem prod_orientation_reindex_finSumFinEquiv {m n : ℕ} (hE : finrank R E = m)
    (hF : finrank R F = n) (hn : finrank R (E × F) = m + n) (e : Basis (Fin m) R E)
    (f : Basis (Fin n) R F) :
    Orientation.prod (e.reindex (finCongr hE.symm)).orientation
        (f.reindex (finCongr hF.symm)).orientation =
      (((e.prod f).reindex finSumFinEquiv).reindex (finCongr hn.symm)).orientation := by
  subst hE
  subst hF
  rw [prod_basis_orientation]
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (finSumFinrankEquiv R E F).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply, Basis.reindex_apply]
  rcases s with i | j
  · have h : finSumFinEquiv.symm ((finCongr hn.symm).symm (finSumFinrankEquiv R E F (Sum.inl i))) =
        Sum.inl i := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv]
    rw [h]
    simp
  · have h : finSumFinEquiv.symm ((finCongr hn.symm).symm (finSumFinrankEquiv R E F (Sum.inr j))) =
        Sum.inr j := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv]
    rw [h]
    simp

end Orientation

namespace Skein

/-- The basis `((1, 0), 0)`, `((0, 1), 0)`, `((0, 0), 1)` of `(ℝ × ℝ) × ℝ`. -/
def planeLineBasis : Basis (Fin 3) ℝ ((ℝ × ℝ) × ℝ) :=
  ((Basis.finTwoProd ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The first vector of `Skein.planeLineBasis`. -/
theorem planeLineBasis_zero : planeLineBasis 0 = ((1, 0), 0) := by
  unfold planeLineBasis
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := by decide
  rw [h, Basis.prod_apply]
  simp

/-- The second vector of `Skein.planeLineBasis`. -/
theorem planeLineBasis_one : planeLineBasis 1 = ((0, 1), 0) := by
  unfold planeLineBasis
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := by decide
  rw [h, Basis.prod_apply]
  simp

/-- The third vector of `Skein.planeLineBasis`. -/
theorem planeLineBasis_two : planeLineBasis 2 = ((0, 0), 1) := by
  unfold planeLineBasis
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := by decide
  rw [h, Basis.prod_apply]
  simp
  rfl

/-- The thickened plane `(ℝ × ℝ) × ℝ`, each line oriented by the vector `1`, is oriented at every
point by the basis `((1, 0), 0)`, `((0, 1), 0)`, `((0, 0), 1)`. -/
theorem prod_realLine_plane_toFun (q : (ℝ × ℝ) × ℝ) :
    ((Manifold3.realLine.prod Manifold3.realLine).prod Manifold3.realLine).toFun q =
      (planeLineBasis.reindex
        (finCongr (show finrank ℝ ((ℝ × ℝ) × ℝ) = 3 by simp).symm)).orientation := by
  have h1 : ((Manifold3.realLine.prod Manifold3.realLine).prod Manifold3.realLine).toFun q =
      Orientation.prod (R := ℝ) (E := ℝ × ℝ) (F := ℝ)
        (Orientation.prod (R := ℝ) (E := ℝ) (F := ℝ)
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation :=
    rfl
  rw [h1, Orientation.prod_singleton_orientation]
  exact Orientation.prod_orientation_reindex_finSumFinEquiv (R := ℝ) (E := ℝ × ℝ) (F := ℝ)
    (m := 2) (n := 1) (by simp) (finrank_self ℝ) (by simp) (Basis.finTwoProd ℝ)
    (Basis.singleton (Fin 1) ℝ)

/-- The differential of the splitting `p ↦ ((p 0, p 1), p 2)`. -/
theorem hasMFDerivAt_splitPlane (x : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)) x
      (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
        (EuclideanSpace.proj (1 : Fin 3))).prod (EuclideanSpace.proj (2 : Fin 3))) := by
  have hcoord : ∀ i : Fin 3, HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanSpace ℝ (Fin 3) => p i) x
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun i =>
    hasMFDerivAt_iff_hasFDerivAt.2
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x))
  exact ((hcoord 0).prodMk (hcoord 1)).prodMk (hcoord 2)

/-- The standard orientation of `ℝ³` is the orientation of the thickened plane `(ℝ × ℝ) × ℝ`,
each line oriented by the vector `1`: the splitting `p ↦ ((p 0, p 1), p 2)` of `ℝ³` into the
plane of the first two coordinates and the line of the third preserves orientation. -/
theorem preserves_splitPlane :
    (Manifold.Orientation.euclidean 3).Preserves
      ((Manifold3.realLine.prod Manifold3.realLine).prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)) := by
  intro x
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    finrank_euclideanSpace_fin (by simp)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis planeLineBasis ?_
    (prod_realLine_plane_toFun _) ?_
  · exact (Basis.orientation_reindex _ _).symm
  · have h : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)) x
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = planeLineBasis := by
      funext i
      rw [(hasMFDerivAt_splitPlane x).mfderiv]
      have happ : ∀ v : EuclideanSpace ℝ (Fin 3),
          (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
            (EuclideanSpace.proj (1 : Fin 3))).prod (EuclideanSpace.proj (2 : Fin 3))) v =
            ((v 0, v 1), v 2) := fun v => rfl
      refine (happ _).trans ?_
      fin_cases i
      · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, planeLineBasis_zero]
        simp
      · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, planeLineBasis_one]
        simp
      · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, planeLineBasis_two]
        simp
    have hdet : (planeLineBasis.det fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)) x
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = 1 := by
      rw [h]
      exact Basis.det_self _
    exact lt_of_lt_of_eq zero_lt_one hdet.symm

/-- The basis `(e₀, 0)`, `(e₁, 0)`, `(0, 1)` of the product of the Euclidean plane and the
line. -/
def euclideanLineBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod (Basis.singleton (Fin 1) ℝ)).reindex
    finSumFinEquiv

/-- The first vector of `Skein.euclideanLineBasis`. -/
theorem euclideanLineBasis_zero : euclideanLineBasis 0 = (EuclideanSpace.single 0 1, 0) := by
  unfold euclideanLineBasis
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := by decide
  rw [h, Basis.prod_apply]
  simp

/-- The second vector of `Skein.euclideanLineBasis`. -/
theorem euclideanLineBasis_one : euclideanLineBasis 1 = (EuclideanSpace.single 1 1, 0) := by
  unfold euclideanLineBasis
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := by decide
  rw [h, Basis.prod_apply]
  simp

/-- The third vector of `Skein.euclideanLineBasis`. -/
theorem euclideanLineBasis_two : euclideanLineBasis 2 = (0, 1) := by
  unfold euclideanLineBasis
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := by decide
  rw [h, Basis.prod_apply]
  simp

/-- The thickened Euclidean plane is oriented at every point by the basis `(e₀, 0)`, `(e₁, 0)`,
`(0, 1)`. -/
theorem prod_realLine_euclidean_toFun (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine).toFun q =
      (euclideanLineBasis.reindex
        (finCongr
          (show finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by simp).symm)).orientation := by
  have h1 : ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine).toFun q =
      Orientation.prod (R := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ)
        (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation :=
    rfl
  rw [h1, ← Basis.orientation_reindex]
  exact Orientation.prod_orientation_reindex_finSumFinEquiv (R := ℝ)
    (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) (m := 2) (n := 1) finrank_euclideanSpace_fin
    (finrank_self ℝ) (by simp) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (Basis.singleton (Fin 1) ℝ)

/-- The projection of `ℝ³` to the plane of the first two coordinates, as a continuous linear
map. -/
def planeCoordinates : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, p 1]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp }

/-- The value of `Skein.planeCoordinates`. -/
theorem planeCoordinates_apply (p : EuclideanSpace ℝ (Fin 3)) : planeCoordinates p = !₂[p 0, p 1] :=
  rfl

/-- The differential of the splitting `p ↦ (!₂[p 0, p 1], p 2)`. -/
theorem hasMFDerivAt_splitEuclidean (x : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) x
      (planeCoordinates.prod (EuclideanSpace.proj (2 : Fin 3))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2)
      (fun p : EuclideanSpace ℝ (Fin 3) => (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))) x
      planeCoordinates :=
    hasMFDerivAt_iff_hasFDerivAt.2 (planeCoordinates.hasFDerivAt (x := x))
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanSpace ℝ (Fin 3) => p 2) x
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x))
  exact h1.prodMk h2

/-- The standard orientation of `ℝ³` is the orientation of the thickened Euclidean plane: the
splitting `p ↦ (!₂[p 0, p 1], p 2)` of `ℝ³` into the plane of the first two coordinates and the
line of the third preserves orientation. -/
theorem preserves_splitEuclidean :
    (Manifold.Orientation.euclidean 3).Preserves
      ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) := by
  intro x
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    finrank_euclideanSpace_fin (by simp)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis euclideanLineBasis ?_
    (prod_realLine_euclidean_toFun _) ?_
  · exact (Basis.orientation_reindex _ _).symm
  · have h : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) x
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = euclideanLineBasis := by
      funext i
      rw [(hasMFDerivAt_splitEuclidean x).mfderiv]
      have happ : ∀ v : EuclideanSpace ℝ (Fin 3),
          (planeCoordinates.prod (EuclideanSpace.proj (2 : Fin 3))) v = (!₂[v 0, v 1], v 2) :=
        fun v => rfl
      refine (happ _).trans ?_
      fin_cases i
      · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, euclideanLineBasis_zero]
        refine Prod.ext ?_ (by simp)
        ext j
        fin_cases j <;> simp
      · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, euclideanLineBasis_one]
        refine Prod.ext ?_ (by simp)
        ext j
        fin_cases j <;> simp
      · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, euclideanLineBasis_two]
        refine Prod.ext ?_ (by simp)
        ext j
        fin_cases j <;> simp
    have hdet : (euclideanLineBasis.det fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) x
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = 1 := by
      rw [h]
      exact Basis.det_self _
    exact lt_of_lt_of_eq zero_lt_one hdet.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]

/-- Thickening an orientation-preserving map of surfaces: if `ψ : P → F` is differentiable and
preserves orientation, then `(x, t) ↦ (ψ x, t)` preserves the orientations of the thickened
surfaces. -/
theorem preserves_prodMap_realLine {oP : Manifold.Orientation J P}
    {o : Manifold.Orientation I F} {ψ : P → F} (ho : oP.Preserves o ψ)
    (hψ : MDifferentiable J I ψ) :
    (oP.prod Manifold3.realLine).Preserves (o.prod Manifold3.realLine) (Prod.map ψ (id : ℝ → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap ho
    (fun t => Manifold.Orientation.preservesAt_id Manifold3.realLine t) hψ mdifferentiable_id

/-- A chart of an oriented surface by the Euclidean plane, thickened: if `ψ : ℝ² → F` is
differentiable and preserves orientation, then `p ↦ (ψ (p 0, p 1), p 2)` preserves orientation
from `ℝ³` with its standard orientation to the thickened surface. -/
theorem preserves_surfaceChart {o : Manifold.Orientation I F}
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : MDifferentiable (𝓡 2) I ψ)
    (ho : (Manifold.Orientation.euclidean 2).Preserves o ψ) :
    (Manifold.Orientation.euclidean 3).Preserves (o.prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => (ψ !₂[p 0, p 1], p 2)) := fun x =>
  Manifold.Orientation.PreservesAt.comp (g := Prod.map ψ (id : ℝ → ℝ))
    (f := fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2))
    (preserves_prodMap_realLine ho hψ _) (preserves_splitEuclidean x)
    ((hψ _).prodMap' mdifferentiableAt_id) (hasMFDerivAt_splitEuclidean x).mdifferentiableAt

/-- A chart of an oriented surface by the Euclidean plane gives an oriented coordinate ball of
the thickened surface: if `ψ : ℝ² → F` is smooth, preserves orientation and is injective on the
square of the points with both coordinates in `[-3, 3]`, then `p ↦ (ψ (p 0, p 1), p 2)`
parametrises an oriented coordinate ball of `F × ℝ`. -/
theorem isOrientedBall_surfaceChart {o : Manifold.Orientation I F}
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (ho : (Manifold.Orientation.euclidean 2).Preserves o ψ)
    (hinj : Set.InjOn ψ {q | ∀ k, |q k| ≤ 3}) :
    IsOrientedBall (o.prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => (ψ !₂[p 0, p 1], p 2)) := by
  refine ⟨?_, preserves_surfaceChart (hψ.mdifferentiable (by simp)) ho, ?_⟩
  · exact (hψ.comp planeCoordinates.contDiff.contMDiff).prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  · intro p hp q hq hpq
    have hsq : ∀ r : EuclideanSpace ℝ (Fin 3), r ∈ standardBall →
        (!₂[r 0, r 1] : EuclideanSpace ℝ (Fin 2)) ∈
          {q : EuclideanSpace ℝ (Fin 2) | ∀ k, |q k| ≤ 3} := by
      intro r hr k
      fin_cases k
      · exact hr 0
      · exact hr 1
    have h1 := hinj (hsq p hp) (hsq q hq) (congrArg Prod.fst hpq)
    have h2 : p 2 = q 2 := congrArg Prod.snd hpq
    ext k
    fin_cases k
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    · exact h2

/-- A chart of an oriented surface by the plane `ℝ × ℝ`, thickened: if `ψ : ℝ × ℝ → F` is
differentiable and preserves orientation from the plane, oriented as the product of two lines,
then `p ↦ (ψ (p 0, p 1), p 2)` preserves orientation from `ℝ³` with its standard orientation to
the thickened surface. -/
theorem preserves_planeChart {o : Manifold.Orientation I F} {ψ : ℝ × ℝ → F}
    (hψ : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ψ)
    (ho : (Manifold3.realLine.prod Manifold3.realLine).Preserves o ψ) :
    (Manifold.Orientation.euclidean 3).Preserves (o.prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => (ψ (p 0, p 1), p 2)) := fun x =>
  Manifold.Orientation.PreservesAt.comp (g := Prod.map ψ (id : ℝ → ℝ))
    (f := fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2))
    (preserves_prodMap_realLine ho hψ _) (preserves_splitPlane x)
    ((hψ _).prodMap' mdifferentiableAt_id) (hasMFDerivAt_splitPlane x).mdifferentiableAt

/-- The linear map `(s, t) ↦ (a s + b t, c s + d t)` of the plane with `a d - b c > 0` preserves
the orientation of the plane as a product of two lines. -/
theorem preserves_plane_linear {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    (Manifold3.realLine.prod Manifold3.realLine).Preserves
      (Manifold3.realLine.prod Manifold3.realLine)
      (fun q : ℝ × ℝ => (a * q.1 + b * q.2, c * q.1 + d * q.2)) := fun q =>
  Manifold.Orientation.preservesAt_plane_of_det_pos rfl rfl
    (Manifold.hasFDerivAt_plane_linear a b c d q)
    (by rw [Manifold.det_plane_linear]; exact hdet)

/-- A chart of an oriented surface by the plane, precomposed with a linear change of frame of
positive determinant and thickened, preserves orientation from `ℝ³` to the thickened surface. -/
theorem preserves_planeChart_linear {o : Manifold.Orientation I F} {ψ : ℝ × ℝ → F}
    (hψ : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ψ)
    (ho : (Manifold3.realLine.prod Manifold3.realLine).Preserves o ψ) {a b c d : ℝ}
    (hdet : 0 < a * d - b * c) :
    (Manifold.Orientation.euclidean 3).Preserves (o.prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        (ψ (a * p 0 + b * p 1, c * p 0 + d * p 1), p 2)) := by
  have hG : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (a * q.1 + b * q.2, c * q.1 + d * q.2)) := fun q =>
    (Manifold.hasMFDerivAt_plane (Manifold.hasFDerivAt_plane_linear a b c d q)).mdifferentiableAt
  exact preserves_planeChart
    (ψ := ψ ∘ fun q : ℝ × ℝ => (a * q.1 + b * q.2, c * q.1 + d * q.2))
    (fun q => (hψ _).comp q (hG q))
    (fun q => Manifold.Orientation.PreservesAt.comp (ho _) (preserves_plane_linear hdet q)
      (hψ _) (hG q))

/-- A chart of an oriented surface by the plane, precomposed with the linear map sending the
standard frame to a positively oriented frame `e₁`, `e₂` and thickened, preserves orientation
from `ℝ³` to the thickened surface. -/
theorem preserves_planeChart_frame {o : Manifold.Orientation I F} {ψ : ℝ × ℝ → F}
    (hψ : MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ψ)
    (ho : (Manifold3.realLine.prod Manifold3.realLine).Preserves o ψ) {e₁ e₂ : ℝ × ℝ}
    (hdet : 0 < e₁.1 * e₂.2 - e₁.2 * e₂.1) :
    (Manifold.Orientation.euclidean 3).Preserves (o.prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => (ψ (p 0 • e₁ + p 1 • e₂), p 2)) := by
  have h := preserves_planeChart_linear hψ ho (a := e₁.1) (b := e₂.1) (c := e₁.2) (d := e₂.2)
    (by linarith)
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) => (ψ (p 0 • e₁ + p 1 • e₂), p 2)) =
      fun p : EuclideanSpace ℝ (Fin 3) =>
        (ψ (e₁.1 * p 0 + e₂.1 * p 1, e₁.2 * p 0 + e₂.2 * p 1), p 2) := by
    funext p
    congr 2
    ext
    · simp
      ring
    · simp
      ring
  rw [heq]
  exact h

/-- A chart of an oriented surface by the plane gives an oriented coordinate ball of the
thickened surface: if `ψ : ℝ × ℝ → F` is smooth, preserves orientation and is injective on the
square `[-3, 3] × [-3, 3]`, then `p ↦ (ψ (p 0, p 1), p 2)` parametrises an oriented coordinate
ball of `F × ℝ`. -/
theorem isOrientedBall_planeChart {o : Manifold.Orientation I F} {ψ : ℝ × ℝ → F}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ ψ)
    (ho : (Manifold3.realLine.prod Manifold3.realLine).Preserves o ψ)
    (hinj : Set.InjOn ψ (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3)) :
    IsOrientedBall (o.prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => (ψ (p 0, p 1), p 2)) := by
  have hcoord : ∀ i : Fin 3, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => p i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  refine ⟨?_, preserves_planeChart (hψ.mdifferentiable (by simp)) ho, ?_⟩
  · exact (hψ.comp ((hcoord 0).prodMk (hcoord 1))).prodMk (hcoord 2)
  · intro p hp q hq hpq
    have hsq : ∀ r : EuclideanSpace ℝ (Fin 3), r ∈ standardBall →
        ((r 0, r 1) : ℝ × ℝ) ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := fun r hr =>
      ⟨abs_le.1 (hr 0), abs_le.1 (hr 1)⟩
    have h1 := hinj (hsq p hp) (hsq q hq) (congrArg Prod.fst hpq)
    have h2 : p 2 = q 2 := congrArg Prod.snd hpq
    ext k
    fin_cases k
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact h2

/-- The coordinates of a point of the exponential chart `(x₀, x₁) ↦ (exp x₀, x₁)` of the closed
half-plane. -/
theorem expChart_two_val (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanHalfSpace.expChart 2 x).val = !₂[Real.exp (x 0), x 1] := by
  rw [EuclideanHalfSpace.expChart_apply]
  ext i
  fin_cases i <;> simp

/-- The exponential chart of the half-plane sends the point `(a, b)` to the point of the
half-plane with coordinates `(exp a, b)`. -/
theorem expChart_two_apply (a b : ℝ) :
    EuclideanHalfSpace.expChart 2 !₂[a, b] = (𝓡∂ 2).symm !₂[Real.exp a, b] := by
  apply Subtype.ext
  rw [expChart_two_val, modelWithCornersEuclideanHalfSpace_symm_apply]
  ext i
  fin_cases i
  · simp [(Real.exp_pos a).le]
  · simp

/-- The derivative of the chart of the half-plane, in coordinates. -/
def expChartDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Real.exp (x 0) • EuclideanSpace.proj (0 : Fin 2),
      EuclideanSpace.proj (1 : Fin 2)])

/-- The derivative of the exponential chart of the half-plane, read in the plane. -/
theorem hasFDerivAt_expChart_two_val (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => (EuclideanHalfSpace.expChart 2 y).val)
      (expChartDeriv x) x := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) =>
      (!₂[Real.exp (y 0), y 1] : EuclideanSpace ℝ (Fin 2))) (expChartDeriv x) x := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      exact h0.exp.hasFDerivWithinAt
    · exact ((EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)).hasFDerivWithinAt
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) => (EuclideanHalfSpace.expChart 2 y).val) =
      fun y : EuclideanSpace ℝ (Fin 2) =>
        (!₂[Real.exp (y 0), y 1] : EuclideanSpace ℝ (Fin 2)) :=
    funext expChart_two_val
  rw [heq]
  exact h

/-- The chart of the half-plane is smooth. -/
theorem contMDiff_expChart_two : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (EuclideanHalfSpace.expChart 2) := by
  have hval : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
      (EuclideanHalfSpace.expChart 2 y).val := by
    have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
        (!₂[Real.exp (y 0), y 1] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact Real.contDiff_exp.comp
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
      · exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) => (EuclideanHalfSpace.expChart 2 y).val) =
        fun y : EuclideanSpace ℝ (Fin 2) =>
          (!₂[Real.exp (y 0), y 1] : EuclideanSpace ℝ (Fin 2)) :=
      funext expChart_two_val
    rw [heq]
    exact h
  intro x
  rw [contMDiffAt_iff]
  refine ⟨Topology.IsEmbedding.subtypeVal.continuousAt_iff.2 hval.continuous.continuousAt, ?_⟩
  simp only [extChartAt_self_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersEuclideanHalfSpace_toFun,
    modelWithCornersSelf_coe, Set.range_id, id]
  exact hval.contDiffAt.contDiffWithinAt

/-- The differential of the chart of the half-plane. -/
theorem hasMFDerivAt_expChart_two (x : EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt (𝓡 2) (𝓡∂ 2) (EuclideanHalfSpace.expChart 2) x (expChartDeriv x) := by
  refine ⟨contMDiff_expChart_two.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_self_eq, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    modelWithCornersEuclideanHalfSpace_toFun, modelWithCornersSelf_coe, Set.range_id, id]
  exact (hasFDerivAt_expChart_two_val x).hasFDerivWithinAt

/-- The derivative of the chart of the half-plane has positive determinant. -/
theorem det_expChartDeriv_two (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (expChartDeriv x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
      Real.exp (x 0) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, expChartDeriv]

/-- The chart `(x₀, x₁) ↦ (exp x₀, x₁)` of the closed half-plane preserves orientation, from the
plane with its standard orientation to the half-plane oriented by the standard basis. -/
theorem preserves_expChart_two :
    (Manifold.Orientation.euclidean 2).Preserves
      (Manifold.Orientation.ofModel (𝓡∂ 2)
        (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation))
      (EuclideanHalfSpace.expChart 2) := fun x =>
  Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (hasMFDerivAt_expChart_two x).mfderiv
    (by rw [det_expChartDeriv_two]; exact Real.exp_pos _)

/-- The exponential chart of the half-plane is injective. -/
theorem injective_expChart_two : Function.Injective (EuclideanHalfSpace.expChart 2) :=
  fun _ _ h => (EuclideanHalfSpace.expChart 2).injOn (Set.mem_univ _) (Set.mem_univ _) h

/-- An oriented coordinate ball of the thickened closed half-plane, oriented by the standard
basis of the plane followed by the upward direction: the map
`p ↦ ((exp (p 0), p 1), p 2)`, whose image is the thickened open half-plane. -/
theorem isOrientedBall_halfPlane :
    IsOrientedBall
      ((Manifold.Orientation.ofModel (𝓡∂ 2)
        (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)).prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        ((𝓡∂ 2).symm (!₂[Real.exp (p 0), p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) := by
  have h := isOrientedBall_surfaceChart contMDiff_expChart_two preserves_expChart_two
    injective_expChart_two.injOn
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) =>
      (EuclideanHalfSpace.expChart 2 !₂[p 0, p 1], p 2)) =
      fun p : EuclideanSpace ℝ (Fin 3) =>
        ((𝓡∂ 2).symm (!₂[Real.exp (p 0), p 1] : EuclideanSpace ℝ (Fin 2)), p 2) :=
    funext fun p => by rw [expChart_two_apply]
  rw [← heq]
  exact h

/-- An oriented coordinate ball of the thickened Euclidean plane: the splitting of `ℝ³` into the
plane of the first two coordinates and the line of the third. -/
theorem isOrientedBall_splitEuclidean :
    IsOrientedBall ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) :=
  isOrientedBall_surfaceChart (ψ := id) contMDiff_id
    (fun x => Manifold.Orientation.preservesAt_id _ x) Function.injective_id.injOn

/-- An oriented coordinate ball of the thickened plane `(ℝ × ℝ) × ℝ`, each line oriented by the
vector `1`: the splitting `p ↦ ((p 0, p 1), p 2)`. -/
theorem isOrientedBall_splitPlane :
    IsOrientedBall ((Manifold3.realLine.prod Manifold3.realLine).prod Manifold3.realLine)
      (fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1), p 2)) :=
  isOrientedBall_planeChart (ψ := id) contMDiff_id
    (fun x => Manifold.Orientation.preservesAt_id _ x) Function.injective_id.injOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Rescaling and translating an oriented coordinate ball: if `φ` parametrises an oriented
coordinate ball and is injective on the image of the standard ball under the affine map
`p ↦ c + l • p` with `l > 0`, then `p ↦ φ (c + l • p)` parametrises an oriented coordinate
ball. -/
theorem IsOrientedBall.comp_affine {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (c : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : 0 < l)
    (hinj : Set.InjOn φ ((fun p : EuclideanSpace ℝ (Fin 3) => c + l • p) '' standardBall)) :
    IsOrientedBall o fun p => φ (c + l • p) := by
  have haff : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => c + l • p :=
    contDiff_const.add (contDiff_id.const_smul l)
  refine ⟨hφ.1.comp haff.contMDiff, fun x => ?_, fun p hp q hq hpq => ?_⟩
  · have hder : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => c + l • p)
        (l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      ((hasFDerivAt_id x).const_smul l).const_add c
    have hdet : 0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => c + l • p) x).det := by
      rw [hder.fderiv]
      have h3 : (l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).det = l ^ 3 := by
        rw [ContinuousLinearMap.det]
        simp [LinearMap.det_smul]
      rw [h3]
      positivity
    have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun p : EuclideanSpace ℝ (Fin 3) => c + l • p) (g := φ) (x := x)
      (hφ.2.1 (c + l • x)) h1 (hφ.1.mdifferentiableAt (by simp))
      (haff.contMDiff.mdifferentiableAt (by simp))
  · have h := hinj (Set.mem_image_of_mem _ hp) (Set.mem_image_of_mem _ hq) hpq
    have h' : l • p = l • q := add_left_cancel h
    exact smul_right_injective _ hl.ne' h'

/-- Rescaling and translating an oriented coordinate ball given by a globally injective map. -/
theorem IsOrientedBall.comp_affine_of_injective {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) (hinj : Function.Injective φ)
    (c : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : 0 < l) :
    IsOrientedBall o fun p => φ (c + l • p) :=
  hφ.comp_affine c hl hinj.injOn

end Skein
