/-
The product orientation in terms of bases indexed by initial segments of the integers.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Prod.Basic
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.MappingTorus

/-!
# Oriented coordinate balls of a thickened surface: basic lemmas

The standard orientation of `ℝ³` is the orientation of the thickened plane: the splitting of
`ℝ³` into the plane of the first two coordinates and the line of the third carries the standard
orientation to the product of the orientation of the plane and the upward orientation of the
line.  Hence an orientation-preserving chart `ψ` of an oriented surface `F` by the plane gives
the orientation-preserving chart `p ↦ (ψ (p 0, p 1), p 2)` of the thickened surface `F × ℝ`, and
an oriented coordinate ball as soon as `ψ` is injective on a square.

## Main statements

* `Orientation.prod_orientation_reindex_finSumFinEquiv`: the product orientation of two bases
  indexed by `Fin m` and `Fin n` is the orientation of their concatenation.
* `Skein.preserves_splitPlane`: the splittings `p ↦ ((p 0, p 1), p 2)` and `p ↦ (!₂[p 0, p 1], p 2)`
  of `ℝ³` preserve orientation.
* `Skein.preserves_prodMap_realLine`: thickening an orientation-preserving map.
* `Skein.preserves_planeChart`: thickened charts of a surface preserve orientation.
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

end Skein
