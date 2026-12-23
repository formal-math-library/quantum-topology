import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.SymmetryType.ExtendedGroup

/-!
# The class of the sphere is fixed by the involution

The class of the fibre sphere of the universal family of spheres of a stabilization of a symmetry
type is fixed by the involution: the extended symmetry group has an element of sign `-1` that
acts by the reflection of the first coordinate, so that
`StiefelThom.homotopyGroupMap_actMap_fibreClass` applies.
-/

open Matrix CategoryTheory

namespace SymmetryType.Stabilization

open StiefelThom

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The class of the sphere `Sᵐ`, `m = n + k`, in `π_m` of the source `Σᵐ (BH_{m+1}^β)₊` of the
collapse map of the universal family of spheres is fixed by the involution: the extended symmetry
group `Ĥ_{m+1}` has an element of sign `-1` that acts on `ℝ^{m+1}` by the reflection of the first
coordinate. -/
theorem homotopyGroupMap_actMap_sphereClass (k : ℕ) :
    SequentialSpectrum.Hom.homotopyGroupMap
        ((reflectionSpectrum (sign (T.extendedRep (k + 1))) (rotation (T.extendedRep (k + 1)))
          (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k)).actMap (-1)) (n + k : ℕ)
        (T.sphereClass k) = T.sphereClass k := by
  have hR : (Matrix.diagonal (Fin.cons (-1) fun _ => 1) :
      Matrix (Fin (n + (k + 1))) (Fin (n + (k + 1))) ℝ) ∈
        orthogonalGroup (Fin (n + (k + 1))) ℝ := by
    rw [mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hdet : (Matrix.diagonal (Fin.cons (-1) fun _ => 1) :
      Matrix (Fin (n + (k + 1))) (Fin (n + (k + 1))) ℝ).det = -1 := by
    rw [Matrix.det_diagonal]
    exact (Fin.prod_univ_succ (n := n + k) _).trans (by simp)
  obtain ⟨γ₀, hγ₀⟩ := T.exists_extendedHom_eq (k + 1) (-1) ⟨_, hR⟩ (by
    simpa using hdet.symm)
  exact homotopyGroupMap_actMap_fibreClass (sign (T.extendedRep (k + 1)))
    (rotation (T.extendedRep (k + 1))) γ₀ (congrArg Prod.fst hγ₀)
    (congrArg (fun z : ℤˣ × orthogonalGroup (Fin (n + (k + 1))) ℝ =>
      (z.2 : Matrix (Fin (n + (k + 1))) (Fin (n + (k + 1))) ℝ)) hγ₀) (MilnorJoin.vertex 1)

end SymmetryType.Stabilization
