/-
Cohomology classes of standard spheres.
-/
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.SingularHomology.SphereTopology

/-!
# The classes of the standard spheres

The unit sphere of `EuclideanSpace ℝ (Fin (d + 1))` carries a sphere class of degree `d`: for
`d = 0` it is the two-point space, and the sphere of dimension `d + 1` is covered by two
punctured spheres, which are contractible and meet in a space homotopy equivalent to the sphere
of dimension `d`.
-/

universe w

open Metric

namespace AlgebraicTopology

variable (R : Type w) [CommRing R]

/-- Every standard sphere has a sphere class in its dimension. -/
theorem exists_isSphereClass_sphere (d : ℕ) :
    ∃ (x : singularCohomologyB R (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) R d)
      (e : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), IsSphereClass R d x e := by
  induction d with
  | zero =>
    let v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨x, hx⟩ := IsSphereClass.exists_bool.{0} (R := R)
    obtain ⟨y, hy⟩ := hx.exists_of_homotopyEquiv
      (Homeomorph.ulift.trans (EuclideanSpace.sphereZeroHomeomorphBool v).symm).toHomotopyEquiv
    exact ⟨y, _, hy⟩
  | succ d ih =>
    let v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨x, e, hx⟩ := ih
    obtain ⟨h⟩ := EuclideanSpace.nonempty_homotopyEquiv_sphere_compl_pair d v
    obtain ⟨x', hx'⟩ := hx.exists_of_homotopyEquiv h.symm
    have := contractibleSpace_sphere_compl_singleton v
    have := contractibleSpace_sphere_compl_singleton (-v)
    have hne : -v ≠ v := (ne_neg_of_mem_unit_sphere ℝ v).symm
    obtain ⟨y, hy⟩ := hx'.exists_suspension isOpen_compl_singleton isOpen_compl_singleton
      (Set.eq_univ_iff_forall.2 fun p => by
        by_cases h : p = v
        · exact Or.inr fun h' => hne ((Set.mem_singleton_iff.1 h').symm.trans h)
        · exact Or.inl h)
    exact ⟨y, _, hy⟩

end AlgebraicTopology
