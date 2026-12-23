import Canon.Lemmas.StringNet.SphereSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The dimension of the string-net space of a closed surface

For a spherical fusion category over an algebraically closed field of characteristic zero, the
string-net space of a closed surface does not depend, up to linear equivalence, on the cell
decomposition, and the one of the sphere is one-dimensional for every cell decomposition.

## Main results

* `StringNet.nonempty_linearEquiv_closedSpace`: two cell decompositions of one surface have
  linearly equivalent string-net spaces.
* `StringNet.finrank_closedSpace_of_hasGenus_zero`: the string-net space of the sphere, for any
  cell decomposition, is one-dimensional.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- Two cell decompositions of one closed surface, with any orientations and first sides, have
linearly equivalent string-net spaces. -/
theorem nonempty_linearEquiv_closedSpace {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} (d : D)
    (h : M.HaveHomeomorphicSurfaces M') (o : Orientation M) (o' : Orientation M')
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    Nonempty (closedSpace k C M o base.1 ≃ₗ[k] closedSpace k C M' o' base'.1) := by
  obtain ⟨r, hr, -, hr'⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  obtain ⟨g, hg⟩ := exists_smul_id_eq (IsFusion.unit_end (k := k) (C := C))
    (∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq g two_pos
  obtain ⟨f, R, hT⟩ := exists_isTransition_of_haveHomeomorphicSurfaces k (C := C)
    ⟨r, hr, hr'⟩ ⟨a, ha.symm ▸ hg⟩ d h o o' base base'
  obtain ⟨T, -⟩ := hT.exists_linearEquiv
  exact ⟨T⟩

variable {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The string-net space of a connected surface of Euler characteristic two is one-dimensional,
for every cell decomposition. -/
theorem finrank_closedSpace_of_componentEulerChar_eq_two (d : D)
    (hconn : ∀ d', M.component d' = M.component d)
    (hχ : M.componentEulerChar (M.component d) = 2) :
    Module.finrank k (closedSpace k C M o base.1) = 1 := by
  obtain ⟨x, hx⟩ := exists_isTrivialNet k (C := C) M o base.1
  obtain ⟨hspan, hne⟩ := exists_smul_eq_and_ne_zero_toClosed k d hconn hχ hx
  exact finrank_eq_one _ hne hspan

/-- The string-net space of the sphere, for every cell decomposition, is one-dimensional. -/
theorem finrank_closedSpace_of_hasGenus_zero (hM : M.HasGenus 0) :
    Module.finrank k (closedSpace k C M o base.1) = 1 := by
  obtain ⟨d⟩ := hM.1
  obtain ⟨hc, hχ⟩ := connected_and_componentEulerChar_of_hasGenus_zero hM d
  exact finrank_closedSpace_of_componentEulerChar_eq_two k d hc hχ

end StringNet
