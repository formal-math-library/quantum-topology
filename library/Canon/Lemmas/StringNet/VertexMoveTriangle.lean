/-
The triangle of the erasure of a vertex in the string-net spaces of the closed surfaces fixes
the scalars of the state sums of the move.
-/
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.VertexMoveClosed

/-!
# Erasing a vertex: the triangle in the closed surfaces fixes the scalars of the state sums

When a vertex of valency two is erased from a cell decomposition, the maps
`ρ = Dg⁻¹ ^ |V| • toClosed ∘ weightedDualGraphMap` of the two decompositions to the string-net
spaces of the closed surfaces correspond along the state sums of the move, under the linear
equivalence `T` that the filling in of the erased vertex induces
(`StringNet.exists_linearEquiv_eraseVertex`). This file shows that these triangles do not
commute for any other multiple of the two state sums, when the string-net space of the closed
surface is not zero.

## Main statements

* `StringNet.eq_one_of_smul_weightedEraseVertex_comp`: if `ρ' ∘ (c • f) = T ∘ ρ` for the state
  sum `f` of the erasure of the vertex, then `c = 1`.
* `StringNet.eq_one_of_comp_smul_weightedAddVertex`: if `T ∘ ρ ∘ (c • f') = ρ'` for the state
  sum `f'` of the addition of the vertex, then `c = 1`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C] [Finite D'] in
/-- A linear equivalence from the string-net space of the closed surface is determined by its
values on the classes of the string nets of the surface without the vertices. -/
theorem linearEquiv_closedSpace_ext {W : Type*} [AddCommGroup W] [Module k W]
    {T T₀ : closedSpace k C M o base ≃ₗ[k] W}
    (h : ∀ x, T (toClosed k C M o base x) = T₀ (toClosed k C M o base x)) : T = T₀ :=
  LinearEquiv.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (crossRelations k C M o base) y
    exact h x

omit [CharZero k] [IsSpherical C] in
/-- The map `Dg⁻¹ ^ |V| • toClosed ∘ weightedDualGraphMap` from the state space to the
string-net space of the closed surface is not zero after a linear equivalence to a space that
is not zero. -/
theorem linearEquiv_comp_smul_toClosed_comp_weightedDualGraphMap_ne_zero
    (hbaseM : ∀ f, M.face (base f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k) (hDg : Dg ≠ 0)
    {W : Type*} [AddCommGroup W] [Module k W] [Nontrivial W]
    (T : closedSpace k C M o base ≃ₗ[k] W) :
    T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
      weightedDualGraphMap k M o base r) ≠ 0 := fun h0 => by
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (crossRelations k C M o base) (T.symm y)
  obtain ⟨z, rfl⟩ := (bijective_weightedDualGraphMap k M o base hbaseM r
    (ne_zero_of_sq_eq_scalarDim k r hr)).2 x
  have h1 := LinearMap.congr_fun h0 z
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul] at h1
  change Dg⁻¹ ^ Nat.card V • T ((crossRelations k C M o base).mkQ _) = 0 at h1
  rw [hx, LinearEquiv.apply_symm_apply] at h1
  exact hy ((smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (inv_ne_zero hDg)))

/-- **The triangle fixes the scalar of the state sum of the erasure of a vertex.**  Let `r i` be
a square root of the dimension of the simple object `i`, `Dg` a square root of the sum of the
squares of the dimensions, and `T` a linear equivalence of the string-net spaces of the closed
surfaces that takes the class of a string net to the class of the net with the erased vertex
filled in. If the maps `Dg⁻¹ ^ |V| • toClosed ∘ weightedDualGraphMap` of the two decompositions
correspond under `T` along `c` times the state sum of the erasure of the vertex after that of
the cylinder, and the string-net space of the closed surface is not zero, then `c = 1`. -/
theorem eq_one_of_smul_weightedEraseVertex_comp (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)
    [Nontrivial (closedSpace k C M' o' base')] (c : k)
    (T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base')
    (hT : ∀ x, T (toClosed k C M o base x) =
      toClosed k C M' o' base' (eraseVertexNetOfCompatible k h ho hbase hbase' x))
    (hc : (Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ
          weightedDualGraphMap k M' o' base' r) ∘ₗ
        (c • weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r) =
      T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
        weightedDualGraphMap k M o base r)) :
    c = 1 := by
  have hDg : Dg ≠ 0 := fun h0 => by
    have hne := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rw [PivotalCategoryB.categoryDim, ← hD, h0, zero_pow two_ne_zero] at hne
    exact hne rfl
  obtain ⟨T₀, hT₀, hG, -⟩ := exists_linearEquiv_eraseVertex k h ho hbaseM hbase hbase' r hr Dg hD
  obtain rfl : T = T₀ := linearEquiv_closedSpace_ext k fun x => (hT x).trans (hT₀ x).symm
  rw [LinearMap.comp_smul, hG] at hc
  by_contra hne
  refine linearEquiv_comp_smul_toClosed_comp_weightedDualGraphMap_ne_zero k hbaseM r hr Dg hDg T
    ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne))
  rw [sub_smul, one_smul, hc, sub_self]

/-- **The triangle fixes the scalar of the state sum of the addition of a vertex.**  Let `r i`
be a square root of the dimension of the simple object `i`, `Dg` a square root of the sum of the
squares of the dimensions, and `T` a linear equivalence of the string-net spaces of the closed
surfaces that takes the class of a string net to the class of the net with the new vertex
filled in. If the maps `Dg⁻¹ ^ |V| • toClosed ∘ weightedDualGraphMap` of the two decompositions
correspond under `T` along `c` times the state sum of the addition of the vertex between those
of the two cylinders, and the string-net space of the closed surface is not zero, then
`c = 1`. -/
theorem eq_one_of_comp_smul_weightedAddVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)
    [Nontrivial (closedSpace k C M' o' base')] (c : k)
    (T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base')
    (hT : ∀ x, T (toClosed k C M o base x) =
      toClosed k C M' o' base' (eraseVertexNetOfCompatible k h ho hbase hbase' x))
    (hc : T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
          weightedDualGraphMap k M o base r) ∘ₗ
        (c • weightedCylinderSum k M o base r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ
          weightedCylinderSum k M' o' base' r) =
      Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r) :
    c = 1 := by
  have hDg : Dg ≠ 0 := fun h0 => by
    have hne := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rw [PivotalCategoryB.categoryDim, ← hD, h0, zero_pow two_ne_zero] at hne
    exact hne rfl
  obtain ⟨T₀, hT₀, -, hH⟩ := exists_linearEquiv_eraseVertex k h ho hbaseM hbase hbase' r hr Dg hD
  obtain rfl : T = T₀ := linearEquiv_closedSpace_ext k fun x => (hT x).trans (hT₀ x).symm
  have hρ' : Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ
      weightedDualGraphMap k M' o' base' r ≠ 0 := by
    have h0 := linearEquiv_comp_smul_toClosed_comp_weightedDualGraphMap_ne_zero k hbase' r hr Dg
      hDg (LinearEquiv.refl k (closedSpace k C M' o' base'))
    rwa [LinearEquiv.refl_toLinearMap, LinearMap.id_comp] at h0
  -- the cylinder over the decomposition with the new vertex is not seen in the closed surface
  have hA : (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r) ∘ₗ
      weightedCylinderSum k M o base r =
        Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r := by
    rw [LinearMap.smul_comp, LinearMap.comp_assoc,
      toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbaseM r hr]
  generalize Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r = ρ
    at hc hA hH
  generalize Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ
    weightedDualGraphMap k M' o' base' r = ρ' at hc hH hρ'
  by_contra hne
  refine hρ' ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne))
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun hc x
  have h2 := LinearMap.congr_fun hA
    (weightedAddVertex k h ho hbase hbase' r Dg (weightedCylinderSum k M' o' base' r x))
  have h3 := LinearMap.congr_fun hH x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_smul,
    LinearMap.comp_apply, LinearMap.comp_apply] at h1
  rw [LinearMap.comp_apply] at h2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h3
  rw [h2, h3] at h1
  rw [LinearMap.smul_apply, sub_smul, one_smul, h1, sub_self, LinearMap.zero_apply]

end StringNet
