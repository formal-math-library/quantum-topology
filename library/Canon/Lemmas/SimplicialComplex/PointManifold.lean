/-
The complex with one point is a rational homology manifold of dimension zero.
-/
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Lemmas.SimplicialComplex.Points
import Canon.Lemmas.SingularHomology.RelativeEmpty

/-!
# The complex with one point as a rational homology manifold

A simplicial complex with finitely many faces is locally finite.  The complex whose only face is
a point `a` has the local rational homology of a `0`-manifold at `a`: it is a rational homology
`0`-manifold, and it is not a rational homology manifold of any positive dimension.
-/

open CategoryTheory Limits

namespace Geometry.SimplicialComplex

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- A complex with finitely many faces is locally finite. -/
theorem isLocallyFinite_of_finite {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    K.IsLocallyFinite := by
  have := hK.to_subtype
  exact locallyFinite_of_finite _

variable (a : E)

/-- The polyhedron of the complex with the one point `a` has one point. -/
noncomputable instance uniqueSpaceOfPointsSingleton : Unique (ofPoints ({a} : Set E)).space where
  default := ⟨a, by rw [space_ofPoints]; exact Set.mem_singleton a⟩
  uniq p := Subtype.ext ((Set.ext_iff.1 (space_ofPoints {a}) p).1 p.2)

/-- In the complex with the one point `a`, the complement of `a` is empty. -/
instance isEmpty_setOf_ne_ofPoints_singleton :
    IsEmpty {p : (ofPoints ({a} : Set E)).space | (p : E) ≠ a} :=
  ⟨fun q => q.2 (congrArg Subtype.val (Subsingleton.elim q.1 default))⟩

/-- The local homology of the complex with the one point `a` at `a` vanishes in every degree
other than `0`. -/
theorem isZero_localHomology_ofPoints_singleton {i : ℕ} (hi : i ≠ 0) :
    IsZero ((ofPoints ({a} : Set E)).localHomology a i) :=
  TopCat.isZero_relativeSingularHomologyFunctor_obj_pair_of_subsingleton ℚ _
    (Nat.cast_ne_zero.2 hi)

/-- The local homology of the complex with the one point `a` at `a` is `ℚ` in degree `0`. -/
noncomputable def localHomologyOfPointsSingletonZeroIso :
    (ofPoints ({a} : Set E)).localHomology a 0 ≅ ModuleCat.of ℚ ℚ :=
  TopCat.relativeSingularHomologyZeroIsoOfUnique ℚ _

/-- The complex with the one point `a` is a rational homology `0`-manifold. -/
theorem isRationalHomologyManifold_ofPoints_singleton :
    (ofPoints ({a} : Set E)).IsRationalHomologyManifold 0 where
  locallyFinite := isLocallyFinite_of_finite
    ((finite_faces_ofPoints_iff _).2 (Set.finite_singleton a))
  isRationalManifoldPoint x hx := by
    rw [space_ofPoints] at hx
    obtain rfl : x = a := hx
    exact ⟨⟨localHomologyOfPointsSingletonZeroIso x⟩,
      fun i hi => isZero_localHomology_ofPoints_singleton x hi⟩

/-- The complex with the one point `a` is not a rational homology manifold of a positive
dimension: its local homology at `a` in that degree is zero, not `ℚ`. -/
theorem not_isRationalHomologyManifold_ofPoints_singleton_succ (n : ℕ) :
    ¬ (ofPoints ({a} : Set E)).IsRationalHomologyManifold (n + 1) := by
  intro h
  obtain ⟨⟨e⟩, -⟩ := h.isRationalManifoldPoint a
    (by rw [space_ofPoints]; exact Set.mem_singleton a)
  have hz : IsZero (ModuleCat.of ℚ ℚ) :=
    (isZero_localHomology_ofPoints_singleton a (Nat.succ_ne_zero n)).of_iso e.symm
  have : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero hz
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

end Geometry.SimplicialComplex
