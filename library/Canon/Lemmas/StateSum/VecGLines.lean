/-
The simplicial invariant of graded vector spaces on lines in given degrees.
-/
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.StateSum.IsoEquivalence

/-!
# The simplicial invariant of `Vec_G^θ` on lines

For a labelling of the edges of an oriented triangulation by objects isomorphic to lines `δ_g`
of `TensorCat.VecG k θ` the simplicial invariant of the state sum model is the product over the
tetrahedra of the values `θ (g₂₃, g₁₂, g₀₁) ^ (-ε)`, or zero.

* `TensorCat.VecG.simplicialInvariant_lines`: this value, for every group, commutative or not.

No declaration of this file is a notion of a source.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

universe u v w

namespace TensorCat.VecG

open Classical in
/-- **The simplicial invariant of lines.**  With the lines of degrees `ℓ` on the edges, each
tetrahedron `0 < 1 < 2 < 3` of sign `ε` contributes `θ (ℓ₂₃, ℓ₁₂, ℓ₀₁) ^ (-ε)` when the degrees
multiply along its triangles as `ℓ₁₂ * ℓ₀₁ = ℓ₀₂`, and zero otherwise. -/
theorem simplicialInvariant_lines {k : Type w} [Field k] {G : Type v} [Group G] [Finite G]
    {θ : groupCohomology.mulCocycles₃ G kˣ} {M : Type u} [TopologicalSpace M]
    {T : TriangulationB M} (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (oT : T.Orientation 3) (L : G → VecG k θ) (hL : ∀ g, IsSimpleObject k (L g))
    (e : ∀ g, L g ≅ single k θ g) (ℓ : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    StateSum.simplicialInvariant (StateSum.categoryModel k (VecG k θ))
        T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings
        (fun d => ⟨L (ℓ d), hL _⟩) =
      ∏ᶠ t : T.Simplex 3, if t.IsFlat (fun d => (ℓ (T.ordEdgeEquiv.symm d))⁻¹) then
        ((θ.1 (ℓ (T.ordEdgeEquiv.symm (t.edge 2 3 (by decide))))
            (ℓ (T.ordEdgeEquiv.symm (t.edge 1 2 (by decide))))
            (ℓ (T.ordEdgeEquiv.symm (t.edge 0 1 (by decide)))) ^
          (-((oT.sign t : ℤˣ) : ℤ)) : kˣ) : k)
      else 0 := by
  have hfin : ∀ Y Z : VecG k θ, Module.Finite k (Y ⟶ Z) := finite_hom
  have hcyc : ∀ (Y Z : VecG k θ) (f : Y ⟶ Z) (g : Z ⟶ Y),
      StateSum.scalarTraceForm k Y (f ≫ g) = StateSum.scalarTraceForm k Z (g ≫ f) := fun Y Z f g => by
    rw [scalarTraceForm_eq, scalarTraceForm_eq, mat_comp, mat_comp, Matrix.trace_mul_comm]
  have hB := fun a b c : G => StateSum.isDualPair_isoVec_isoCovec hcyc (e a) (e b) (e c)
    (fun _ : Unit => splitHom a b c) (fun _ : Unit => fuseHom a b c)
    (isDualPair_splitHom_fuseHom a b c)
  have hP := oT.isOrientation_positiveOrderings hK
  have h1 : StateSum.simplicialInvariant (StateSum.categoryModel k (VecG k θ))
        T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings
        (fun d => ⟨L (ℓ d), hL _⟩) =
      StateSum.simplicialInvariant (StateSum.familyModel (StateSum.scalarTraceForm k) L)
        T.complex.toPreAbstractSimplicialComplex oT.positiveOrderings ℓ := by
    rw [← StateSum.sphericalTrace_eq_scalarTraceForm]
    rfl
  rw [h1, StateSum.simplicialInvariant_familyModel (StateSum.scalarTraceForm k) L _ _ hB hK hP,
    finsum_unique, ← finprod_comp_equiv T.ordTetrahedronEquiv]
  refine finprod_congr fun σ => ?_
  have e01 := T.edge_ordTetrahedronEquiv σ 0 1 (by decide) σ.face3.edge2 rfl
  have e02 := T.edge_ordTetrahedronEquiv σ 0 2 (by decide) σ.face3.edge1 rfl
  have e12 := T.edge_ordTetrahedronEquiv σ 1 2 (by decide) σ.face3.edge0 rfl
  have e23 := T.edge_ordTetrahedronEquiv σ 2 3 (by decide) σ.face0.edge0 rfl
  have e13 := T.edge_ordTetrahedronEquiv σ 1 3 (by decide) σ.face0.edge1 rfl
  have e03 := T.edge_ordTetrahedronEquiv σ 0 3 (by decide) σ.face1.edge1 rfl
  have hiff : σ.toFun ∈ oT.positiveOrderings ↔ oT.sign (T.ordTetrahedronEquiv σ) = 1 := by
    have h := oT.vertex_comp_mem_positiveOrderings_iff (T.ordTetrahedronEquiv σ) 1
    rw [Equiv.Perm.sign_one] at h
    rw [← T.coe_vertex_ordTetrahedronEquiv σ]
    exact h.trans eq_comm
  unfold StateSum.tetScalar TriangulationB.Simplex.IsFlat
  simp only []
  rw [e01, e02, e12, e23, e13, e03]
  simp only [Equiv.symm_apply_apply, ← mul_inv_rev, inv_inj]
  by_cases hp : σ.toFun ∈ oT.positiveOrderings
  · rw [if_pos hp, hiff.1 hp]
    refine (StateSum.posWeight_isoVec_isoCovec hcyc (e _) (e _) (e _) (e _) (e _) (e _)
      _ _ _ _).trans ((labelModel_gp _ _ _ _ _ _ () () () ()).trans ?_)
    refine if_congr ?_ (by simp) rfl
    constructor <;> rintro ⟨_, _, _, _⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | assumption | exact Eq.symm (by assumption)
  · have hs : oT.sign (T.ordTetrahedronEquiv σ) = -1 :=
      (Int.units_eq_one_or _).resolve_left fun h => hp (hiff.2 h)
    rw [if_neg hp, hs]
    refine (StateSum.negWeight_isoVec_isoCovec hcyc (e _) (e _) (e _) (e _) (e _) (e _)
      _ _ _ _).trans ((labelModel_gn _ _ _ _ _ _ () () () ()).trans ?_)
    refine if_congr ?_ (by simp) rfl
    constructor <;> rintro ⟨_, _, _, _⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | assumption | exact Eq.symm (by assumption)

end TensorCat.VecG
