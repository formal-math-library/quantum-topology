/-
The skein module at `A = -1` as the algebra of links under disjoint union.
-/
import Canon.Lemmas.Skein.UnionProductExists

/-!
# The algebra of links under disjoint union at `A = -1`

In an oriented 3-manifold the product `L L' = L ∪ L'` of disjoint links makes the skein module over
`ℂ` at `A = -1` a commutative algebra whose unit is the empty link.  The linear isomorphisms onto
commutative algebras which respect disjoint union are the isomorphisms of algebras from this one.

## Main results

* `Skein.SkeinModule.isUnionAlgebra_iff`: the isomorphisms which respect disjoint union are those
  which carry the product of links to the product of the algebra.
* `Skein.SkeinModule.exists_isUnionAlgebra`: every oriented 3-manifold has one.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- **The algebra of links.**  Let `μ` be the product of the skein module at `A = -1` for which two
disjoint links have their union as product.  A linear isomorphism onto a commutative algebra makes
the skein module an algebra under disjoint union if and only if it carries `μ` to the product and
the empty link to the unit. -/
theorem isUnionAlgebra_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {μ : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1)}
    (hμ : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      μ (mk o ℂ (-1) L) (mk o ℂ (-1) L') = mk o ℂ (-1) L'')
    {V : Type*} [CommRing V] [Algebra ℂ V] (e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V) :
    IsUnionAlgebra e ↔ e (mk o ℂ (-1) ∅) = 1 ∧ ∀ x y, e (μ x y) = e x * e y := by
  refine ⟨fun h => ⟨h.1, fun x y => ?_⟩, fun h => ⟨h.1, fun L L' L'' hd hu => ?_⟩⟩
  · have key : μ.compr₂ (e : SkeinModule o ℂ (-1) →ₗ[ℂ] V) =
        (LinearMap.mul ℂ V).compl₁₂ (e : SkeinModule o ℂ (-1) →ₗ[ℂ] V) e :=
      bilinear_ext_of_disjoint o hE fun L L' L'' hd hu => by
        simpa [hμ L L' L'' hd hu] using h.2 L L' L'' hd hu
    exact LinearMap.congr_fun₂ key x y
  · rw [← hμ L L' L'' hd hu]
    exact h.2 _ _

/-- The skein module at `A = -1` of every oriented 3-manifold is a commutative algebra under
disjoint union. -/
theorem exists_isUnionAlgebra {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) :
    ∃ (V : Type u) (_ : CommRing V) (_ : Algebra ℂ V) (e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V),
      IsUnionAlgebra e := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_bilinear_union o hE
  obtain ⟨hcomm, hassoc, hone⟩ := bilinear_union_laws o hE hμ
  let _ : CommRing (SkeinModule o ℂ (-1)) :=
    { (inferInstance : AddCommGroup (SkeinModule o ℂ (-1))) with
      mul := fun x y => μ x y
      one := mk o ℂ (-1) ∅
      mul_assoc := hassoc
      mul_comm := hcomm
      one_mul := hone
      mul_one := fun x => (hcomm _ _).trans (hone x)
      zero_mul := fun x => by simp [HMul.hMul]
      mul_zero := fun x => by simp [HMul.hMul]
      left_distrib := fun x y z => (μ x).map_add y z
      right_distrib := fun x y z => by simp [HMul.hMul] }
  let _ : Algebra ℂ (SkeinModule o ℂ (-1)) := Algebra.ofModule
    (fun r x y => LinearMap.congr_fun (μ.map_smul r x) y) fun r x y => (μ x).map_smul r y
  exact ⟨_, inferInstance, inferInstance,
    { Equiv.refl (SkeinModule o ℂ (-1)) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl },
    (isUnionAlgebra_iff o hE hμ _).2 ⟨rfl, fun _ _ => rfl⟩⟩

end Skein.SkeinModule
