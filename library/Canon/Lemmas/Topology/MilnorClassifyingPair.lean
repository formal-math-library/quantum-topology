import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.Topology.AssociatedFrameMap
import Canon.Topology.ClassifyingReduction

/-!
# Classifying pairs over Milnor's classifying space

A continuous homomorphism from a topological group to the orthogonal group turns Milnor's universal
bundle into a vector bundle with inner product over Milnor's classifying space, and the infinite
join maps equivariantly to its orthonormal frames.

## Main results

* `MilnorJoin.exists_isClassifyingReduction`
-/

open Bundle

namespace MilnorJoin

/-- **A continuous homomorphism to the orthogonal group has a classifying pair** over Milnor's
classifying space. -/
theorem exists_isClassifyingReduction {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (E : Base G → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
      (φ : Point G → (orthonormalFrameBundle n E).TotalSpace),
      IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (proj G) φ := by
  obtain ⟨E, e₁, e₂, e₃, e₄, e₅, e₆, φ, hφ⟩ :=
    CobordismGeneral.StructureGroup.exists_frameMap isPrincipalBundle_proj χ
  refine ⟨E, e₁, e₂, e₃, e₄, e₅, e₆, φ, isPrincipalBundle_proj, ⟨inferInstance, fun k p => ?_⟩, hφ⟩
  rcases k with _ | k
  · exact (HomotopyGroup.pi0EquivZerothHomotopy (X := Point G) (x := p)).subsingleton
  · exact HomotopyGroup.subsingleton_of_contractibleSpace p

end MilnorJoin
