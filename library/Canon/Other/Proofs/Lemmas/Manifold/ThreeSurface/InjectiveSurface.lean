import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep

/-!
# π₁-injective surfaces with a given trace on the boundary

Compressing as long as possible turns a smooth two-sided surface into a π₁-injective one that
meets the boundary of the manifold in the same set.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_isPi1Injective`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

/-- A constant is a labelling of every subset by a point with the trivial action. -/
def Labelling.punit {x₀ : M} (W : Set M) :
    Labelling (fun (_ : FundamentalGroup M x₀) (v : Unit) => v) W where
  toFun _ _ _ := ()
  map_loop _ _ _ _ := rfl
  map_path _ _ _ _ _ _ _ := rfl

/-- In a compact 3-manifold a smooth two-sided surface can be compressed to a π₁-injective one
with the same trace on the boundary. -/
theorem IsSmoothTwoSidedSurface.exists_isPi1Injective [T2Space M] [CompactSpace M]
    (hS : IsSmoothTwoSidedSurface S) :
    ∃ S', IsSmoothTwoSidedSurface S' ∧ S' ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧
      IsPi1Injective S' := by
  induction hm : surfaceMeasure S using WellFoundedLT.induction generalizing S with
  | _ m ih =>
    by_cases hinj : IsPi1Injective S
    · exact ⟨S, hS, rfl, hinj⟩
    · have hne : Nonempty S := not_isEmpty_iff.1 fun h => hinj fun x => isEmptyElim x
      obtain ⟨x₀⟩ := hne
      have hL : IsLabelledSurface (fun (_ : FundamentalGroup M (x₀ : M)) (v : Unit) => v)
          (fun _ (v : Unit) => v) S :=
        ⟨hS, ⟨Labelling.punit _⟩, ⟨Labelling.punit _⟩⟩
      obtain ⟨S₁, h₁, hb, hlt⟩ := hL.exists_lt_of_not_isPi1Injective hinj
      obtain ⟨S', h', hb', hinj'⟩ := ih _ (hm ▸ hlt) h₁.smooth rfl
      exact ⟨S', h', hb'.trans hb, hinj'⟩

end Canon

end
