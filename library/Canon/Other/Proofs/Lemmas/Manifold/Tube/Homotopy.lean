import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup

/-!
# The exterior of a tube and the complement of its core

The inclusion of the exterior of a tube in the complement of the core is a homotopy equivalence,
so it induces an isomorphism of fundamental groups.

## Main results

* `Canon.IsTube.exists_exteriorHomotopyEquiv`
* `Canon.IsTube.bijective_map_knotExteriorToCompl`
-/

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {τ : SolidTorus → X}

/-- The inclusion of the exterior in the complement of the core is a homotopy equivalence. -/
theorem IsTube.exists_exteriorHomotopyEquiv (hτ : IsTube τ) :
    ∃ e : ContinuousMap.HomotopyEquiv (knotExterior τ) ↥(tubeCore τ)ᶜ,
      e.toFun = knotExteriorToCompl τ := by
  obtain ⟨r, hra, hom⟩ := hτ.exists_exteriorRetraction
  exact ⟨⟨knotExteriorToCompl τ, r,
    by rw [show r.comp (knotExteriorToCompl τ) = ContinuousMap.id _ from ContinuousMap.ext hra],
    hom⟩, rfl⟩

/-- The inclusion of the exterior induces an isomorphism of fundamental groups. -/
theorem IsTube.bijective_map_knotExteriorToCompl (hτ : IsTube τ) (a : knotExterior τ) :
    Function.Bijective (FundamentalGroup.map (knotExteriorToCompl τ) a) := by
  refine ⟨fun g g' h => ?_, hτ.surjective_map_knotExteriorToCompl a⟩
  obtain ⟨r, hra, -⟩ := hτ.exists_exteriorRetraction
  induction g using Quotient.inductionOn with | _ l
  induction g' using Quotient.inductionOn with | _ l'
  have h2 := congrArg (FundamentalGroup.mapOfEq r (hra a)) h
  have hl : ∀ m : Path a a,
      FundamentalGroup.mapOfEq r (hra a)
          (FundamentalGroup.map (knotExteriorToCompl τ) a ⟦m⟧) = ⟦m⟧ := fun m => by
    refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hra (m t)))
  exact (hl l).symm.trans (h2.trans (hl l'))

end Canon
